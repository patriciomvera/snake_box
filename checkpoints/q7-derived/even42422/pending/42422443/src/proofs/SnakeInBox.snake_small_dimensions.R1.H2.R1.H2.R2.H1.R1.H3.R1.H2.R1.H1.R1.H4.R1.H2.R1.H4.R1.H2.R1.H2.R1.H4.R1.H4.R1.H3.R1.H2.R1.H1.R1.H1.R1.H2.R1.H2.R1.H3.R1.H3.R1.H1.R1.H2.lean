import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s28958 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117015860944044056) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 860288695038050342) (lf 1400875) (lf 1400875)) (node (lf 991319) (lf 129756331606064) (lf 991319) (lf 991319)) (lf 139105067245757)) (node (node (lf 10537279629) (lf 954858784151732270) (lf 10537279629) (lf 10537279629)) (node (lf 11363716799950966136852) (lf 1062960569982378058) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 139103322218653) (lf 990906280787542090) (lf 139103322218653) (lf 139103322218653)) (lf 3408153)) (node (node (lf 1237015) (lf 138550948364346) (lf 1237015) (lf 1237015)) (node (lf 516143) (lf 13960265864) (lf 516143) (lf 516143)) (lf 136355080093864) (lf 3244381)) (node (node (lf 188431) (lf 9150593983432754987092) (lf 188431) (lf 188431)) (node (lf 123159329751184) (lf 936849887495389204) (lf 123159329751184) (lf 123159329751184)) (lf 139104664576213) (lf 100065222246416))) (node (node (node (lf 106501) (lf 819740899189112860) (lf 106501) (lf 106501)) (node (lf 15906349227) (lf 103360468844592) (lf 15906349227) (lf 15906349227)) (node (lf 104576584825608357357961242) (lf 9002857882564526833714) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9335178535360133824700)) (node (node (lf 1187857) (lf 12214255668) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 828739306377379852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1843297) (lf 3162407)) (node (node (lf 6107389979) (lf 138552290541646) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575395639430) (lf 666609713886167052) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1941613) (lf 3457393)) (node (node (lf 2214830105) (lf 105015709597752) (lf 2214830105) (lf 2214830105)) (node (lf 8043744303020015894674) (lf 1044956069761875988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130775) (lf 783712100156669976))) (node (node (node (lf 13356032135) (lf 8043735265026314502172) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 846774592856358962) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810525) (lf 8117477220718175928376) (lf 1810525) (lf 1810525)) (lf 2056383)) (node (node (lf 936836693155233932) (lf 123151745384500) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16644513974) (lf 127554490007590) (lf 16644513974) (lf 16644513974)) (lf 1925351) (lf 3424567)) (node (node (lf 85835946946058649289785356) (lf 15033303136) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1053962173196812426) (lf 1044936278015410188) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16040911023) (lf 3506557)) (node (node (lf 15302197380) (lf 134149546344543) (lf 15302197380) (lf 15302197380)) (node (lf 958549) (lf 828760191729549360) (lf 958549) (lf 958549)) (lf 136905641238713) (lf 117653515960344))) (node (node (node (lf 11476787339) (lf 837761894768394280) (lf 11476787339) (lf 11476787339)) (node (lf 133053122240658) (lf 127556168155196) (lf 133053122240658) (lf 133053122240658)) (node (lf 68725987057693) (lf 936859785784541244) (lf 68725987057693) (lf 68725987057693)) (lf 3482023)) (node (node (lf 1220629) (lf 136351656640566) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 1098976174741028914) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16040927463) (lf 3260747)) (node (node (lf 103914386137229) (lf 1008923970718318668) (lf 103914386137229) (lf 103914386137229)) (node (lf 114912858300615) (lf 1044956069225005068) (lf 114912858300615) (lf 114912858300615)) (lf 16443662515) (lf 14631329882)) (node (node (lf 1035927981531652230) (lf 105013292957716) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 135804116164807) (lf 108864268107824) (lf 135804116164807) (lf 135804116164807)) (lf 16846315739) (lf 16643981336)))) (node (node (node (node (lf 1106053) (lf 1135043453861691416) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 93464864096298) (lf 11745452171) (lf 11745452171)) (node (lf 8120967253) (lf 1062970465587003440) (lf 8120967253) (lf 8120967253)) (lf 141304224719069)) (node (node (lf 3154255887) (lf 837765193303277614) (lf 3154255887) (lf 3154255887)) (node (lf 93694038668630720082395158) (lf 15570960479) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9298167940976811344028) (lf 8707854105766852788298) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3375389)) (node (node (lf 12282159251) (lf 13825065036) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 114362766393418) (lf 1630403) (lf 1630403)) (lf 7315742763) (lf 3408225)) (node (node (lf 1319063) (lf 9150593984532266614870) (lf 1319063) (lf 1319063)) (node (lf 12470512453668972429395) (lf 9002839851673342902292) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 139104664461525) (lf 116557896908816))) (node (node (node (lf 1122437) (lf 117658213859356) (lf 1122437) (lf 1122437)) (node (lf 1941645) (lf 13960208432) (lf 1941645) (lf 1941645)) (node (lf 121510733439131) (lf 1099005864373551154) (lf 121510733439131) (lf 121510733439131)) (lf 1056863)) (node (node (lf 10035244966473436872716) (lf 1135009369000722484) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 31339772813337) (lf 127552745177100) (lf 31339772813337) (lf 31339772813337)) (lf 1153045214564942032) (lf 3244331)) (node (node (lf 14698127515) (lf 14227996756) (lf 14698127515) (lf 14698127515)) (node (lf 12175328519692063703115) (lf 8707529812508821061644) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 13429788191944845590604) (lf 3178869)) (node (node (lf 6509830169) (lf 13288669279) (lf 6509830169) (lf 6509830169)) (node (lf 1744981) (lf 9003074038853966594068) (lf 1744981) (lf 1744981)) (lf 16577781975) (lf 85769423388696))) (node (node (node (lf 756683911430455428) (lf 8265105201110486532124) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695688721) (lf 127556168073266) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332555816989) (lf 990906279579582520) (lf 53332555816989) (lf 53332555816989)) (lf 1958079)) (node (node (lf 5570207763) (lf 116555749425204) (lf 5570207763) (lf 5570207763)) (node (lf 67624059232307) (lf 101164197019696) (lf 67624059232307) (lf 67624059232307)) (lf 1925315) (lf 3391803)) (node (node (lf 85837127663780156267462668) (lf 16912449648) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5167996941) (lf 1044938477038698508) (lf 5167996941) (lf 5167996941)) (lf 1657395039200723052) (lf 3408255)) (node (node (lf 100617059377319) (lf 76972189679628) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241820693) (lf 990889780730806320) (lf 6241820693) (lf 6241820693)) (lf 1153058410315284664) (lf 100060658843672))) (node (node (node (lf 13624500363) (lf 119858042454056) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579221) (lf 13960265823) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718491165) (lf 945870283574231100) (lf 68725718491165) (lf 68725718491165)) (lf 3326221)) (node (node (lf 46732801187861) (lf 1008906378532192310) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548349) (lf 114361558433848) (lf 1548349) (lf 1548349)) (lf 16040911047) (lf 3408207)) (node (node (lf 6936696433977169445004) (lf 1135026961187029068) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 114912858267791) (lf 801722100888240148) (lf 114912858267791) (lf 114912858267791)) (lf 16846315699) (lf 16913031292)) (node (node (lf 1333096279248805926) (lf 860288693830090772) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1108007568553951430) (lf 990895278289027120) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16846119099) (lf 119852807847960)))) (node (node (node (node (lf 1138823) (lf 95667980976156) (lf 1138823) (lf 1138823)) (node (lf 15771984011) (lf 114360618573866) (lf 15771984011) (lf 15771984011)) (node (lf 8120868889) (lf 1099008059235991600) (lf 8120868889) (lf 8120868889)) (lf 139104664527069)) (node (node (lf 9731956871) (lf 117659421818926) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957911) (lf 127558114336860) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 1062970472298020956) (lf 794719) (lf 794719)) (lf 3490077)) (node (node (lf 14429905047) (lf 15033172044) (lf 14429905047) (lf 14429905047)) (node (lf 1459221260487196676) (lf 15570960520) (lf 1459221260487196676) (lf 1459221260487196676)) (lf 15906726091) (lf 3514795)) (node (node (lf 1269903) (lf 1135043453861691504) (lf 1269903) (lf 1269903)) (node (lf 118211795902611) (lf 127556637589524) (lf 118211795902611) (lf 118211795902611)) (lf 1117027414004498644) (lf 9664593936))) (node (node (node (lf 9597689991) (lf 136349911810076) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 120952655151152) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 138003407855819) (lf 8117414170323392626744) (lf 138003407855819) (lf 138003407855819)) (lf 909407)) (node (node (lf 114908697059469) (lf 14362001460) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524279136281) (lf 828743704423890964) (lf 66524279136281) (lf 66524279136281)) (lf 1153045214564843680) (lf 3162419)) (node (node (lf 14698111115) (lf 123159664394326) (lf 14698111115) (lf 14698111115)) (node (lf 12175328519692063694858) (lf 945832893065068556) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 138554371817700) (lf 3424633)) (node (node (lf 15100813457) (lf 115457848500306) (lf 15100813457) (lf 15100813457)) (node (lf 6241820755) (lf 114360618188842) (lf 6241820755) (lf 6241820755)) (lf 2039929) (lf 92366493253656))) (node (node (node (lf 92368641532036) (lf 9150593952646429409308) (lf 92368641532036) (lf 92368641532036)) (node (lf 92487031301390908245950482) (lf 127556168122424) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725718605901) (lf 8117513249515194957880) (lf 68725718605901) (lf 68725718605901)) (lf 8658067553)) (node (node (lf 12013707411) (lf 102266795671606) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 120955406614576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 893029) (lf 3350935)) (node (node (lf 121506572230805) (lf 981897974504865868) (lf 121506572230805) (lf 121506572230805)) (node (lf 7315628109) (lf 8117477196528920117260) (lf 7315628109) (lf 7315628109)) (lf 1657395039200722992) (lf 13087506460)) (node (node (lf 127005875314855) (lf 909804095509356556) (lf 127005875314855) (lf 127005875314855)) (node (lf 134704470319253) (lf 108863999639600) (lf 134704470319253) (lf 134704470319253)) (lf 2056315) (lf 102259682131992))) (node (node (node (lf 9887797105876965343236) (lf 138549740404776) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64324987412501) (lf 15570878655) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709890978005) (lf 1098992670905106492) (lf 123709890978005) (lf 123709890978005)) (lf 3457297)) (node (node (lf 83418980840616371656237060) (lf 12482871354) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 68723570810909) (lf 1098979473275912248) (lf 68723570810909) (lf 68723570810909)) (lf 15503777959) (lf 3162451)) (node (node (lf 8117414155484147122316) (lf 7896161339924160348238) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8191291231262545068174) (lf 945837291111579668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727597867093) (lf 954842291477086224)) (node (node (lf 101716168335497) (lf 909808494965243924) (lf 101716168335497) (lf 101716168335497)) (node (lf 9076798001593970114710) (lf 13960265776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727329366077) (lf 1008919572671741976)))) (node (node (node (node (lf 1597579) (lf 1008892084880834588) (lf 1597579) (lf 1597579)) (node (lf 1548459) (lf 1098983323848310826) (lf 1548459) (lf 1548459)) (node (lf 991257) (lf 936852088531943474) (lf 991257) (lf 991257)) (lf 9445872513900345131228)) (node (node (lf 13892706443) (lf 136351119769646) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 129757942218847) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 9003002015344788996178) (lf 1843423) (lf 1843423)) (lf 3440927)) (node (node (lf 10330428900450345598996) (lf 116562057658446) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 127008023044231) (lf 1062970467466182748) (lf 127008023044231) (lf 127008023044231)) (lf 16846250187) (lf 3342701)) (node (node (lf 1564823) (lf 105014501638182) (lf 1564823) (lf 1564823)) (node (lf 120410953375891) (lf 127557308678164) (lf 120410953375891) (lf 120410953375891)) (lf 8121147447) (lf 981863889644388368))) (node (node (node (lf 11208351879) (lf 981870486714155036) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 134153237332016) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191345281055680184474) (lf 114362498351160) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105583)) (node (node (lf 114909770817677) (lf 16643981364) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524279021593) (lf 945837294735736852) (lf 66524279021593) (lf 66524279021593)) (lf 1892581) (lf 3424565)) (node (node (lf 33537050976269) (lf 123159932829786) (lf 33537050976269) (lf 33537050976269)) (node (lf 129207314768011) (lf 6936804511016068513804) (lf 129207314768011) (lf 129207314768011)) (lf 7449731119) (lf 3375485)) (node (node (lf 417827) (lf 15571083400) (lf 417827) (lf 417827)) (node (lf 64327135158293) (lf 6789203553321033809962) (lf 64327135158293) (lf 64327135158293)) (lf 136905775554745) (lf 1135002771930857496))) (node (node (node (lf 9597722763) (lf 11274715176) (lf 9597722763) (lf 9597722763)) (node (lf 133602945163411) (lf 909832140706365500) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057749) (lf 9003074058645175894072) (lf 68725987057749) (lf 68725987057749)) (lf 17249050849)) (node (node (lf 12013756563) (lf 116560447045686) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 846774595607822386) (lf 102816351084699) (lf 102816351084699)) (lf 1908965) (lf 3260741)) (node (node (lf 103914654638229) (lf 1008922871206674508) (lf 103914654638229) (lf 103914654638229)) (node (lf 1695823) (lf 990906276626792460) (lf 1695823) (lf 1695823)) (lf 7718199347) (lf 1597516)) (node (node (lf 819750800968704134) (lf 1062954524816015372) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 134154714497172) (lf 990893079265738800) (lf 134154714497172) (lf 134154714497172)) (lf 16980599027) (lf 14362001432))) (node (node (node (lf 86321394720907) (lf 9298275998224501112872) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325524299797) (lf 114362766057546) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733455517) (lf 1099005865044639804) (lf 121510733455517) (lf 121510733455517)) (lf 3227925)) (node (node (lf 116558702747794) (lf 119859250413626) (lf 116558702747794) (lf 116558702747794)) (node (lf 16980091037) (lf 127555966402620) (lf 16980091037) (lf 16980091037)) (lf 136355080093924) (lf 3391835)) (node (node (lf 778273) (lf 9150593980134220103758) (lf 778273) (lf 778273)) (node (lf 123709085573265) (lf 1098959680723877908) (lf 123709085573265) (lf 123709085573265)) (lf 112434528969722038816768052) (lf 92368640737296)) (node (node (lf 15637881001) (lf 127553281712148) (lf 15637881001) (lf 15637881001)) (node (lf 5839167513) (lf 127556905418800) (lf 5839167513) (lf 5839167513)) (lf 114852675792889672658288700) (lf 1135023662652096536))))) (node (node (node (node (node (lf 155653) (lf 1135030259721961496) (lf 155653) (lf 155653)) (node (lf 10994736874783047434250) (lf 127556167974950) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 712729) (lf 134154378182704) (lf 712729) (lf 712729)) (lf 139105067180253)) (node (node (lf 10537246853) (lf 1135002771930906670) (lf 10537246853) (lf 10537246853)) (node (lf 1499191) (lf 115462680338514) (lf 1499191) (lf 1499191)) (node (lf 139103053717661) (lf 127557309120586) (lf 139103053717661) (lf 139103053717661)) (lf 3424537)) (node (node (lf 3691192343) (lf 963872580610654266) (lf 3691192343) (lf 3691192343)) (node (lf 1564859) (lf 15570878600) (lf 1564859) (lf 1564859)) (lf 136355080077480) (lf 3277149)) (node (node (lf 778255) (lf 9298167936022699835476) (lf 778255) (lf 778255)) (node (lf 15034097808) (lf 7748461254658811691028) (lf 15034097808) (lf 15034097808)) (lf 139104933028069) (lf 102264245534736))) (node (node (node (lf 172037) (lf 102265050841116) (lf 172037) (lf 172037)) (node (lf 15906201741) (lf 13289119792) (lf 15906201741) (lf 15906201741)) (node (lf 104576584825608357357895706) (lf 8117477217419641045042) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445872510601273245884)) (node (node (lf 26939175854093) (lf 100060658843700) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653868811560468630) (lf 909804099670196236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12987084341976450695200) (lf 3424553)) (node (node (lf 10537361555) (lf 117661971955796) (lf 10537361555) (lf 10537361555)) (node (lf 8486466157489704943750) (lf 6789068428839538032652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 68727060930637) (lf 3482023)) (node (node (lf 2214830097) (lf 101164197339192) (lf 2214830097) (lf 2214830097)) (node (lf 8929188018558074372242) (lf 8707854076080038838292) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16712130743) (lf 10469212184))) (node (node (node (lf 7305658333200028598407) (lf 8265096193911231774748) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 114362028539954) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332555817045) (lf 8707773031077955321912) (lf 53332555817045) (lf 53332555817045)) (lf 2023663)) (node (node (lf 936836693155233928) (lf 138546787221556) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16644513960) (lf 108863060770858) (lf 16644513960) (lf 16644513960)) (lf 1990887) (lf 3506487)) (node (node (lf 85837127537679366701088780) (lf 136354475212896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8634058124478159274122) (lf 8707691942095406694412) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040714415) (lf 3539325)) (node (node (lf 1368103) (lf 860268902083624972) (lf 1368103) (lf 1368103)) (node (lf 696341) (lf 846774590507466800) (lf 696341) (lf 696341)) (lf 141303956185273) (lf 123151745187864))) (node (node (node (lf 13624270987) (lf 11274911784) (lf 13624270987) (lf 13624270987)) (node (lf 133053390676114) (lf 127555966066748) (lf 133053390676114) (lf 133053390676114)) (node (lf 68725718556749) (lf 8117477222917199183932) (lf 68725718556749) (lf 68725718556749)) (lf 3383707)) (node (node (lf 29139004497941) (lf 138550679928886) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029082) (lf 846777894142705720) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16577798375) (lf 3293515)) (node (node (lf 121506572181645) (lf 1117010363385823308) (lf 121506572181645) (lf 121506572181645)) (node (lf 131405666967755) (lf 8707854071681992327180) (lf 131405666967755) (lf 131405666967755)) (lf 16577880275) (lf 15033983072)) (node (node (lf 1384489) (lf 81370236190740) (lf 1384489) (lf 1384489)) (node (lf 118211661586583) (lf 909830483788398640) (lf 118211661586583) (lf 118211661586583)) (lf 16846315707) (lf 16912449560)))) (node (node (node (node (lf 1138821) (lf 92369446043676) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 860285396771553322) (lf 15772016811) (lf 15772016811)) (node (lf 6510256153) (lf 1098999263142838320) (lf 6510256153) (lf 6510256153)) (lf 141304224719037)) (node (node (lf 5301739535) (lf 9297996778346138517550) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 129756331606111) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232520860) (lf 1062977068965134410) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3391773)) (node (node (lf 14429642899) (lf 14227767372) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 127556905926730) (lf 1663171) (lf 1663171)) (lf 7181262891) (lf 3440993)) (node (node (lf 1319055) (lf 1008926170815397978) (lf 1319055) (lf 1319055)) (node (lf 12470404365078758055954) (lf 936852086518677524) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 9298276040563618513108) (lf 117657408552976))) (node (node (node (lf 10000375941) (lf 119857237147676) (lf 10000375941) (lf 10000375941)) (node (lf 129754989936780) (lf 13959422000) (lf 129754989936780) (lf 129754989936780)) (node (lf 138003542139083) (lf 7453331383668640809016) (lf 138003542139083) (lf 138003542139083)) (lf 1007727)) (node (node (lf 1225005489071464462) (lf 622644) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 66524279136309) (lf 1062926487001071628) (lf 66524279136309) (lf 66524279136309)) (lf 1013431976714698912) (lf 3260715)) (node (node (lf 12550627475) (lf 136353669906516) (lf 12550627475) (lf 12550627475)) (node (lf 12175256455500821782538) (lf 828739301008605196) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 13429788193594314358860) (lf 3277173)) (node (node (lf 6509830161) (lf 14966898824) (lf 6509830161) (lf 6509830161)) (node (lf 696403) (lf 1044936279760240678) (lf 696403) (lf 696403)) (lf 16577781943) (lf 1134992876326060056))) (node (node (node (lf 79174032212100) (lf 963856089681149980) (lf 79174032212100) (lf 79174032212100)) (node (lf 62125695639569) (lf 860290895269298232) (lf 62125695639569) (lf 62125695639569)) (node (lf 51133398294605) (lf 127557308973112) (lf 51133398294605) (lf 51133398294605)) (lf 9445859000902036996286)) (node (node (lf 5570453523) (lf 1008926169741606964) (lf 5570453523) (lf 5570453523)) (node (lf 94902964506261946789871642) (lf 103363220308016) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1990851) (lf 3440955)) (node (node (lf 85837127663781805736230924) (lf 138555109113976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 59929625469003) (lf 8707709956493916209164) (lf 59929625469003) (lf 59929625469003)) (lf 13577380161132323242032) (lf 3539327)) (node (node (lf 96218610196615) (lf 860288693293219852) (lf 96218610196615) (lf 96218610196615)) (node (lf 7852433429) (lf 127555294609456) (lf 7852433429) (lf 7852433429)) (lf 1121531563521933496) (lf 100063074762776))) (node (node (node (lf 7453250302387237781643) (lf 123156577386536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 14966980806) (lf 64325255864371) (lf 64325255864371)) (node (lf 105181121531399715726983244) (lf 990906279848017980) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3375377)) (node (node (lf 83418980840616371656237074) (lf 1116992771199696950) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 33539064504349) (lf 990893082218823736) (lf 33539064504349) (lf 33539064504349)) (lf 16040911015) (lf 3457359)) (node (node (lf 8117288054694580748428) (lf 1117015860944044108) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 131405666967695) (lf 828743699055116308) (lf 131405666967695) (lf 131405666967695)) (lf 16309182643) (lf 702640708586242064)) (node (node (lf 12416524455) (lf 828743701672427540) (lf 12416524455) (lf 12416524455)) (node (lf 999917328870719638) (lf 127555965780016) (lf 999917328870719638) (lf 999917328870719638)) (lf 9298289549712696230074) (lf 123151745384472)))) (node (node (node (node (lf 1204359) (lf 10469408796) (lf 1204359) (lf 1204359)) (node (lf 102816082649227) (lf 990896932791222314) (lf 102816082649227) (lf 102816082649227)) (node (lf 991329) (lf 6936804531906789441586) (lf 991329) (lf 991329)) (lf 139104664527037)) (node (node (lf 11745239183) (lf 119858445107246) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669491) (lf 127558113550428) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 1098999269317050460) (lf 778331) (lf 778331)) (lf 3522845)) (node (node (lf 963870385950048390) (lf 917580) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127008023109831) (lf 129756331835500) (lf 127008023109831) (lf 127008023109831)) (lf 15906726059) (lf 3539297)) (node (node (lf 1564827) (lf 105012756807692) (lf 1564827) (lf 1564827)) (node (lf 133605361361107) (lf 1062958373643583508) (lf 133605361361107) (lf 133605361361107)) (lf 1135041812513980628) (lf 136349106503696))) (node (node (node (lf 10134560903) (lf 138548935098396) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 15570821168) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410684874907) (lf 1044938479991488568) (lf 120410684874907) (lf 120410684874907)) (lf 115457138689183988937637950)) (node (node (lf 114908697059465) (lf 14630469684) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638497305) (lf 846758102933405716) (lf 31339638497305) (lf 31339638497305)) (lf 876645) (lf 3227955)) (node (node (lf 14698373275) (lf 14362214486) (lf 14698373275) (lf 14698373275)) (node (lf 129207314800843) (lf 990868890009862156) (lf 129207314800843) (lf 129207314800843)) (lf 1957999) (lf 3449251)) (node (node (lf 123156108116112) (lf 120955406639196) (lf 123156108116112) (lf 123156108116112)) (node (lf 64327672045651) (lf 990885382684278826) (lf 64327672045651) (lf 64327672045651)) (lf 8121131065) (lf 1134999473395925016))) (node (node (node (lf 2885787659) (lf 9298167905236374257692) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 127555697631288) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398229021) (lf 8707854095871248138296) (lf 51133398229021) (lf 51133398229021)) (lf 8658034801)) (node (node (lf 14161191059) (lf 9297996782744185028662) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 15570370608) (lf 103916399648939) (lf 103916399648939)) (lf 958565) (lf 3547567)) (node (node (lf 103914386186381) (lf 1008919572671742028) (lf 103914386186381) (lf 103914386186381)) (node (lf 6241755149) (lf 1044946173620207628) (lf 6241755149) (lf 6241755149)) (lf 1657395039200706608) (lf 13087653934)) (node (node (lf 100617059360903) (lf 114358605307916) (lf 100617059360903) (lf 100617059360903)) (node (lf 134705007206549) (lf 909828284765110320) (lf 134705007206549) (lf 134705007206549)) (lf 8389615707) (lf 622616))) (node (node (node (lf 9887797112474236461066) (lf 954855485617045544) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 33538930286613) (lf 15570878559) (lf 33538930286613) (lf 33538930286613)) (node (lf 139103322218715) (lf 1044956072446230588) (lf 139103322218715) (lf 139103322218715)) (lf 3490065)) (node (node (lf 117108525670547) (lf 113262180548666) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107357) (lf 108864268730428) (lf 12685107357) (lf 12685107357)) (lf 9076870068535266164902) (lf 3227987)) (node (node (lf 8117414157133615890572) (lf 8265096221399022469198) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8781650092566125297806) (lf 990873288056373268) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 68727597867061) (lf 702640710196887568)) (node (node (lf 128105521160359) (lf 114359142178836) (lf 128105521160359) (lf 128105521160359)) (node (lf 6510272597) (lf 15570878512) (lf 6510272597) (lf 6510272597)) (lf 68727329235005) (lf 1008922871206674456)))) (node (node (node (node (lf 1597587) (lf 85769423585308) (lf 1597587) (lf 1597587)) (node (lf 1400973) (lf 105015306240048) (lf 1400973) (lf 1400973)) (node (lf 12691900407449786155032) (lf 7748479285549995622450) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 9445872513900345131196)) (node (node (lf 11745222791) (lf 138550143057966) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 134155988795487) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 9003074072938827055186) (lf 1827035) (lf 1827035)) (lf 3473695)) (node (node (lf 1269787) (lf 117661569302606) (lf 1269787) (lf 1269787)) (node (lf 1035945575865442498) (lf 129757942448236) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16846250155) (lf 3285391)) (node (node (lf 1564815) (lf 12818907184) (lf 1564815) (lf 1564815)) (node (lf 133605092909203) (lf 8117513229723985657876) (lf 133605092909203) (lf 133605092909203)) (lf 7986667575) (lf 954842293356625936))) (node (node (node (lf 13355835527) (lf 1008892084881031196) (lf 13355835527) (lf 13355835527)) (node (lf 855780147877691534) (lf 860288695843356722) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029675162) (lf 127556637884472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105535)) (node (node (lf 114909770817673) (lf 16912449588) (lf 114909770817673) (lf 114909770817673)) (node (lf 136901614297257) (lf 127553282048020) (lf 136901614297257) (lf 136901614297257)) (lf 1925349) (lf 3506485)) (node (node (lf 51129237020685) (lf 14630649946) (lf 51129237020685) (lf 51129237020685)) (node (lf 1053962173398212802) (lf 7453313345080875483148) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16040943823) (lf 3391869)) (node (node (lf 1384581) (lf 129755190984812) (lf 1384581) (lf 1384581)) (node (lf 761941) (lf 1044936280028676138) (lf 761941) (lf 761941)) (lf 136905775456441) (lf 426008))) (node (node (node (lf 10403029131) (lf 1134999473396023336) (lf 10403029131) (lf 10403029131)) (node (lf 133603213598867) (lf 114361826533436) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555767837) (lf 114362498383932) (lf 53332555767837) (lf 53332555767837)) (lf 17249018081)) (node (node (lf 14161240211) (lf 119858981978166) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109995) (lf 108863597641778) (lf 138001260109995) (lf 138001260109995)) (lf 16443613413) (lf 3293509)) (node (node (lf 121506840682645) (lf 116555749425228) (lf 121506840682645) (lf 121506840682645)) (node (lf 1504262754990153802) (lf 127557308612620) (lf 1504262754990153802) (lf 1504262754990153802)) (lf 16577896691) (lf 13826023502)) (node (node (lf 1035927981531660455) (lf 1098983321835044876) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1098999269653364884) (lf 127555697311792) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980599019) (lf 14630469656))) (node (node (node (lf 9731940491) (lf 819750793317351470) (lf 9731940491) (lf 9731940491)) (node (lf 11363464596172608782356) (lf 990902975072010314) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 139103053766813) (lf 9003074060844199149628) (lf 139103053766813) (lf 139103053766813)) (lf 3293461)) (node (node (lf 116558232961156) (lf 123157785346106) (lf 116558232961156) (lf 116558232961156)) (node (lf 138551150198940) (lf 1062952875280138300) (lf 138551150198940) (lf 138551150198940)) (lf 1117020816129425576) (lf 3473755)) (node (node (lf 221207) (lf 8265105231896812109908) (lf 221207) (lf 221207)) (node (lf 15034097870) (lf 6789203541226405904404) (lf 15034097870) (lf 15034097870)) (lf 112434676543674628493180980) (lf 95667175669776)) (node (node (lf 15637749897) (lf 1062954525352886292) (lf 15637749897) (lf 15637749897)) (node (lf 794711) (lf 1062960569982206000) (lf 794711) (lf 794711)) (lf 114852675792889672121417788) (lf 1008923970718318616))))) (node (node (node (node (node (lf 90119) (lf 136347495825432) (lf 90119) (lf 90119)) (node (lf 10994736881380117200906) (lf 1098983323579875366) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8120885273) (lf 990907372917112880) (lf 8120885273) (lf 8120885273)) (lf 139105067049149)) (node (node (lf 702640716170477700) (lf 100067235512366) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339772796967) (lf 120960238477404) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135030266232520916) (lf 1062963874825601098) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3473689)) (node (node (lf 5838675991) (lf 1008908577555447866) (lf 5838675991) (lf 5838675991)) (node (lf 1564855) (lf 129755660746860) (lf 1564855) (lf 1564855)) (lf 1925227) (lf 3318163)) (node (node (lf 86441664369572614215221262) (lf 8265123247394833252438) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728595) (lf 8117396136133673811988) (lf 1728595) (lf 1728595)) (lf 139104933028053) (lf 9664299024))) (node (node (node (lf 9463472261) (lf 10469605404) (lf 9463472261) (lf 9463472261)) (node (lf 1548429) (lf 111063492804656) (lf 1548429) (lf 1548429)) (node (lf 121510733439179) (lf 990906279176929330) (lf 121510733439179) (lf 121510733439179)) (lf 1056891)) (node (node (lf 1224996691971784716) (lf 100063074762804) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1515577) (lf 114358605643788) (lf 1515577) (lf 1515577)) (lf 141302345474257) (lf 3506473)) (node (node (lf 10537361547) (lf 119860995244116) (lf 10537361547) (lf 10537361547)) (node (lf 1663051) (lf 7453151215494289850380) (lf 1663051) (lf 1663051)) (lf 13429734148749317144652) (lf 3506545)) (node (node (lf 6509830173) (lf 105015978033212) (lf 6509830173) (lf 6509830173)) (node (lf 8929206032956583854226) (lf 9003001981259928535060) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16577880279) (lf 85767007469592))) (node (node (node (lf 92918464454791) (lf 954848890426392604) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941189333009) (lf 114361155444786) (lf 26941189333009) (lf 26941189333009)) (node (lf 53332555817037) (lf 9002920936257845018680) (lf 53332555817037) (lf 53332555817037)) (lf 2023615)) (node (node (lf 936836693155217544) (lf 963886874261880884) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1531963) (lf 114360618909738) (lf 1531963) (lf 1531963)) (lf 1892547) (lf 3522871)) (node (node (lf 85837127663781805736280084) (lf 138553498501216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 6241755211) (lf 7453331359479384997900) (lf 6241755211) (lf 6241755211)) (lf 1076488969238724782) (lf 3359103)) (node (node (lf 30239724216359) (lf 860280996711710732) (lf 30239724216359) (lf 30239724216359)) (node (lf 7852433429) (lf 114361155076144) (lf 7852433429) (lf 7852433429)) (lf 1153058410315284712) (lf 7516618776))) (node (node (node (lf 11476885643) (lf 116559507521576) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376620322962) (lf 1062954528037240892) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51132995575837) (lf 1044946176841433148) (lf 51132995575837) (lf 51132995575837)) (lf 3178765)) (node (node (lf 46731190542357) (lf 963870381587398710) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150619963546) (lf 108864000294968) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15638257863) (lf 3391821)) (node (node (lf 121508719730837) (lf 1008926169741606988) (lf 121508719730837) (lf 121508719730837)) (node (lf 114912858300559) (lf 1062977064804384780) (lf 114912858300559) (lf 114912858300559)) (lf 16577880243) (lf 1597552)) (node (node (lf 31339370061863) (lf 860285395295158292) (lf 31339370061863) (lf 31339370061863)) (node (lf 135804116164759) (lf 114361826246704) (lf 135804116164759) (lf 135804116164759)) (lf 16846250203) (lf 116553870311448)))) (node (node (node (node (lf 1204357) (lf 756690504405811228) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 860288695306485802) (lf 12550758539) (lf 12550758539)) (node (lf 991317) (lf 129757942218800) (lf 991317) (lf 991317)) (lf 141304224653533)) (node (node (lf 5301985295) (lf 11677564974) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 127557442461778) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1135028616763703452) (lf 9003074068540780544074) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3440925)) (node (node (lf 12282159239) (lf 14362001484) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 1062960571861532746) (lf 1728707) (lf 1728707)) (lf 16040960235) (lf 3473761)) (node (node (lf 1564833) (lf 9150593986731289870426) (lf 1564833) (lf 1564833)) (node (lf 120410953392339) (lf 1044938477575569428) (lf 120410953392339) (lf 120410953392339)) (lf 1135043461982863588) (lf 119856431841296))) (node (node (node (lf 1155205) (lf 123155772080156) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 115461539381296) (lf 1433647) (lf 1433647)) (node (lf 121510733373595) (lf 936852088934596664) (lf 121510733373595) (lf 121510733373595)) (lf 1007711)) (node (node (lf 1225005489071464460) (lf 13825065012) (lf 1225005489071464460) (lf 1225005489071464460)) (node (lf 31339772715033) (lf 81372987654164) (lf 31339772715033) (lf 31339772715033)) (lf 1153045214564941984) (lf 3309867)) (node (node (lf 14698111123) (lf 138552693194836) (lf 14698111123) (lf 14698111123)) (node (lf 12175328513094859710474) (lf 846753699786522636) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 16980484331) (lf 3309941)) (node (node (lf 10805813393) (lf 111059801989194) (lf 10805813393) (lf 10805813393)) (node (lf 7852433491) (lf 828755793683021866) (lf 7852433491) (lf 7852433491)) (lf 16577650871) (lf 11274616856))) (node (node (node (lf 92368171745412) (lf 8265123215508996046876) (lf 92368171745412) (lf 92368171745412)) (node (lf 1466419) (lf 114362028589112) (lf 1466419) (lf 1466419)) (node (lf 68725718605909) (lf 1062963873617641528) (lf 68725718605909) (lf 68725718605909)) (lf 8658067577)) (node (node (lf 10134659219) (lf 1135026961187029044) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665770) (lf 13288669232) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1089999768121016514) (lf 3506491)) (node (node (lf 86322065875085) (lf 954876376337989708) (lf 86322065875085) (lf 86322065875085)) (node (lf 51132458688525) (lf 127556637523980) (lf 51132458688525) (lf 51132458688525)) (lf 1657386792662171696) (lf 13087408144)) (node (node (lf 127005338443943) (lf 860290892316508172) (lf 127005338443943) (lf 127005338443943)) (node (lf 134705007206611) (lf 1098976173398310960) (lf 134705007206611) (lf 134705007206611)) (lf 1153058410315186360) (lf 1135007169977434136))) (node (node (node (lf 1155085) (lf 11275206696) (lf 1155085) (lf 1155085)) (node (lf 33538661834773) (lf 115462009249874) (lf 33538661834773) (lf 33538661834773)) (node (lf 105180088500219139439820828) (lf 127557309005884) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3408145)) (node (node (lf 83418980840614172431630340) (lf 1116992771199991862) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570860085) (lf 127555697967160) (lf 68723570860085) (lf 68723570860085)) (lf 16577781959) (lf 3490127)) (node (node (lf 8117414157133615939732) (lf 1135030259721961548) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 131405532717255) (lf 846758097833033748) (lf 131405532717255) (lf 131405532717255)) (lf 9224480056519836713138) (lf 79168327057424)) (node (node (lf 11342766217) (lf 860290892853379092) (lf 11342766217) (lf 11342766217)) (node (lf 1108007568553951382) (lf 1062952873400696880) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2072701) (lf 136347495530520)))) (node (node (node (node (lf 1597575) (lf 85767007666204) (lf 1597575) (lf 1597575)) (node (lf 129205167022219) (lf 127556168007722) (lf 129205167022219) (lf 129205167022219)) (node (lf 794649) (lf 936849889508655154) (lf 794649) (lf 794649)) (lf 139104664395965)) (node (node (lf 13892722831) (lf 123156980039726) (lf 13892722831) (lf 13892722831)) (node (lf 101717107859607) (lf 1062970465587028060) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 129757943038060) (lf 778327) (lf 778327)) (lf 3359007)) (node (node (lf 1677910037) (lf 16643981388) (lf 1677910037) (lf 1677910037)) (node (lf 118211393151111) (lf 134154378346612) (lf 118211393151111) (lf 118211393151111)) (lf 16040943819) (lf 3178861)) (node (node (lf 1826971) (lf 76974941528076) (lf 1826971) (lf 1826971)) (node (lf 120410819158163) (lf 8117477200926966628372) (lf 120410819158163) (lf 120410819158163)) (lf 1135043461982748884) (lf 138548129792016))) (node (node (node (lf 11208302727) (lf 954848888547278876) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 15570034736) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003407855771) (lf 8707709980683172020280) (lf 138003407855771) (lf 138003407855771)) (lf 2105595)) (node (node (lf 88520417976457) (lf 15033172020) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279119913) (lf 108861584375828) (lf 66524279119913) (lf 66524279119913)) (lf 876647) (lf 3375413)) (node (node (lf 8043618171440365453450) (lf 136353804124246) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 120410416439435) (lf 1062926485121531916) (lf 120410416439435) (lf 120410416439435)) (lf 7584211023) (lf 3506553)) (node (node (lf 319523) (lf 15570821256) (lf 319523) (lf 319523)) (node (lf 7852433491) (lf 127554757722154) (lf 7852433491) (lf 7852433491)) (lf 13872528070710259515448) (lf 95661001654296))) (node (node (node (lf 5033271307) (lf 95668786282536) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 1062954527768805432) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718605853) (lf 9003002001051137835064) (lf 68725718605853) (lf 68725718605853)) (lf 8657969249)) (node (node (lf 12013723795) (lf 12214435894) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 129751499767856) (lf 103916399648923) (lf 103916399648923)) (lf 15906709733) (lf 3178821)) (node (node (lf 121506572230797) (lf 963886874261880908) (lf 121506572230797) (lf 121506572230797)) (node (lf 7315496973) (lf 8707773006888699510796) (lf 7315496973) (lf 7315496973)) (lf 7852679251) (lf 1597492)) (node (node (lf 127005875364007) (lf 127556167761932) (lf 127005875364007) (lf 127005875364007)) (node (lf 134155184283858) (lf 114361557778480) (lf 134155184283858) (lf 134155184283858)) (lf 8389615675) (lf 13825064984))) (node (node (node (lf 9887797112474035109892) (lf 1008898681950797864) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325524332597) (lf 15571083462) (lf 64325524332597) (lf 64325524332597)) (node (lf 123709890977949) (lf 8707854098070271393852) (lf 123709890977949) (lf 123709890977949)) (lf 3522833)) (node (node (lf 117108525670533) (lf 116560715481146) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091067) (lf 114361826869308) (lf 16980091067) (lf 16980091067)) (lf 136904835915945) (lf 3342681)) (node (node (lf 270363) (lf 8265105228598277226574) (lf 270363) (lf 270363)) (node (lf 8781650092566125265038) (lf 127553281327124) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 66528305913909) (lf 85771570872336)) (node (node (lf 128104447402121) (lf 990873288258060308) (lf 128104447402121) (lf 128104447402121)) (node (lf 712789) (lf 114362765885488) (lf 712789) (lf 712789)) (lf 68726792364093) (lf 116555749425176)))) (node (node (node (node (lf 873778601320824964) (lf 1134992876326256668) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1941675) (lf 105015708942384) (lf 1941675) (lf 1941675)) (node (lf 1794139) (lf 8117414167024857743410) (lf 1794139) (lf 1794139)) (lf 9445872513900345000124)) (node (node (lf 13892706439) (lf 9298276001523035996206) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 1099008064269221996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 1062977070173093980) (lf 1827031) (lf 1827031)) (lf 3490079)) (node (node (lf 3959660571) (lf 123159127523406) (lf 3959660571) (lf 3959660571)) (node (lf 963883583311200390) (lf 134155988959348) (lf 963883583311200390) (lf 963883583311200390)) (lf 15772246187) (lf 3375473)) (node (node (lf 8191210140627507527822) (lf 9127583792) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133605361344659) (lf 8707809040083765051412) (lf 133605361344659) (lf 133605361344659)) (lf 16712130803) (lf 9298113855443775946768))) (node (node (node (lf 11208417415) (lf 1134992876326453276) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 828760194346844210) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029609626) (lf 1098987173078532152) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056439)) (node (node (lf 720655664502898824) (lf 116553870311476) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12416630952) (lf 1098959682066612244) (lf 12416630952) (lf 12416630952)) (lf 1990885) (lf 3359031)) (node (node (lf 51131384569877) (lf 136354072559706) (lf 51131384569877) (lf 51131384569877)) (node (lf 981897982089117834) (lf 936849886958518284) (lf 981897982089117834) (lf 981897982089117834)) (lf 16040943791) (lf 3416479)) (node (node (lf 1876137) (lf 129751499767903) (lf 1876137) (lf 1876137)) (node (lf 7852499029) (lf 8117477213021594533930) (lf 7852499029) (lf 7852499029)) (lf 141303956283625) (lf 5100699672))) (node (node (node (lf 11476770955) (lf 100066832859176) (lf 11476770955) (lf 11476770955)) (node (lf 102266796662930) (lf 990896933999181884) (lf 102266796662930) (lf 102266796662930)) (node (lf 68725987057741) (lf 127556637917244) (lf 68725987057741) (lf 68725987057741)) (lf 141304157634784)) (node (node (lf 14161436819) (lf 123157516910646) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109979) (lf 114361155780658) (lf 138001260109979) (lf 138001260109979)) (lf 1941733) (lf 3342661)) (node (node (lf 103914654638221) (lf 1117009263874179148) (lf 103914654638221) (lf 103914654638221)) (node (lf 12322920488879339945998) (lf 1062963870664851468) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16846332147) (lf 14228676692)) (node (node (lf 1035923583082487942) (lf 860278798225293332) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 134155184283796) (lf 1062950674377408560) (lf 134155184283796) (lf 134155184283796)) (lf 16980599003) (lf 15033171992))) (node (node (node (lf 10537246859) (lf 837765192095268910) (lf 10537246859) (lf 10537246859)) (node (lf 11363716799950966136882) (lf 127556906377290) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 139103322218709) (lf 15570960582) (lf 139103322218709) (lf 139103322218709)) (lf 3326229)) (node (node (lf 954848892909928580) (lf 12483166266) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516155) (lf 1098981672299167804) (lf 516155) (lf 516155)) (lf 128108541542568) (lf 3490139)) (node (node (lf 221199) (lf 8265123246295321624660) (lf 221199) (lf 221199)) (node (lf 14027440272) (lf 6936777493816350752788) (lf 14027440272) (lf 14027440272)) (lf 139104933028083) (lf 9664102416)) (node (node (lf 128105521160329) (lf 1098983322371915796) (lf 128105521160329) (lf 128105521160329)) (node (lf 8120967255) (lf 1098989367538040880) (lf 8120967255) (lf 8120967255)) (lf 139105067245805) (lf 1117010363385823256))))) (node (node (node (node (node (lf 155659) (lf 138546787516440) (lf 155659) (lf 155659)) (node (lf 12550791339) (lf 105014769352746) (lf 12550791339) (lf 12550791339)) (node (lf 794709) (lf 1098993765584617520) (lf 794709) (lf 794709)) (lf 141304224719085)) (node (node (lf 1171471) (lf 102266258800686) (lf 1171471) (lf 1171471)) (node (lf 65424767508531) (lf 15570960575) (lf 65424767508531) (lf 65424767508531)) (node (lf 1008927827197329564) (lf 1044956073385754698) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3490073)) (node (node (lf 5838921751) (lf 1116994970222952506) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 134153707257972) (lf 1564847) (lf 1564847)) (lf 7315742795) (lf 3375457)) (node (node (lf 1319067) (lf 9150566962934502342742) (lf 1319067) (lf 1319067)) (node (lf 50033618231379) (lf 1044936278552281108) (lf 50033618231379) (lf 50033618231379)) (lf 136905641205973) (lf 113259361976336))) (node (node (node (lf 10000343173) (lf 116558702215196) (lf 10000343173) (lf 10000343173)) (node (lf 1941693) (lf 111057050353712) (lf 1941693) (lf 1941693)) (node (lf 138003542139091) (lf 1098992670234017842) (lf 138003542139091) (lf 138003542139091)) (lf 1056879)) (node (node (lf 1225005488064806924) (lf 12482723892) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 31339772813353) (lf 990868892963012620) (lf 31339772813353) (lf 31339772813353)) (lf 123709890896033) (lf 3162411)) (node (node (lf 12550643867) (lf 123159530176596) (lf 12550643867) (lf 12550643867)) (node (lf 50033081294923) (lf 8117234002149041668108) (lf 50033081294923) (lf 50033081294923)) (lf 13429788193594314408012) (lf 3539313)) (node (node (lf 2214797329) (lf 103363220594748) (lf 2214797329) (lf 2214797329)) (node (lf 8929206034056095482002) (lf 1099005862360285204) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577880247) (lf 1008892084880637976))) (node (node (node (lf 92918464454789) (lf 9298113862040845713436) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695688745) (lf 990896933328093234) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057755) (lf 945870283305795640) (lf 68725987057755) (lf 68725987057755)) (lf 1958111)) (node (node (lf 3422724115) (lf 1008922871206674484) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 127554758443050) (lf 33539064487979) (lf 33539064487979)) (lf 1990891) (lf 3359035)) (node (node (lf 85837127663781805736280076) (lf 16643981424) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7315497035) (lf 936852085981806604) (lf 7315497035) (lf 7315497035)) (lf 62129856946225) (lf 3383707)) (node (node (lf 88859811120685952352403462) (lf 105012756086796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7852499029) (lf 945853783786012720) (lf 7852499029) (lf 7852499029)) (lf 9445854497302812360888) (lf 12214255640))) (node (node (node (lf 13624369291) (lf 117659019165736) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286643) (lf 1098983325056270396) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725718556701) (lf 8707773033276978577468) (lf 68725718556701) (lf 68725718556701)) (lf 3293453)) (node (node (lf 46732801155093) (lf 981884780365316150) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227823600260169882) (lf 909828288926007352) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15638257831) (lf 3359055)) (node (node (lf 121508719730829) (lf 119854284357708) (lf 121508719730829) (lf 121508719730829)) (node (lf 131405666967751) (lf 9003074034455920082956) (lf 131405666967751) (lf 131405666967751)) (lf 16846315731) (lf 16644595832)) (node (node (lf 162730942472230) (lf 801722103908155412) (lf 162730942472230) (lf 162730942472230)) (node (lf 135804116066455) (lf 945859281344233520) (lf 135804116066455) (lf 135804116066455)) (lf 16846250171) (lf 117653516156952)))) (node (node (node (node (lf 1597573) (lf 783712100559470620) (lf 1597573) (lf 1597573)) (node (lf 15772115115) (lf 860290894329774122) (lf 15772115115) (lf 15772115115)) (node (lf 696345) (lf 134155988795440) (lf 696345) (lf 696345)) (lf 141304224522429)) (node (node (lf 9731956875) (lf 116559910174766) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957927) (lf 1062964968028889170) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232471708) (lf 990907380701823058) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3473693)) (node (node (lf 14429642887) (lf 14630469708) (lf 14429642887) (lf 14429642887)) (node (lf 696397) (lf 120960238813276) (lf 696397) (lf 696397)) (lf 16846266603) (lf 3490145)) (node (node (lf 1269911) (lf 9298167939321234718810) (lf 1269911) (lf 1269911)) (node (lf 133605092925651) (lf 9002857866071852417044) (lf 133605092925651) (lf 133605092925651)) (lf 1135043461982863572) (lf 123154966773776))) (node (node (node (lf 1220741) (lf 10469900316) (lf 1220741) (lf 1220741)) (node (lf 26941189349415) (lf 120959097602096) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003542139035) (lf 7748479288848530505784) (lf 138003542139035) (lf 138003542139035)) (lf 974959)) (node (node (lf 79724190736521) (lf 14227767348) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279136297) (lf 801722106659618836) (lf 66524279136297) (lf 66524279136297)) (lf 9445746397716005126304) (lf 3359023)) (node (node (lf 12550627467) (lf 119861129461846) (lf 12550627467) (lf 12550627467)) (node (lf 12175328519691929477130) (lf 909804095509233676) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 16980484325) (lf 3252619)) (node (node (lf 15100813469) (lf 13959757919) (lf 15100813469) (lf 15100813469)) (node (lf 5704933397) (lf 909820588183650346) (lf 5704933397) (lf 5704933397)) (lf 9150697582724241866934) (lf 92364077334552))) (node (node (node (lf 92368641532038) (lf 9298140883638609985564) (lf 92368641532038) (lf 92368641532038)) (node (lf 32439284441139) (lf 990896933730746424) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133398294557) (lf 1098992670636671032) (lf 51133398294557) (lf 51133398294557)) (lf 8658067569)) (node (node (lf 10403094675) (lf 1135030259721961524) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 13959757872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7852630117) (lf 3522875)) (node (node (lf 103914386186389) (lf 963883575726948428) (lf 103914386186389) (lf 103914386186389)) (node (lf 59928551710733) (lf 936859782563315724) (lf 59928551710733) (lf 59928551710733)) (lf 13577380161132323242032) (lf 1597464)) (node (node (lf 100616656707719) (lf 108861047169036) (lf 100616656707719) (lf 100616656707719)) (node (lf 121510330785941) (lf 846777889042399280) (lf 121510330785941) (lf 121510330785941)) (lf 1153058410180968632) (lf 12482723864))) (node (node (node (lf 42333143965709) (lf 136350717116456) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325524299827) (lf 120959567388764) (lf 64325524299827) (lf 64325524299827)) (node (lf 105181121531399715726983196) (lf 1062963873886076988) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3440913)) (node (node (lf 83418980840616371454885892) (lf 9298276005921082507318) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723570860061) (lf 1062950676256882744) (lf 68723570860061) (lf 68723570860061)) (lf 16577781927) (lf 3539279)) (node (node (lf 8117414157133615939724) (lf 1135043453861691468) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113813078204559) (lf 909808493555744788) (lf 113813078204559) (lf 113813078204559)) (lf 2007157) (lf 9663873040)) (node (node (lf 15637749927) (lf 108861584039956) (lf 15637749927) (lf 15637749927)) (node (lf 1108007568553853078) (lf 1098981670956531760) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 68727329366109) (lf 138546787221528)))) (node (node (node (node (lf 1204363) (lf 981870486713958428) (lf 1204363) (lf 1204363)) (node (lf 1053944579064422538) (lf 1062954526829281322) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8120967193) (lf 9002839868166017318962) (lf 8120967193) (lf 8120967193)) (lf 139104127525053)) (node (node (lf 11745222795) (lf 11677859886) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 129757942898796) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 134155989549172) (lf 778319) (lf 778319)) (lf 3408159)) (node (node (lf 3825410069) (lf 16912449612) (lf 3825410069) (lf 3825410069)) (node (lf 127007486173319) (lf 127558113886300) (lf 127007486173319) (lf 127007486173319)) (lf 16040943787) (lf 3244397)) (node (node (lf 1237135) (lf 81372988039188) (lf 1237135) (lf 1237135)) (node (lf 133604958691475) (lf 8707773011286746021908) (lf 133604958691475) (lf 133604958691475)) (lf 8121147479) (lf 954842291477512208))) (node (node (node (lf 13355786375) (lf 963856087936237596) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971431) (lf 129755190755376) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029675210) (lf 9002857885863061717048) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105591)) (node (node (lf 114908697043081) (lf 917556) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279119897) (lf 114359142514708) (lf 66524279119897) (lf 66524279119897)) (lf 942187) (lf 3391797)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (node (lf 129206509461643) (lf 1044932979480477708) (lf 129206509461643) (lf 129206509461643)) (lf 7584210991) (lf 3187075)) (node (node (lf 352291) (lf 15570370655) (lf 352291) (lf 352291)) (node (lf 5704933397) (lf 1098971775351783466) (lf 5704933397) (lf 5704933397)) (lf 136905775554793) (lf 11677319192))) (node (node (node (lf 5033517067) (lf 819747494782468136) (lf 5033517067) (lf 5033517067)) (node (lf 133603213631667) (lf 1098983324787834936) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555767885) (lf 1062977067757174840) (lf 53332555767885) (lf 53332555767885)) (lf 17249050873)) (node (node (lf 14161207443) (lf 113261912113206) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393267) (lf 134149546344496) (lf 138001394393267) (lf 138001394393267)) (lf 16443580645) (lf 3227973)) (node (node (lf 88521223348365) (lf 981901273039798348) (lf 88521223348365) (lf 88521223348365)) (node (lf 12249124504285601153036) (lf 9002920912068589207564) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 7852679219) (lf 13087752250)) (node (node (lf 127005338427527) (lf 127552744841228) (lf 127005338427527) (lf 127005338427527)) (node (lf 120960574963860) (lf 945857082320945200) (lf 120960574963860) (lf 120960574963860)) (lf 8255135803) (lf 14227767320))) (node (node (node (lf 9887797112474236461060) (lf 1134999473396219944) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 64325255864341) (lf 129755660517471) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103053766869) (lf 1062977068025610300) (lf 139103053766869) (lf 139103053766869)) (lf 3178773)) (node (node (lf 85771907383428) (lf 117660227125306) (lf 85771907383428) (lf 85771907383428)) (node (lf 139100906021021) (lf 990895281242079292) (lf 139100906021021) (lf 139100906021021)) (lf 136904835899561) (lf 3359067)) (node (node (lf 270351) (lf 8265123242996786741326) (lf 270351) (lf 270351)) (node (lf 8781650092016033906830) (lf 1062930883168043028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727329169461) (lf 7822122127965194256400)) (node (node (lf 12416524425) (lf 127556167827476) (lf 12416524425) (lf 12416524425)) (node (lf 8120885333) (lf 990902974870536240) (lf 8120885333) (lf 8120885333)) (lf 114852675792889672658419804) (lf 1117009263874179096)))) (node (node (node (node (lf 1409392645) (lf 100066027552796) (lf 1409392645) (lf 1409392645)) (node (lf 12684976269) (lf 105015977410608) (lf 12684976269) (lf 12684976269)) (node (lf 51133398278219) (lf 1044938479588835378) (lf 51133398278219) (lf 51133398278219)) (lf 9445872513899808129212)) (node (node (lf 13892968591) (lf 837769590141796404) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 666609719791747084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 1099008067020685420) (lf 1827023) (lf 1827023)) (lf 3522847)) (node (node (lf 6107144219) (lf 136353267253326) (lf 6107144219) (lf 6107144219)) (node (lf 1035941177349128326) (lf 1099008060578234476) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 9224444023324234301610) (lf 3408241)) (node (node (lf 1318945) (lf 105015306944562) (lf 1318945) (lf 1318945)) (node (lf 8929206034056162730178) (lf 9002956945263654748180) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16712130791) (lf 9298275985030361579536))) (node (node (node (lf 13355901063) (lf 8265069172313467502620) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260750) (lf 860290894866645042) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956382669815962) (lf 936859785516105784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056431)) (node (node (lf 936828446616682632) (lf 119852807847988) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 136351858475176) (lf 846767998538055718) (lf 136351858475176) (lf 136351858475176)) (lf 1876163) (lf 3408183)) (node (node (lf 51131384569869) (lf 138553095848026) (lf 51131384569869) (lf 51131384569869)) (node (lf 1053955576127045770) (lf 8117396131735627300876) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16040911055) (lf 3473789)) (node (node (lf 1876101) (lf 134153237495924) (lf 1876101) (lf 1876101)) (node (lf 6241820693) (lf 990906278640058410) (lf 6241820693) (lf 6241820693)) (lf 141303956283577) (lf 116553870114840))) (node (node (node (lf 13624254603) (lf 102265856147496) (lf 13624254603) (lf 13624254603)) (node (lf 133053390700723) (lf 990895278490615868) (lf 133053390700723) (lf 133053390700723)) (node (lf 53332555702301) (lf 1062958376327938108) (lf 53332555702301) (lf 53332555702301)) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 12214730806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 127555295313970) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 2007269) (lf 3162443)) (node (node (lf 121506840682637) (lf 1135023662652096588) (lf 121506840682637) (lf 121506840682637)) (node (lf 1504262754990153742) (lf 9002956940865608237068) (lf 1504262754990153742) (lf 1504262754990153742)) (lf 16443662547) (lf 14362894422)) (node (node (lf 1035927981128999046) (lf 860280997248581652) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1761367) (lf 1098979471933243440) (lf 1761367) (lf 1761367)) (lf 16980598971) (lf 917528))) (node (node (node (lf 9731940485) (lf 11677368366) (lf 9731940485) (lf 9731940485)) (node (lf 93091568025198314593337364) (lf 127556905590858) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709890928797) (lf 1062970471626932316) (lf 123709890928797) (lf 123709890928797)) (lf 3375385)) (node (node (lf 116558702747780) (lf 136351925076026) (lf 116558702747780) (lf 116558702747780)) (node (lf 516151) (lf 111063963074634) (lf 516151) (lf 516151)) (lf 1117020816129425576) (lf 3178845)) (node (node (lf 778267) (lf 9298140914424935563348) (lf 778267) (lf 778267)) (node (lf 123159329751184) (lf 6936804515414115024916) (lf 123159329751184) (lf 123159329751184)) (lf 136905641320661) (lf 954842291477315600)) (node (node (lf 1044936279962468488) (lf 860285396503117862) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6510272537) (lf 15570960432) (lf 6510272537) (lf 6510272537)) (lf 139105067245789) (lf 1008926169741606936))))))
set_option maxRecDepth 524288 in
private def p28958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf467c4bf586162fd2680c49b1a01331623d8cc4847b0c1c11e4243860e090a1bbc49f06ed10de24d843686870c2c1a1433d86160cf219dc30b06750dc624f837086eb127c1ba429d860a0a72150c30505410a8e18282a2873f0c341cf42e786060b9a170c30305c10b7e18182de874f0c341d343a1861a0e82190c30906410fc624e83f087df12741f743ed893a0fb214dc30505350a7e182829e8b2b025c2ca432386120c8a18fc309063d0c6e184831a863b0c2418e433f86160cfa1a0c30b06810e9618683a487d312741f443eb893a0faa256c499095910fe24d843e8877126c21d4439893610e221ec49b087912ae24c84aa8953126425444af893212ba6c7c3091b1d368e26f8d2699bb127466e4ce7860a339a6d0c4d70b19367e061803903b91a0e39986829b3b034c07e46978d2e06126cdc4d709f63666261858c8d471ccc35146c18e661b026cbc1d903b61cb600484b903811b6e36d872c8cf719ec3964d95807236340ee4d93826203e26c8c64b047206726c7c04109e20c8a6c6c09b012e00726c5c47d095936265b98be902722cca656c12f19590e8e18683a29b0f069438981450d271b4c34943878242175c1c384209b0b177c17043f7882210241fb87fa8e631ccc39842af855e1eb4158885c855f0ae415787c69b072be455481391575360627384fa96af0d1c1aa8b569aff2e941db8c989afb18dc31e8618874715ac1d148e191c21f826bdc12500fa05a26bccb79076e301a1d1c0dd074535de185851d09990b8e18182e2809300a401a804891c321bc15688e09aeb034c1d24d7389de35c601a81de89df13bc275864a9adf081c1704251837209426b6c249113135ae18680d3074535a62ef82e29acf0c341d14d6589ce076a119c08904650b9618182e49ac70c0c2ef82e49ac312041c14d5f8c9a15cc2fc4d59835a02040604241860e09026aacd551ab1357611e8d5b8a8214f42664d59836e014c1024b5196a235641a38b629ab30d145a84d5783d60a7c0f04b5196aa0d445a84d5599aa19926a8ccbd1aa222846a9c2b11171354665e87ba9a9f00bc07b4d4d8c7a18d42e64d4b8c9e17e26a4c3030aba15841734d47804234fa6a2c3030aba15841704d43836e015c1024d418b1e157c1eb4d3f89a20c42353c35509a214240db80530042081435383108db71c1436d4d3d89be163233dc7050cf534ee36e867d8da219f269cc35106a62aaa69bc4c1098617aa69ac4bb097a17aa661c4f11985308e0748144977b308c1638bbc9a6706ac04486718e1a1c8c33880aa846314dc1808249011208c238fc73b0e7a1c7a698c4910caa128a311c08100fa188c01c801c9a5f133c2f885289a5b344c32b864a9a2306c46884d2b8b76170c3254d2980ae080a358c20904160d02062c7370d6102fe062818b017d349e01781c09a4b091c3bd4d2381ba0e9a145c2ff051534861f983ff0fc9347e184803b013e0c8a68ec01d198e096414f4d1b80be0cf268cc49d19920074091819c8d5f1d1c3574d178e12345639e868a9a27176c2ec84cc9a23024c0614d0f8a2a15125fac05f067d2d76600834717e92d3e5a78349068e2d725a7cc8506aa2d3a686c519067617842664b0996260d1c5844d0b89ae170427d4d098bba11ec30f4d07823e108a682c537048e1542681c05f068134062f08393087533fe23d82f90c412a965898355154933f61a8835316b92d665ac835519211c3e388870e99f700ac66c801c99f3175c09082ce99ef126423f84ac99eb126c18185e90c9533ce0e0802f07b933c62c2861c99df15ac06e826082e7156c266859f0b2105c60b8818702e5031e13883cb018e03ba676c2ad11a933ae03284c50982085c095801c8b9f00ac07b45cb8b9e18dc2e544b38be212ca674c6d70e2f1cbc38b4ce58be215ea353cce50d4d339e2d68111053d1b7e36f8ce58e6e1b52671c0110016012a670c4d300460f2c1884cdd8b5a04441f640ff8b6e16f432540f98bba10ea028c0ff001a03e2027c0510012013a258c499096114ae1858cdc8a4f139c0f98295852a00f40ef44b38a5612cc2934cdf99b203da66ec51d00d20cfa66dc4cd0a8a15743254cd9819e03340ce423f860e08fa652c49f0a860dda311c14d02ae01f40ce80cd1949188631086350c453296042801d029a055c6524373893e0dca371c6e30d4d335e39b86de99ab1cdc3534cd38a121c54294465f8cbe1ab2371c7370e291ace327855084770c1c11d465f8cbe1b8a350c7370d411aa6359872f0d5133460d484910946333e0568ccd8e1a332e39186709993042c087801c998f0434084801c998b1774094843a998701040ef46638d8e1d1c39c46618a6e195424980890356128c383870d0cc6198437b86710e42108c054834f0a9d33060688260997f0114023801c8b2b18ec31c8209047d163e2ca84bd0b1d32f665e82b705561f1a65ec8e105521f8265dc40b08120fcc3fe4b0f86a22c3a65cc0d1196f15841304cb58312063c0b74c2786a60d2462049638fda25ac1ff896298330d241aa8c42982b30646138c1504de313a613c27504ce309a60ccc19185a09ac6384cb3831606440b74cb1851e0b02657c4c304ae0782656c63b0c6a08341724cab8eca1d3412487529953034400e84cb04c5329e01c8ca5807a0672651c02b01f932861d583bb1735) (ReplayFast.packedGroup 6 0x3aa632d85c89d4f023c048801c9d4b11fc751c65b1af13a8608e85d5059d3a7e17a8d629d3b16ac1514e9b8cb60df425841078b36041c0e34e9988d21d0a74bc5230f5d1d0e17787429d2b33241f74cfb80ba33ea749c455089e260a748c599038d327e62b85b3193d3a3e74688010ff710043fd4e8d880610644c447f78826101c3fb47fd882a1ff2745c11107e11ff620983fb0ff93a265a8834906aa3222743c41712c53a1606d80d703393a0e22e845f088a213a3d5c7ab08ba11843d247ab8fde117c3d54e8186ee0dea73fc45d08be115c4234e7d8ba611346a54e7b824e0b9270accaf1c2939460838e509cf3056466c4e1185ee384273bc5d71b9139d60938d688a07068c327806f19e1140628084b90a0539ce03781a31bd639c666680a89c33049c70c4e6f840e0b92358c5431aa6027c12086b10396073419083768d371a6c0544141871a0fb2051c11d05fa068c738814101461a6673786989ce31a34737c6830231398e731812d04b939b626d858c9cd70df4729c5431ca5398e6778e6304bd39a607181a10289399e2e985fa8d231a440a24e658c7a169c2d68d6b0875398e2b4843a9cc3009c0254e5f82120a6a72ec6eb0e1933e61278cf88d8b041c3624e5b81a2097272cc11107dd1b1624a82fd0b36093c14586338d8a18ca6e1c6511b85395e6c682409cab0c3418584389ca7027c1204e518b360a2a727c01301ed1a7e34f86ee9aaf355c0554e4d8d26051a348c6910d991d0e08e85d50e86051a725c1dd05411a2e230868a9c93082411f4e45839208f411d86431c89391e0e482411c8b065c1504e43840e354e04f8d529c83070c0f44e3f8cd21b7271ec6410c3d38ee2f3820f05c937f61818dfc9c73009c67e801c9c6f06440614e3589da0c82719c12908ea05ba718c0d101f538be0d88659096138b625d84c70b2138761068e1c9c5703940a14e298df21c22713c08b015138966a28e2389be1642678c52319e1388631f8dcc9c3f074c70ec2550039386e0f6823a9b6319646d841238246049465f4e19840e358a168c11d05a1385e091812500390b4617782d09c2b0a5c130469b99961a6a709c6f90dd138460938d629c1f048c079816c9c1b18dc31e861e9c1719a438c4e098cb2177c30f4e0796660d145974e058cb212b26c0c4d903de3602701c1ef1b4538062d2864a9bff0c9c29c835c9bfb178c1718dfb8aca192a6f4c1271bd137e601080749bef0d4c1a48bf69beb146c10b4df38a6237c62f382e49bdf1774239861e99e3022429b8cf09bdb081c6e681911ac537ae23086510519341638687211a0934ce1248d329bd3081c6f3cdcd1bcb18fc17242d18baa0b4268ec6551a3a36926f1c473095937862eb83270845377e105851e9bbb011c03f80be9bb7331c1504dd9811a0d7a6ebc5e9087d375603f807b003936b629a8dac9ba700ac0424dd18bc604ac12d82e69b9f024c6e6c207047d36d6291864f08d2047c2e983270bf636d421146979a2a1a5a3a1c5fb0d271a4c3a14dcb8242175c1684dc98242108a6e3c0931ab1371601a81dc9b8734741464dc189ce07726dfc1af096136f6094843c9b7714d41ae4db989e20c826dbc11f08aa174c2114db58da21d0237ac67d0de9189e09985e90879154e07281448a9b154c313854c9b67024c11f4db1890235e26d7c029038136b6045835c9b57051c68b828c9b5306c42564d918052341a6c5c1b1096135e60d784ac9adf00a4026470f851a1c3c3924d5d8e4e02aa6abc6e70cd5354e2a1823e9a8f0f046bc4d2981561c9c2a84d25828e02b4665868e9a3b17ec39587088ce319c46d24d0d805e341e26c81c08d4f2f745d686a716551a7634e870699fb00c4019819c999f333c6d24cf18152153c393c6750e4d2d662e986d28e27022c05546cf8d9e1c4a470c0dd0ad6098a3a5c5f9099e17ea311c02b0c451d261838d908e8f355c0ee473d860a3472330c4450cc11cee1838d5c8e6f33f45ac47338932362a1c3c493070d1cbe1aa8d4684670c041194723860e35ba388c2a91aa50abe15788e08e0b092c69246fd8a1634a2358c30b0d611b4e2498d0689470c2c68640c78046031a166c65719e108160db8204840706dc101428d8922128a0e3c2ff051906d60da81c685130bfc144425385fa0b320dcc1b904a5108e249842286bb125c1ae469f8da61a7a367c6d30d9d1b1636986c48ceb1b4c33a41858e220612348c7110d211bb638886ec8da31c4437e46738e2219ca343c7110d0d19a636886688ccf1c1433347218e461c82375c7230dd51ae639986b88e571cf439d46f98e7a1be2372c73d0dc91b2639e86c88d6f1cf435b469d8e8e1a7234ac7470d291bde3a386f68dcf1d1c37346c78e8e1b1a35ec7470d791c6e38d872a8e071c6c38147018e5e1c02378c7370de118ce3a586328e8b1d24319469d8e8a18ca0c2c69d03091a6e34d81848d3f1a7c0c246998d32061234ac69503091a2e0d2849109461c2439e868b023a051439d85d50bf21c1c6d3c7470d8e09c416742cb85fa0b2a167c2fd059d0b4617e82d08843124c210435b892e0d6a1afc49706bd32861e18ca09b27126c6c94d858606361207cc49b01f101260f680489ad30c0c6b44d75861a35d26d2c1ab1a61350e2858d429a370c2c68d4d238ad6348a681c30b1a0533de0d78cf699f3)) (q (ReplayFast.packedGroup 6 0xd245b34f8d835a05a27c5c36317e93e2601b831e9eeb03641304f6d835a02f2759cd5b1d653ade28a83408e7b132c39e43b984f20ee270ac03d1c291a2e176868a9ae73adc6b9480189c23dd21fbc3f7100139c60d58e709e77008479d4f3580423cd24ecc4d113b13a4e2248e929bff02346ff4de985e637a26f0c1211bc1270e1e689c29d8304347b64ea185de3a8270cc2f51c3138ce0d78e329bd706946f546fd8cb21cca0dbc1b70df933161e88ec08937126c6624203830e0644060405380a614241014f87884a0d0207eccd901f939662d68e588b331384271864a851716641454f8589b207fa7c1c2f31f03081c791435f851a39741af4f7f822e0f0c3df4f7d825210ea7bdc4c5097e13e27bcc03f06393dde28a83429eeb143426a84cc9ee713a418f4f718c92190c24e810f07de3dbe01d819c9edb073c15048038ff2260c20788028ff3101c20a87f89ed706b4048819c9b2307ec6c842bf9b46349c26c82be9ed337ec1314e8d893e02540ce4cbb861213c468947fb8b623a343fd46f38e021bca631c351068e318a4c4c989197622bc07187d6997703a407287ba93131e8c40980e7104d200665d880119760fe44c4427f849e09fa7b3c51d00d211ec1a04f658a761332738c249011239c46d24f63811614d41af4f618c7218fc30c4f5f8cae17127aec4451b493d6e0d281469eb3157c1d34f578ac21632423c84710853d5626f81eb03810ebe0fb804c81db03241d780ec9ea707b475e4d7183e235c278cc3b1068a3c627a8c28f04bd333e0d58cce9e9f09841734f4d802e03f27a5c01701ed3d2606880f68d3f1a7c1ae4f47806a01327a2c2f902dd3d0e2b08f4181a2098a79fc1f71b5d38fe76b8e3f1a7d29d6308848a937326e453a4f3d9182205422488be9e770d241884f39898e0e9a79bc56104c526e624e849f063a00dc4dc4f3586a60c42799c2a3058119ee33d857a9e63034417982629e5f0a8412f4f119c7e3c42796c4dd1a4d3cae0688d4e9a470c346914f2989ba36ba793c51106753c9601b831c908f211c22388409e4717a409982e49c0f0bbc3e7452589a214926fbcdf71c0d36e60208db88af316cc2bc4f218d920b3a78fc5310982143c2868d2b1e093c76272831e8cef1bc433b4f1b8bba10da78cc41f12ad3c5e288833e9e2b1f9420b89589e2714741a04f1180aa0d3c0384f0f890a04a42474f0d890a123c785c129087d3c2666e82609e030a3c0ef4ed986f20c7a768c28f04c13a2e2d68e8a9d7312ec25c8361063e285e008833e93fb083409782de93b7136c2c949d9868e141c29449c5800e06e24e1c4db1da126fe18288a0932726641818305060e3c0c778825d04be3ae400b84c7042e264c4fe89db143208945338a39045e26ec52b81f7137d26ee183827310fd264e181830504ba097c2638307002e085c4dd8ef11e0626644c989c313b208944e289c7045e285a4eccf031de226ec182830304be131c183825d002e085c4c989c30a42190431d861b1db227645074ed984ee266445d85f1142e08bc50f4a1784ee0c1c43f49c38a422664320863b060e270c4ef82250c3627b44f08275142d264e75c8f03132627a40fc89f693273ae44dd8ef11325285e2f8822f1105264e4c98225142d264e4c989ca942f1484320863b0c36276452581f71349276613c8ed893773bc47848f031e1a27ec4ec89bb14aa09dc4cc8303060a0c1c12f84c71e02285c7858a3693773ae40fb89ba9e1b3c0c1148f0d13963ae44c9c1f713253c364e18277043a27144cc8307138e3c2e117887e9e13276c1148a9c9dd700947754f07801a005c0424525862233a42924f0589aa13e2672c5090a520bbc6a143b9877215546724f0386060c1472d4f0186060c1c77b4eef895a0e02076c11701d9359612487b694e3157c6b3499993320c141838a7103de3592538c9991dde29c277fc4c10a613bf6124888e9d9310941cf48579d92215a77dc4c70b193be6004801301f50afe18282be9def017410b4ef580a601c2743c51d00d2085a1efc3df12c23a1c3f34963849222321fec1eb1a4d0f7e1ef896307fa10143f54ef389820cfa778c303060a3b72330c1210bae1982777c305060e3bb6278804103c13bae0258ee980220212773c03706413b9602b850b065d3b8e181830501ba15ac1324ee18a2214c276fc87f0efa092445b4edd8ac2097a76dc2c711513b662f888ba9daf014c03a4a0387a6058c02849dd802e03ea4ccc9dd140607ec4cc4ed589ae1642769c6110b1d3b462af86110b253b3e31d86450b993b3627283209d8b16cc45c4ebf87a2281606980fa940318ec32285c893ff17b409b82fa93bb28041828ebf14020c145028ec513ba228475c827113fd0afe76182be9d7f3afc4504a01860a0af45004ecb8aae15e2760c55f1ae928067608a011d93216415687ba9d8f0c1415e4ec5805e070426c8a029d8718ec32285c49d8318ec18286451d7227fc75f8a0504e209ac4ee8a011a4e0afc26c85c49d7f3ae44ff83051b46277413482bd14013af60148ebb89be070275cc303060a097c12e84bd001a070275bc305060e00d40ec4dfb8ad237ea2fdc5d50bf5392600e8d8d1c91198612486609d6b16042c48d5a9d6708fc120820b039a1332758c3790c7212c2757c5130a613ab609985e908753aae32b85850b91) (ReplayFast.packedGroup 6 0x4443fe504b8612412a826c82d11f60bbc4a2500f8892243a1ccc3990a1a18e4321900f1b52362c1bc8693205e151429884e92099403e1cc87fd201e419e11480bea01f40cc286864304523e741f784e906ce403a144c103051141962748322a0c722e43f080e31061411e823843ea0c3148c6e1505981c609ea82bce1d20ae3e5a1c3c8b1114e22cc1c388aea0970c2c2628371812a0dc2823c43d072a123a81cc09100853cc67988f2a87330e6431c8d8b12853a7e0d281a90f450e66321839920620de41b39060873318e432183991b523a7c03f807b06f60d9c81f50178c92191c66f4e9f9f3a18e41cc8da90c863a7c1b38e8e9d3f18e482a83999d3e0e64040822515f23dee7bd8fcd917210643dd4f7ba082106441882f112953a7e3218f9d1d3e0de40d880bd01223dcc1f7808f07323dec7cb822b05f611fc80d4f978a2e085a7bdc091098a3e747cb81ff202e06ec7bd90189f2f13147ce8643058207ac82381bb1ef709547534e9f9f2e41624a1c943082a3f321ccc6392096362c05f8ffd0c9218fc32386431d3e16647f68f7b2062416c7b0861b05ea3a3c25e8399064236e40098f8504c63cca1ccc08107da0c546ea839107311fde3fb89429d3f412c05f8ffd1c6e18e46c58e9f0c863a3c31f86390c860c2481c8db9208e06f41128f650ac2186a81cc3090c860fb418a81bd20710e661cc8486a0733d941cd8dd49d3f190c747869309d2151428b8e9f2071416e26b8feca09718e431f905b0c3e412c1b38379044a416282dd04b012a417c82d5061a0b201fc03d903ea0bf06b404080bca0bb39643fe505ba0960d9c1bc864320b6121c3fe8fe707d20e641f7810f1baa3e7282dd04b06ce0de482c863f0c72190c112861b079a0fa43fe50598c863e747475057802e098a825c639209641566d4837aa0a713a418d505191c20f5a7cec1891f39413e048810d008540be25c902ea0971a4c8258f730c860dec826c47308fa3f4480d504b812206f47d7863f0c720dec23e82250b22186a824c0110012073c6638042a08f3ccc0ff4c1784da305a822c949105e0bbc47e5043986e2dfc1388c12a02f192432190170e8e07fa820c7bb0f460bc43f150398c863dcc020801303fe098c81c4d879b0e1faa81fce950ff91cf6760873c9d2b3f9c74a503d8eaa1d9c15b874e9ffb06247fe503b8fba06844164e8f87de1ff63fe8e8ea0730b0480ec1eb05451fee1fb87f70ff540462b09010a01f190c7b9831b00820fb40ff81bd201e0b0280dd01b0802407281bc22b05c6085a815c0d1205540d660a88b8a06713547f650318c9218fc32386390b323fb4817c4bb0a8940b636382caa057132c7534ff588d211544b244cb89960982262c4c51fe94066324863f0c8e18e480c502985ce0bea813c515067d409604a837aa047158469e502180b601640ce501f80760c7a80ec3f51255406e49a840d1245406627781e0a02f138427581fea02b1e9c07487c29c6f061c71b501387ae0f742af858ca0233f941ec500f9fca0a8a806c2b710b11cce0d887329ff706247fd500b91c20a7a0a2c5d308aa047c0a250098822256245fc45d088e22fa803c455121d0e4e23c8392a00b105c3a75003857617226afc4e109f91a4e26184c70a8905160a286931abd400624b810301453ffe14f829d021a07727fec19701853fee0cb80c09ff30bac0514ff7871e0fb27fac4c90a89308e08e82eb18453fce1518ff191c233727f7cea105de04743484fed89c213e27b2c53f1ec92d2e5a58c66973b0eac5ce439387263df27f5c38f1fd30fb41f4810f063d3f9e186830907d13f96186856b09993f8e012804c9fc3337415e4fdf870a0f6a7e8c3ef1fa20fa24b7c96f0aea230a7eecde11bff384c6ff4fdb887e063c1f8480f81ce03944074fd98ba6047c2fc8693028937162bb88b89b3f17541294d87883225aa68bcdc51b3d206e071881a91931af43638289045e094a422c1110545206e1788d168c672114319881a908b038c07288c88c67039c422459b9b0e0a32083c2ff0b3618cc0834fd7830e10ea7eac1ad1d193f4e23e83dc9fa3042c1d249438fba10644a14fcf82060a2a7e6c4130fc13f2e66c81129f930de46c54eb183623ac27e3c0d90339306660c8b43068e2cea62ac5f50be231527e2c3471a7d3f0e099812b07493f0608882a09f7f004c0254ccd999a02927decc8b06922d9216ac0d905a93ebe05e8faf017d393674283a482eb047c7268e668297038c08c4149829205d40a54fbb81ba0f5a68bc4611bd6345c0a5468b8ca21a2a7dccd8f1a3e08ea7d3c31f013608ea476cf9f0082150c7b948a59f4e0a72402c12b197d1f2e3e588b9114a0ac43e247cb900a0adc15587ca900b23b415488049f6f23841514fb582660b9a7cfc04103b93e6e04b8f9e930318fc31c8f9a85ab0b5413147f7882a1fda3fdc7fb13013ece20c88b89f6310643db4faf83620dea7d6c6390c8617327d5c00b002201327d4c03500660a8a7d3c10904c53e9637e80509f4711f41bd4fa185460af27cfc05d04753e760cb80bc9f3711f430c40779d0a0e9a039c6390c861712000c077000201ca7ccc0371e393c460108f110e5d3e5e1b3837a9f2b11fc1c04f93812608ea7c8c70d0e4215227c7c2370a892d161a38b4496970d245a54c8d830e064405e4b67991a))) (q (q (ReplayFast.packedGroup 6 0x445632b8618a22715f47af511187c600fc190467b8b420fba063c4d3018e155c33d4e3f86aa38fa887c537011234a27f4c4b9097a3fa47e883a500260c7a42ac85510d944361dd8c0a9dfb3bf43c450538636414c885c4ed0c9544262cc84f8a20f0aac80b485590aa09243bc51059b7209042a19052a207196c2565101803a363401a82409eb30f747ac83d6a1ff0bb447a46538ca6154287ec4c309f143ee261901ea19b433460583cb16e543e628c833aa1ef161487ac4830c4143ce7f88ce69f6f044472c8cdd1f3e3eda258c6350c7a1712078c63d0bfe3d7a075c65b0961000e078800301d543c627284fc8da30c9c29a864f0a4611442e985490e4a1b44376842302fa0d72877c13b027e2db2874c30921d143b6405887105de217a85dc6550ca225227b8cf7110d50ee626783b89c2b035470a45038492140a7c7c5171f1d42060b190ba895f19642574ff7834e42026ecc5a51fed14e629c8dd8872717841c94fc18b5a3f027cfc4f11f3d3e2e28a8f8a9ceb0bdc73a469f892e1a7a78fc4d51e3d23b627588eca1d70d9c7b950e989d21332873c863122a0ae43e950e5989a0d5459e50e386a62cf2870c5b3181d013600680130099437e2148134a1bb0f041e18b78a1b7145419d50d989c2151286bc3c107860eac5cf50d5831e10ea869c7010dad4346229845f12f9433e0338433026943361e483c716f1432e04980bca19310443f550c789d6076a862c7d307fe2432387c6550e1e153a861c51704553e4632a8f9105193e3e2758f8ea183138485fc4d909f942f627483670a89364e6c98f168d571c6c35550bb80560f3c6ce50b996de2dcc78c8b70a16f15542bd50b589c2135427e50b3848e1eda7b8c941048e2252257c47d095d343e18d8f73216242cc2148f7086db0db46874c9b87560f0464d50b39ee642c400983a4a0d715ac835503b8892255a804d00912d53a7e74f903aa01340243f550b18c8613a47f4905297370ed45cd50af81ba0f62856c207024e0bcc17244218ba6047c22a8420a1570dec6e34deb81a615b2367cdeb0d9e0b42854c1410915411e0969046a14f122c1ee50a589b63d5a851c349187d3dd61728f7505c109fe35c827ea1430be4684509f88ba0a3284ec51506c60cea82bd03d05e2415a0bdc28b02f60b3a744c4770c3136ae0d58daa96a32d441a98e88a13711d46bc509985da23c284bc417122136ae037845f1b55425620788aea1271e54178877c9ff32384745455388ce154a7e7c77505de1e0a790c0e302060ac4127811d1ff23f3c3168f210d7d17ee29185faa1230624256508f88fa187280bd0170f01423617582ed1065422e20288b09b7b11d46de5089986a0d1c615508785da23fa0a2c2f10289421610d8f22a00f401c48b508388fa187a77ecefd125142060d087748997068407184caa0ff1434298507d91760aac471507b913621fc1768886a0f318fc31c8229044a186a83bc2ed11f941d629784cc999b33341465073856e3592838cf070b9d41be2028f7aa0d703741d2506988e61862831c77d0f260adc3b75017a02e237a82bc82f20970924408503d9292092444d5019804a012a80bc24911090d7e328835e80870c54021439987323fbe6b684191ac93f6e446852311353dee7bd878a9e8b3d143c74f7b912209244994f459e8a25026b6c7931ada251a6b2c7df1aca1dba7a2c24911293ba61ec83dd071a122a758c0d307a92eee4708f4307ad2eae0048ee8923f18fc3218fda914b313c5c082791859132e1278fee898b0d141a98b5287330e644528943123e0e644528d51008a4064262903305822eac10e8bbb045e1eda262c8a50a1a0e644a181b10996020406084c5205e048c29884811e89132e1cc88a51286132c48fc1f70a1a18fc3218eb10d2615142758227043a41b414e818f02120b9413144cb8832250c1cc88a5008a08a40608f730c7e35444189063044e087448f82e505c2201406c84ca9683136c29848a5a09622941cc8047008a2d046a882a5207a3dec7fd810920ae0de480b50578c861a4c0f6829d20ae098c179822aa02f41a46a84f7b8c8641b25a0d04b0732250c06090311682106445289430c72103c67b892a914b22943ef88a50832251a62bc94708321f7a5c9c20d00d522968258943018240bc34983990c862e4c83982f5114a3dea5a0c7d303ee2d0462b4f7b9726250c82580c1073240c40d880470c7207dc83580b3202e2e1c399898896830d545a04b9397260e643218f7b1aa241b4088906f056e10043ec506f880222c27bdcf7b2096250c06084c5073206c4324863f0c8e18e4837907105f6086483580b3100a0b9c0ce80d5197e01ac28a833b131211c46d44805825e20125c9d04b128603048178693073201147b986430fc220c48318b9320e60bd448f88a5854a35440f688a520d9247e0d086431132247c47f8301092e023408e8699020204141f78934a0e718fc31c861b0c3e11f42c84b938732418c022904b128603047b9864320e20a946a8894b03da0a7479589150a462e4a838c3992096250c06090310362011c0fb906b170e02cc80b40c1836202541bc80c0a0df36440fb8c32a0db07dc0f682a0a0d736440fb8c4aa0970e6405b904b015e02d403d80470c8636440fb81ed20da063c150906aa0db1924323819d198e41ae6a88c4aa0d3) (ReplayFast.packedGroup 6 0x1d741e085f6a47f1d6400c800f06162d3c6428085064e0d1491f87609cab11d472a523f88ea32427f3c7631fce104c3b34fe787f63f9c3af523d834e1d3a91dc06f199d48de2a19236a473375c3b0523786120c2c04f83769fcf16847f34e5582523952652c09f194948d679b88e101b203e2919c567073d48c6291870ea2d745ac11f522f88ce20ea916c4150fc548ae2ee911907493dce7298f73048148a630686030c95489e45c92258832104c3e150a9a152123a911c0c10fed488689783a4a43f0a8427685ad1dcd2e4e0978b92a43b0694224859a90832a5c1aa89d488af111422f84571081370e23081a51b85486e32d85cca43313b42d08ee6a42f109c2f54d6f806e35ba90ac1b101d52176154885ca4271434287864a9dff12e477f520fa41e22da908c7ad04961dba907c77d04962162906cd5b099a144c11f47a98c661ea407487c4a41718d42b652098bfa180c1ee52078c0e18341ee52058b46480e32b85cca40314342898db2a3ff10941a151f99ca6409c8fc51d58f0a47544314efb89763bea8fec2bb20dd47ee42280dd19b930fe1a38c3ea3f314ac11e4dbf8cb636fa46fc8df0fbe0aa445b51f7872247d608591c0a3e7173432b8592a3e3157c1d251ef80c2018c28f51ed9aca102c7a251eb8afa160c26651e98fc60bb43e7506f9ada41bc6b251e79ada35942088efca3cb0ffc7bd494790de251c1258792a3c70f0c1e08b8ea3c3394c29551df84962192480c2f1120147761c883d8a3b718fc11e51858c2a449a5d4c3c307822ea275ec1f71d792d6e8c28b5a8d7b1af46b251d9911e091c49451d7891e122c8e9c42507b1411e823848aa36f131c8db47058e0a474c44b51d58496244a8e9c2450f21474604a808f067d473e2af850a938b01f47a64205858e271410251cd8c222d025eacedf17a9472e32d91c98b4217328e3c6570c3618f47af51c5812609028e1c029009547062d083eca37f196c7e451bda2c2446a38fc4150f75152e2fb871f0a9521162d68844a377083c8dcc5e705cd46de105873aa2f745ec6c751a5879a46928dac1ed00523d1a215c51908560d028d9c361194d46c66658d53067946be0318365067946b623a8050a3570d8c1bd51a9898612f427c50f9885643e285fc1ef09ce42fa8d3c361063d46962af842507491b8e29486e31a85468e08e82ef028d05d622a81749ff33fe4673515b8976456a8d0c87104961e526a0cd410b19467e11780529047204c84688229e6b0f1c79a519d884a33128cdc24f182546664dc91289c03127470044ff898612f427f4c238752014486646fb88ca308a375c4bd0a6105de19385d70242378421186fb02ee1bac1ae519787ba3e1c1ec5195822216b467382a3232707241615191825a0e5421c518f975a2f041638bce815b06b40b640a7814e05dc0564d578116355c7b14e2985860a82211c28d1c52108a8c6cca71cb117ee32785faa31712e4261859282f70bb40bd4e4d813e44bc72646478c7e191c31c85991a1546262d185cca25b24546e2c4190fa525be8968dc512dd461e3ac801c84a3032c128518586aa32528c1c511068146063e988d5055222aa8bfc4f509ee13327e5cfcb033945f6431888d048e244a5afc3ab07822d7a27dcccb0455132626084bb09f512fe26484bf0a6145ee66e8cc29f8f0c140848fc722f3168c14f51779c2e05a28bac3611f3145ce00f813900e945c61b08f1799c63c5a8b7ccd9004e03ea5cec3c3173943be83a861a965b14242944b21a1de2c8409e8b2ca2db20d44af846112b11af615490168d6b127424f914e82f70aac12785d50ae605ec13ec6b504f905ee35e86c702f509fe13f86caa2d73e7c04f8ca6a2d304a40d7847502d9459e0158e30a2c7458c43951658b420fa28b1c40f0f5d45862c3857f0999457e18385410c9545760d6808102dd453e272831a826304c48a7513f804a44fa8adc4c70b25236e673906b19b90ac63ed82b111b5456607188c6a2af123c7565155826617a4171450b8616136c2855153a252157c2ad819907d9454624a890ca29f04b400e497987d216844bc87f09e97002c7a54979882225e28a6c4930922263420c87fea23b196488e514b832e0fc26ebc1331bad45262f085e509993d360058f4ca28f138c2d284cca28b00b40e043318dbe0cc28a1c32b02761b84381846ca283196c254450b8a221332198c4970926015c2858330875f00a41d7513d8cb212a2379c65b22350cae24b8493065511ae249849122790e2624984950aaa0e221d9c493092a15541d9846b0de60e22235c493092217bc1d9846aa27f017c00e513d8bde11aa194c4970926141c194432b80aa0caa89dc13b08d90e2e249849501920e2a128c55904a10cbe283832ea27315f42c18f64a26f0c142d1864a9e27070c1204ccb80d23c4a653c041226d1a3e2d085c68d07329c0f040a5834e038c03781490d1a1a3c3418ccb02320604052513789e20c7a89ac5a907dd44ce6fd825e8d23047434882d0a2632e8c1a28b969b8b15c46e2512f8ace158c325512d92be22f42b9895ca257025c11f51298aba156c325512789be164a892cd030bce1474172512381e603d46c651218b3e167426650758a5a41d22a7c5350a9d447e10e8e449f6f16b47db511d88fa12a288dc5a10b8944662c28f5e866b0cd41bb51178bba)) (q (ReplayFast.packedGroup 6 0x230a81dd16108b640ea8b0c839088620d2726c543093e0c1c7264e079c0e1e8a8a9cd5b1cad4526203840f0fd544e67cf8e588aaf136489c42058aae133c2f885090af61ca466a80c5040944ae895810b07d522fe45f88c108a2232a8a3c5a10b912d5e08f8b5699a73b9466b8cd28bc317841ce8f7ca27f135c2c94f6f807e3dba277c4ef09ce26e213fc27f19f1108e30a855f1f8635a20d2c11f034a108a338c1ab0ce144e60fc8d26a2570fa472c85a504c1448e2ee861a88cf119c4b64e678c9e148c73351218c8618e42e3511388e212b40c48140a21711749184d5d834e3574329510185f205c2877c4e709ae16f407f91290a361332868c4e92215003e007920ca0eb003c8f55049801e41d272bc00f1cad404600791b6a00b003c8de4feb801e45fa7f3c00f22c13f66007913e9f73003c8774f65801e452279ac00f228d04c600781309e43003c8bb4f1b801e440275ac00f2245385e0078e169d67003c8904ddb801e376a753c00f227138760078e1c900b003c4024123801e048a744c00f209139560078f649003003c4004e49801e3ad271cc00f1c9138ae0078ea69c3f003c7594cfb801e33ea6adc00f1ab538660078e1e9c27003c71c4dd5801e37526cac00f1b291cee007873a8c47003c3114d2d801e34b268cc00f1a3105ce00781729a27003c6894cdb801e336a663c00f198d33260078cc8997f003c65f401d801e0072266c00f099937fe1768cf89bdf14ac8d890db225537b62b38427074d372600780ff0a3645826ddc0f905f506560c98194995712f46554c678c9e319a6dac2f51bd919264cc91988c8f1924323449d893a454a6c6c5dd1d11318e2d28c629b13134c79a4d438b3a444a687c00f1b1933c62748d0e8b3706942cd4ccd85d63c82655c4c3202131fe22a8fd898cf092467845538342154a39ec5a70e79318e2618fea9037068440d4107892a041a62fc46521a12e0e6a98fb896cf0ec45f34373812a0dca5acc6591bdd2d5e22a8e6896633a941614b2f8c6a35e2590c5d508a20c9c6e44743864e1d0a42ac1b10df91da61d583c317051d9e0d7847f02d51d9607280e710291d8e2a190268ec3058c3afc05f1ba51d762cf84f28eb7113c233845b131d1d665908d888eaf0bbc45d47058e0a21523aac43f087217742474753965e0d545fd47519252477c3c4474fa4221f7a3a6c4d50a611c3e007857f0b0e3aca354c5a3054119866138b3e8bf730241a38bf68ab318f430e44bf96ae2d9a20fcc6318ce0d1463a4371835a0204865435f85660ae445c40cb8ab2032a186c37b070602541bb430b8b463aa20cac1950c9506e62d1829c8197032c16381b90d52350a184c12705bd05de0f781de81530f6430a83d6803718f431a85c88033171c00ac63d0c35003e7f383090ed238641848769002a1d8c1858019001e36c4042401586121da4054875f0ec20c2c03681770eca1d4c3a6801b002a00640078e71088a461a054c30b00da1d943a681770ea611040548e710ec50c2e3a683090ed20d7c3b1830d061612041b8430b82ee32ac18585fa861b0c243b4835f0ec6384c3b0817719560c2c18684bf165e107c59845fb9bee1d6225fc35f0ec602a40bb8cab166502a618487691c261d840bb8cab0ea61d340448441090211f43a8875d0346047c054866d1a2a36ea1afc7650e9a05dc3a9835f088239c43a683090ed20c3425f876109360dc225fc74d097e10740bb87530eca1d342208da50e0e1abc118820109420c243b48759090e19847088756897f0c243b4848306e31d64037875086bf1d941848769061a1d7c66687610a420d7c22190050eba0f542c2876686130c247f3435f82ee1d4c29b874d195606ac387430986be1d44184847f0e9d0c261af87511caa1d843ac84510bda0c243b284bf0a4631fa1afc76506be1d8c0d2875908d205dc3a985370a463e421afc75902ee1d4c184830b061a0d7c17787571bae17ec3ad87650a060dc43a645fb8ec21d6423481770ea60c9c6ff8b5886bf1d643b281770ea60c2418585030e9a0d7c3ad837186f20dc21afc1770ea611a4185830d1b6a1d846eb87570bf61d04376853882ef1d540bb835f061a0c2c62f8dd70ec21d443b482f1246e1d6c00d80150032003c3b28db5230d317e0bb835f0ea21da417882fb06be1da41848759097e1d942918c5e86bf3f9c1af8e198cb206c4256847d0e9f1d74207874e9c2711cc3af4dbb9c561d3a0bbcdbb02ee36c43b14177a46e1d6c6dd87650a6a1d6432a81769b7736ec3b087690eca48dc3ad86d10eb136ee1af8dc7246e39541bd4ccd86162d443ac469782060bfc34b8e689913190c11e4b55868e32024e8c67301551d7e185830d1e351d0e6dd8e130da50d7e3b2874d246e1d6c29a808b0eb21d0c3b181ab0caa1d7c0bb876908ba0d7a0bbd2370eb60c3424d8e190ec21d5c22281768ebf19543a681ab0eb2022c3a8845f00de33323a1c7590e9a1d6c3b28019001e0c2c186923d0e8636c43a880850ebe1d842ee8473086d1d7e3a6806f0a6a022c184830b061a0c9c08f89d10d3e1d3c080810507d61d7a3a1c7590eb61d943b484bf0c9e148c91f8c890eb21d3400c800f06160c343a8808508d201bc3a18b550eae0c9c91c4c898eca148c327874d0eb6022c1858e550ec2174c19384511b7632243748f950e56) (ReplayFast.packedGroup 6 0x2aae0d487d295472c34551834715552c361aa834916194c6e03282169cff128473f931a9eb30f5c7428f588fdf1fbc1ee531d9d0a488298dd16d08b2116c41e531988ba117c41947ab882a1eaa98bc5a1240546368c68fc0a62b02ec059819c9c03380432553139d664462988ceb3258a17f4325530f80ce0cf2986c03d03b94c2e8eb83dca61344a476a53078c7e187a5a3cc6f06aa2d1a277c99909dd4c0e7bc9302a60b434495b53039f3e3a7418d5139a27221120b7c16f02e2009c70b5301826210e297fc18f00d6331a97ec3a321ad4bee172812b24960b8297cc305198e00740ce80d90545497e43882ad11c540ee67e925e889f115c4b28959089e20ea22bc4572075162e894858aa5eb0d7c97a82b50fc14bd697a88b8a5ef16a427952f585721eea871d0e318910e761ce80f8a5e70c0c0ce484fa0ea186a221c443109d4bc666c8e8507b13c5678a895ca5df413c00e52ed867e2d3a5a2c35516894bae00881d88d1f49943479052a5d3448c2474879a31a211242dc85b0f660adc43c47ef9bda0f62089c5a102251f4683a80728f931fbc3e8817b0f914b9e7158f6ca5cb1f4c48a84051219203e05a880ea5c7045c55652e1a5120a7a54fca9f1541149e0cb852704814b7e87785c8a5bb4a2415152db8b5a1ff296cccc70579342e2cc8d0a901f02bc66c8cbe8f43203c3d080e90f694b5e26b860122114a4617385e325212e961e18ba4a5ab047c47c52d3a25244bc1ec52d18cb636a2967c6430c721722966c5e30bce3faa965cf611a5944d62729134a59319140cc83eea58f178c17352c38c7a4b0a962ceb30b894b0e28f92889f6b17a47da52c189be172a95fc12b033a0354173527b802249ea0a2c0e302894af66738db8a57706340cd80bc8f5318cc3d487f4a57344a469e52b789320c8295ad2ab204204d2959c1ad02d54ac631e82d705454abe91b8b50a05700bc81552ad8cae0b025cbc605172d4aae05c80b103394aa6944864aa54f18f416b829e83bf0c1c11e823f0072077a78dc0111e354a963f38958a54733dc1bf52a189320c7294fc4c31acd4a7632b9136a53710643d65299901a1b3c43041df89de077a895ccef22552e6e1e48b9a9aff2e6c1e58d7e91bb22d446e87dca52f143c2f184cc9e37002478d4e019c0216a4266481588c220527cccf99252d41f683e894aa52f248c49383ff0fad3e667cc840b07f224c294ac2771171425e3e9909712294a4e6e882e72523179c2664d1f860e434468f4a9f822e2a7a947c37d16014a367428d66972f183c3254b2986922e5a592cb29068e2c92945d0d1063d4a262d585a709994a1e098843ca50b150429e8fe700e54a0e28c864a918f22e43df8417118d4a062dc85bf0c9549fe2d0864aa4fb144c266527b802e044a93cc0df1a1d49de73c8159029e497a1f3c03f07cd49d665f8e2b00d549ce6648f78a4e32014172526f9d66171a936c117156549ae3aa84868d07070c4cc819d198e1a0a934c6570c353c6e0098f1aa4cf06440c5816ca4cb18f431a85c6a4c7057c0aa819ca4c300dc6538f72a327464c160525f8226067212dc25b09993bd67598d2c8eff181c8944777a25213323b9c0d100391dc62f785f517dd1dae3b887730eda03a43b5477381ca039c3b947718ee21dfc07187769aab355477a525d9e6e097c0849250a4b7344c30c421584aa085400e525980ce067292bc20f0a3d49567b28436a4a7130410b52518d520a8427184f8a49f33241f5524d9fce3a0a1fdd24d08060fec3ee524d8fb21054498524b9bf60982924c519068510d621a81948dc7142437152479eca10f2922c12f1c6b04ac00e43e787ce38d2921c4d51dc1490615d8e44a337026404783809bcf0aa48cd4213842604bc6f3523f89aa43c26f1c6591bc543ae1f084270852192c24c90eaa2d70d846c7403d807a00e40ce48ed91da45ac7cf523d87da042c07d4b9f804e337a5cdcb9b07620f1c5cf4b9b97362e9291cc065033948de19f833d0a3210ea914c19d1c2e337a87ec0b5015e29ac0ce4f6fa1fa162a24cc4991edd43be24c90eea1a312648684dc989323722899c4992265484e24c9212a44312649105177893248a27e5c4991f95457e24c915ea2df12648b74fc789323f1a7b4c4991ed1442624c9108a0431264810512f893244ba894c4992251414e24c90528d0712643415137893244da07ec49901f93dae24c8f6a8b3312642cc4f1f89323c7a6fdc4991bf539e624c8e7899f7126467d4e8589323a12709c4991c2537f624c8dfc99fb126467e474989321d226b9c4991ae5188e24c86229a5712646954d2d893234b207fc49901fd336e24c8cda99bf126466f4cd989323362325c4990c95067624c819c80ef126489780769f331f741f987d89d073acc2e44a6b8932053466f49b989323dbc18f46b59d0645da24fc0251e8d12664dc86b5093e3e645358499093e0dea918c3fb082a1f0290ec4c3097a13f2908c11f243926ae26185908d6b26e435a89aaa41b17048f5c1f90585477e6b280e71df9393e0048e4ea37b0fcc3c5417789ce05da8dbc4e50645237615488dca333139c27e51878af612dc69740c784e2031a807d00f1049348648a87d3056e22aa223c90f088e245a3f3cd210fce102c4aa517f83e247128bbc969107a111c41c4969889211844b45161917e)))) (q (q (q (ReplayFast.packedGroup 6 0x6e415351358d520a9a79ad135099a3cd499a53b5a25e0e7a9d9c35118694ec60168d06871f03cc71c42ad871e0f62153c2a70559413645c840908221f0a703d04d10ae105c47f48579c0e1f8a01ec01300790ab61568856a75f4b8c5644bfb868a2fea03bcee50d2601da1f2c3e525193de66538f78a75b35fc13053ab87ce0dda6e4cdc925254ea62cc84cc9ef33f0418d8f7909da0a82121c54304854e862d083208487027c12153459be213322d7c64b21a216ba86fc0110026437c24c403d802204d401e52a9a5120a7228dc5170a3603fa42eccd919450ab642e87ac854f0a9c3dd82ad11414a4e2de85b71a5a44a489f50fd882a21aa864c0d905c943166bf826288b3098467791f488871d6c22c8442a133426448b48ff906223fc177894a9fc74d1445747c79d5a1f1a7a3c827125a0bbc47a4c8f91f60bb44a24c81a4261d3262fcc5f10852e4e5c9801c9873323c5df8c8101963092601c0e901ce1e925c0c8ab122e0bc4412496b8c0e17f495442d58a864192157d0c912d5013616a804f1fc602dc01b8033009a0c1459482af0cf648541fd4b299d8e013616a8fe30066013c01290fd00990abe28082af1895013659482d5009e02dc90a804f16524a4c601921d05aa3f8c01b80330cf6020405a8cfd015e02dc0128f47009a4e843548c39218a4e6426b8b80a743013c5948c03243a0b547f18037006619ec05a8cfd009a17047cc939987ba4e841ec4c0385aa3f8c01b8c03009d4a4e02782d51fc600dc05b8bf0980702dc63e4b81a6aa4bf48598b3b10ba038c5c04c01826210fa5e2c12b25252ec67b2843a82bb2f946018bc517620814600415382ba054c0ce532d860a35fc72f52c38c864b0a6ccc4b91b314b065b68bef04e22f0a859c7ad21661f7a6bfc0d5265935be66c80fa85ab36446b792c11ade013c16a82bc9adf40341618d6f18752e6e5cd8d7ea703196c32c858ea313196c8c44f2985860af432d85a30b89171e322863b0b8d36be09493a8984f038c2cd42d5809a3eac9c080291e5236bc7a38cc7097a0b5259dd39910b119866138661068a2cea9d4c47925652ca616185011ade403461d485d85662172592cb2506aa2ca29d3c1d50eb94e569ca88aaa74b484c9c84fa9a5060cea21ac43526390b5605d80b3060a168c7d4931505aa098c16c822a9e730f641ee9197084a3ce29d1ccb70ac24bce06c80d525e6097a9d0c429074d4e7e9418340a73b2dac5ef827117814e6e3a983de966b4e6c1a8835316694e6e604835516654dae71f8bac8f8f3df417d4753a6d61d4a153c2b3054e1f1a5b9c3bb07862dca5b8c3c307562dc23facea700e5146628a85191a561322319c6330fe94e6645b824710fd4e5e32b85c6a58300a468392c11b5d4e5615987d2a7270f0c5b551d3a3a60f729c8c58516814e3e2c9938d8d2644a2941c51525054e2e9c590cc84b309641515249a4923ddc89b538b884a351a6aac5091aa94e260718b72a70f3bec5a053858c262d0297acfe722410dce7928ee70a7e0dca3a4d15b16810a568af82950e91403697a87ad201a21ba9c1cd431ab64c429c0cd6f0052341c63e50af81a242ba9bfc11f0d2d4df628d851725014dee15987d6a6f3120c1ea5377860a168c90944498b7e11229bac52f24dd4dce8a4874ca6e3195c9374ef386c23bcc7c4536f8cae1872954c30525514db68fc935ea6d70d1c1a48b34a6d3409c19f833d0bca4a0297ed2fd105d4d9e6b390d6a6cb123469183d8a6c711ec0b852a584164a929b0c19d046a1aa29aec0690455452626084bb09f943169b0935c8fd743148a487eaa6c3101c20787dca3b34764432535f9996455474351a587de0fa408591a48fdf1fbc695535d90ca236415687d699db33b4431510d878244329adc4dd0a5a4c4632b9310a6b306340b450e1a1c22f6a9abc4c3074d0dd672a8374a6ab356c12053538c7a18fc27952fd9016091c40852a583aa1332915d2891bb51bae26386ea9dcb0f741ec8471074d1f9e1d492fc8cbf4a943f3896107f21faa0dbc1b70cbe3b92224c5b924263f9a0d2c449034908161378204a21f1764887496988be25a2211c3cd0845399e2288e66a02312ec80840c78796031a71fc0211c7d32ae2638caa8427025c10944ef838613ba34bc1a10d2d152e327854aa21f18f49154c4d8496443a348c2ef0d21260e73f8983108530fe61f8c4c84b704ac12d4ba587762e929a8cf231a452e961e08ba4a5334a6443a4ced99da1f4a0a2c1a102893ea67d492f8a68f4d1c4a2534f8fba22d4159886aa69b37547ce534b9b8200246835349998e0a7a654c02f19514d1e45a82f110594d1649682f1104d4d0e247848b08520f629a0c8450ff94cfe66e87fca67b07446ed533ba5120a82054c2f511c202a299cc2b712554cde626835118914cd689783eca667086481447c98f921fb2998c20d05cd4cbe4c1885308c6210a81fc4e509c640fa620c3471881096e12d82e4a65b03640ce532b922a15cc48b5299a53221da994ca3706aa271a993c561224d3d3e00b812f1e9d4c961aa8aeea4bf497c3f15323905a22d417588fa9307119423489828c9b188489184868b6b19342b985b4a293100c4b0508da292256212dc20f04b60b8a3abc757114d24068468900a64333241f6531f8436351489343f1808e32fc6648e8507e1) (ReplayFast.packedGroup 6 0x36a222bc4d509f2138c7ce84e51d1d088e11382290446112495d8c8d09ba087422b8f2d0cb63bfc298907f242637f42d08af903b24b9c1fac3f50806103c64788c487eb1f5c8f483f49e5b115c10e84dd08923234298837b1be202547b6941a88af112422b81b10dfa02f47968481890232ca796c0511c0f262455d4457889208743fa837b012a3db422b8f2d16764bf485980e31575115e2248223043a1fd422b837a8feb024c6a98fae8447089c11147e78d623bb2111c2290586088c3f383990892323457c82c10fea396480d92e703b213746f9c21d1be51fd657c8449191a4aec10e84dd1dfe1fd40d8837913711fd632e8c8d1dfe0dec6fe80951eda381a3f3c22908920dc464694030fce381c57c47e79b9e081c6f24223844611241608e5920ba215480d4223844e0b0c10e852d044642f457c89b5045214b4297844905824a244b5917725123e746468d6322ba07ac9f8940505464f4c3f388f4844714b42978449012643ec1118faf0fea394a758c1f32331112611384488eaf2114981444988923ac40fc87569f4f359420a8f449d631124758937308923ac428085bb0706196c26a84fd233242d491f941306fa4ffc382899b22ee12b40c58377280e460a758c1f9089123fe1ea8eb1074d215e42b841911fd112658884491f4e1c145694fa78892505493f8ad3282e3e9c7528d65081e3bf281ed03d0f2949fe224837d15a63e9c22bc9b508ae4d6a7d3c4491fde2b4a358cd531f4d112658894150d6249fc18384491e514416882809b013e0c7293fc3070a5e14b49c146b1a82a5074a0c83070dd60df46a98e530a86027c11182070392387c7198d350d620b0432d927ea83b5054a0c941d06f9374639d8dd1281550766a982072837076457c5419860e14bc296865906fa394c2a1809f039a387c689877f0c3a380423986b09f4f43ec65384b91f4d505e569905715f150561c18b10a82719646f185dd031a166297cce8925f140260ab9008a82325b4229898e9d0302c47405209879e15b2903d2f12569342e1ee92072412342aa07c5fd0c0e4422758ceb107b947868f08e86a81b063c9d943978e760e5ca05cd0f0475502611b8e38873f0e7c86b540780160702a02c3dd07aa424e0698d4ea0af3b7c82b9092a49f493c80d52c58cb64b12a01c1b1219503ae6a98db3047e0df40c580eaa80306bc0b653ff9ca647141be53fd9aa6332c6525383a7060b0a973cc8d25ce3e329fdc1cd046e3bd21c7c0f5071d4fe603e93f7810600728c9c02b0b9e3d2406782de88931bac77f84490e9143b62e79071019a033c9555045a71a16423fac1c31332411222bc7f50731113e6dc8cdd1dd9112e22b844b089d41169c1919291eb22bc47a82eb104d3f3e82290ed2342092c7e750fb9aa6329c39d90fb04754fd601783fd1bd54fce0178e308acf3f8c0ec856717354fc694493eca7df120c88053ed9e56353c06682a2a7d7078415d81dca5bb3bec96e82c0a4f308ec0c8819724f132260c8818b02d109666448258a3db47b477e52e781e603d497353e989620b9a6f5c23d0e7608ec321863f1a1e03446f553e7a50a4de6687823ea18f4f4c3fd4e6d93ba03ec66380d10545096639d823b032e0964687490191c23d0c9bc8f4890470a4414993d9032a0672224c4491cd91d5e91f8b0083b31d5c480882280733e7c0ec90c700720dda3abc75710454f9665c8cef07ad4f8e90990bd0c954156455882505d623c26c2c2571b09156631b85589e4f41541be4d939b263c9a97bc31325ed1f06277904887eb0fd420787c082b74f341f6415182b605440ce53d3908a4f4c66e49dd801627729f0c4e322ed3d1e7918f46a7bf01ac66453dd8a5e344c30e53db9cb633042b48e7aa7b3067416e90c4a7af331c15152338bba48ca87fc13916c10dae12e913304be35fc1b586929f87004c7804c9987763262647d0ff1259317e64788b4889f115c62f844e8acf3c8c835856699330f041d58c988acf0b8416f85671f8511965b08349190d112e227844b08ca21329eac8bf119d45b6429844d1099260e4c1916ca7a741ac79188e0a19f036c86753d180de029a9d6d3ad04be1a4c89953ad85ca4bec0c8869327594f3e2c085fd21a241229e6c63d0c86191470052f3a5e60982121c2431986329216dc06905b6085a645c34906aa322a9d9cf65087d4c1645788d9055624aa0cdc19103364c12917c80b00de1de2610ce7f245e25b25e6d3b31861032e5e68bfd176e301c13380ca971f3c1c6514b7d971e09dc1358b7c971f30845c753cb80263b32610c26918414d16689861aa47312640ce89b901320072030c061247137f66fe9344a79303447b44a1786360c742608a16a78f103c20687eca7433a1c1154c558b3e4e8204ec09d0641314e62a8c590be6314a9e2cbef17da17bc5f453c3a506340a021c10f00853186630834718dd14961aa8524a6db01a49b64dd382c6374a021c09d0085424e8498774a7834c9455045258042149297fc29d05364a240cb851125fd310e0cb92fe96872d0c1a9835518a52d0e5a18351167d2dee137827916f53106621835118814efe31e84f2a01303cc0a684990039310e629834518853c5642c885f05da21c2204cf152012102c20487eca77b24449ddc4170fa54ee62c0858909994ede041807d1bb540868108084a66b)) (q (ReplayFast.packedGroup 6 0x8ac1cb8449a3a6332a1cbc3d925ce0e5c245838d15461faa1cbc3d9017e5104551891111960dec3f5818b06ee14fc1f08413082a34b43f642d7844e007c64682d7035a1d9c46542d7803e3e7464681eb05ae06c47e980bd05f6023c04881bd0376086400e90af23ba2f14999844926a50b5e00f83d9191a0b5c15d84b119de4ccc88c836b8b420fea16bc01f07b20f747ce8c8d03d60b04612836b05f606f40dd821925620e5c173829305ae0e648eb90a927350dae1ee8f9d06d64b6c5cb436b8c8602a4151401f8446007a06fd3e90581007e646801f1f1a4acc7b680bf037a06ec10c8e2b01be12c4039836b258a11d48d7851e86d706b446540df83d6510a00fc223003e511405f8c8d037a037c0d88379258a13044dc942e81bf12c4934848f174a3f8c57c401f83d6511415d8073238a088c03984b1017e3e7464680a1037a06ec10c944703620de432d92c5017a3c9c2e284c1098e147c71585a1203e3b248d790d701be378c1b582c5160a2aec49686330a46007aa23c4b11f3a3234a23933319de47047cc54479ebe16847cc54458fee06c405e81eb037638aca21d01b23f60b02974d2e9090d42d6280914909aa42d49b98eb322ed13fe27f8ed4a88318e431f861aa87f15cc495543d897e0f2c592543b8bbe50e632c861aa3e747cc2e55437a27e17fc07f54359ab64a02a19d0d10641494e4228e9d0645419e8d48ed49893455492993b2984b183c32e4c0f984a31241338c38898b07ac10d823a88cb13142324bcb8c22419a5dac5df24d11cb618e872d06352dd65da8c0f179630345ba83cb040950c62848528a85f2aec57c8b07155204e413c88128b5f17f430385aea85b18242ff81949abf40bc6af49ab897226aa9b7cd1326dd116e22d859aa84344149fe4b3799162cda138c27118f138f61028ade99d318ec71e46e3868e1b8a294c4cf0a5233a4670482b96223b345804815902a5084415481591862054460500f894a19726ddc42d261d355624588fe96cb44645a5c6370c7a38341e9861a968b2d145a54449a57632342244b619aaa2d941a88b609aab0d541a98c9c803f2aa455d801f15862aa46aa8b0480ef01dc1ec47ef8b821fba465c8cb017d233e7568dba9057207422f88ce902f205c41548cba04a02f2415c8191196114c46044a18942403c22f882aa857375405e4bb397d2302c6048bc9040a2eca9dfc16320e149fe10d823c9927186c9df9344977f31ac6498c91184a08145df4b9586a20d1c5ca4391802e0e44990512b9cb244aa223c1c91ca51116223845d0889492e93f924a980f48dc21c43c7878e0ec4603414f829e03da68fcd1f0481162e26d858aa7ab33dc31c838e909b21349ea49758922125424b8974a853352417d5427a7be19eaa12cdb100a1508e01580faa2c3063c6b449699d66480a466c2a911c522fe9d3907090a7005c12d8216888b111c222893e909b458445f844511991ad64b486b51076214c228884c9c6b0b7c4fe8e34a84311742348818a83f43845b588b8a74f03cc311537592de30da98fcc05076a302a5c7c163171d460e2968ef486eb018c1ba482b905a111441548f790520bac47b4f4d8c221d22656c255195936767a68d9d01f2460a97bcc430d511f062c085fd0c0e1f0296bc0510acd23468f482ed05522342833c52d0c1a4dd2427c193109d3fd65d5906692d325a47fa508f8a824e9a1cec659211d04b6096839c8a7f14fc97b42db8a3a0b6a92ec56124b94ad605c92b4a4eb011c93a516d844a4c7a347c5c70d1d3dbe30592d694d7135c7b7484f830e29aa423c657109d110e423844322d94a5e94b8e7aa7bf063c0cb93de96472ce409f813d1645432607a80f300392dfe13090c904bd2ce65bf8c3102762ce2a0ecc43053d506608b8ab6a09b098412f80d91ac5231e82688c69a1f343ca0bcd5b047d505612487828c47070c4cc8622a79b18dc9e64c97992e312a91dc45f247515c62b88946a82703dc00b9348992f16cc64b516fa52e0b925b6d321199245ba5b5cb6d16d550461da8efca08701bc4084b7d96fa410a14dc29d0536502631b9090a80f098412d825e81fb00bc07e53ff979e2f7c1378bc096f307441504b6d96da2de41398bee96db09d413b8b6ca0e741cc6b64b6b979e2f7c13c8b6aa00f35fc12e4ff59fea504279ed00710493296a0393ff1065066e0c5819a824b049403548179e7a111422f88168073330c6528038a80f114c234893e995b32b400e53ff88a220aa8d0d1a112914f4e99f82c0a79f072ca045383839638e20fec1fd00993c060068ed109863c029adc84520354c0e0ec8c5ca5f3393c7304fbf801a3efa950c209197d0b5e14982d70c9549fe181825c826304c49d952318412502a8b7c63702b543ee17988e082d345bc0b44b2983ee2ca2833cf071fb1088e111804d03ee088a796c1f100993c7e01b90189a17181c9e7422384462b34796822315a5112674692a084471124111906688af464c0ec4223844e088c22484571a16020478f830303b22692685c22308ae112495d8f1e88af08a411184570b76170c22484d51d624aec0fc90b5238a45dc6d48f710aae42cc685840b23b1417691888b49e5b07e491f44578892088c26a8eb10a0213e427284e308ae01ec03f80b901624be41604457a066135427c84e3257645dc22b8dfd8cb2) (ReplayFast.packedGroup 6 0x13dc9a24c479b22417a5c5c4ff05f205b452186211b622e2c6b084d903f613e42728b00981f4f5c1604be5981e31aa526d1df1dbd290e26b816d09fe0be4521865709ea17042db8c4f1a26187c5f2808102be35840f781fb20224edc52685850afa03fc7538cf116012f96521865702da0be426b84ff09ea344c30f8c4f1b622e2c6b085c10456146c1058305149b29345ba8a28971706b45f24a4389ae13e427284e305f236c45218b8b196a3a3a5c5c48320cd290e6d8807d0106135c81f84f882db13fc17c8db10a5e14b45c586110c0e17f462383830446313c78290332212138c8af896b032a06341818999149a05b47a18a29148631a61429016989f15f47f54c4781023644659905e971736c45c581ad01022f966c888ca971713fc0dd8db105f20e0c296852f09fe088c93984f526de120c9588c151fca07bc0fd821d17162b244528c4f188e37aca084b8ba59231c45f28c6904ee0ed45c58deb1df94b2613a8b14a5630be429784ff1b620e0c11481ef03f60874958823b1bd63222939c22905f2088c6d883830a5a14bc27f8f05206646a427184e724e607ec10e8e112562305413180d52676097a958cedf159d49ce29782f9060e387c8bb8cb28ab30a1444f40158c6e005227fd3b109b213fc17c84830a02161487a855904463aaa27fcd911a1a341c00584ff21e249ca27fc2f909fe430e0c9935889ff13fc2db82f902e217fc30486110c9616648619074a4e70be4280865724e618f432186450b3e460c30d527385f232249b18db10cae17241118ec728824e7c1bb837b1601482e30485ff22524ea21cfcfd1073d3cf63c2888d122a244c79e87d28eef26ac26f8776a263188430f89ab09be344a5cacb952261481e1608e890585475e30c91d70bb617647f550d3a1a60c421e3c3c7263d47765ee936b1655475e9328618a34f065c9d551199d360e021f2c3e50339444e1d48d671931431e2e587f69f873234091804c9e33129c1ee482390464bca731c4bd09723f0c768458b8c22162a617ccef1d5a398a615cc2b185e3c646184ff1a0363fc44224113a26e044a853c16310b940ae1f492c90c96407e213931c9faf16843258f3501e13f2e1be84aa9f4b0c9c6d64f498b46391a79ec0890a6e09246ae4f33808a0132774c04d017d3b2602680c29d1b058c8764e2f9b623e926c2ccd9029e3f2a6aac29d0ac21332654d39510c5329699a900c95572aac4884c93a59e460a628c7d3080624325aac35116a931261dd83ab18a1309631c93069817135477a8f04978b13948d34b758d7a3b7a5b2c471071a444c256863d1fad1d5e32582932265183e9698ee48b4f0c4c1f74481a7fa4bac1a043f58a7e3d9216bcca51e79050e0d1806f0285096e5ba8bea80ef3e7c3ab401f8446007c2ab807682c30584876407780ee2c4206fc4b1222901de06f81ad0102232c00f80df010232347ce8c9320be01dc15d86f304b607ac240902b05ae0fd457c425b81be01dc00f81651d45037e00f807721da096c06f81eb04563cac9b68d4f00a212c45b290472809037e12d8077003e43b464680511c9e0aec6a78f2b043247dc258940501be183ca1987eb160a0d54554425b80ee007c8768c8d00a20aec0d8865b0dfa1714258859f0b3a33040de8d4f2666096ca0d41a98c6e482a03cc1a9116901de00f855700f201dc05f44af836212ba03bc22300f23e74646801f178a07ac01781bd0b4e014471881ad1d1a01dc16045a7a5ce353c7958c0b0b4e2d2c63c45a78456034c973936d1e963e74646837b0582394c15188451892169c6aa4c0b84563cac7ce82c11d3a4fc4605820f28352f1600f8bc500a20b041798ef913ba07ac654935a978b01e47ce8c8d003e309464981eb1e562f12649cf6b20be023c8644c2580f2007c0f581bd184931e69f682c0984b32347ce81b1033a023c04890c91e560864a028471235e0b04427d2c3054501e600f808100f207ac427802b1e922f169a082c0909f362c160863727d901e600f802b016202e4876884f033a01e45e24c0b8cb24d125e2ccc70581007e0fc801e92bb257420c87e48fdb06c404a8379018513a63fb8ee90ff9037e06f82fa8793189c1b6c4e906d906a60d487ba855b0a3c97940ad8b423d7a03bc8792035007e00f822916222b4c00f80b1098a086c03d8081079202b43f6802d03d62f140ec8f2318160f741bc80b9016212949788077055a446c66482c107324aac42285ad27b20652605cf230102429a5e2c7ed15f10f2600f807b015a1fb40168bc50792471c1604bc5803e086c05687ed0c4211f40f58d630bbe04ac9348dd5058236149cc804380860dea1e4c621090611dc05c80b1198e481a056c7ed003e0f245e28e37015a188410d92d718d92f161e487ed003e2f14040821b091a3c8c0ec8c6c978b1fb41e4801f010238bc9748afb8cae1fda1e4c7ed003e2f1431080810436159c57b8b8d079224b457d85ef18f12f1600f87ed178a020410d848d1e46506a5e2c7ed2882007c05c80b1005a07ac0de807b178a0de432c861b192618f425885d90bbe49cc16090c505452f1600f821b010207ac3f692e90cae431c16047ed844a007e111801e8c6717cc3b88c10872f30242f88c0a85af0b8c31e84b11e65007e00f83dd003e0b5c97381eb037a08ac22483971fa62a8c5c08af8872f))) (q (q (ReplayFast.packedGroup 6 0xafc5ed4857a76e4fb2427c2951a1a368c2e54747805638c44e29348852b0a5445f82950586168c026821b044a00ac9f6816302ae383c598940b057e0e0c56742958586168c8a284bd097612e46d1821b045208940c6802b1c620144a118a05138a3be47368163029a055c18480cd0e8e18846a98c070bd60a5432d8c9906fe1d440ae46e3a7fe1af6133827513b10afe15f86bd0e0a034410d8225031a00ac6a78e3100fa4f6c80482bb225641ba35ec2bf01a23b7c10d8229044a353c03c816327b6188c5f8902320e618842f7903c8c8b38346128d2c8adb20bc8258774857f0afc83843ff9a9e0b04066884e857f1c141128229277e0ffc15f81eb00fa35942b682c11d463d14322840b1df919167518f45032e063401590090cf647922b6c705108a47f215fc19700fa053476f802b00f240f42b68ebf0c760afc1b2cc41266e0d9491b43ff84360894184807d02ae05349df8edf045206340158cd9033a0074709810d007e043c5ba8f7b07fe01e481e863b15c641dc17687830a46092483d8c348c771e144b1891287ff35949038ea307fe3d122b6c5ef057f1af48bc907283334b3c00d85cb0a3e3acc2b68fea831b01b41838645033226944c988e3043608940c6888b0c761d8411488570dc60f3c15f83ed20dd215e10d864106060c1c11494390dc640f477e81d91dbe15dc53346e3943e28e450d8a07146e289426982c70be21b8a31dc18d00a2089447189a50c8208a4a1c888b210206340cc83030c76191423882bf1f920fb468d885714ca29641a392e4831b0634471863b02c612b24daca39076a28b2471c88b134a0664322908107da1ff415fca011d8607e415f48d3850a26fa445c225043601b44c989a5060a26d4469888b054a171e2e38d50911718ec320861d0606222c51c8a1b140e287c13785f31db5222e52486410c761874530888b0be617d452b82231539222e4458a1904de22ea445c99906060c1c44548d3936a086c0368993134a266432083030c760c1c2ab82250c3a234c50e8a571496283451d85f3111708bc163888a91a7086c4cc8303060a238c51c8a1b140e287c14282c70be6234a471c21b13320c145238285142608bc50c8a0f0be6238a523c9d9147e17cc13a88ba94270c141838884936b086c036899313320c0c1838a13148e28bc1178a910aae08945278a5d04ce21f6163887c934b368c4da81f91b222694543c305060e266c5ba89a0934b368c0fc8d910452086c1128303166e02041e989a519d207624dac9b51d7a2e2405b8a8697130c141838ecf14662e245284c53860a0c1c5258b75143d17be6298c37186217bc61a4e0b841208dc32181bb1bb534ee9eb82a300fe3e7207ec303030e064409380fc8623008c0778d3b062137ee26d940e9bf306c480f8da89bcb44ac1d14ddf81263b226eec12727b60b7a0a7c0cf029d370e00f82c29ac3056c0cc8e00904735fc1318823248a3792411cdfb104535667d69310972735fc6ac8b93218935666bf829724b2007267fd2451ac5333e93d8060996b0e342388eac8e4738843914c6b8cae1932614d3b3032209046eb931a982f149c7d04b899ada441c76f4b7b98864b0c1504b3780a2020403c874904550efe1df813d00052b8605b8f1e9487168c9cb49d995c2364461449019b72339c3f348db83de4d2a463c1f91a0d21660fb801e8ff7202c17888588d3b17541778dc289374e7c00b922088f707ac161428789360d0203ccdb1050e02041c1816d00f2312a1efc36118750a1e1438079006a05b417c8db108f638345a18cb502e2480c34e83d107da0f7a34ec7fb07da12760178a0488f701e401a816d05f236c4241847b24061684521865e88f70a1c304847b090601e401a8db10ff610248728c19213a1274711428780f200d40b682f91b6243d43108cff002a4e5c3fd88c708120a1c521808300fa058c9908cef0d39228602a89d91c1637e234ecb7d05932dec60b8b88850f236c3fd4079806a05b417c89011aa2195c03c8018812f229c73b88b280f30be44808d510afa160c63584c10bb6501c73a8657006a187c22082a7012e43dc6d888dd11be1954248816d199e08ac7b39181168a2cdc1338079114e21fc450828d05fa0b2429b82870d39333e220806d01022dd446f88dd1aa2472466791bd0f11338e10d851e98d700d44808d510b060be487b816d18d5025e2be85831c3e025c17c8d5b21ee195c850816d23622f54635c17324052f562ed8dde920300d417c8bd5090643d42c48e0d0b0a40347608c6b03a2344c30f8901010601f49d393491f760072480c2f9006a120c70693ef196a03d414f8cad120131ae9db8cb505412fc62d193b7196a1aa25eac16d240a36c43fb4b8b8fae4ce44574a4398323d9c115403582da0be46d8822314862e2c01a8383035a0204022816f09062f2c3fb403597aa2e2c521816d0a5a14bc0dd8ce30446012c0188037006a48ac10e8e1b17e22dd46254bd59716290c0b682230a5a0be404081231bba01146ac915d1f1a023c8e68bcb0ee6325c81a4b8b809a290e6d88a43070605b45884a439b6206b404088ca89ff356c7cb416d98d613fc17c816d148618845c581630102313c00a944103de07e410d93b7047a35444528bd498d70be40b68a430c422e2c0408d6097170be427f816d14862e2c627c65709ea) (ReplayFast.packedGroup 6 0xc1418385571b22405c4d08285133d1c562e484f88d5b364495d45c7860a171c5284667977a00840368a3313320c0c113821910822a5c50a84d1233e1ab466a86670e2a3b5c4ff8b2c977b08944ea4bb385d2430c82a4bad8bfe18242774ba78b3217325c7c2230cae005462785c4971316448749280970b3aec0068f36970745141154295852a020479544c989b207e42e084c88c8f04dc82a44c99b36191c264920a96cf017c1b0808506f645a419e4b5d86c22fd236dc6db027a04ec5a446dba1fe31ca2bdc5f1099e461a25bc57b096e14a224dc425213a126a2bdc4cf0af61b6c3974b538caa04746134b0795f22c1c13c8aba9697133468992130c3d15c63a8857123410e5e1a38396961747d47844397872e2d4c2908c8a886b1294304848e872f10d41a88c8714fa0e5c5854435990602dc5854193832610d2407c18d101d2cfe6ef8d16967306347464a4f86064afa1c8c00d072119063208a4e9663063467d49a58cb226922d4c643234d169e15d804c866b16a42d3409981320cd2591c12f26612af67ab92dc8acf0ba42b34a9d89ae4a4a533c4d724b9297618393fa94b30c0c97d4435830e10d252bc30726c1293e2b493d8948f06348764a19a7ba1882509c4d71b9125ae26d896a85ef426445542cd8bbe120c17b82cc9403195490849c58b0a44524dfc1b108e2440a4b1cdb112c526962ee906892c706b4040807903ee232a471c12319190d76760801c82fb05f46d541438116047c19381430d121b9c37b835d0c561b4a1bac34106ea0cea468c1a103461dba45fc01f057922a611192ce91171fec438485796462ce459f81391709213e0499354909b104445c47718126387a3b0c3ed07d613b418f475f9226193c48b464987524d9a319d1c303fd188e05b83968beb0d847c445ef8bde2af2227c22d089d17be6c88ba688af14442128f87213a005c1d29221097a1834770443f923e3c2c1bb863d22950ffe189916487eb0fd470043b589aa40cc27c93e11dfd0ec68f487ba872f406477580310066498a098c00b00be04c21b2c2fb1aa2076461642bf909a2efa14cd3c50c660e5a12cc35117f505365e18bef04d62f3a07ec3910c7a190c079c51f2799012614a80490aae07dc07982bf15a503ce0798295009207dc0f58557037a086c1148225098a354c9fa823d1f36062c6e98c250b1e440c1bf8b1081e70a5402481eb037a086c1148225005603cc15f84c51aa64fd412c873b047a3e6c22b819107a632e42bf8d011eee0ffa079c295009207dc065c55715a5012683880cb009201b403c88ab117621fc45b877d0f76069c63340cb80f20a6411280cb005603f403e8157029a058c079818d06ca383c8048e1315990d9603c802b1d7e058c1148e3106ca45b41338c8f17920ec45e3429981fa032c10d822521320c2414c916c81fb032c0b180f3045208940158bcf17da2fa41a88ebf1a4246045b38bf1274e242a065c0f3045208940658bcf17da2fbc07e8bc304d641c40b1862117d21dc445d40fd852a06f410d82250056459c07e80d1052a00ac72d82630e7a01f47a540cb8056032c71880cb0452089414c90f51e550a66068829500560a6472d826303b201f439e4299852a06f410d8225005603f6795814d00fa4f6c9d38df12455032e10d822501960c248c940cb844a08a410d80f301fa1b8c14c83a9019607640b18bb3117617d42f98c1081971b8c5a590f50c421d7c8408eab1d8a032a14cc22501e61b8c45780f3053207640b1910c853308a41128b8f0c4103f65d68bdd17be2f042f88205075203f414c862121020ed207ec0fd05bd0126112821b0092115c83840498436354c0798295037a089401586231bd6404439d823d28163e6c2af8173002601245f0932120c90126311821b052a06f4015873b0986374411482250c9217bc0ec821b00560a540de8deb0092058c7cd90111aa6502c067873b0986157c21f83430476062c11e863901e608a448b8eef16b919260158deb047a3e6c2c78dd31849188e14a80f303de07b456945ef831a344c32288470ec2118e29e8bd4887f3d9421f8761087503ce14a821b057e39146a98229044a00ac079907102c6053403e8ddd00f2245c45d8457140a0d9491b841f119a47a222bc15702c600ac9d38e0f28150d9603e8157029a058c0c6802b140a0d946b740f3857e115c838804980563afc10d8d530452058c0a6807d246e012462080f3274e118a079d40b01e6118e624890a80930a5410d8e450bda3544231804903f63eb411e4463852a086c7228d5102c6354c23181ff0b7a1ac47938b0088c70a5410d8e451aa2055c0158ebf1aa606340e18e03039a4e9c3118d6f224e08e4324865b23ea0dfc5c18c7c88af17b414a821b057e39146a981bd045208940158deb03de072c427845702c6053403e93db1bba4e9c2f78a0511a248dc98088ad115e460445388b308c60c9c5de484f9aa61d1e1be8c6c876b2eb45ee8bc117ae0ed410242959b46086c1148225228a12f414a8cc120e2058c6ee8621057a0a9c2f791a105334ffc8c788a8852b451425c8da3043608a4112802b052a213c806885705321d1c9d38f2b28250a660c6802b0c7a005414c82e120e2058c0a6815700fa4e9c2f78e65261a35bc50291b118560d9484c88c290af213c80682951a1a086c42b8643047a)) (q (ReplayFast.packedGroup 6 0x10543e941b58c7646fc31d87d318a206d442a822e836b18ec2d0888d1212023424b87d322fa1d7c0da822f881e242a0f2c055271d06d648b865b1b5211043e988ab1d4a26fc5c08825121e038c0d0811f18fe1a5c2b788d505763aa20abc0550b3213bc0ff40ef938a16142ee85d911fd01c61b08a16800f09440ec400587820f0c2f7400183c60134117815715a62b040f28aed096e00041118b1a80032be4560802100da078c39783550daa1b74350867d0cd201c458e8da31d762aec6c1800d22e600040028007048a092c077852504da12d456f81b5050632da038c72f0dae1c5c36c871b0dba19a436a86a106aa00840f1857b052a12cc697826f1576092c12384b515be349c03884bd000a330414181b4896f2b4c560822f02ae089c58d872f0daa33548cf8219158d0a5613c83550be212da117c22f07862aea117c1e31b460f0458e41578e4608bc1d481e3155200b475d9145163a055c1e58aba845f078c3918af9045e2aa455d82291b462c6c58e821b052a38f45634723844a2aa2117c1e3045e2aa4114802d16363aec58e821b0be250c4563422f95a6078c5608aa9045200b458d8ebb072e0d4458e821b228a017c58b85f104f22b1c25d91f9045e340c441847711011c66106801c8dc707ac73181c08d5b015426b91cd0c2241fc77f850f01fe3c12333ce1d039e0c1a1a2cb55190a0d14648415780aa00ac26e8049019203ec028815719b1199690e8647a6aa1c122e3c4cd042e178c42944af895e2e322acd09d06c611cc1bd44af9b222aca255c0550a22490c1da90b50446473427a8c9286cb024c103823b1c32072403f804d19190cbe0498207047e18fc0c64311840e3742183c20f041a48aa182c2f528750c0e485892d0a4624a2163c79d0f36148c3cb42bf88a61d0a128c20705be0644391418d840e084c172812b0376066400e412f80aa04bc0ec82e9031a18e43218c81045504be0ec82e9276200b402a863f031a0b94097812b030e0b8431c8643003a06649d681f91d8106660e5940a831b081c10790d882bb170482d414d805a053207ec225019300b471580d10322024c10d82df031a032412880af012a02c4047808100a203f490a8d8b095e18dc9a4836481fb0ea4068821b05be034c016815d167606f415f8b3b01fa346c23b81d915e903f60cc80fd0ff90afe3108c07057d09460168e2b01a6034404a80b1011e062c0c882250102086c02883d3095648dc603881717c90636064802d1c56034c06880af012a02c4047818b0322086c0c68225140602042559237180e205c61c8af6831b01540168e2b01a202bc058808f0316007c0e084b9167e0af46e185a31a75032601680c9029b231c05780b11621032610d802d1c56034c04880af012a02c404781910192137c1128b3707a648dc07e882a819300b471580d10162089460a40c58dc6053203ac8d11fee1e8a02ac303060e015406280751466032442089d506a60d245488a7d1d0e28541118999045e0c0c183907b0c22171a064c075146603144cc8303060e01b40c6821b132627dc50a8a49045e21f203ac0c513320c0c1828075019201b40c6821b132627845038a1b14a209b416385591439032603a8055138e1ab41a48a2514520df41b08a2280eb294406486ad060e01d438240c9818a01b410d899314a206344cc888513be282c506826d11a503160648999060a0c1c50f8a61018a01b40c6821b132627b45078a3f14a208bc43d8a4a818b03245308a1f00aa0c1c35689cd06aa2994382822300eb07ec543405581920c4402a8075142a086c4ea830706063a1c53e8a61043a2a5c06285ed0c8e2282062c0c90622015403a830305ee298203ac0750436266a03aca0f00ea1ab411589b51e06267a03ac30300da264c4da808120a9015618880c91466281c18383031d0e289450f89990cce06344e3802100aa222409b80750cca19a40628cd70e323c0c528821d1436287451b828504ce141c1978d2f04a2107451c8cc51459222650f830320a9199e50f830320aa086c861431181920c0c33383111112287c44f8a369113222418886670606268444f8a96934326641178a51133e27ec4dd8a54933f0c0c44fc2291765222633380c914c2299452882290d5a314a188c18d01923c0c44f888914c228fc52886ad0622292a444c9990192227c1178f0306060c1c4cf8a49058e22224cfc18d13370c1c356863a913f3c0c4cc8303060a28cc50f8a1b14a20b1c50e828504ce227a333c20101921484333818d0455199e2908201019226641818307133629445198a6113ee08bc333806d132621f4524499b8a4208040648999060a0c1c4cd822f0cce01b44c9888513da292c51f887b850a09a443d4885933208bc1818307110a27a451d887d84da21f2442c999060a0c1c4dd8885050a27924cdc99b1465199e11580c98cce267c06482250d5a089c10c89a0936b29445058311141926865288305060e3b7c6b28b75139627a45068a5501ce038c71f431193320c141838c688193199c0648a2f00da268499440c9933e278433389990192286c5288a1d04d2234a064c3031dc63bc451689b5147203242698ce10db21c6c596831113fe42da596c277143a29460fc8ec6945f08944e349a186a60d245178a250c2e490a4cfc667133e266e6c8899a933f06343568f031332) (q (ReplayFast.packedGroup 6 0x20c083863f0a860e3c8c0809b040e0bcc03a882501c6244c3c288d512120bfc08184970116046434c867f0236047c37382e7121e36b4677867c830b173427b924c8137244c3e98785034e06d4083868b013608dc0e1838f2302150c04182e9045a2354478890905fe040c1b8824f092e022c412828900f21b0c35f89170dda06143648dad024206dc6cf409b836a149411d809b00a607ec31945258432020a1c7c1b501060e3c02941078106014c0da8107071f086472241078f0a0e3c03c8917020e460404182e90fa606d4116891311aa23c4127852503860a2436186bf0dda1b246cf8cf90a6b08040db8d531b5a2422292c1b50106086411e438f820e460404182e90fa6209417d878500aa038c46a88f10206093c66680a3122a27ac51e86572791041e0da8207047a1a2c0f6805281071f4c0da868b0106209407181071e360e3c5c08db520a90e3e73084ae820f014c0da8643020e06ec2e84107836a150c3e98083104a038c3c281a72302242446a849701160bfc0818699023a047c4788f81121d020e04180790d161f4c02981b50a6a009c3558f1b020e05241c780cd01a214941288c1322f223c412788d48d57014c0da86430c7e42b447885d111aa396c6f345d1839239141048dda8a6b020c34587d3036a12bc073890b0a6a18e42a085430a7a4a8c6168d2104ee3f9c6384535836a3c6c34e8107070630b2083c053036a34847a49180810701e43af8053036a0bdc48982071bd2094410990ad1aa639146ee8c8919de18f42e8863f1212460446a8083047a14d499081c3020e2432345c053036a1a2c10c81a900a606d4355820720aa2b8c69091810b46382c72346ab80a606d4345cd531c8a46041be8ae8831b177c0c643718fa6038c02981b51aa639144849181200223520d4c053036a06a411c81c91156460455887d301ce242c35581b506e21a2c1be86cf8432354a355c053036a08e40e4918115d11a2e34581b500a608e40e581a9212e1a760d7847f1af6383c9fb81708d1706d41b88053047207248c088ab039a072c0d480791d4a1a2c0dd81ef1c2e1a741bf809f0e1e172a34ec1b5185a229417b8fe7040e37c2345c1b500a608e40e49181047206d41b8805303de08646a9837f189508e6029868b036a07fc729837104711a2e0da805300f23e140dd831105ee0dc445590111ca606a4008801323f248ac0a4825d22a6502c31f821b043205c45be855f0d161494786837d1b7d1a2e0da805300f23e140dd831105ee4044008922b002609740d488ab281608645be809b0e1e348457141a9836a01e41b880530352394c0ff8f85202206ec18882f70d16086434e80131df2052431c8541249a3fb234ecf1d06fa316a292cd210a491a2e0da8e530476026c11ccf1d251d06a60da80530d16072c03c81bb03de27743b981a904a20bdc57c41a980aa06d4029868b047206ec0a480cd140a072c70b89dd0ee607bc0de81cd00f239e411381650432027c91b81a90a3e456c93286aa8353133434e81a924de1aae690896f15e11a7602a858f0ab644a432d83ed0cbd08e602a81cb00f20dc42a182391f1e06f40dd804913ba41fc00e8e7904551a2e02981b503963ad41c790c9274e150c7c781251bde0e4c0de8d5a8c771f243de45258b1e4dd2233c0172461113685f8b10870b4cac4554149a706395a029c3850292014c2d881b523aa024c02690e720be14042268c3320aa081c3588ae4889b47540da81b1009a024c11280bc870b4ef4029414980a616c41614053a3aa11346c881b50126119c48a905f104a245c029806d00fe01ec34e84410d1634440d887ed0cb61f4c0d08385234623c46e7812f0fa606840a481470c76047c4df890e870b015434486f7080624342d08cc926420fbc1c290eb0a491a7648a92d10d1711346c881b50126417c412805300da119c48b89110fa6206c455405388ce245c2268d91036a024c82f88250ebe08b4a018c8d1556244436e828d0e161ae443189130fa6014c6e782070c7e150c173812f272a22ac126905880a70a34384872b1a2a1c1c363905511e2175408e868b0d3a1b3c75091a30e96352c2a980530d563b2a36ec7ab12211a862d0814088cf1134860805523aa113448a81b51b66471410584e709b23bd2226c9150d4247543a1844d0e361f4c028848f08ce20ec41a8e7f0eca2e82233c48f0c762e844c18e7f08cd113602a86a123aa1b743a18001009a06d404981b10fda1cbca018ca710ba01ec3919027046e11343d28669157511360da822d15762b0c57f81b7083a123431d883d106a113458b4743809a0dc40da471ba3aa01340da92851b66024c6e6871a8e471c8c0da472fa3aa01340da8093036202f49428723843636ca36ed1d5009a06d4049887720be203436e940322c64a146d98dcd043e21841778af88dbb47543d788750e461b7420588728e4701340da809320be36cc6e6820125311b7694281b48d431a848ea81b51b6a0134049905f20aa1b746d9471ba0aa1b7610c8af88d4324540da853d0a821f4233ec3251bad15ee09b80510cd225bc2bd4669826e18ec3f28c030f7918ee07180e5117915ee2c785ee836b06d489645258842243a25ec419122912d632b8585096912de205890a896b01542d0911b0b92364400f41b5836a091e12389108967003412a9348848f) (ReplayFast.packedGroup 6 0x1542d7481780aa50da407c055200d1fbe02a87ee901b01548c147eb80aa40820b4c05502d11f9602a8d0a82a301540a847d180aa4f8a3e4c05527911ef602a8f348f5f01549da47a580aa4f0a3cec05526111e6e02a92628f2f015491c477f80aa2a723adc055218900f602a803c8e97015486f474780aa284a28dc0550a351d1602a939e8e870154978472f80aa35fa28cc0550a311c8e02a937c8e370154946415380aa054a388c05525051c2e02a93a48ddb01547d446dd80aa4e32366c05526d11b2e02a931c8d9301547ac43f180aa0fc2362c05526291b0e02a8e008d7f015481d46b980aa2e5a35bc0551edd1aae02a92d28d33015495b468b80aa4ad233fc055257119f602a92768cc70154955464b80aa4a2a31dc055250118ce02a877e8bdb015487545d180aa48a22ccc055173d165e02a89b88933015424c457b80aa43ba2a0c05521a114d602a9220896f01548bb446780aa3da2230c0552211110e02a912e882f0154894440580aa414a1c7c0551ed50e1602a859886e3015474242fd80aa33f2165c0551a550a2602a8d2c8507015468c40ff80aa03fa13fc05519b509ee02a8cde84df015466c425380aa192a0cec055033909360a0838d21a908e620a87b683eb10543d641b7891232847f18af2836b110c749875b12fe11844be412d802e38b42c8812d068506a617584ae8257069c05541219ab636ca082c10513b209e4557410584da09bc2f7409b901e0132041c0550cb64b7c8e54053a25a020c0da80531ca6026c08287d306fa10546df891080a7026c041805303e607d40d441058126311a04dc08300a606d404d812b020a1e14049917f20bd04160298dc5122a04ac45581b711aa06d414588f1049e08e417b89130fa60a9404d8917020a0a240e18e53047a24241008d9f0d9a1bb47b1410580a6371448a812b115606dc46a81b5051623c41278239122e175417b8913045a1b0c35f86ed0d9237fc29a82528137026c0828914813708e448b81b5010618fc85688f10baa026c152875f0a7a150431c8533036e23543e988ab05ee1b1448690051216102c2bb80e7122209fc84d890e820b08e49dd8911024206d402980830136041431f90ad0a860bdc3a34121836a014c04185b1122e18fc85688f10baa244c31c82e911560e140bd88d5039205148fc87d31b7a1014487890d024233dc8ca890b049a39f433182ce8473020c6d889110136088c17c8239122a43dc25b87d28473020c6d893bc846f0be487a41458016119a095c09b0105041604981f720bd020e095827b0256235404182cb020a05143af8053036a111c0e491c50a6608dc364891505fa245c484890d0baa125c2cb8744846f020c0da805303923e4c1008145059620941688238828b04143e9808300a606d40a281c91f26081c48384051205051608287d3025623ac20288e4820b1f4c09582cb0106014c0da8237020a23c41038f930392208447588a30af6105c0a288e9196a239a082c105104908e61b888c2820b1f4c09588d5020a22aa095c7d3104a0684165810305060e3c0418053036a460445580e3047204ac36184cb8d0e046211cc8ab122e209447882fb0472132c29282d7137e1b72292c66900a212ba25ac22b037a14c2095c2071b9e3e4c31f81c303960a2412682e7100a04ac6ea8c8c871f020c02981b505d20cbc82a4237846e2092165c2cb1049020e4128083059717b411bc2371155020e02a838f0f0a23545c088ab01060a9441287d30582038c08182cb0c6a18fc25a82fb11e244cc1278a41014512d631f81b50bd2373416b890f010e124c9bf438f904a020c02981b50fa622ac5c080e3039240440de828b25120bec9f684ae86e308dc41e42cb846e0bc42f68053036a020c3e9822301c60b2c1b882fb095e0144838822b03d6082c8f081f9037a353c962904723221ad463943718106014c14581b4859701543e980e3046e17b404182f100a606d42e09281250a014425782fb051707ac0de81bb062108de02981b5122e08dc17a818c846f08dc478425d8b0615f43b84237922e08dc12e827b836e235212ec7d3020a1064475410580a606d40e480e31a4204143c28f93238a0804104864304ba0bac08e82cb0d961ae413d410580a606d42238909092e072407182eb058a028c0808105121a16b47f9425d849a34ec02393d6846f08dc3e98239849e038c081871104720a2c48a4237849e014c11b80830fa6038c15482391ca2243425a822e8473093c17586bf0d6e09ea11bc7d300aa093c14182eb058a06d40718103046e08e412e86010b0615f4a1a425d80aa06d40d082a5023a097445f8f2d02323e4c33f82012059097616287850146265c4f38fbf04b908e672d822300aa014c02885851e96195c0da8d8d2362118c11c84f509ee3fac2dd92cb1a26482211cc1b500a63d2c02885850cae36348d88463037a4c4a11bc053095e01442c28b8e836f014c0da82bb0106041e72281c91c16471204dc055036a020c04980530136417c6e390ab008e048c98a85430292042c3f5409b813606d404181070126417c6e38c4706f249848c08c3a820f014c0d681b5012639140e48fc7254208e204dc055036a020c0498053212e417c6e380811bd201140238123262a026c7228209198d026e6d8863b036a103c4ae93d50ecd020e45587d3036a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e40c386fd126105ce00185f30a220f0426d83ad02e6157c6b58cc5086210cc3618363204e41fc00580351b3905ce001851102e60f0626d86070a6105ce2f98003075a106c1b1817309a6144426d83c10bfa1b0a1e0c3c10005106e28884db1b2614c20b9c5110006136c5a086590bfa05cc12943ad8be6000c1e9919d075a0d8428583cf0835142e07e83550be615541d58a6c8837000c2f983ad06c6142c252841707a6106c54c450b80060f4c26985f3075a0d841b18003233a0f4c07e91a522ca18dc31e858b0a160d54204450b8be60d8c001849309222a3c54c84d707563584199897c875b000c8ce83d30a16188c1d68491092e25e44b943ad80060f4c8ce86230be6142c1f581970759188e311864186f617ca311c5f30b2f36ec87c84a7094a1264325450b892e12544b8830f129d134e24a849112c20c3c4bd44cf892e12444a9446b81fa0d541a98a94883744fc76a8559102d0e2626b8388849b18d4126441183ee35321e7c6110783136c77043bd86c200dc4cd43b992ae103c3f443b3931a10443ff412988ea04a40d7816a875b00bc1e984a711010e262888ee1239a17f43038385239e142c6c983630c65059e0178ebe82c7136c83f8a6b0e9a017628780fe800719041e08163075a059c1c489b3000601244fa40038006059c54a805d0046031c53d805f1de629ba1c4c0030c820ecc0118389137a364454c43b3875a058c1d98d910092265a1d9c04913f10eb60b3816300ba000c1d6438989a60e221d6c0b7133a0ca4029438986a2434c235432993660d444de42fd936e26a41b084e51b76165a0b3c16700ba0bf44d689b713520d845e28dbb06f6129c24c42fd800626f41a380531339059e02e862302c70f3c07ec9d71b222652063c3290dbe3f1202ec64100ba0f144f983cf13a601741d98641075a4204541405d935e0f3c4e9802d076619040018a8b099e124c07e89f302c62a0c1c4813702be05540b382fd14b617c40638a4501ba00747ec805d14f228441a38cd28713106c1a38a7900be3fd405780b5009a0dc465f416387121bc439483b9044a296a07ec3cf13a600b41d9800302c6012407e80b504f50ece320800315160f3c4e98a85077a0d441d9846b15061bfc3818cd70db20ca46708a7913e6017c4d7804901a632fc02643cf879e17ce5448d91135d0f3e1e7857986aa05fa2aac497092a25544a6836122ca2572255c497092225d41c6897288df12542488960877b0ef432043cf8006190426983c1079e2a64540845794ee45d44de441b80a628aa1a6c49309220d3489d4331892612444d689b3069a450a001c3310452190420d82230006274c26983cf14f21444544805308de13541da86f50e990f3e1a4832b0dbe3cea001c331095617cc029834914fe089c2f9822314a6298c4d08641083612ac26985f304ea000c54683890aaa1bc43948578800709d422b83cf000627e24d0c4ab0662014c1a98a930be70cc426a84ab0be613e42728053076a0d4c53745f38be6135411185310deb195c74145f386624524029851109560d240fd89ac895708a425585f3229207ec4ca45f38956135411185f309ca3c1496788410a6117ce11489ce895708a44eb446f93a60d4c542441b87821902198c2290c8227241138a21092612441988a310be604fc1de846f0e061b646c44331843a282426e84d307820cc451384ab14690cc61988f3a800716cc24a84910272045c20d86f50005267e32d914693370dec87c84a50c95190654d8d9113810ca61a383288aa718f4320829e82ff1f4c2488911092a2434249890f0c62244c0bf89170cb2266a0bfc497121212444888495121a124c487817f0306014c4d08785133e150c3e9812b1aba19b448a8d150cb6168484d8b6519ea209448590550aa5268624b8909092224441bc92152259267e2488911092a2434249890f0fa63cf432d899b96ca08ba4ccc2a722f240324c9c3971f791436967850d20ea41fa4bfc397192925be64788ae92471d4418d8405024e34da483c0531595240e55188eb80a62b323a8c49906390fc68ec83f10ea1239e2b980e30bdd239624c8f1c8217042c6ea47f38fe6456442148c3918642e20b4c1ad024602dc0b448d38e5e0072468cb5100a5230e33488348f7f3ecc3df46ed84a6177437648bf8c9e3a6245ec881004e00ac05e48a99b22007c28048a5911e0fc61f887d7083224aa1f8c7d707e2105449343f1a42a242c32d81b101261f5c1bc84031e4e248c2d083f100a226243a5902b114a14f48e688a88e97024c65386b1238a3dcc103874b216122962d0867b22ca042c08780551baa2c921f8c5a106f2196c0d880930102426c82f8def009a498402383f10412509a24dce0d09e62222167c11d059d015602a849a8c47015431148a380aa22fa450c0551711227e02a8ba6911301545a544c980aa1322411c0551045221602a8df888af015422b43f580aa0fd2441c0551fa9220602a8d6e90fb0154667487b80aa2e4a43bc0551ab121d602a8dc28c8b0154322487380aa37ea1dac0550769218602a90a687cb01541f2406180aa01823bbc0550eed217602a901e90b3015442c485580aa3f5a429c0551b09162e02a858a803f015400f416180aa0582420c05518151d5e02a8756907b0154a19460f80aa183a410c0552089206e02a90b48b5f) (ReplayFast.packedGroup 6 0x499a0b1c2f9184a08f4120821b1965050617c813f044605a401a80c909be0504115804900a6058c32b85850c8a342452684c106822e520b1c0c9006a0be41118e0d027e05a438281bb02e6137c16081630b2105ce2b0857d181d0506064822305f204fc38281bb006a05040b4c07d26ba23420b1c035027e088c17c80c91c1a4f5c0a0822b1c220124828414185f2086c46881710a3a3afc143413f819236c41c1816d17fd04f67168d0282732dbc1a38b7682531dcc9a440fd8cae475a01ac03500f103e66c78d1e806b36c40648383006a07e40fb8b10806b0be40b68079006a471c16140ed91c2351a064c081035a36c446580ed01f2059424180c9009a02cc0b440f981f23db40648db1204903e60d6804d008a0be40b740ed835a36c4465804d008e011417c8f20819302044b18ee880570324024402187562f9a001c0f9136e00ac0108003005a07e475d402b81fa00ac07c83c30046008411289a3134e045c13987d7025226c41c5867701d904a607c802b0786000c24984910abe0f344d983bf027a19e4380846d004e0ca207ec9b701f33644544802115c2008453489a9016e29cc0fd804e8057008401589ef01f23c7c015899681f300ac4f98021016e265a063c4d700bb139427c402b8be600840158049017202c4040827a804f009c400805c804f3bfc013405d90e617f407f40279002135c782805d0999008601085f3018e03e4253802701fa000c17e83bd13de29cc1e1812908e211cc21281630aaa0d5453b4129804217cc06380f9094e0bf41de8a7301fa000c0a083550d5a29da063c021004e17cc06389f913de45d44cb40c781fa15e40948a99152603e400180210a220f046bc80c701fa124c24a8353027620d441c824d106d04a601085f300060e2422b40c7804e04a2010c0270042031c094c3c3077627d2063c0fd00420ac409c832b0dc21c0c01380c7025236444cb41398042009c07e89f1027e29fc094cd910661031e07e802715260d344fc402181f205fc23984710882009c07e81290692014c01083c313c5008607e834900a60084001856f0c6218b4063895f0a96256a094c0f902fe11cc2388027025217cc22080fd000615bc316849702f2060c31489f1027e05cc540835500a620d44a6895f02720de42fc82c713a21d020b9c0f902fe11cc2388173000505fe07e83b3028303e42f98631092e124c0bc81830c52014c4a8837912ce34a43cc413f804e0f0c4f840f98926124409f817f0926124409f897d0926124409f80fd12ca0d4c0ca80f9028106562f984930922125c09f897706c212544c2800314de0f348b2914c81f304fc07c8003092612444b28a75056105062498491092e04fc0a08976827f125c24883b912a612544b083ad027e110407c85f3000615bc316862907ea0abc1b383771bae337448288e9032a11dc4b682ef0bf21ce436382cf049e23020cac0030be603e409f849509220ee44b082af092e254c1b3837707ea256424784350eaa17741f5819486ef0f3421383e1086a094a157c49709220ee44a9813f01f217cc0018377079a109c4ac848f086a102475382ae8813124424a896104a60fae2d082ae86ef0fd424b84910772254c24a8961123e0ddc0cb867b07d50fd624883b9092e254c24a8961027e17cc212836122ca361a1f5c4911b0d0ee62f9837b01fa0d5409f85f300060ee41998361239a29da1dcc0fd07670d541a4800315021ab453f43ad827e03e42f98003092e1254248883b109220fc3d3830f10860f3420c88510b0e45948e083ff06c2503209fc0f90be6000c24a8491075a04fc41d8849056211ac187833306c60e2426d884307822d043e083f4827f0eb401380fd027e0ecc0298a310276278a1d9c0fd00060d4c158846b14be0ccc9c243ad81f2009c07e8497092220fc4a987f1075a0d4c07289f4827f009c07e8139027e27d21d6c027092e124425583d712e503e62f9802701f20e0c7e192b281f3000c07c86110a4211042b786310c5a124c3148491075a263c2fb873f0e4215244c543ad800603e423c8f4c81f31904248814108f242342f980f901f905062f980fd092612444b280f986920d54540836114ed009e2f980f906f6050407c802707660ac400180fd06920d5454086111e1e123c1d684d309b6270c9d98313087d0ece07c8491211a05061d680f9004e000c24a849107a60f441588437087218f40c7814112c10eb607c80270006124c24883ad07a60ac44b243ad8926124407c897d02ff0c3c4b240f9804e000c07c83d302fe0ac607e834906a629ea07cc02701fa000c07c834906aa0d4c5408a7b0c2205ce0b18a7e81f303e48d6802700a22cbc6de40f989260ee2013c02702e60eb400193811af20142013c3ad01f211ac24b849112a617cc1b08363075a03e4235846f02e6000c1588cc50862026420485a101fe3a540138b02856317cc1b083ad01f211ac2378173092612441f4916507d618f40c7843b076625f20b9c3ad01f211ac2f98003092612441e8915102e60ac41b083e907d618f40c7843b12c90ac62f983ad01f211ac00183d122a2133c0b9c497092605cc1b08951049b2d9431b824c82e70fa4a0483ea81f30eb4001817307a2000c2f985110782136c24984951682088c9c885fd1b2611841b1836112d61b0c07c8987056230ea07cc4950922)) (q (ReplayFast.packedGroup 6 0x3fc7414421916622ec210881289e7083c17044d380a2133e01a915a899312e4261859f23e512de27a877e895751046e744a38a4a209224bc73700a512561298d4d0e8e17221d2c3a50d5109be2bf8e5501fd02f61378b31197e02f2249cca716050ebe0268045075d12461a88ad4890346a46d0446f80a62faa236c053088511ae7d6875c88af135c27c444397fe3644567405d89b2017221fd41915d10f1e1d490cd1aea0f1a21dc54d0e4e4f4221cc433006a185c30686110a5a14bc74183b5087212dc1dc8d51223e0e6487088b9018a3cac5b54439a512354221bc05113120c62219c60d0c0610cc21b84d508c110de6258433187614bc296860d0c0610dc1bd83670d861ff221bc6030c2e184430685411f7211f421b84a71b62183430184b70fa20d9c3a5837c886f169480d443397961834301838509aa1844967880c88631c7c45a40af997e02bc397442384ea09cc2f7441b8102238c8ae44098fae22bc15488d887fb009c8d4857d0dd50fd67668ae487d72f8c1a38bec87c3128c987833d21b647bc0ce424d88e209321e4c4c1097613e21e0c6571b190efe5ff897f00a50ee68068a43054d0ece1cb8c9c875b00d402843a5a09e0426084934c8723196430884a887174b0c14e43899ef23a221bbc05315910d36857901a866f1ecc74b87b08663396466e85ed20d644e4726887886573ce46b34329872e327a18ccab11b222e1a17ec5770bdd08ce5a28052838f4bb402941c5838a08cc31781c685df16e409f857d0b06356a16ccb4f00a500e6240803884ff43cc6a84269915a1f5415488d6839717fc3048252836f4b346a641b5843a36ca0b6c3c307562ae20add0c1217e0bbc097815b02bb14ec1bd415b8c7e18e482d84d7025e13843218fe720ea13342af815d02d2056c8d58f0c82d301440d688bc82bb0254049827e82b713846c8905b09ae04bc0ad80b120be13846c8905b09ae13342af812f02ba056c7c5925520ea3f9c10d8561036a05a46a281d9095e307461882691efd05a682d8d9109c2135c097822502b713342af856120ea3f9c31c863f191a3e74959843b02b605b40db82fb164635241108eb702d104be0d883790c7204bc16c80810396329c1778d5f0e9612b2177c4e10c72190c6c8801f1f0a1c520e5c2d900f601fc058812f03620de43218d9105de4b3c28091a91fda40c474a8f85045a072c18c826f05f90bbe16c80b106f2020409781b11b22007c454921d1abe0bbc116831904de173a18cc1b1063222943a18ee486330ea438d90d685b304bc0d883790c72190c6c890cb1abe40c400f85c8825f06c41bc84e10c72190c6c884d702ba416c256850d05b20c64755847f249a04bc28a8903044a2bca18ccd9120b6057431c84e106f206c425682d909ae143418c80b110c202044c48ab4863313846c890cb0a8a1a4c28b918504550bf66ea80bd037638aa177c67b02173e74087810a85b318e418f831b2162004c1e685ed23e10b3e38883370cb60dea018cbab006600c2163d1650abe3f42158c44518bd0abe1ea844311fd010e20f80528083010401b8042855b1c445ae429389da0c641c8801c85230d8419b8e94850f40449154153a78e2572018c03102a509566a88ae4842b306402941958b0615f46ad929c830741ac2114179840e3b7a061c4df018505ce36280b3017620143ad40c382e615842ef825f11c2030c0d88b8505764cfa0b9c173018606c40c380a90ac23cfc05f821b228a413417282bb11c24f4a0b9c0c3031606240c385610cc61b140bc818302e60654160829304a639547d741958152088c0bc818302e6187c26480c3030e062436285610b0a1c8c4508b0282e7195c31c86370186061c0c486c50362062c0b9865703760b0a0b9c2c303f20b0412a8cb10ac21c640b9820f099a0c643fe418382f2030c0d8856111c2098c12f8f51002e004c42784ff042e4a74260818323f60c820c1ce8b0ff905e606181870312198c11180a90455030e11180c2829b1bf43fe40c38ac202a401a814d27461cbc3ad82ad05260a442ef819d05b204cc0bc8c8d0186173c8a28dd5057616440968183285a010c36441838ac20aec2c880a9184a0f3499f4179a4e201320a6c14d01221584054822b1e7e060c2ef820f099a065432b85c102f1065616082c3037638720c1c0a90456023c2b08183006a13fc6fa8e87170a1d5c0fc860916a2234482a8bea8307213c04982ac825b196484140d581ba23846f283c9074902a630a86010c2602a44e28583044a15843058183226e39542d182f504c604b400680d511a207048368f27159d02a6054818385ea3b72054c1830152162480d40a98ac2164417a8f430151060e66e82f511c105fe65088c2825b1854305856104c648d400b8343249212ec0964173a40e13cc10a84cc82db0d9c18d416996a2197a001c0030d2d058e001869a8147000c051414180061a5209fc60b0c02094a064c0ff0f3900d603c813f02da00d40648db10282120c30485ff09be3af40b181eb02d205cc0bcc541160505ce266901123d905a60b181bb03d604fc0a080350c12156c2be8417073205140b94163806a137c0a085ff044604fc17c80c91a4e45141158c8902d2058c161416989862eb432341638e46211a0a0c0350282137c0f583fd228a44020a0c22302c60502015ccb30056) (ReplayFast.packedGroup 6 0x85610a91dc82e701340b7813b016e02cc05d8d911d4a08ac0fb82fb1a9a462435f416f8276013402280b30176364426d821d1dc2162c0b993a30a623bfc83f87490a1e089c170816f06420c3462e8ea503b105be09d84db0b1608746c8804d02de014c3a48ee1008e02dc2d093df07da0f34232458b82764e1a0b7c13b09b63b8410e804d008a011c05b80b3017636440b993a30b16276c298850f044e0b840b783d31e4207645f5416f9bee05bc378cb8117d5162e09d86ea82e704ec26d8ee1009a088c10e8047016e168c621941d0ac205ca09dc13b0afa162c2fe82230cae18cc824458b809a04ec2c280b3017600d42cc80b71b2207dc8da858b0c2a02a40dc86f109821f0438c88d10bea30ec65084088f8315f42c293170e351c6605b8b35016602ec2cc8ca112151bc609d804d03ee160c6c889688b1702dc05980bb006a16640268047027646d42c1857d109e0a74022822b0b161c641068805041e18c639790368b1702dc09d8583045615f48da884f0b0a02cc05d80350b323a1c4c484af164a415214ec5ff0bbe180443091e1045504ee02681f70b161fa42c48581009a02cc05d80350b32011402380b71c3e18c48da813b04564d7c43085ff0c1211f41bd8e550de2094a09dc3a90c2a086414e88430632014c09d429d9aa21b8414e413b96562f6409d91dc8c6318c43ad872f0e3208aa2c5c7e90b0202cc05d8613009a011c022821d19fe1d6c11184390b1200d42cc80b70b16210c3e092ff1aa11fa601a80b71c5a21cc11184db1da616442b091b50fd2210c2cb4873935638b40268045016e02ec3fb901b06f2378c76c912b10f2054c19d8d5105823062430cb510af121763d28b2690ab221ca0a88fc90a330ec6c88ae4909308ac0298661076a30ea2e7c3630b9d211e550866106920d54577843324862b9a330d0e30cc20f7c421883f06f9210e3308b430a2247441ef90e31f5e20fe1b08ae487bf19848718d9107be20fc8718b430cc236441bd8c3b0bea37f477f483f9686438c3308d9107be3c5a41dc0e705f920e6457937b10c920de409881f8f460aa440f483586ce42c2410c8130f460adc41848199eae3bec3f443cfa41a0f3a28dd1810ed2242a21fc4f50b6e16f4906851b03090a262db920d09ae00d47558051087e056c14448179d4e0a22072d01501ca039c40c480d8792176c07f48018afa356c14447ff8756242a359c71d0d65138626b84e109f11fc6017827a8fd34aa46a847d1806a121a3e4d38110411ece6308d1b168d1ec65878b128f4f378c7e843cf86ee0ff41e747a189ae43c23cec40f0fa50f3e5778ae906a20d1c5758ae7079e135c5648053264a2a847c5805f085603fc2308609201d1e664c4805115690d161bf834481a7444c64c80d317491dfe6be85c88ee7435c452475785ea38223aac06f1215189644282528aa3189431585508cd319a411185cb0eaa0e0c5ff8c971ada1ac463e4755a18e36bc27446698eaa122c242822707b2088c26e822919123bfc375865d043a4a5c00785cb11c20b2462383830cd11d56113848509160f641118eff09ba087494b88e10592489c8a3905c888f111c3a59105200a0b023a5c1cd1ca5088611090288e8f32bc96347419f3a470239fd10305851ce61ee8ba51149006632b8c4f00311cde17a8d688e67137c8a2472980a23282356c2490d5917ee67788e11f824d422d3cf3f0b4e12e46b8425984b217ea393cf7b08063592048c1ad0322023c04890c902d51c8e19882bc83a7002400881d31bb50d16221834500a51c562728acc8d7f201452786be850f391410482868e0742cc97e80e316751c0623887ed06791a3e9368ae286371eb487e87ad247e0de420c886f2396196c18d868f080a17f477f46ff8fbe20bc07188b68deb139478246f18c6e1ccc4a146e389c63c12370c6370e661ff42d68d508dbf1b8c0048f008c3b186c219861c82fb0bc40be42c985922df22d2ce7f265e169236cc1a3016b01bc05a46ad8f42223a354c2b710dd19468fb801c82fb19440be8e72891317fc24444e19b32138c270813e8d370dec441848e8d2f354c48e4695a26a4032138cd3904e11a4e45c9087129519e683b88b68cef020402446699dbe110a32fd195058109c65538355163109b61368c1f04f22762136c26d04e1192e0de93708c8f161493445e78bce495a320c2f116ad060e1e68182833300240cc46338b3e227a306c6350c190b2621182c8832706440c945f981ae17e2057c0af009913ce2f384f2878316141e040319e6600c2318c0a91ead18b60d087d28967005c25944638a5a118a314ce7b024e15a416f462390f64bca30bc65710a90e7e1d4839e8227044c12945af8c6616ba0a1c453028504c600881308c1b18fc42e460b854a32922b1c8171da914be297880c87cb158c1f2460391da00022fcc3e3253e44422fbc189032e1d6a2f9c45d20c117b6328909e8b9f056c1be4597904a01442cb45c18706110a2d2cc211305165e33483188b17014c01a86130eb220922bcc0530aef1d640b8882487870d842cb837a816b148c45f40af816a02ba10fc21f26bd0eee1e1831887570eec1d58c048aab069c3ef454b8e8a2d422a4d1b91f6a0d022a2c3810885149695e81b88a2f466439d45159b722c0a286c63d254e1f2414f450b9dda2c0a27fc65b09ee))) (q (q (ReplayFast.packedGroup 6 0xfe01f807f00f602f40a68081148e04d405881b1021e05bc106816d0cb61bcc35587432731083601f807f1d7505ce95291c482df04d401f80bd03620de4022816f0586440c1e690b1160505be31c8643026a17140b6c0bd007e0b0a087c16f021e00fc1f880bd016206c4022816d06e247c4214873e82df04d401f8f290179053696c8662821f043c09ac0bd00fe231a087c04515a502f605e803f06f20114087813b026a214209dd14f0f42267a09ac12f00fe01ec05e865b016206c409a8cc70aa644da09ac03f054d043e32d91cb1a9a101458140bd808a00fc280900d15d900fe0588379008a01ec03f803f0446007c90680bd098a06f408786cd008a2b4c02983971635043e0d882c10f92331c37e8abc817b01fc01f80451eaa007a01fc379008a00fc030c49303fd00fe85f812f008a01fc03d80b106f23e14112821b045201840098389007e3c8c68d85e7017a453c81c818f05be0b9431a924a817b2db466487bd0bf618d4170403f808a0de405882250102086c0308389002608a40d887f11f0a01ec05e81d9095e2bcc5718499007e453c6a889890d4204d205ec1b1002604bc6f186fd017a1a2c27a810f2035018603f807b010206c46ea8061236e1cbc71a8af303b21bf43cc40bd89f2196c9a2880d20e902ee7e38dd4816f0f2c14a40b39b5a39746d2407183b20c4482b406796d61d6414c881c80c301fc3f681b1285633241b88760808f02241248670808b013403388591b22172c05e8d51187601c405b804d00ce018442c80470276014c1ef84331dfe02ec0598d91008a0ef41908ed927be174433440bd9b2201c48da822700ce013442c85cb01763f0405e814d203504ee0b780671b22013442c90e10b9622e409d8cbc82df019c6c8804d10b22f6a09dc0671b22013442c90e10b9622e403880b3017646d41138b6b017a00d42cc407180ce364405b804d00c221642e58047236a06f409d90e111722f6c65e8fc116f601c45f9413b817602cc026804700ce02dc03088591b22172c8da823b04560e64029816f1aa204ea0b7cfc1265a1ff480d816f280a0f5487d829a82df129423f827b0c1d04ee05b804d00ce21646c8884318760ef460c4137a73a09dc1358b68818320b407188b4817b013405b8061008e02cc05d822b096a088c37584dd0a1e4cb497f927104c501965a8890a80c3019c0268d9100c221642e540618182014c032821d00ce013402280b7016602ec6c88061017a1664034820d16a205940fb8b4506521a4a030c0c100a6019410e8067009a011402380b7016602ec09b84bf164a0f1409d8061003a0dc43a1816f0506406a030c01700c205cc1ec911107c6130c77287fc82e722bca1f892c8277019c032804d008a011c05980bb1b2204ec10682cf043235ea09dc01d06e21d0c927413780ce02dc29584492445030610e8067009a011405b80b3017604dc3a9852b00d2332c06080bd23a61fda09bcd2100ce013402380b3017604dc1d4888121b904de0338065009a02cc05d890b0e8632fc10682f7043207dc5e74065816602ec01a804d0b32019c022804700ca08b4104801d06e20f643b94065827602cc05d8035009a08742cc80671d0e05cc1b88cbf00ca018409b85f907ca085418686590c4904de7e983dd08ee04dc1868215843251020b9c13b1d0e02cc05d8035016e08742cc806702df0f6486b890b13122c9209dc04d008a011c05980bb100a1cdc10688d2826f44441f193568247014c86e4067a36a048c033816f0276013405b80b3017607dc26f8137083620642cc8b430af104de059804d008e0864022813b00ce34f42af812309be156c0fb90231df64aa46cc80b7017604dc1f483ed0bea4f7a09bc8531a81048e09d80671a7a156c2ae8173009a086481184df236a07dc05b816f0b1e0f4c1d48819082204dc0918767042a1ff41de91a488230bec402933282e704ec033858f07a63bec0b7804d008a011c05b80bb1b223c8425a81ed03ee137c811881926da306402986f0824b105c8934067809a02cc05d81250276462c03380451b2205cc15d8fc71f5a462465f806900c20444190830c82e702cc05d93a3027604948ad804d008e22048c5806702de011405b8d9103ee46d426f912704323eb48e2855f26be3c84614848d10c104960268d910b0e049432d81731d6607dc2e64173809a04947528067027601146c884c1041e3b6416741258afe161c0338d9116523eb40928d7702e63f9a167c2fb260505ce0268045008e0c3410886511dcd04966c88b291a9a3eb42bf8067009a05bc0228047016e02cc05d84c1024a05cc3a58ceb236a11ac10c82cf10fa08343ad8524859f18c400e41739b223c948da875c824b36445948fad00ce01348fb8cbf00d20494278830c824b36442324067824a04ec033915b009a011c05980bb1102462c0b78d9103ee06f48da91271f5a3acc6aa855f082e146c3b48b9d0cb6237c2918802824b019c09d918b024a242c0b7804d016e36440fb8c3b0bea3062092c0670276456c8c5804d054a06f48da8eb31aaa1022033c04d1b2205cc8fb85a1197e049403382cf0d8a3f9c08884111d4a46d4232c53f06f51046026816f027602dc6c8822b0afe0bec2088f4e824b013465f816f0276011c05b80b3017649d409293df100a16641f682fb079a21820b9c17307f5) (ReplayFast.packedGroup 6 0x2520a6c0ed012618dc022863d02ae156c01f84570ffa07fc2d684df0ee23bb457240ed808a024c2db85a1012b14540ff409381ae0114049814d054a05b408480ed012a1b841508d810a2902560a680931a42011480682a502da042401a80f119ce3f040e881cf1b0206f468981bb012a0bd4656861a812b339c04a80f11ff223841b08c01132602e4397868a829b024c152814c82db024c1528d51029b195c8a38107807e0fea076c093054a03c407681071aa20064153410781e203b401a803f18d603c40768015012600d402882a5008a40345c58109053e435c47083a320d6067c89140ed812600d402882a501e2011417a814d1aa22e2c08480ed1afa402c5cd40ed812605346a882a5201a041c022810917160bd401a8051007e03b42d683f681db1ae414f839901d905360a68093054a00fc05e836b0d71053632b8093054a03c43bf409381e200fc0228093029a00d4028816d05d20bd421b88a310ea168c32b81a5222a1774225816f13122e8c5ca835510b9069602880450d72056c703416d806a0534078803f15f619320a6c0f1046e03c401f814d02da250a0a6c09301e206943e9882520aa053420984410942445c48a41a5836a024c0788045042a07940d2820d163d08562098092834b06d404980f103ca105401f8e9f01e21f843ef87a30f9e0f0432a8d3105d604743ed87090bae34540d2834f1eb5083601f8e9f01e210543f087df0f461f3c1e086551a620bac08e87db0e0e166c2eb8da683cb128422f83c1106106d638f8092833f3b0467381bb195905be3e98825029b22ac4898b5311e1043662c83471889024e049803f1221042608681088127024c01a803f018303043ee4093812600d40788045029a0c647a58a4718322d0c23b883f06790536049803501e200fc02288a310ea168c32b83c1029a05b4991816f033e445489b909d03622ce43a941b181e204e20cfc3c10cae18141ee816182c23d2c2a5416f81e2188493484af16723d2c2158b4482db0bd45da414d81e2024c02288750782007c01a803f1ee2053417a84aa829b00fc7b89323116a1f7447d882d127204742298e690d121b1c37b8dcb1bc2080434b4093806a03c401f8051124e2ea445a803f006a03c4022816d10ea195c3268219006a00fc0a6804502da007c07888750cae193417a816f124e01444168e9f11f61bec34486e71282151c7b88093047e354c48e835b064a41e4592416f81e200d401f805102de249a0ced0dd121505be01a8c23029a121c9c5813882db014418c814d81ca1fca09dc3c3160504d62488ad0821f01ec7ce40f181e2056c09d81b509aa087411180450452236c1138f9d24a2043c296884109ea13946a8884917a1043e078810f09821d32087c0f1008a08a47ce810f07fa04d401f8f05280a122c35083fa827703c426a8223008a140491f919902760e94153413b81e248fc022822315c903c61148135044601147ce80f10276403415389990d2a2b4c0878f2b029a2aec38181b52402423c97a414d843a23b209dc0f1043a088c0228ae50c0604ea078c03f06f601140878c8d043a0534078816986c22c0a078c22309ba089c0ff81d122de06ec078873d2092506a0a6c045043a1fd4111850b03fd04ee111804506362b9209ac223026a053409d85cb099214bc3a4413b826a04ec27a83fd029a0114290803f045214bc7ce8c8d06f6232c34d80951106067c0b485a50e722e9449485371f22249a0a6c22302b63eb209dc223007e01141bd809520be10dc01f934f080e20e209ac03f0fed04be3b287d2822706b401f88ca821f06b401f8045119503c68cd806a81af00fc1bd40bd82b6448203bc1ad20be02040c8816a80c31684163403f807e06c41bc80451f5e3234047806111ca03c432d910300ee044c38084750f3101de0d880f1007e01dc022837900c2323447288eb22061104423865b017a035c48184c70a5a4ddc10e850f044e3dd45bf8af315b6076413388a720f609a47198fdd116503c601f8045191a06c41bc806111ca3ebc03b83c923a2035e48180d70e9901861bc804501e201dc03040f181e20a9c0878501008a0de40d8803f00ee04ec32d812f226e1404881881b21f2240a087c0f100ee0de40228b031ef20a9a078c0f1008a00fc03b884715d903c603b804506ed035e21c8dfc80ef011403b801f241a00fc0d8837901ae04d458140d781ae011403b801f06f20b0443c80c32045035e0228077003e02f401f81b106f2196c2dc910301ae094c07883cd21624592078d02f0dba33c43d381e481af007c32d81b1220616e490680f10e820f342138fe903c901de05e81b106f20b0c06b810f025e0b2c15e8fb71cb201dc16e88e4821f0b0c0d8910301ae196c3798fe1079a1c8a06bc1b10586440c05e8045021e0534097920d059616ec2138ded1a46004c06b8dc10546228a0a6c37903620b0c32d9103021e05b4202875101b637b2087c14d021e05b60228b02829b00fc0d88379008a04d66468750822743e46dd833d213a46bc0ce8011002e044a087c2c3021e26fc1bc91490676088c01f804515463142087c1b10586440c32d8223007e0de4022810f121604d409782cb21f22a8a09acb03080a1d44078842f12461232087c223007e043c906879d16be0d5464d410f86f201143968b02817b00fc0d880452195)) (q (ReplayFast.packedGroup 6 0xb8c7f2915717363f8c058404380a201064c484ae8013011401e8093007e130425d84c70082010c388851d0cba16fc2e18121003e33cc0e08d2700122e949f5800110c9010e26384bb098203c40228c8d012600fc5a8924711a202f48dd82f70086417c048915b0129010e17d804280ef024c078804500ed02f607888d1008a323425d84c1248e2d442638093007e02f47a0807780ee0bec43040bd8fa6131c71d82f31e62209403fc6b5271222aa020c045007a323404980f1007e01fc71d82f30082189c46886b515a10106020803d00fe06ec0228c8d237602f419c8ead185e03741ae40bd807a131c020807f008a32348dd8e3b05d20bcc7988093037602e48ad83d727ca348c148918c81772cd448540b987ba02c601f906b173624a44938989104e2804492407f898e12ec26080f1007a01146468f9d012601fc11582fb035a417c441816b011e0244893849d255e2ec41f0809591a20f1c485407f898e12ec0208771008a00f4646809301e200fc108851d1bea2d4421e88d105ee08648ae80438d6a2fa2020c4bb1a4e12ec01e809301e2011403b81c100820bec430851d045501060068009098e12ec2608045007a32347ce820f237604847258260807b0894058808101721fc404980f1007e00f40218095170202ec05e848b1a062e540208c41022e4102020c081012602f40ec807f1d7601fc06092450b7e483401f80810126122c05880b90fe201141978b03008242f43648124818300fc0408093091602c405c87f100f601fc3318cc90d9245b205dc0810126025401f80bb017a122a05dc0430126163c058808101721fc426f9012812b0114483803d01e2011405d8095083d02ee0408043007e024c03d807f091e0f349908106812b2fd41b08af2808700f4058808101721fc403d809301e200fc0228095017612bc0218907018226248cb9088818301fc02280c30d1e0302061c1e31a0e2be2060c4af017202c404980f10f760b2413b821b0e5e31ec7918dd5066e3b04407404389161ad4681804317d102ee04a80b1010202e43f8809301e200fc9a38b81217602f42458d0301762e5205ec081012642140ec40bb97024d1c74f848b0d6a340c1468c410e0e108c37b89891fbe108204ac0b1010202e43f8807b00fe024c078803f008a007c4518cc70cc602545c081d90266122c6818259172a1c0c1b28250812b01fc03d80451146331c33180b1010202e43f8809301e200fc2578989012a110440a86b507b604cc47090cf00864b0204ac0b1010202e43f884af00fe01ec02288a3198e198c08d803f1d3e01b404980f10dfe030485d828d0e1234547ad88251066148c9a18c74807b02c404080b90fe2024c01f803d091e169404a84bb098e164c2b3820f03b102560228af6807b12ec8a2809301763bec26380b1010202e4022803d241a0aec97984f3283500f604980bb1df600f426380b1010202e403d807f01e200fc0228ddb03fe4bcc21f85bd02b613cc38881d9012a241a05dc4bb007a130402280c3003e07fc27c80450186007c05e80ba818712ec8a240bb898e02c401e803f010202e43f8807b00fe024c0788045003e376c10d92f309e60b240ec88ab2616025628f841f0bca122a01ec0c3098e12ec26080b1010202e43f8807b00fe024c078803f008a45140f7801f1c3e1a0c0c780950cba00f41cc941e807b1c4426082530bce17942a9803d03c1025605884bb098e451470f8045003e07bc05c912101760252061c4c7097601fc05c80b1012600fc77d91451eaa387c05d815d012902ee0e780ba812b131c2608081017202c401f8eed25e60784279803d06f60ccc7404093812a053404a80930b0615f40b78093006a161402880d70186185406d80c3012602542dc813f241a01141b68b028187025404985b90cae03c4061810b0c3e17742ef87a52741042e2ac81ca8187024c01a858500a2025406b80c3007e042c4c481b1095e121c8aa90548217024c01a858500a2035c06d4109a0aa128a06dc0f116e6096448540d78126025490680c301e200fc022803502da195c2c2857d0b72014458180d7031e06240cb8f9d02161cdc15682250e36014c9358109083d035e049816d01b615f42c180d6821323d41cb8b9c81b70254084809302da483402281730a1600d42c280510b72195c078863b027e072c2ee85df053a1a2c3d2866301b6014c20f872911e9042604a809302da48340228173160616e406182bb1f3e04241514173812605b42be8583012a05be12e81211ab605cc15e416d812a053616182c10126030c022814d021240720a6c095058200fc96d4095812a03b601f894281af395406b409580f2024c2c28437012615f42c180ed1ab602540788045054e05340548ea702122e0c7c78694829b0a9c3218fff09d6182a076c0790126161404a80ed0b460a9c21b40ed80f2024c2c280510b06195c04a80f1007e04fc1298b830bb617742ef848901da47142bd85cc81db3bdc7438860812b024c04a80ed0cae16142e6815b096d043e08583ee81db0254049803f01da031c747810b0ff903b604a8045012603c401f81ff09be06ec3fe810b01da46cc6538367062a0c4c65d813f04a6182494383ed09be157c66284cd19c62182085c045021503b602283ef021e3a5204ac093008a18dc31e815701da05346a885ad08ae) (q (ReplayFast.packedGroup 6 0x103c413404f8cb6318c74d818b1c3e1c3c27b911a809710543d14033804a3baa014c033004a00a40258037009e07ec5f94033805200940258037009e07ec63e8025236a39ac0128029009600dc01980c70cf61c9a063c0251fdd030e2b68efd10aa03a40d440c18682218205fc037004a398205ecaf9001302f400480c115f9002657a8009018602f405f81f915c62b2c2d988b904d62b64068802f09b23fb40a48d6c818702f405f81f915c612bc0618afd0b664a52061c0bd0183031c57940bd817e2b2c0fc81ef15ea002405e868f1cd6359205ec0bf09ea07e457a8009009202f457e83fd02ce16f42db822b15e620d424a40bd817e13d40fc8ae3159607bc55f84d915ea00242b792cf0036030432d8ea909fe44dc2ce9011202e501c05e40c195ea00241c08e531f4d02fe26c84fd09ca2bca05ec28515b102c6004838280ff11bc03f8c6d06aa02f45a4407f98da11bc0588b4900fe0d2463283c318b901fe63980bf095e2d2436d817100fd02fe57c8025017e31dc0248b4918da11bc62e834922e2319205fc02500922d241aa846e817b2fac02980b106a20e5c0048c7300be374c016800916ce3172058c22918ed02be80682a71a9a44da04dc02d118d02667168776812b07ac36f409380de389a048ce530a89023e037882081034bfc28992a880ff0d4c412407b802647dc190407785ee0c245c0406b84c211649e54067a36a1132022c20723b642b201ec1bb037a07241434025807a011402681ed00ce01ac03d80af23f2087c00480811e6601340128d91044a07dc00e8e351cbe31f462581f71b2200246a8921918da480c0ec406b845201ec057800901023ccc02680251b2246d4112821b03ee06f404d8c611c6a0e2c61f8b9903b235444c485850031019e6c88009236a01341018ffb075e06f403b8067011e0c3c63e921f1aa2102403f8b4f043a01aa03fcc7d16b63b8428887e50c9501de00483df167a428c87284391dc1019e0268cbf037a0ebc0048ffb236a3644033830f18fa487c6a88409243247dc9018ee106e5019e0048d9116b50116004846c807b00240228b15007a020403d8229044a086c5898af5158a110c7fe8e3700a62c243d8842b05ca07641879269002a2c4410288a923520f2426c8add00861332022c009017e137c004808100f608a4112821b15ea110c71b805316121ec421582e503b20114187860916221f5c8338385051101160ec8b110c12191c230403d817e002600480ed0b42041a004c045007a044c00440438986139c797403f85f607642574009807a011401f80091f3a024c85483fa803f2a8c0294009807a024c078803f014200245a888d1003e010c017805101ee0ea48c886b517ee30247888b32808703c45a8882501261f4c468803f00ee189c03f401f808a32340d6905f02d6024424e87fe8013002401e8045191a3e74049803f003e06b482f888302d645741c7808f01220d0c017801d093a17843e387f70126449c2588feb1a19007e022803d191a024c078801f008606f426c809504560bec0588099224249946d9806705cd02e65d283f08133011402188a3007a3234004801f097206f404a80f10456024c17d82e9037e00fc3fa837b1d720d8c04c83410a92233c06e8e6325dd0266022803d1f3a00447a5809903ba02e415140b181e2011443a900d1686024c11582fb058a00fc3fb83a900a61a9a04ac043007e0254a0287f6812b007c26c804309620864665801f09b2011404980951f02506a04ac045007a323410c8069003e13640de800901e240dc033cf2b0179010e26f801f801200f40498043098602540348ccb003e019c05880c1185e0a9c06182fb1d0e076442781d702ee30ca061c045191a024c06a40c18012011401e8f9d25c20a8479584e703aa02f2058c093098616346658069008a48342df82bd0162000410c888b15f102c627581d519ea085a033c4c3012616340048045007a32347ce8771018202c200fc095199601a402184c30012011401e8c8d1f3a024c0338771003e02c610b8c2f01a9019e04a8ccb00d2010c004803d008a32340498067114602c414781d501ad02c60228043012a01a4665806710ea228c2618009007a3e7442793ed0546085c16d80b11d59019e2618009008a00f4646809300ce30bc061884f01af085c06ac5e926664552061c2a70126139c2758d971b9e0bec0ec8c3280cf0024022803d1f3a024c07892e105423cac0ea821705a6019c59d92fd0e06215c21184ae817b011455d870315a502c606e8ed119e603545d288650596000204ac043098600f4078822b01260bec04a8fb51e623ab406e8c2f0bd200240228f9d0162163405e80c185762de205ec0930b1a164c02281c100160cfc137816881633ab42618045003e0704005833f066a0caa00fc01f16f10256021803d01e208ac0048093007e0d040058f4b038202542748045003e0ba4646809309ea02e49329332812b00241a08f4b002e024c02184c3007e164c1eb83a7021e0c4c1bd4043801203c401e8045191a024c26680430abe2ec466594290455010e00480f1007a13340228c8d0126010c6808ccb04560bec9488fe51e560f6a021c009007a01440788045191a024c01f80430456159c17d92911fca455c0584043899a01146468093043202540ec8042812b0144049803f0bc6) (ReplayFast.packedGroup 6 0x435a06cc6eb044e1374130825f01b237ca090c2230242168c1fe8ea88243088c78286e30792139c15081890e9a0ed47024117920202e2073c9430446045c1fe92cf058a048410e823d01cd048685f8117805203e60588b1081cf06c420a81b2818305b408982a9024102e601481fe8013386412b81bf282d001e0f280070432002426c82de8013001c10c80e7001201cc11e85a700171ac45814007800e00d414180c101ce02e410180090446002c03980f904562e0c11e86771cc6169c11a40f981ce001c00480350506030405c82db0017088c2ab93b1118e478c115800b07e2082c8cb82328183002400390ad008a42fc258400981ce483400380350506088c75e84df1606002405c8af904321ac205cc2030cf20bb442f824b02b5002610382f31705001e07380f9000e002490680951d7a2c0c3588207241a3af417040958b7248341118d4305de160c6ad822b0c76072c104820b0bba0302004c009017212c403980950cae4a7410c81de812b02e403984b10012039c17d82191b9a08f40c88095266502e607c80e70012045c09480b90506080c41d82048253088c28c853d0bce0bea05cc0e701f202e41f883d9022e04a40c581d3000e364411188c700160d0c00f41d388e203b20c5c5c30a86354c16586ab0416081c90b412981ce170c00380f904460b6428c84250252150c6a982cb0d56081c2f54129857a0d0a08bc0e70b76002407c80b9000e088c35c853d0a86231c005811707e23e8c0e3411781ce001c11180f9001202e42dd86b90a86231c005853d21ae045c8ff82d8822f001c073822301f2435c1d480b90b76170c02a943d00a5002600380f901ce088c115820b022e170c46384d9001a0024a2092690bb2149c3de86490fde0fc2004c0e7000e045c11181fd0456081c11f8008822f039c11180070456081c2589269009a0b82003c0e70446045c17493b10e66086c8a284b100e649a411e8e63000d045e11280e7022e48340268af8822f03e411291e307e24ec410d802d02ee4f9a05cc3dd017103e6849804d0252368c5818073031603e48bd8657022e08f20c5c07309622c0c7298d531986081c94e82e08253155c07340f98b8a12c403985a101f1045e10382e081cf0a3c073857f0b0e356c026818b040a0acc15385a303a604a408b8aba856701340c58aec81cf0b8c147820504060fc407382b3063200bc75f8e3100a23be407d8035019a462c8bc8cc31ca6470419142b387e2080c102818b05660a9c205918910d50b8e0c5804d16050b8611f82fb15f10a3e2e5818b851e42fc72992cf047a09040c8818b032e295c153804d11ca2b92147d0bf09ae0a3c0cb8695009a0f3a16fd21d0a2d0b7611582bd1be90b6e10c807e857b002c4634129805e38e400b812884ef0ad4329862f0b69034602f80c7805a0212019c0d1044a36c423e817708e6196418294410a6a119c0638225006605dc65190d70f7e08d604d8105820a2be2068cdb10066034413b40c79b6200cc0ea8659018e0af406885ff241a08d215ec0c7044a005404d8f5e818f36c4019847d02ee328c0ea84730cb2031c4cf83a10b92172c86b85a308120fd2063c5ff1b6200cc23e81d50cb218cc063831f05b5031e2be85830c2a031c40b856318aa2c0a13bd20d0c1217fc6d881d5046b20f4581421f81d212ba0cac2351c3d05fe0298b731215034611280d1005a086c01a81d519fd03460688732825b2624084c8f5095d034601a81771e6e00b410d81eb037a0214422805f02124ab401a81771e6e21140ca821f241a089411180d116b20b042c285b9018614d40e5825902fd042601a802d010a017c0ca821f044a088c31f8277025a04240618223131204e2061c0c303b909de906822301e702c41df40d181a218f407940d1882e072c24d8889062603420cac195006a05dc79b82230cbe0af432b85b90b0615f44008e1f1ab613043a5818b032e185c13b86ed01a1065601a81771e6e0444906865f2382443c0ca41ad855a09440ee81a502f6078a018c03103590b6e0788b0085a703c458842cf9aa603b46538c7c858f06cc142825103ba239c0d24025804a1c9a061c02501850b1601285c08123009404842ad804a2152038c02500e10a8e01292f8853b00942a24295804a4462148c02523cd05e6012817880eb009403a428f804a1992144c0250ae10a1e0128a4c850b00942b64283804a4682024c025009109de0128fca84df00945ba426b804a3efa134c0251fe9099e012907284bb00943f54251804a40f211fc0251f9d08de0129056843f00948384215804a48ba108c0250ed508360128946840b00943a74203804a483a0f2c0250e09078e012901683c3009477e41dd804a3b7a0ebc02520c507560128baa836b00947bd41b3804a35920d8c0251e8906b60129018834b00946b6419f804a3e520bbc0251e0d05ce0128e9a810b0094042416f804a06ca0b6c0250ef905ae012876c82bb00943bc415b804a1e0a0a6c0250ef505260128786826700943c4412f804a1e42092c0250f3d04860128780823700943ba4113804a1dba087c0250f15042e012878e820f00943c940f1804a0df2076c02506fd036e012878481af00943ca40d5804a1e32068c0250689031e7539440814304bc485404f9fb6225a025c24b1016412c05087a3009620b42018829009e))))) (q (q (q (ReplayFast.packedGroup 6 0x6d200cc007054a0aec051810303c50056006800f000e105401a8037003205bc45a80ed01c6005446e802700a200bc15180f7029e2ba48fb8751118e31f2013c31903ee2ada00cc00b000200643799105004d00de367800c803300044d28046801f105401a8001001e0a1400589a50806006401b804781e2014c6c88def161100de01a8001015a012c4254019801600044d280071ca6354c1058a5d09ee02b4a104015800e000432b85a32005003e01a882c801b00040078223002a00346278f5e801f0034000800b0031003632b8001001649a400a94410bbe006c258800b118e026c85f800d05ba119c60b40018cae16142c180b5001e00dc0008047184a187c32284b70bba1394003806124660eaa023c0370afa160c2db813f1ab6003c0464037815e003c05a8657006e066c0008c250c3e35347aa804724fe025201bc585006a01442c180af043208943008613038200dc00780b50afa039409f8d5b008d039632185a11d6616e45b9851f03fe125c8b58b02815f00bc00780b516e606ec0034037801e00dc2be85831ab6023605a8585006a0144023cb73081e06ca01bc047006e18ec01a858500a2003c05a826b221e3282023c585096e013201bc585262e003c05a803500a209ac5388ca0801f011c00785ff0c2a195c0788ea704a603fc2d0812d18ba00dc57c4047801e17fc30a8657008e094c07f8af524323172023c00f0c2218542be85830b0a00d472a8051095e011c23987b30945011e05a8035080e0392007c0b5081e003c2c1857d015e02346ad844102d61f143e180470f69023600787bb016a0fe4239800f0b0615f40578e550b0a00d44c488b3034222b4409814302d9003e2be8583015e356c72a85330c8602d401a8075001e03a4175816108e6061c1fc81a10316053406a8149021e056c180811f064e02340c183ed02021a7a0c5c0b501d2160c2be80af1caa190c30a8199037e060c0c5891a834302bc32186150afa00d482a81a1121906fe05a80e90b0615f40578e550c8618540a18199125e06860c1818b87da2c2c8b041878faa044c3e981430fb5058601a80750afa160c0578d5b0882061c0b087de830f103c05a41618fba044c3db8655030d003e01a857d0b0602bc6ad82851caa003a057c5ff0cae1854057858302c102be0c585ff0cae094c2d080b5006a22c405783f3264502be2ff865704a616840c580350336160c75980ff0c7644dc05a857d0b0a41542398441077620dc05781a104de387c231809f1bdd068606093d10cd61bdc1c3419b8b0a0eb20c5c5ff0cae094c2d0863b226e185405a85830b0a00d40b0818b11ed066617588f9028623ca0c5c437106e0bac1fc87ce825b20f462e40b5825a195c05a863b226e161401a8409086d02d62c2857d0b0600d472a8d5b03c2209c48c818b0cd61b9c05a418b8266024c48541879a660a320b0d13704a629641078eb2825b177c3008585006a014409640938346024a090c6350241004e009819882af001c10641518732079201cccc30071052e12281c4802f005c2e34129a41a299a090c63f0a19045e0d0814a8107168404140d9800e0a22062d2891aa902d644785391231020629187de80ef01dc0408cf700ea1e8c3e980b50fc611f412687db00ee020467b80750f461f4c05a87e308a612b425481891bb20cd482480c50fc219ec2c28361143208945a840c58b62031422b8d7d07ba058450c40c587662d841348b16810301dc12687db0cb21f8c04080750f461f4c05ac1130a0602d43db8e430f9d020632c87e308fe1f4c2918451001632746c88b1880ef09343ed87d500ee19643f186d10fa501de3ea8113011609343ed8cf70f4601dc3f185d3057e1f4a03bd11d08fa3c9a012c1dd04a215cc0d2400f81e2110a005c0e70002088c040801b001642fc012822909aa003c754865b133e16742cf8eb324fa144439d81dd044e41242798d91159a2b2c0cd83e700ee07644238df702a24b8c1d84081843a002c6c080251b2213548d486f50e76077456640258016364411484d50002003c1118227217e0b240178081004a1bd412a402580161354111800f217e000411382c9018a00bc10e8deb01ce267c012400b8016000411185cb01b222e40ee90e081b3002c0008223001e03ac06c822303ca087408b40eb80522c0a06cc2270189002e014800a804f03c463e400b843a002a000c0010a5a136c11183fd10ee039c1c880f1001e184430384ad03124b840138d511875009e2fe860709b60d9c36185ae80034e1c37580270446000409080b88003039c26d907f1d5e1d24075865b0e1614c428786eb004e3a947708eff01b2003c11181db03ca00044458129030e06241108695179d04a611181730b521a545ed412189b63abc06c87e70dd6009c7a98b0281b3088c07386eb270e009c8c4400f81ce088c06c8121231204a48528157001e43cc1a68262801f04a41138eff09ba14c40ab80d90242088c8c490a5043a4a5c71d8f2b0322507c00782c682af1bac094c22301b204848c48db11e5604a42b58cdd1956406a094c659044600a406c8121231213741119049044e08742d5812904c6177c6b1815709de063c71441298b56003400b933d0381036606c812904c2097c0068013044e087467f4129844615942b08ea90ad2036432c8cef044e0e7430e930527e6) (ReplayFast.packedGroup 6 0x12486e802b006a08a4002806786060262015c02b0452089410d80050112019c1148225043600140158089005a020c485848d1e8e0faa044c02d00921884a20806d02ee020c0ea890b26f233fc09c888f0fae0c04051847300ea04cc044811502c6023c41340a3888224a44938e71026500ae02490dd000b086c016822504520124002802b037a029405680ab1312028c257803f002601c4145924503de499417240ab815a0124112821b000a00ac0168291002602ac4c4863f007e491473740ad809208a4112821b000a00aca20800d052202ae11e898903d607246a88318814b029400680a52882078411e8989171607ac18c40a593123f8c257402b800a01240ab83f1040615d42f780e9101620bc125811a800b00d4024800503c20a1c12882fd03b900160028007005605540de821b044a08a46a9804501e2014c01a830f12de0c0c637400580a600d410d8225045201243fb9169014a02ac0de802b052205546a980450f6600144b740ab809a036458a40a584360a446a980f0808b18a40228df1039a1332051c1dd046e087c142402b84520894310804900564334033c299125900ae11482250c42086c02480a30452089410d80490056019c5d281e080cf354c11d80f100cd028e2b38040813f001c280409b892e0a7204ccad5009a07ec60640978002037a04ac41701320034893409385f20032047c11d25a90236029819c81172e9405d4087811e075a041c05f010901e603c800b15dd01e6041804900f20ddc1a38ae7010e2ba203cc07915e20f3c576407980f202f4112808280f30c6405b85f1154200b41bb834715ce2b2402f808523f201e41284087a3662b92041c52127820dda030c53b0a3d00de00085ca800731441238003006e44b415d8fc103de472a01bc7d3097a036c01b88250c5a218c48980531aae2424007875f189a223404f85430fa609040e180610256060465481e90d4a1a1c08b801880c319bc35181e6806f000c0888247035e44b432d8ea51d4636fc8e0909b20d645e415d83308007091c00187d3225a3a941174003806e036c001800f2259000e123824d104a243c08f82d701b6018444680890005018612380610cb644b2030c08b00c2021c896890f00a6110c078808327f9022e3e98247049a08ba001c8d500322e0400187d28107091c06d800f122e150c2d08253104a18b420e84551c86394c6a988f11a6a080410580830d223ac42238988810f091c67b803680c3235412380db10c600dc12687d319da069c0818093011a018404a888d010e19bc33586c1012e1b1c48b890f104a022c100820705a223c2043c0870d1a091c01b824d121e1f4c04989170832245475288250c82006204bcea519ee1d9c48a863903223c4c74840878fa6218c67680db11aa040c35181a7012a223402987130156242404385431c82090204ac053011202ac337866b0d821abc0a5406180da024c48b87d3048e00dc126890f10c6014c04a866f0cda19cc3988d150e4a018400c409581b6014c053408b823e235417f80db0dee05046db808b064a090c484408d82060232049c7d301b6003c25e408d81b6069c0708119122e006434387350d0a1c843408d15048e0934487805300c319044128ea5122609dc48a40378f3a242a00cc019115e0c3c455401980320d6401b843108e2018201bc16d011a204c00c8359001622dc455806100de10c401b88bb08d2140c29186d910fe2d8c45382251f01023600c8359001622dc04988af006a22ec04a808d1d4a22d445580ed0a461174648408d80320d6445c8061012a489404988af0f7633dc31a808d1ef9025604988af00320d6423c806081271eec049840b1169024e00c835900c211d4751884d0f7500664568fcd0f7610c484a816d001e22ec45b8ea510260064455408d871a422a00cc5030db20062030c8ab02da22dc459800b115a3e9437486e70df21cac38e8061011a22ec32785231642399c2a788a705d205e4115408d82da22cc45b88ab115a3e9437387071eba22d437786750dd21be468a83271b62204c0d1806f011901860b688b3116e22ac4568fa50dce1c1c7ae88b50dde19d437486f90dca3454193806d00c222ec6d8881303460236229811f0126051c04b820303ba0ba40c640618a4611441ab404b80be46c201bc16d006e003c45c40378f7609348454019914e390c43f4015800e2b4a007c019002a088c007800d0fa6089401b800f0fa6003400a82250032088c023c0b116b5006600a8223001e000432b89a5008e1bf44c0847d031235f430c85c50bb6006415740478fae0c3c3e940379b2202c455240278002001200ac001001e00d400a8051000a1f5a00ac0010cae002c00d8619228e11f41fd400f806a00340008657082a009c0058225001e006c2e585c90c3236442d1801508fa02c446e8ae8802b014454f80050ea9003e007800b0002195c1628015095a35f47b09115031217142ec85db1b2204d400c80d301de242a00cc65709b21ef200ac00d001e009c0058225058a0a94220847d002a00341748403081e242c00c80a51189009e0068015044a02c401a88250016009c02882a308fa09c2013c0b1006a00047e98005104d0066058800d00021bcc2d08d91154604d42e786b8802b110c007c00f082a0034174800105ea00540ee82ad0362038c00c899f0806)) (q (ReplayFast.packedGroup 6 0xa00dc01100a20f4c00b801b1b324504594920d04460d844688ad2804337648fa8d3c80370044028802f09be03dc06680171eaa01ec55e40179b46137c0178f550022088c00080170b02006c70f80211caa393c7a58f2b01ee09ec06787370076344c0b782c10cb247ec41e403b898213b410b813f045500860088e4f002e00bc0088021063e3d2c1494021800200bc7aa8011064613b463c401b800200bc7aa8011032e00ec79580f7058247ec74e809d24a5005e0288011802e03d41e88035241a2ca47aa84df00223a940d78d9905822af466e818f0d322c0a008d20d044603cc00d8da309be005c07a8f5507a20f4c33b8223008a16fc2dc857f05761c44266801121920c5c01080ed092d0046008806900c608ac0ac867d07fe0a5404d4045806a34f477d8393068205141b6865d0cfd006e594920d1605005e00b920d16522b4a00bc0350b1e16e40178ebf247a005c0b28ea31f31005e01780fb1d7e00d42c785b9247a001c2df84d323163be433b920d044606f411580171652025416a8b028027004c0168d910036010409b401b805a36440208b6b0432136400590dd159e4ebc56684e500ba13f400d92cf008a32ac3eb40459fd601ac28f83611ef1010626c81f90e2a13f2016c02915a5004e0148ad6800b004c1128009006a001410d802d0452020c0ea8cff0082011423e825920a9011600982c480832f8c162809908fa2fa41a580028027002401a821b005a0894024817703aa33fc00981b303ba0a1415680e30351004e0048005043600b49bc8e4920f100261128045005a012c0048057118e01fa004c0450082014c00481bd000a086c0168d53002601640bb940b1a1e4de40f7857f00e50166002802d044a08a403e8ea527f2385c076805b0f65015e0248005044a0114257804100a6086c016822903ba06cc0718057050a078c137807d211230b45e6842b014639ec6f382ac80af00241128041043649040ee85a3009212bc0718285276e07b4347404b808a01040048005005a0894114804b00b200f402981dd004a099c8448057186e3bec681405983ee02f2025c2c1009601140208053043600b4112822900b2018429187cb21122f3402f8083236210ac73d81ac80c3354461a4059808a01040298005005a08941148d5100ad012e022804100a6001401682250452012c160907d00af42245e684790105012e004804b03d6015a025c0450082014c112822904a241f4025908880af0114020822504520b04029805720fa422202bc05f23f20942022c05900fa01040298009000a086c01682250452012402280231aa6004c34e801d1c2e317c076805b0562018402b801880c324844a480d7127e0c9c059405b88f20e546034057a0ee1174176852311e6056c64880b308f20c9c47c402383ba008c128404580b2010400481bd000a086c112822900923c8c1848629024e01146f89125099a015c23f940080af015c27a80f280af0774029802d00920094811842300ae043202cc041005a089404281d9042608da02bc8c701e501060018229001206f4002802d044a012402b83eb0082020a02bc229005a015c0418259058a00b4042805b00b207542218009000a086c1128049094e12940ec825d13fa084c1728e151956208c31f85fb036e19fc1ec4057801206f4002804900830b1423f8ea5202500ae04087e280470bb41564009804607943998005043600b4112802b228a12e4004804907b1002606e88e119de502c6ca8213001100ae01580230e66089402493b1040609b42f7402b8046080c01181570ae60a0a011c049004600a455640238e6600ac02082290132001410d822500c2022401183a9005a029469f86d70e2e1b5466b8cd509a22edc284808f17fa015c672832d104a0d640cf8442811f00b404740a5868e2ff4047c0a308850226399800500c20224112802d0436001401582290e66010403080990be2023c294844301460d1c02480a500fa122c78c83d926ca09741f18e5917f2497c4638bd2814b021423f82c48147017c21580831cf611e40af91af1a061cbc3cd84c7198e0992047c5050a12141c5d7805f0682022623882c480c301241ee4041844a4ec403f402b84521ccc10d822500924ec412d4021862e0a72002c21b005a08940248005004200ac03e8ebb006a4c9c18484df099e449c2c78eb30abe010439e806124f207bc90d82ce80c3094415681e103ba078c176824f095e0edc60d4041a24e157c9938f5524f20944156828703ba0bb4257402b8042001426f821b005a08941148049010a05dc0158041001a022403085910ab6157404781cb02a2354ca0581ed03de0b4a047c61f0b2a030a030c7330009010699389fd03b100ae112804900810086112800500c2003401a802109be00b42c889ab0abe023c243802a811f00d4098808480c3110c002802b011e008426f821b005a08a40308155090a137c893918b0abe4eca015c02b00922dca047c02b004201245b98485084a2dc2030c48f090e10d42ff80ed02ee0754600806114e2157c72a86c280430084015c02d009200aa044c00d1c4900ae014802b275e1f5a015c029118e2b4a010c005044a01240158ad3000a00b41128049118e4ebc833800d22da449c1d8855f004100ae26f8b29236a01349c981fb270202547d68d511c5a26ac0624005800a) (ReplayFast.packedGroup 6 0x1edc68e8f83076100e602a800300b6018c22e8037008a001c030803901ce017c23c90bb19a201b459a406380c248b402a405f8032000c85d87ab00c605f4037805e80c706ac85d9319051a20bc41985231a0a442c408862b1a3a0ba47c081d880b7016c030c055008a00e4073800d006a018c08d82f50032056c08e806101aa04bc32a800d05d24844071811280c304bc32a800d05d20f04030813280cb24a420587de80c7003c022405f99a21f8a02dc00301ae04bc010c045000e00e4073802080ab011400380390216250402d800f128a0154001405b807201144168093128a250400380e70042000a025d043029901164a180398072000c0258007002e0c3c02d805f00aa10ec9e887e3125a0d441a3866b0ce61bdc39285510da624fc126804480bf012c02f8015809a005202fc01701ae000c01c85230096001c9b9809880b7012c001830f00b604cc752811a80b7012c001830f0072001c00b805b1b224dcc02f8ea500cd017e00180171066148c2a68b0516261c94078867306c22c34053405b809a0054025c039002e140402581571296017c083893d00060c3c02a8451125620c423f804d162d012e026804a80ab148c21d404b806e012c15c82c300f1012e01c840d0fae100403b87d88073012c01c89288097012c49d824d1266100c3ef404b807224a4097855518ae001c752882f023e005c4a48455025e244c0378d2500770bc400c4039881e1f7a01bd29b02ba1eb40d3886d10c600e4435803b10e200dc42f85d51e2a17ca01cc86d007621c40ae803710be218c36c880b10de3a9401c403b806e217c437815d10da005c006886b05d200d432a880b023a36ac0014037806e1eb40fa886b0806103c433824d10c900de43480370073219420787ac806f21bc0ab886d10c600dc073886b0072202c166802110e100e60ae886d02ae48ea01bc15d10da218c3d681a710de005c75288711016085432785230ff605d2019c1af02e500c600c835f0d51009e103804080370bc40ba4017802e00e42538e2f007219640138031000217fc00d40318076016c01b8319006600e400b800b0062196486b85c900aa012c5928d20809700e40058473006236c40bb830504fe0e8201dc0370066016c01c8027002e002c23984a7006219646d8863d0c86032486b87af0d9614d44cf91af02ee2c940314037806600e401384730062196490690d7006e190c2dd87af0b5a0b0201bc03908e600c400b80270066483486b805b0016129c32c803b006e048a01dc61b288217643068193073e0da44724033802e00e4005802700b600c4485803300760b0402580370b5a406a025c033004e002c02d8031241a36c4a1d8108807700342dd8037844a1ae42ac8b248067016c018831917161024000830a804f00c46d880270072012c00b800b006e00cc07880650f52002c551804d03e2394c01d875280cb005c01c80290275009e01c8017001600dc0198027164a0f0c5c840278062242c013803102a500de01b805b0632348402d8319006e00c41878b8a80b700c46d88988807300e40188659001a002c8984041800a08aa01cc00b002e03c4032803900823cb46d8803100a2089402d920d013e022a032c03900823cb46d8803100a207cc035822500b7005c018807d02fd010601c805b000244542ed85d9012e3fac0fe809f0081016e01c803105821d5c7f8403980b601fc0188659007200044cf80fd00d220e201cc05b00fe00c432c8065007201a45c5403980fe00e47e08d5080cb01fc01c80a90536354201cc03900ca03f46c0803900ca01ec27880ea80cb019403fc0311b6210da032c0650002354201cc0650072000430086b70cb235cc6618b028073196430c85db134a019401c806a80cb1964848806480f7196403f406580f60a7c05486590c32048401889a520d60204032829f01522e6c41c8078810301ec14f80a90cb2074403fc1bd24b501964d280310cb23eac24f87451736019203dc5a30b5a00c480d405ba84a00c623e807f000600c40028660806301ec23e800b0eae2eec32c84ad0312000c03f85810b12005c0788e55000236c46a8808700b6339c970829f1b7220347068b0300622d3203fc07b0b123cfc002847d0446483400b80f100020044160847b00fa014c2bb80a9108a4b9203ec16916a101ee6d8847d280901ae078801680d318649198b9a802f00a40058017000a2a9200bc017223a36c4028808c802f44f40058017000a2d3c00140639b6234842cb406181d2116a02fc05f1256103c3f0405f8fc20934201893480b706e4954829b103211f47164059834a00f46a8405785ea0092025c47d014101266a9829c808b100c49b403b8d5a0842010c5230131006e26b8460802f00ec01a801704d2006c58840178002184430a86090bfe005c23b935d1c5a10b426f80950b221584010403b802e11dc000906680431d8c81b4017999618543088001004238b4241801704550086010803b0b121f4201dc021003617fc30487d10b024ee42a08374802f017c00b402188e611f4000813d08e6185430884fa803700d406886150c2208ac2ac86090c2a332c23b8094802f031c115401180922ca49068b03002e059c0178011241a088c0288e4f01ee0334010801b02de174418e836f01e5006e008816700a200bc07b80cf07a63d2c111801b255e))) (q (q (ReplayFast.packedGroup 5 0x9c32d8033030a207c028803f01d21022013c00b00aa0242011c00f0032002c0208201001a00740f781bb0046009c04180c111be018411885370089009e005804109ee168c0dc830702523aa2007c01d09ee002c0138219044a07bc0dd803d0102016c060800f05f600cc02a8048804f0064005801d09ee13d40118017043208940f781bb004e196c2d192f70e22031475440278106237c03080990a464602011c01d005207bc01180830589008e2d18fc11d82010a00ec01d001606ec0de80290082009c0118095009601ec0138b031b7233241cd91c0804700740dd800d0052009c03285a3039e2be45818ad30b9a14946568022803b00a410c801d00fe2c0a00ec029004e00748e58514803b00741798029004e01948798514803b05bc0dd81bd044a0864014802700ca007490282fa80cb020c569401d8b4612cc0e881cf003a4914948808d052e188c3cb919b18f9018646687e280ab01ac043806f06f6071a029c007037606f4002807300a608640068055131201c42574055991201540328063107601f2029c07300a60194031883b081601f400b8060804f02e40104003804e000a01cc22d0071015e1168056809301240014023845a008a04ac195000500961168024812708b4163403d807a000a048c0910005023e11682ac811b08b43a3408b8cbe000a044c28b0005021e0a28002810b08b41424083845a09ba040cdd1000501fe358800280fb08b4128407ba79e000a03bcdeb000501be808800280db4414001406b9ca6000a034c22d03c5019e116815080cb08b40f04063845a06ca030c22d0361017e11681a480b7354c00140598e76000a02ac2410005014e11e8002809f082c001404b8412000a023c0b11601011635786b280772be458e85f11635006e1aa80528007000c7d8889880071edc00c803b0006011400b804f112e226c327814d034e103c4478ea508e22044025801b112500ee3db803b0806224201dc14d008a1edc0d3865b0006005c02788971136193c8a08ea3095a03c4408804b03121b6433d888706c2189c449803b02e9011611c8894808702c4415403984ce0062018c4e30bee010a015c019005200c415a82ab056e044c015885b0f9a201c01e82490f7100ae00c83b90056099a018c03100b20ee2018c019132204944048249055200c444e803d11dd00de073804700a500ae1528d51039207fa010c02b00aa019400180550056018401087f8805700dc02a805b0356018485d8045000e000c222828d0e1a1c8401c87df0056153201cc41500a900de022800700c20154001805b035642ec01b805f00c617b422e80390fbe00ac8858d050c56) (ReplayFast.packedGroup 4 0x1854807867e800f000400184e10059000e00381f90026000c00c8005005204145838015003707ac0dd81bd0112021c037806d11c22db2003c0130032000c0148001000e0174572842315e5001e014800b000200ec58e8af90056001a001c00303f2004c10c800500522c0c03f8015963a000400780248007004c0018219005200040ff8b03163a36e43f3807f00ae43ca009c0130031003e00b8036800f09e418c4003800206f400c801303de46a410c805900060bd41798092800707bc00091a9037a086402c84f900ba006400983c9000a00a401892a90016000402f8d5100d2023c18c884715de30f40bd824f28622ee2000c0030002001c007921d2292135c26684e51b222b32007c0010029000e00080070006003c02680ca801f000c01780011a0e172a001c0190002001c0094001800607e40758003000202fc0028aa915a6088c00d8b1a8003000c0fc80eb0006006415d822300522b4c5888005037a06ec0f5800f0002007457c8071001a05c200ec0010ade0a94174821900fe018c034807d02060074179808f0baa093c464827c803b018c1748075010a038c14084cb0d75003e5698b1100a60f74006c3c3003d00260148aec8007000c01480788007007427a84f7001e003400c800b0082008c001804f1d6600240f7803d00d6)) (q (ReplayFast.packedGroup 3 0x3401490bf160500360038003005e000401481bd0432003c03b800d002647ac57280010071004e01480071605003e00180010022138405c400d80522b34003c001001a001c014805d043201fc0128b1c801b000c000801109c2163c05c83d1089e086403f4007800200a402e8ad2800b113c6dc804b16d9000e00180050026001c906800f002600a40018007241a2c0c588800b000a06f4000800d1a81001e00380190052000400a805d15ca2ad41398af2802b004c0058005005207fc5888b032366007a009c02900022b4c02e8acc800f000c0de802900020864270800716222c0c03f8067002603e400b8d408027) (q (ReplayFast.packedGroup 2 0x47ac240800915ca1af45794009800206f400284f923d646a4003800b0082000c01780310cce3302002c007001601040de8003005e0004004801102ce3bec05c800501d50026004802901d62b4c58e800d0002003c045806c801f0004012400d8002009400d4009800e00640148af9163a09d40044007800e) (ReplayFast.packedGroup 1 0x210006001400b8001005201740234003800a005c01a8003054603e2002c001000e00a400c800500ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28958 : (runProg 6 (evenMask 217) (s28958,get4 s28958 0) p28958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h34 h36 h44 h76 h82 h86 h88 h90 h96 h98 h100 h102 h108 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s28958 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5052 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,Z6246,Z1023,Z1023⟩,⟨(R u44 (R u36 Z2250 36) 44),(R (R Z7550 u40 40) u88 88),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3210⟩,⟨⟨(R u86 Z287 86),(R Z5424 u90 90),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1314 u18 18),Z6623,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2390,(R Z7799 u40 40),Z2390,Z2390⟩,Z3433⟩,⟨⟨Z512,(R (R Z5662 u32 32) u96 96),Z512,Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6849 u4 4) u35 35) u40 40),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2698 u100 100) u120 120),Z3745⟩,⟨⟨(R u15 Z735 15),Z5848,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7111 u40 40),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z2997,(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z5118 u102 102),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u86 Z1111 86),(R Z6359 u88 88),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2318,Z7587,Z2318,Z2318⟩,Z3228⟩,⟨⟨Z353,(R (R (R Z5510 u32 32) u90 90) u96 96),Z353,Z353⟩,⟨Z1392,(R Z6719 u4 4),Z1392,Z1392⟩,Z2454,Z3498⟩,⟨⟨(R u15 Z634 15),(R (R Z5731 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1815 u100 100),(R Z6887 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2753,Z3829⟩,⟨⟨(R u15 Z759 15),(R Z5982 u4 4),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2131,(R Z7167 u52 52),Z2131,Z2131⟩,(R u127 Z3050 127),(R Z4906 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5173,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1180 u88 88),Z6407,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2348,Z7663,Z2348,Z2348⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z403 u88 88),(R (R Z5555 u90 90) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z6776 u4 4) u52 52),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u113 Z2530 113),Z3575⟩,⟨⟨Z692,(R (R (R Z5747 u32 32) u96 96) u120 120),Z692,Z692⟩,⟨(R Z1922 u102 102),(R Z6979 u52 52),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z2850 127),Z3878⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z6027 u4 4),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u44 (R u34 Z2150 34) 44),(R Z7489 u88 88),(R u44 (R u34 Z2150 34) 44),(R u44 (R u34 Z2150 34) 44)⟩,Z3112,(R (R Z4973 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5249 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6522 u52 52),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2364,(R Z7705 u40 40),Z2364,Z2364⟩,Z3335⟩,⟨⟨Z459,(R (R Z5606 u32 32) u96 96),Z459,Z459⟩,⟨Z1495,(R Z6817 u4 4),Z1495,Z1495⟩,(R u113 Z2621 113),Z3666⟩,⟨⟨Z714,(R Z5803 u102 102),Z714,Z714⟩,⟨Z2004,(R Z7031 u52 52),Z2004,Z2004⟩,(R u113 Z2947 113),(R (R Z4536 u32 32) u96 96)⟩,⟨⟨(R Z969 u81 81),(R Z6114 u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2229,(R (R Z7513 u35 35) u88 88),Z2229,Z2229⟩,(R u127 Z3162 127),(R (R (R Z5010 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5056 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1052 86),(R Z6295 u88 88),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 Z2254 44),(R Z7562 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3215⟩,⟨⟨(R u15 Z308 15),(R Z5445 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1362,(R (R Z6643 u40 40) u52 52),Z1362,Z1362⟩,⟨Z2397,Z7813,Z2397,Z2397⟩,Z3451⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5717 u32 32) u96 96) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6856 u4 4) u40 40),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2707 49),Z3759⟩,⟨⟨(R u79 Z743 79),Z5858,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2104 u33 33),Z7117,(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3008,(R (R Z4852 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z5142 u32 32) u96 96),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z6374 u40 40) u88 88),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2328,(R Z7631 u52 52),Z2328,Z2328⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z377 u40 40),(R Z5531 u90 90),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1397,(R (R Z6728 u4 4) u52 52),Z1397,Z1397⟩,(R Z2501 u108 108),Z3521⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5735 u32 32) u96 96) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1892 u33 33),Z6899,(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R Z2778 u22 22),Z3842⟩,⟨⟨(R u15 Z765 15),(R (R Z5995 u4 4) u35 35),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2136,Z7172,Z2136,Z2136⟩,(R u127 Z3061 127),(R (R Z4918 u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5179,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1192,(R Z6438 u52 52),Z1192,Z1192⟩,⟨Z2352,(R Z7669 u40 40),Z2352,Z2352⟩,(R u127 Z3261 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5569 u90 90) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1454,(R (R Z6794 u4 4) u88 88),Z1454,Z1454⟩,(R u113 Z2535 113),Z3591⟩,⟨⟨Z696,(R (R (R Z5751 u32 32) u96 96) u120 120),Z696,Z696⟩,⟨(R u34 Z1931 34),(R Z6989 u52 52),(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R (R Z2880 u40 40) u52 52),Z3882⟩,⟨⟨Z948,(R Z6047 u88 88),Z948,Z948⟩,⟨(R u34 Z2154 34),(R Z7497 u88 88),(R u34 Z2154 34),(R u34 Z2154 34)⟩,(R Z3120 u108 108),(R (R Z4982 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5263 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1291,(R (R Z6575 u35 35) u40 40),Z1291,Z1291⟩,⟨Z2368,(R Z7712 u40 40),Z2368,Z2368⟩,Z3380⟩,⟨⟨Z478,(R Z5621 u102 102),Z478,Z478⟩,⟨Z1500,(R (R Z6822 u4 4) u40 40),Z1500,Z1500⟩,(R u113 Z2632 113),Z3682⟩,⟨⟨Z718,(R Z5810 u102 102),Z718,Z718⟩,⟨Z2010,(R Z7082 u88 88),Z2010,Z2010⟩,(R u113 Z2956 113),(R (R Z4552 u32 32) u96 96)⟩,⟨⟨(R (R Z995 u4 4) u52 52),Z6122,(R (R Z995 u4 4) u52 52),(R (R Z995 u4 4) u52 52)⟩,⟨(R Z2236 u108 108),(R Z7518 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3166 127),(R (R Z5024 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5091 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1059 86),(R Z6323 u40 40),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 Z2258 44),(R Z7566 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3220⟩,⟨⟨(R u79 Z331 79),(R (R Z5458 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1370,(R Z6690 u52 52),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7828 u40 40),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3456⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5721 u32 32) u96 96) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R (R Z6866 u4 4) u40 40) u52 52),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,(R u113 Z2732 113),Z3763⟩,⟨⟨(R u79 Z748 79),(R Z5872 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2113,(R (R Z7142 u35 35) u52 52),Z2113,Z2113⟩,(R Z3015 u90 90),(R (R (R Z4856 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5146 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1153,(R Z6387 u88 88),Z1153,Z1153⟩,⟨Z2338,Z7639,Z2338,Z2338⟩,(R u63 Z3244 63)⟩,⟨⟨Z383,(R (R (R Z5536 u32 32) u90 90) u96 96),Z383,Z383⟩,⟨Z1404,(R Z6736 u4 4),Z1404,Z1404⟩,(R Z2505 u108 108),Z3553⟩,⟨⟨(R u79 Z659 79),(R (R Z5739 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1897 u33 33),(R Z6953 u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R (R Z2800 u102 102) u120 120),Z3860⟩,⟨⟨(R u79 Z793 79),(R Z6007 u4 4),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u34 Z2141 34),(R (R Z7404 u40 40) u88 88),(R u34 Z2141 34),(R u34 Z2141 34)⟩,Z3071,(R (R Z4934 u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z5188,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1259,(R Z6482 u52 52),Z1259,Z1259⟩,⟨Z2356,Z7674,Z2356,Z2356⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z440 65),(R (R Z5587 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,(R (R Z6802 u4 4) u88 88),Z1471,Z1471⟩,(R u49 (R u34 Z2547 34) 49),Z3613⟩,⟨⟨Z704,(R Z5791 u102 102),Z704,Z704⟩,⟨(R u34 Z1941 34),Z7012,(R u34 Z1941 34),(R u34 Z1941 34)⟩,(R (R Z2884 u40 40) u52 52),(R (R Z4148 u32 32) u96 96)⟩,⟨⟨Z952,Z6069,Z952,Z952⟩,⟨Z2172,(R (R Z7503 u35 35) u88 88),Z2172,Z2172⟩,Z3124,(R (R Z4993 u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z5267 u32 32) u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1298,(R (R Z6590 u35 35) u52 52),Z1298,Z1298⟩,⟨Z2375,(R Z7717 u40 40),Z2375,Z2375⟩,Z3395⟩,⟨⟨Z485,(R (R (R Z5654 u32 32) u96 96) u102 102),Z485,Z485⟩,⟨Z1519,(R Z6828 u4 4),Z1519,Z1519⟩,(R u113 Z2636 113),Z3697⟩,⟨⟨Z722,Z5817,Z722,Z722⟩,⟨Z2025,(R Z7089 u88 88),Z2025,Z2025⟩,Z2977,(R Z4744 u76 76)⟩,⟨⟨Z1004,Z6139,Z1004,Z1004⟩,⟨Z2241,(R (R (R Z7532 u35 35) u40 40) u88 88),Z2241,Z2241⟩,Z3195,(R Z5032 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5111 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z6346,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z7581 u40 40),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3224⟩,⟨⟨(R u79 Z341 79),(R (R Z5462 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,(R Z6703 u52 52),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7839,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3463⟩,⟨⟨(R Z586 u4 4),(R (R Z5725 u32 32) u96 96),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1811,(R Z6879 u4 4),Z1811,Z1811⟩,(R u113 Z2743 113),Z3817⟩,⟨⟨(R u79 Z752 79),(R Z5966 u4 4),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2122,(R (R Z7155 u40 40) u52 52),Z2122,Z2122⟩,(R u63 Z3025 63),(R Z4871 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5160 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1174,(R Z6398 u88 88),Z1174,Z1174⟩,⟨Z2343,(R (R Z7653 u35 35) u40 40),Z2343,Z2343⟩,(R u127 Z3250 127)⟩,⟨⟨Z394,(R (R (R Z5540 u32 32) u90 90) u96 96),Z394,Z394⟩,⟨Z1414,(R Z6742 u4 4),Z1414,Z1414⟩,(R u113 Z2525 113),Z3566⟩,⟨⟨Z688,(R (R Z5743 u32 32) u96 96),Z688,Z688⟩,⟨Z1917,Z6971,Z1917,Z1917⟩,(R u63 Z2826 63),Z3873⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6020 u4 4) u52 52),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2146,Z7411,Z2146,Z2146⟩,Z3101,(R Z4965 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1277,Z6502,Z1277,Z1277⟩,⟨Z2360,Z7687,Z2360,Z2360⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5601 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,(R Z6807 u4 4),Z1490,Z1490⟩,(R u113 (R u82 Z2571 82) 113),Z3637⟩,⟨⟨Z709,(R Z5798 u102 102),Z709,Z709⟩,⟨Z1977,(R Z7018 u40 40),Z1977,Z1977⟩,(R u49 Z2932 49),(R (R (R Z4520 u32 32) u96 96) u102 102)⟩,⟨⟨(R Z964 u81 81),Z6094,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z7508 u88 88),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,(R u127 Z3151 127),(R (R (R Z5006 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z275,Z5312,Z275,Z275⟩,⟨Z1307,(R Z6603 u40 40),Z1307,Z1307⟩,⟨Z2381,(R Z7731 u52 52),Z2381,Z2381⟩,Z3415⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5658 u32 32) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u86 Z1546 86),(R (R Z6836 u4 4) u52 52),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R (R Z2694 u100 100) u120 120),Z3735⟩,⟨⟨(R u15 Z730 15),Z5833,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2065,(R Z7094 u88 88),Z2065,Z2065⟩,Z2989,(R (R Z4773 u32 32) u96 96)⟩,⟨⟨(R u82 Z1011 82),(R Z6159 u52 52),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u44 Z2246 44),(R (R Z7543 u52 52) u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3200,(R Z5041 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5053 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1046 u22 22),(R Z6282 u52 52),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R (R Z7551 u40 40) u88 88),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3211⟩,⟨⟨(R u86 Z290 86),(R Z5430 u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1341,(R Z6631 u40 40),Z1341,Z1341⟩,⟨Z2393,(R (R Z7800 u40 40) u52 52),Z2393,Z2393⟩,Z3434⟩,⟨⟨(R u15 Z518 15),(R Z5674 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z6853 u4 4) u35 35) u52 52),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z2699 u100 100) u120 120),Z3746⟩,⟨⟨(R u15 Z739 15),Z5849,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z7112,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,Z3002,(R (R Z4838 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z5127 u32 32) u96 96),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u86 Z1112 86),(R (R Z6366 u35 35) u88 88),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2319,Z7608,Z2319,Z2319⟩,Z3229⟩,⟨⟨Z356,(R (R Z5512 u90 90) u102 102),Z356,Z356⟩,⟨Z1393,(R Z6723 u4 4),Z1393,Z1393⟩,(R Z2478 u40 40),Z3510⟩,⟨⟨(R u79 Z645 79),(R (R Z5732 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1817,Z6889,Z1817,Z1817⟩,Z2767,Z3830⟩,⟨⟨(R u15 Z760 15),(R Z5983 u4 4),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2133,Z7168,Z2133,Z2133⟩,(R u127 Z3051 127),(R (R (R Z4910 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z139,Z5174,Z139,Z139⟩,⟨Z1181,(R Z6422 u40 40),Z1181,Z1181⟩,⟨Z2349,Z7665,Z2349,Z2349⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z404 u88 88),(R (R Z5558 u90 90) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z6784 u4 4) u35 35),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R u113 Z2531 113),Z3578⟩,⟨⟨Z693,(R (R Z5748 u32 32) u96 96),Z693,Z693⟩,⟨Z1923,Z6980,Z1923,Z1923⟩,(R u127 Z2852 127),Z3879⟩,⟨⟨Z917,Z6030,Z917,Z917⟩,⟨(R u44 (R u34 Z2151 34) 44),(R Z7490 u88 88),(R u44 (R u34 Z2151 34) 44),(R u44 (R u34 Z2151 34) 44)⟩,Z3115,(R (R Z4975 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z5259 u32 32) u96 96) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6523 u52 52),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2365,Z7708,Z2365,Z2365⟩,Z3341⟩,⟨⟨Z471,(R (R Z5607 u32 32) u96 96),Z471,Z471⟩,⟨Z1496,(R Z6818 u4 4),Z1496,Z1496⟩,(R u113 Z2622 113),Z3668⟩,⟨⟨Z715,(R Z5805 u102 102),Z715,Z715⟩,⟨Z2006,Z7032,Z2006,Z2006⟩,(R u113 Z2952 113),(R (R Z4540 u32 32) u96 96)⟩,⟨⟨Z970,(R Z6115 u88 88),Z970,Z970⟩,⟨Z2230,(R Z7514 u88 88),Z2230,Z2230⟩,(R u127 Z3163 127),(R (R (R Z5011 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5062 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1053 86),Z6298,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 Z2255 44),(R Z7563 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3216⟩,⟨⟨(R u15 Z309 15),Z5453,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,(R Z6647 u40 40),Z1364,Z1364⟩,⟨(R Z2398 u102 102),(R Z7815 u52 52),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3452⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5718 u32 32) u96 96) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6860 u4 4) u52 52),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2719 49),Z3760⟩,⟨⟨(R u79 Z744 79),(R Z5863 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2105 u33 33),(R Z7121 u40 40),(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z3012,(R (R Z4853 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5143 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z6375 u40 40) u88 88),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2329,Z7635,Z2329,Z2329⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z378 u4 4) u40 40),(R (R (R (R Z5533 u32 32) u90 90) u96 96) u102 102),(R (R Z378 u4 4) u40 40),(R (R Z378 u4 4) u40 40)⟩,⟨Z1398,(R Z6729 u4 4),Z1398,Z1398⟩,(R Z2502 u108 108),Z3522⟩,⟨⟨(R u79 Z656 79),(R (R Z5736 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1893 u33 33),(R Z6947 u88 88),(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R Z2779 u22 22),Z3847⟩,⟨⟨(R u15 Z767 15),(R (R Z5996 u4 4) u35 35),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 (R u34 Z2138 34) 44),(R Z7340 u52 52),(R u44 (R u34 Z2138 34) 44),(R u44 (R u34 Z2138 34) 44)⟩,(R u127 Z3062 127),(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5180 u120 120),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1201,Z6450,Z1201,Z1201⟩,⟨Z2353,(R (R Z7670 u40 40) u52 52),Z2353,Z2353⟩,(R u127 Z3263 127)⟩,⟨⟨(R u1 Z426 1),(R Z5577 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1468,(R (R Z6795 u4 4) u88 88),Z1468,Z1468⟩,(R u113 Z2537 113),Z3593⟩,⟨⟨Z697,(R (R Z5752 u32 32) u96 96),Z697,Z697⟩,⟨Z1932,Z6990,Z1932,Z1932⟩,(R Z2881 u52 52),Z3886⟩,⟨⟨Z949,Z6054,Z949,Z949⟩,⟨(R u34 Z2156 34),(R (R Z7498 u52 52) u88 88),(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R Z3121 u108 108),(R (R Z4988 u76 76) u120 120)⟩⟩,⟨⟨⟨Z244,(R (R Z5264 u32 32) u96 96),Z244,Z244⟩,⟨Z1292,(R (R Z6576 u35 35) u40 40),Z1292,Z1292⟩,⟨Z2369,(R Z7714 u40 40),Z2369,Z2369⟩,Z3392⟩,⟨⟨Z482,(R Z5623 u102 102),Z482,Z482⟩,⟨Z1506,(R Z6825 u4 4),Z1506,Z1506⟩,(R u113 Z2633 113),Z3684⟩,⟨⟨Z719,(R Z5812 u102 102),Z719,Z719⟩,⟨Z2013,(R Z7083 u88 88),Z2013,Z2013⟩,(R u113 Z2958 113),(R Z4733 u76 76)⟩,⟨⟨(R u82 Z998 82),Z6123,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2237 u108 108),(R (R Z7519 u52 52) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3175,(R (R Z5025 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1063,Z6334,Z1063,Z1063⟩,⟨(R u44 (R u36 Z2259 36) 44),Z7567,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3221⟩,⟨⟨(R u79 Z334 79),(R (R Z5459 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1371,(R Z6691 u52 52),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7829 u40 40),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3458⟩,⟨⟨(R Z562 u76 76),(R (R (R (R Z5722 u32 32) u96 96) u102 102) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1808,(R (R Z6867 u4 4) u40 40),Z1808,Z1808⟩,(R u113 Z2733 113),Z3764⟩,⟨⟨(R u79 Z749 79),(R Z5954 u4 4),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2115,(R Z7143 u35 35),Z2115,Z2115⟩,(R Z3016 u90 90),(R (R Z4857 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5147 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,(R (R Z6390 u52 52) u88 88),Z1154,Z1154⟩,⟨Z2339,(R Z7640 u52 52),Z2339,Z2339⟩,(R u63 Z3247 63)⟩,⟨⟨Z386,(R (R (R Z5537 u32 32) u90 90) u96 96),Z386,Z386⟩,⟨Z1408,(R Z6737 u4 4),Z1408,Z1408⟩,(R u49 Z2510 49),Z3557⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5740 u32 32) u96 96) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1911,(R Z6955 u88 88),Z1911,Z1911⟩,Z2806,Z3861⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z6015 u4 4),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2142,(R Z7407 u88 88),Z2142,Z2142⟩,(R u44 Z3087 44),(R Z4936 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5189,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1260,(R Z6483 u52 52),Z1260,Z1260⟩,⟨Z2357,Z7683,Z2357,Z2357⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z441 65),Z5597,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1478,(R (R (R Z6803 u4 4) u52 52) u88 88),Z1478,Z1478⟩,(R u49 (R u34 Z2549 34) 49),Z3620⟩,⟨⟨Z705,(R Z5792 u102 102),Z705,Z705⟩,⟨(R u34 Z1942 34),(R Z7013 u52 52),(R u34 Z1942 34),(R u34 Z1942 34)⟩,(R (R Z2885 u40 40) u52 52),(R (R Z4328 u32 32) u96 96)⟩,⟨⟨Z960,(R Z6075 u40 40),Z960,Z960⟩,⟨Z2181,(R Z7504 u88 88),Z2181,Z2181⟩,(R u63 Z3127 63),(R (R (R (R Z5003 u32 32) u76 76) u96 96) u102 102)⟩⟩,⟨⟨⟨(R Z271 u22 22),(R Z5278 u102 102),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1300,(R (R Z6591 u35 35) u52 52),Z1300,Z1300⟩,⟨Z2377,(R Z7727 u52 52),Z2377,Z2377⟩,Z3397⟩,⟨⟨Z492,(R (R Z5655 u32 32) u96 96),Z492,Z492⟩,⟨(R u86 Z1534 86),(R (R Z6830 u4 4) u35 35),(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z2645,Z3701⟩,⟨⟨Z723,Z5819,Z723,Z723⟩,⟨Z2027,(R Z7091 u88 88),Z2027,Z2027⟩,Z2978,(R Z4754 u90 90)⟩,⟨⟨Z1005,(R Z6143 u40 40),Z1005,Z1005⟩,⟨(R u44 Z2243 44),(R (R (R Z7536 u35 35) u52 52) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3196,(R Z5038 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5112 u90 90) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z6350 u88 88),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u44 Z2265 44),Z7582,(R u44 Z2265 44),(R u44 Z2265 44)⟩,Z3225⟩,⟨⟨(R u79 Z343 79),(R (R Z5463 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1388,(R Z6707 u52 52),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7842,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3464⟩,⟨⟨Z618,(R (R Z5726 u32 32) u96 96),Z618,Z618⟩,⟨(R Z1812 u100 100),(R (R Z6881 u4 4) u52 52),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u113 Z2744 113),Z3823⟩,⟨⟨(R u79 Z754 79),(R (R Z5974 u4 4) u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2125,Z7159,Z2125,Z2125⟩,(R u63 Z3037 63),(R Z4886 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5161 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1176 u88 88),Z6402,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2344,(R (R Z7657 u35 35) u52 52),Z2344,Z2344⟩,(R u127 Z3252 127)⟩,⟨⟨Z397,(R (R (R Z5541 u32 32) u90 90) u96 96),Z397,Z397⟩,⟨Z1429,(R (R Z6745 u4 4) u52 52),Z1429,Z1429⟩,(R u113 Z2526 113),Z3569⟩,⟨⟨Z689,(R (R (R Z5744 u32 32) u96 96) u120 120),Z689,Z689⟩,⟨(R Z1918 u102 102),Z6974,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z2846 127),Z3874⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z6022 u4 4),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u44 (R u34 Z2147 34) 44),(R Z7431 u52 52),(R u44 (R u34 Z2147 34) 44),(R u44 (R u34 Z2147 34) 44)⟩,Z3106,(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5234 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1280,(R Z6507 u40 40),Z1280,Z1280⟩,⟨Z2361,(R (R Z7698 u35 35) u40 40),Z2361,Z2361⟩,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5603 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1491,(R (R Z6809 u4 4) u35 35),Z1491,Z1491⟩,(R u113 Z2572 113),Z3639⟩,⟨⟨Z710,(R (R Z5799 u102 102) u120 120),Z710,Z710⟩,⟨(R (R Z1998 u35 35) u40 40),(R (R Z7019 u40 40) u52 52),(R (R Z1998 u35 35) u40 40),(R (R Z1998 u35 35) u40 40)⟩,(R u113 Z2940 113),(R (R Z4524 u32 32) u96 96)⟩,⟨⟨(R Z965 u81 81),Z6098,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2187 u98 98),(R (R Z7509 u52 52) u88 88),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u127 Z3152 127),(R (R (R Z5007 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u86 Z276 86),(R Z5418 u90 90),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1309 u18 18),Z6615,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2384,Z7732,Z2384,Z2384⟩,Z3418⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5659 u32 32) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6837 u4 4),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R Z2695 u120 120),Z3738⟩,⟨⟨(R u15 Z731 15),Z5839,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z7095,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,Z2990,(R (R Z4802 u32 32) u96 96)⟩,⟨⟨(R u82 Z1012 82),Z6162,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z7544 u88 88),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3201,(R Z5043 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5054 u76 76) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1048 u22 22),Z6290,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2252 44),(R Z7553 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3213⟩,⟨⟨(R Z295 u102 102),(R (R Z5432 u32 32) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1343,(R Z6639 u40 40),Z1343,Z1343⟩,⟨(R Z2395 u102 102),(R Z7801 u40 40),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3436⟩,⟨⟨(R u15 Z519 15),(R Z5676 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6854 u4 4) u35 35),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2700,Z3756⟩,⟨⟨(R u15 Z741 15),Z5853,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2083,Z7114,Z2083,Z2083⟩,Z3003,(R (R (R Z4850 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5139 u32 32) u96 96) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z6370 u88 88),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2326,(R Z7614 u40 40),Z2326,Z2326⟩,(R u63 Z3232 63)⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R (R Z5518 u90 90) u120 120),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨Z1394,(R (R Z6724 u4 4) u40 40),Z1394,Z1394⟩,Z2494,Z3514⟩,⟨⟨(R u79 Z646 79),(R (R Z5733 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1871,Z6893,Z1871,Z1871⟩,(R Z2776 u22 22),Z3831⟩,⟨⟨(R u15 Z762 15),(R Z5986 u4 4),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2134,Z7169,Z2134,Z2134⟩,(R u127 Z3056 127),(R (R Z4912 u76 76) u102 102)⟩⟩,⟨⟨⟨Z173,(R Z5175 u120 120),Z173,Z173⟩,⟨Z1188,(R Z6423 u40 40),Z1188,Z1188⟩,⟨Z2350,Z7666,Z2350,Z2350⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z405 u88 88),(R Z5566 u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1447,(R (R Z6786 u4 4) u40 40),Z1447,Z1447⟩,(R u113 Z2532 113),Z3579⟩,⟨⟨Z694,(R (R Z5749 u32 32) u96 96),Z694,Z694⟩,⟨(R u34 Z1929 34),Z6984,(R u34 Z1929 34),(R u34 Z1929 34)⟩,(R Z2855 u120 120),Z3880⟩,⟨⟨Z922,Z6042,Z922,Z922⟩,⟨(R u44 Z2152 44),(R (R Z7494 u40 40) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R Z3118 u108 108),(R (R (R Z4976 u76 76) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5261 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1287 u81 81),Z6526,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2366,(R Z7709 u52 52),Z2366,Z2366⟩,Z3372⟩,⟨⟨Z472,(R Z5619 u102 102),Z472,Z472⟩,⟨Z1497,(R (R Z6820 u4 4) u35 35),Z1497,Z1497⟩,(R u113 Z2623 113),Z3672⟩,⟨⟨Z716,(R Z5807 u102 102),Z716,Z716⟩,⟨Z2007,(R Z7034 u52 52),Z2007,Z2007⟩,(R u113 Z2953 113),(R (R (R Z4544 u32 32) u96 96) u120 120)⟩,⟨⟨Z975,Z6118,Z975,Z975⟩,⟨Z2231,(R (R Z7515 u40 40) u88 88),Z2231,Z2231⟩,(R u127 Z3164 127),(R (R Z5022 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5064 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1057 86),Z6302,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R (R Z7564 u52 52) u88 88),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3217⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5455 u32 32) u96 96) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,(R Z6663 u52 52),Z1366,Z1366⟩,⟨(R Z2399 u102 102),Z7817,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3454⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5719 u32 32) u96 96) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6861 u4 4),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2727 113),Z3761⟩,⟨⟨(R u79 Z745 79),Z5864,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2110,(R Z7125 u52 52),Z2110,Z2110⟩,(R Z3013 u90 90),(R (R Z4854 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5144 u32 32) u96 96),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1129,(R Z6378 u88 88),Z1129,Z1129⟩,⟨Z2330,(R Z7636 u40 40),Z2330,Z2330⟩,(R u63 Z3239 63)⟩,⟨⟨(R (R Z379 u4 4) u40 40),(R (R (R Z5534 u32 32) u90 90) u96 96),(R (R Z379 u4 4) u40 40),(R (R Z379 u4 4) u40 40)⟩,⟨Z1402,(R (R Z6734 u4 4) u88 88),Z1402,Z1402⟩,(R Z2503 u108 108),Z3524⟩,⟨⟨(R u79 Z657 79),(R (R Z5737 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1894 u33 33),(R Z6948 u88 88),(R Z1894 u33 33),(R Z1894 u33 33)⟩,(R u86 Z2788 86),Z3848⟩,⟨⟨(R u79 Z786 79),(R Z5999 u4 4),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u44 Z2139 44),(R Z7399 u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u127 Z3063 127),(R (R (R Z4926 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5183,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1235,(R Z6466 u40 40),Z1235,Z1235⟩,⟨Z2354,(R Z7671 u40 40),Z2354,Z2354⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z434 65),(R Z5580 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1469,(R (R (R Z6797 u4 4) u35 35) u88 88),Z1469,Z1469⟩,(R u113 (R Z2540 u81 81) 113),Z3595⟩,⟨⟨Z702,(R Z5789 u102 102),Z702,Z702⟩,⟨Z1933,(R (R Z7006 u35 35) u52 52),Z1933,Z1933⟩,(R (R Z2882 u40 40) u52 52),(R (R Z4008 u32 32) u96 96)⟩,⟨⟨Z950,Z6058,Z950,Z950⟩,⟨Z2168,(R Z7500 u88 88),Z2168,Z2168⟩,(R Z3122 u108 108),(R Z4990 u76 76)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5265 u32 32) u96 96) u120 120),Z247,Z247⟩,⟨Z1294,(R Z6579 u35 35),Z1294,Z1294⟩,⟨Z2370,(R (R Z7715 u40 40) u52 52),Z2370,Z2370⟩,Z3393⟩,⟨⟨Z483,(R Z5650 u120 120),Z483,Z483⟩,⟨Z1507,(R (R Z6826 u4 4) u52 52),Z1507,Z1507⟩,(R u113 Z2634 113),Z3686⟩,⟨⟨Z720,(R Z5813 u102 102),Z720,Z720⟩,⟨Z2015,(R Z7084 u88 88),Z2015,Z2015⟩,Z2961,(R (R Z4737 u76 76) u90 90)⟩,⟨⟨(R u82 Z999 82),Z6126,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2238 u108 108),(R Z7520 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3177,(R (R Z5027 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5106 u90 90) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1069,(R Z6338 u52 52),Z1069,Z1069⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z7571 u40 40),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3222⟩,⟨⟨(R u79 Z335 79),(R (R Z5460 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1375,Z6695,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7830 u40 40) u52 52),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3460⟩,⟨⟨(R u44 Z569 44),(R (R (R Z5723 u32 32) u96 96) u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1809,(R (R Z6868 u4 4) u40 40),Z1809,Z1809⟩,(R u113 Z2738 113),Z3810⟩,⟨⟨(R u79 Z750 79),(R Z5955 u4 4),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2116,Z7148,Z2116,Z2116⟩,(R Z3017 u90 90),(R (R Z4858 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5158 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R (R Z6391 u52 52) u88 88),Z1167,Z1167⟩,⟨Z2340,Z7641,Z2340,Z2340⟩,(R u127 Z3248 127)⟩,⟨⟨Z390,(R (R (R Z5538 u32 32) u90 90) u96 96),Z390,Z390⟩,⟨Z1409,(R (R Z6739 u4 4) u35 35),Z1409,Z1409⟩,(R u49 Z2514 49),Z3563⟩,⟨⟨Z669,(R (R Z5741 u32 32) u96 96),Z669,Z669⟩,⟨Z1912,(R Z6957 u88 88),Z1912,Z1912⟩,(R u63 Z2814 63),Z3863⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6018 u4 4) u52 52),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u34 Z2144 34),(R (R Z7408 u52 52) u88 88),(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R Z3093 u52 52),(R (R Z4952 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5211 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,Z6486,Z1273,Z1273⟩,⟨Z2358,Z7684,Z2358,Z2358⟩,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5599 u32 32) u96 96) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1479,(R (R Z6804 u4 4) u88 88),Z1479,Z1479⟩,(R u113 Z2568 113),Z3632⟩,⟨⟨Z706,(R Z5796 u102 102),Z706,Z706⟩,⟨(R u34 Z1943 34),Z7014,(R u34 Z1943 34),(R u34 Z1943 34)⟩,(R u49 Z2920 49),(R (R (R Z4380 u32 32) u90 90) u96 96)⟩,⟨⟨Z961,(R Z6090 u52 52),Z961,Z961⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R Z7505 u40 40) u88 88),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,(R u63 Z3128 63),(R (R (R Z5004 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z5281 u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1301,(R (R Z6592 u35 35) u52 52),Z1301,Z1301⟩,⟨Z2378,Z7728,Z2378,Z2378⟩,Z3399⟩,⟨⟨Z503,(R (R Z5656 u32 32) u96 96),Z503,Z503⟩,⟨(R u86 Z1535 86),(R (R Z6832 u4 4) u40 40),(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2682,Z3732⟩,⟨⟨(R u15 Z726 15),Z5824,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2028,(R (R Z7092 u52 52) u88 88),Z2028,Z2028⟩,Z2981,(R (R Z4757 u32 32) u96 96)⟩,⟨⟨Z1006,Z6155,Z1006,Z1006⟩,⟨(R u44 (R u36 Z2244 36) 44),(R (R Z7539 u40 40) u88 88),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3197,(R (R Z5039 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z5114 u90 90),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z6354 u88 88),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2295,Z7584,Z2295,Z2295⟩,Z3226⟩,⟨⟨(R u79 Z344 79),Z5508,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1389,Z6710,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7849 u52 52),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3465⟩,⟨⟨(R u15 Z621 15),(R (R Z5728 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1813 u100 100),(R (R Z6882 u4 4) u52 52),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u113 Z2745 113),Z3826⟩,⟨⟨(R u79 Z757 79),(R (R Z5975 u4 4) u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2128,Z7161,Z2128,Z2128⟩,(R u127 Z3045 127),Z4888⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5164 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1177 u88 88),Z6403,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2345,(R Z7659 u35 35),Z2345,Z2345⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z400 u88 88),(R (R Z5552 u90 90) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6747 u4 4),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u113 Z2527 113),Z3572⟩,⟨⟨Z690,(R (R Z5745 u32 32) u96 96),Z690,Z690⟩,⟨(R Z1919 u102 102),(R Z6975 u40 40),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z2847 127),Z3875⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R Z6023 u4 4),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u44 Z2148 44),Z7464,(R u44 Z2148 44),(R u44 Z2148 44)⟩,Z3108,(R (R (R Z4970 u76 76) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5236 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6518,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2362,(R (R Z7702 u35 35) u52 52),Z2362,Z2362⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u65 Z452 65),(R (R Z5604 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1492,(R (R Z6811 u4 4) u40 40),Z1492,Z1492⟩,(R u113 (R u82 Z2574 82) 113),Z3641⟩,⟨⟨Z711,(R Z5800 u102 102),Z711,Z711⟩,⟨(R Z2001 u40 40),(R Z7020 u40 40),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u113 Z2943 113),(R (R Z4528 u32 32) u96 96)⟩,⟨⟨(R Z966 u81 81),Z6106,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z7510 u88 88),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,(R u127 Z3153 127),(R (R (R Z5008 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u86 Z281 86),(R Z5419 u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1310 u18 18),(R Z6618 u52 52),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2386,(R (R (R Z7779 u35 35) u40 40) u52 52),Z2386,Z2386⟩,Z3420⟩,⟨⟨(R Z510 u90 90),(R (R (R Z5660 u32 32) u96 96) u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6838 u4 4),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z2696 u100 100) u120 120),Z3739⟩,⟨⟨(R u15 Z732 15),Z5843,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z7096,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,Z2992,(R (R (R Z4815 u32 32) u90 90) u96 96)⟩,⟨⟨Z1016,Z6166,Z1016,Z1016⟩,⟨(R u44 Z2248 44),(R Z7545 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3208,(R Z5045 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5055 u76 76) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1051 86),(R Z6294 u88 88),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z7556 u88 88),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3214⟩,⟨⟨Z300,(R (R Z5443 u32 32) u96 96),Z300,Z300⟩,⟨Z1345,(R (R Z6642 u40 40) u52 52),Z1345,Z1345⟩,⟨(R Z2396 u102 102),(R Z7812 u52 52),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3437⟩,⟨⟨(R u15 Z531 15),(R Z5678 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6855 u4 4) u35 35),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2706 49),Z3758⟩,⟨⟨(R u79 Z742 79),Z5855,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2084,(R Z7115 u52 52),Z2084,Z2084⟩,Z3005,(R (R Z4851 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5141 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z6371 u88 88),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2327,(R Z7617 u40 40),Z2327,Z2327⟩,(R u63 Z3234 63)⟩,⟨⟨(R (R Z376 u4 4) u40 40),(R (R (R Z5521 u32 32) u90 90) u96 96),(R (R Z376 u4 4) u40 40),(R (R Z376 u4 4) u40 40)⟩,⟨Z1396,(R Z6727 u4 4),Z1396,Z1396⟩,Z2495,Z3517⟩,⟨⟨(R u79 Z647 79),(R (R Z5734 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1873,Z6897,Z1873,Z1873⟩,(R Z2777 u22 22),Z3832⟩,⟨⟨(R u15 Z763 15),(R Z5987 u4 4),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2135,(R Z7171 u52 52),Z2135,Z2135⟩,(R u127 Z3057 127),(R Z4917 u76 76)⟩⟩,⟨⟨⟨Z179,Z5177,Z179,Z179⟩,⟨Z1189,Z6434,Z1189,Z1189⟩,⟨Z2351,(R Z7667 u40 40),Z2351,Z2351⟩,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z414 1),(R Z5568 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,(R (R Z6790 u4 4) u52 52),Z1452,Z1452⟩,(R u113 Z2534 113),Z3589⟩,⟨⟨Z695,(R (R (R Z5750 u32 32) u96 96) u120 120),Z695,Z695⟩,⟨(R u34 Z1930 34),(R Z6985 u40 40),(R u34 Z1930 34),(R u34 Z1930 34)⟩,Z2863,Z3881⟩,⟨⟨Z943,(R Z6046 u88 88),Z943,Z943⟩,⟨(R u34 Z2153 34),(R Z7495 u88 88),(R u34 Z2153 34),(R u34 Z2153 34)⟩,Z3119,(R (R (R Z4980 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5262 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1289,Z6530,Z1289,Z1289⟩,⟨Z2367,Z7710,Z2367,Z2367⟩,Z3378⟩,⟨⟨Z475,(R Z5620 u102 102),Z475,Z475⟩,⟨Z1499,(R Z6821 u4 4),Z1499,Z1499⟩,(R u113 Z2624 113),Z3680⟩,⟨⟨Z717,(R (R Z5808 u102 102) u120 120),Z717,Z717⟩,⟨Z2009,Z7036,Z2009,Z2009⟩,(R u113 Z2955 113),(R (R Z4548 u32 32) u96 96)⟩,⟨⟨(R (R (R Z993 u4 4) u18 18) u52 52),Z6119,(R (R (R Z993 u4 4) u18 18) u52 52),(R (R (R Z993 u4 4) u18 18) u52 52)⟩,⟨Z2235,(R Z7516 u88 88),Z2235,Z2235⟩,(R u127 Z3165 127),(R (R Z5023 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5088 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1058 86),Z6306,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R (R Z7565 u52 52) u88 88),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3219⟩,⟨⟨(R u79 Z328 79),(R (R Z5457 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1369,Z6667,Z1369,Z1369⟩,⟨(R Z2400 u102 102),(R Z7819 u40 40),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3455⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5720 u32 32) u96 96) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 (R u34 Z1723 34) 36),(R (R Z6865 u4 4) u40 40),(R u36 (R u34 Z1723 34) 36),(R u36 (R u34 Z1723 34) 36)⟩,(R u113 Z2731 113),Z3762⟩,⟨⟨(R u79 Z747 79),Z5865,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2112,Z7127,Z2112,Z2112⟩,(R Z3014 u90 90),(R (R Z4855 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z5145 u32 32) u96 96) u120 120),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1130,(R Z6386 u88 88),Z1130,Z1130⟩,⟨Z2331,Z7637,Z2331,Z2331⟩,(R u63 Z3241 63)⟩,⟨⟨Z380,(R (R (R Z5535 u32 32) u90 90) u96 96),Z380,Z380⟩,⟨Z1403,(R Z6735 u4 4),Z1403,Z1403⟩,Z2504,Z3536⟩,⟨⟨(R u79 Z658 79),(R (R Z5738 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1896 u33 33),(R Z6951 u88 88),(R Z1896 u33 33),(R Z1896 u33 33)⟩,(R u86 Z2797 86),Z3854⟩,⟨⟨(R u79 Z788 79),(R (R Z6003 u4 4) u40 40),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u44 Z2140 44),(R Z7403 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3068,(R (R Z4928 u76 76) u102 102)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5186,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1236,Z6478,Z1236,Z1236⟩,⟨Z2355,(R Z7672 u40 40),Z2355,Z2355⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z437 65),(R Z5583 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,(R (R (R Z6799 u4 4) u40 40) u88 88),Z1470,Z1470⟩,(R u49 Z2546 49),Z3596⟩,⟨⟨Z703,(R Z5790 u102 102),Z703,Z703⟩,⟨Z1934,(R Z7009 u40 40),Z1934,Z1934⟩,(R Z2883 u40 40),(R (R (R Z4080 u32 32) u76 76) u96 96)⟩,⟨⟨Z951,(R Z6067 u35 35),Z951,Z951⟩,⟨Z2169,(R Z7501 u88 88),Z2169,Z2169⟩,(R Z3123 u108 108),(R (R (R Z4991 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z262,(R (R Z5266 u32 32) u96 96),Z262,Z262⟩,⟨Z1295,(R Z6587 u35 35),Z1295,Z1295⟩,⟨Z2371,(R Z7716 u40 40),Z2371,Z2371⟩,Z3394⟩,⟨⟨Z484,Z5652,Z484,Z484⟩,⟨Z1510,(R Z6827 u4 4),Z1510,Z1510⟩,(R u113 Z2635 113),Z3688⟩,⟨⟨Z721,(R Z5816 u102 102),Z721,Z721⟩,⟨Z2016,(R Z7087 u88 88),Z2016,Z2016⟩,Z2965,(R (R (R Z4740 u32 32) u76 76) u96 96)⟩,⟨⟨(R u82 Z1000 82),(R Z6135 u35 35),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2240 u108 108),(R Z7521 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3194,(R (R Z5028 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5110 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1075 u81 81),Z6342,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u44 Z2261 44),Z7577,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3223⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5461 u32 32) u96 96) u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1381,(R Z6702 u52 52),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7831 u40 40) u52 52),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3462⟩,⟨⟨(R u44 Z581 44),(R (R (R Z5724 u32 32) u96 96) u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1810,(R (R Z6878 u4 4) u52 52),Z1810,Z1810⟩,(R u113 Z2739 113),Z3813⟩,⟨⟨(R u79 Z751 79),(R Z5959 u4 4),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2119,Z7150,Z2119,Z2119⟩,(R u63 Z3024 63),(R Z4869 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5159 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1168,(R Z6394 u88 88),Z1168,Z1168⟩,⟨Z2342,Z7642,Z2342,Z2342⟩,(R u127 Z3249 127)⟩,⟨⟨Z392,(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120),Z392,Z392⟩,⟨Z1410,(R (R Z6741 u4 4) u40 40),Z1410,Z1410⟩,(R u49 Z2518 49),Z3564⟩,⟨⟨Z671,(R (R Z5742 u32 32) u96 96),Z671,Z671⟩,⟨Z1913,(R Z6968 u52 52),Z1913,Z1913⟩,(R u63 Z2815 63),Z3866⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6019 u4 4) u52 52),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u34 Z2145 34),(R Z7410 u88 88),(R u34 Z2145 34),(R u34 Z2145 34)⟩,Z3099,(R (R (R Z4955 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5222 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1274,Z6490,Z1274,Z1274⟩,⟨Z2359,(R Z7685 u52 52),Z2359,Z2359⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5600 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,(R (R Z6805 u4 4) u88 88),Z1480,Z1480⟩,(R u113 Z2569 113),Z3635⟩,⟨⟨Z708,(R Z5797 u102 102),Z708,Z708⟩,⟨(R Z1948 u40 40),Z7015,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u49 Z2921 49),(R (R Z4472 u32 32) u96 96)⟩,⟨⟨Z962,(R Z6091 u52 52),Z962,Z962⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z7506 u88 88),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,(R u63 Z3140 63),(R (R (R Z5005 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z273 u22 22),(R Z5284 u102 102),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1304,(R Z6595 u35 35),Z1304,Z1304⟩,⟨Z2380,(R Z7730 u52 52),Z2380,Z2380⟩,Z3412⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5657 u32 32) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1536,(R Z6835 u4 4),Z1536,Z1536⟩,Z2688,Z3733⟩,⟨⟨(R u15 Z728 15),Z5828,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2029,(R Z7093 u88 88),Z2029,Z2029⟩,Z2984,Z4761⟩,⟨⟨(R u82 Z1010 82),(R Z6158 u52 52),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u44 Z2245 44),(R Z7542 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3198,(R Z5040 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5116 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1110 86),(R Z6358 u88 88),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2300,(R Z7585 u52 52),Z2300,Z2300⟩,Z3227⟩,⟨⟨(R u79 Z346 79),(R Z5509 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1390,(R Z6713 u4 4),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7852 u52 52),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3467⟩,⟨⟨(R u15 Z622 15),(R (R Z5730 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1814 u100 100),(R Z6883 u4 4),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2750,Z3827⟩,⟨⟨Z758,(R Z5978 u4 4),Z758,Z758⟩,⟨Z2130,Z7162,Z2130,Z2130⟩,(R u127 Z3049 127),Z4903⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5168,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1179 u88 88),Z6406,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2347,(R Z7660 u40 40),Z2347,Z2347⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z402 u88 88),(R (R Z5554 u90 90) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6768 u4 4),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u113 Z2528 113),Z3574⟩,⟨⟨Z691,(R (R Z5746 u32 32) u96 96),Z691,Z691⟩,⟨(R Z1920 u102 102),Z6978,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z2849 127),Z3877⟩,⟨⟨(R u86 (R u82 Z909 82) 86),(R Z6026 u4 4),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u44 Z2149 44),(R Z7470 u40 40),(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3110,(R (R Z4972 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5247 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6519,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2363,(R Z7703 u35 35),Z2363,Z2363⟩,Z3326⟩,⟨⟨Z455,(R (R (R Z5605 u32 32) u96 96) u120 120),Z455,Z455⟩,⟨Z1494,(R (R Z6815 u4 4) u52 52),Z1494,Z1494⟩,(R u113 (R u82 Z2576 82) 113),Z3661⟩,⟨⟨Z712,(R Z5801 u102 102),Z712,Z712⟩,⟨(R (R Z2002 u35 35) u40 40),Z7026,(R (R Z2002 u35 35) u40 40),(R (R Z2002 u35 35) u40 40)⟩,(R u113 Z2946 113),(R (R Z4532 u32 32) u96 96)⟩,⟨⟨(R Z967 u81 81),Z6110,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2189,(R Z7511 u88 88),Z2189,Z2189⟩,(R u127 Z3154 127),(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u86 Z285 86),(R (R (R Z5420 u32 32) u90 90) u96 96),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1311,(R Z6619 u52 52),Z1311,Z1311⟩,⟨Z2387,(R Z7792 u35 35),Z2387,Z2387⟩,Z3432⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5661 u32 32) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6848 u4 4) u35 35),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2697 u100 100),Z3742⟩,⟨⟨(R u15 Z734 15),Z5846,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z2080 u102 102) u120 120),Z7107,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z2994,(R Z4819 u90 90)⟩,⟨⟨(R Z1021 u88 88),Z6242,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u44 Z2249 44),(R (R (R Z7549 u40 40) u52 52) u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3209,(R Z5047 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28958 ok28958)
