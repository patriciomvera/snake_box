import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s18929 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1135002771930857496) (lf 155659) (lf 155659)) (node (lf 96218744414351) (lf 1004393986301149204) (lf 96218744414351) (lf 96218744414351)) (node (lf 117112149942421) (lf 8707746006181656166450) (lf 117112149942421) (lf 117112149942421)) (lf 1056879)) (node (node (lf 85771571798154) (lf 8855193845887406506012) (lf 85771571798154) (lf 85771571798154)) (node (lf 31339638497305) (lf 1062972122370768988) (lf 31339638497305) (lf 31339638497305)) (lf 68725718491165) (lf 3350935)) (node (node (lf 14429642899) (lf 8855401021365870575662) (lf 14429642899) (lf 14429642899)) (node (lf 1630279) (lf 828739301008605196) (lf 1630279) (lf 1630279)) (lf 8389533805) (lf 3539327)) (node (node (lf 4362346521) (lf 116554675683404) (lf 4362346521) (lf 4362346521)) (node (lf 8781650092566125297806) (lf 801731996492890150) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104933028069) (lf 819734302119346192))) (node (node (node (lf 10000343173) (lf 1116992771199516696) (lf 10000343173) (lf 10000343173)) (node (lf 7583703081) (lf 1004410480452206634) (lf 7583703081) (lf 7583703081)) (node (lf 135804116066455) (lf 7674737355146901635140) (lf 135804116066455) (lf 135804116066455)) (lf 8658067569)) (node (node (lf 26939175854089) (lf 7084333443002902364200) (lf 26939175854089) (lf 26939175854089)) (node (lf 1531963) (lf 9002677715489687502856) (lf 1531963) (lf 1531963)) (lf 1827023) (lf 3359055)) (node (node (lf 12550643867) (lf 105558217064500) (lf 12550643867) (lf 12550643867)) (node (lf 581641) (lf 8707691942095406694412) (lf 581641) (lf 581641)) (lf 16175194347) (lf 79168327057424)) (node (node (lf 30239724216359) (lf 1135043453861691468) (lf 30239724216359) (lf 30239724216359)) (node (lf 62128917192781) (lf 8707691958588081111082) (lf 62128917192781) (lf 62128917192781)) (lf 16712130775) (lf 1080943082922934288))) (node (node (node (lf 11208417415) (lf 116553870311448) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 122607492726834) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510256153) (lf 8117504252211544850506) (lf 6510256153) (lf 6510256153)) (lf 3391773)) (node (node (lf 1204243) (lf 9150666016837537234984) (lf 1204243) (lf 1204243)) (node (lf 16913006778) (lf 945830694041813000) (lf 16913006778) (lf 16913006778)) (lf 7852564549) (lf 3514795)) (node (node (lf 10805813397) (lf 8855301946572114755638) (lf 10805813397) (lf 10805813397)) (node (lf 1053955576127045770) (lf 1062926485121990668) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 111225898279994892218925104) (lf 7822122127965194256400)) (node (node (lf 57728185999369) (lf 1117012562409160794) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410953392339) (lf 891813885987192880) (lf 120410953392339) (lf 120410953392339)) (lf 136905708437688) (lf 756690501989793816))) (node (node (node (lf 13624254603) (lf 1080980466318344216) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651826838) (lf 1004413780866187334) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9224371956382669815962) (lf 3440943)) (node (node (lf 46731190542357) (lf 7600923345159537033262) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526433) (lf 936823496263729160) (lf 12953526433) (lf 12953526433)) (lf 8121098345) (lf 3408249)) (node (node (lf 1319055) (lf 927847082797678656) (lf 1319055) (lf 1319055)) (node (lf 59929625501773) (lf 7231952420594004721684) (lf 59929625501773) (lf 59929625501773)) (lf 16577880243) (lf 7084333429808762830864)) (node (node (lf 128654538793098) (lf 1099000913752653832) (lf 128654538793098) (lf 128654538793098)) (node (lf 51132995624981) (lf 108858631045168) (lf 51132995624981) (lf 51132995624981)) (lf 68727329366109) (lf 981877083783626776)))) (node (node (node (node (lf 1204357) (lf 116553870114840) (lf 1204357) (lf 1204357)) (node (lf 855780147877691534) (lf 1004410478975811604) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206549) (lf 7748515317645549535288) (lf 134705007206549) (lf 134705007206549)) (lf 115457138689183988937637950)) (node (node (lf 3154255887) (lf 8855220867485170778140) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023593) (lf 1099008066416705644) (lf 66524816023593) (lf 66524816023593)) (lf 139103053717661) (lf 3473729)) (node (node (lf 31337759285257) (lf 9298140893534214635566) (lf 31337759285257) (lf 31337759285257)) (node (lf 963883583311200390) (lf 990868890009862156) (lf 963883583311200390) (lf 963883583311200390)) (lf 139104396091627) (lf 116561319460888)) (node (node (lf 10805813393) (lf 117654187327564) (lf 10805813393) (lf 10805813393)) (node (lf 5436465229) (lf 828755793683021866) (lf 5436465229) (lf 5436465229)) (lf 1135043461982863588) (lf 837748700628860944))) (node (node (node (lf 1155205) (lf 102261024309272) (lf 1155205) (lf 1155205)) (node (lf 1466419) (lf 105015708942384) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 8117477227315245695044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658034753)) (node (node (lf 114908697059469) (lf 9150368779262130241576) (lf 114908697059469) (lf 114908697059469)) (node (lf 11585104751532957843482) (lf 6567806576947399835656) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1892581) (lf 3162451)) (node (node (lf 12550627467) (lf 1116998268757737524) (lf 12550627467) (lf 12550627467)) (node (lf 5436383241) (lf 8117450174931155845132) (lf 5436383241) (lf 5436383241)) (lf 16040943823) (lf 79169937670160)) (node (node (lf 127005338443943) (lf 1117005965339394126) (lf 127005338443943) (lf 127005338443943)) (node (lf 6510223377) (lf 882798992432857130) (lf 6510223377) (lf 6510223377)) (lf 16577781975) (lf 9150512881256066826256))) (node (node (node (lf 2751668233) (lf 131948912148504) (lf 2751668233) (lf 2751668233)) (node (lf 93696104730989123407855654) (lf 1099000916973879352) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 991329) (lf 8707854109065387671632) (lf 991329) (lf 991329)) (lf 3522845)) (node (node (lf 10134659219) (lf 954858784151732270) (lf 10134659219) (lf 10134659219)) (node (lf 532543) (lf 7231952413996934955016) (lf 532543) (lf 532543)) (lf 16443547845) (lf 3309923)) (node (node (lf 121506572181645) (lf 9150539923744552026166) (lf 121506572181645) (lf 121506572181645)) (node (lf 51132727140427) (lf 765693303735009300) (lf 51132727140427) (lf 51132727140427)) (lf 132507124990160) (lf 6420223621556246741008)) (node (node (lf 11342766217) (lf 1135039055815114848) (lf 11342766217) (lf 11342766217)) (node (lf 8929206034056162730178) (lf 990893079265738800) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 2056315) (lf 954848888546885656))) (node (node (node (lf 13624369291) (lf 117654187327512) (lf 13624369291) (lf 13624369291)) (node (lf 31339772813353) (lf 122608834904134) (lf 31339772813353) (lf 31339772813353)) (lf 68725987057755) (lf 3195187)) (node (node (lf 117108525670547) (lf 8855301942174068244526) (lf 117108525670547) (lf 117108525670547)) (node (lf 680003) (lf 6124985642184786214924) (lf 680003) (lf 680003)) (lf 7181262891) (lf 3187075)) (node (node (lf 1269903) (lf 9298113881832055013440) (lf 1269903) (lf 1269903)) (node (lf 51132458639373) (lf 7748515297854340235284) (lf 51132458639373) (lf 51132458639373)) (lf 9224480056519836713138) (lf 8855220860888101011472)) (node (node (lf 7315218445) (lf 1004396184787566604) (lf 7315218445) (lf 7315218445)) (node (lf 6241820741) (lf 945870276460675120) (lf 6241820741) (lf 6241820741)) (lf 14020102025498824900700) (lf 1134999473395925016)))) (node (node (node (node (lf 1204363) (lf 131948911951896) (lf 1204363) (lf 1204363)) (node (lf 3288719401) (lf 1004423673115541524) (lf 3288719401) (lf 3288719401)) (node (lf 9003002017000365523092) (lf 7674737348549831868472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056383)) (node (node (lf 9731956871) (lf 8855301932278463594524) (lf 9731956871) (lf 9731956871)) (node (lf 136902151184567) (lf 7305541231908302716936) (lf 136902151184567) (lf 136902151184567)) (lf 138553297944732) (lf 3178821)) (node (node (lf 84626873552489231146975240) (lf 9150666020136072118318) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 5436399685) (lf 6789203536828359393292) (lf 5436399685) (lf 5436399685)) (lf 131957302051044) (lf 107214061436974)) (node (node (lf 352291) (lf 1080983764853276748) (lf 352291) (lf 352291)) (node (lf 6510223439) (lf 7674647268860702900266) (lf 6510223439) (lf 6510223439)) (lf 1135043461982748884) (lf 864770298393133072))) (node (node (node (lf 1613957) (lf 927847081589604376) (lf 1613957) (lf 1613957)) (node (lf 133603213631667) (lf 122609103093808) (lf 133603213631667) (lf 133603213631667)) (node (lf 794711) (lf 936856481612562500) (lf 794711) (lf 794711)) (lf 3285391)) (node (node (lf 114909770817677) (lf 9150404808059149271080) (lf 114909770817677) (lf 114909770817677)) (node (lf 12550758555) (lf 7674611221371986198536) (lf 12550758555) (lf 12550758555)) (lf 1925351) (lf 3391835)) (node (node (lf 51129237020685) (lf 113256140750900) (lf 51129237020685) (lf 51129237020685)) (node (lf 860241) (lf 891789699013197836) (lf 860241) (lf 860241)) (lf 16040714415) (lf 79171279847440)) (node (node (lf 1035927981531660455) (lf 1117009263874277460) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16107839694) (lf 1062942977796407338) (lf 16107839694) (lf 16107839694)) (lf 2039929) (lf 9298113855443775946768))) (node (node (node (lf 79174032212100) (lf 963883575726948376) (lf 79174032212100) (lf 79174032212100)) (node (lf 135802102669491) (lf 1004417079266902084) (lf 135802102669491) (lf 135802102669491)) (lf 51133398278219) (lf 3211559)) (node (node (lf 12013723795) (lf 819750796135940142) (lf 12013723795) (lf 12013723795)) (node (lf 1581247) (lf 7674728314962298044424) (lf 1581247) (lf 1581247)) (lf 7047274535) (lf 3441009)) (node (node (lf 270363) (lf 1080966172667117626) (lf 270363) (lf 270363)) (node (lf 59928551710789) (lf 882786895388868628) (lf 59928551710789) (lf 59928551710789)) (lf 7852679251) (lf 756683907336044560)) (node (node (lf 1400875) (lf 1004384089891045384) (lf 1400875) (lf 1400875)) (node (lf 8929206034056095482002) (lf 891820483057057840) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16980599027) (lf 1116978477548142616))) (node (node (node (lf 1946296333) (lf 1117012562409111576) (lf 1946296333) (lf 1946296333)) (node (lf 35737953558553) (lf 1004423677142073424) (lf 35737953558553) (lf 35737953558553)) (lf 68725718605853) (lf 3408183)) (node (node (lf 116558232961156) (lf 1080959575597350958) (lf 116558232961156) (lf 116558232961156)) (node (lf 1728707) (lf 7231790286609372577804) (lf 1728707) (lf 1728707)) (lf 15906726059) (lf 3416479)) (node (node (lf 1826967) (lf 1135012667535917120) (lf 1826967) (lf 1826967)) (node (lf 100344827939109294114897932) (lf 936830093333495828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 66528305913909) (lf 864770297587728400)) (node (node (lf 164933992316940) (lf 1004411577950584844) (lf 164933992316940) (lf 164933992316940)) (node (lf 7852433429) (lf 1098992666072973360) (lf 7852433429) (lf 7852433429)) (lf 16980599021) (lf 864786790262095896)))) (node (node (node (node (lf 1089541) (lf 100060658843672) (lf 1089541) (lf 1089541)) (node (lf 62125695688745) (lf 105014500917286) (lf 62125695688745) (lf 62125695688745)) (node (lf 7986667591) (lf 8707800052675719594040) (lf 7986667591) (lf 7986667591)) (lf 1958111)) (node (node (lf 11745222791) (lf 8043735265026314502172) (lf 11745222791) (lf 11745222791)) (node (lf 136352328261814) (lf 666607514862911496) (lf 136352328261814) (lf 136352328261814)) (lf 778327) (lf 3244363)) (node (node (lf 3959644179) (lf 954863182198259764) (lf 3959644179) (lf 3959644179)) (node (lf 663623) (lf 7453313345080875483148) (lf 663623) (lf 663623)) (lf 1957999) (lf 136352529055840)) (node (node (lf 1867944) (lf 136347495694412) (lf 1867944) (lf 1867944)) (node (lf 62127843434513) (lf 7231952432688632627242) (lf 62127843434513) (lf 62127843434513)) (lf 7986798647) (lf 8855301925681393827856))) (node (node (node (lf 11208302727) (lf 1080969471201902616) (lf 11208302727) (lf 11208302727)) (node (lf 133053122240658) (lf 12818645040) (lf 133053122240658) (lf 133053122240658)) (node (lf 712729) (lf 8707854102468317904964) (lf 712729) (lf 712729)) (lf 3293461)) (node (node (lf 936828446616682632) (lf 954855486422417448) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16980123835) (lf 828737101985349640) (lf 16980123835) (lf 16980123835)) (lf 7315726437) (lf 3408225)) (node (node (lf 10478164980977407000588) (lf 131948912312372) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 50033081294923) (lf 9002920912068589207564) (lf 50033081294923) (lf 50033081294923)) (lf 62129722499121) (lf 6198808649475800924176)) (node (node (lf 1384489) (lf 981902372954128470) (lf 1384489) (lf 1384489)) (node (lf 131955422773392) (lf 936846584397054000) (lf 131955422773392) (lf 131955422773392)) (lf 8121032761) (lf 1134986279256850448))) (node (node (node (lf 5033271307) (lf 1135020364117164056) (lf 5033271307) (lf 5033271307)) (node (lf 135801968320663) (lf 122608700686404) (lf 135801968320663) (lf 135801968320663)) (lf 121510733439179) (lf 3440941)) (node (node (lf 14161436819) (lf 837765194645454894) (lf 14161436819) (lf 14161436819)) (node (lf 1581121) (lf 9002893888271801679880) (lf 1581121) (lf 1581121)) (lf 16577781959) (lf 3539313)) (node (node (lf 188431) (lf 954868679756578880) (lf 188431) (lf 188431)) (node (lf 59928551710733) (lf 990873288056373268) (lf 59928551710733) (lf 59928551710733)) (lf 16846332147) (lf 9297915697060171284496)) (node (node (lf 102816082649227) (lf 1004413776705437704) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852433491) (lf 107759119401008) (lf 7852433491) (lf 7852433491)) (lf 16846315707) (lf 837761893560287256))) (node (node (node (lf 86321394720907) (lf 138546787385368) (lf 86321394720907) (lf 86321394720907)) (node (lf 66524279136281) (lf 122609640210514) (lf 66524279136281) (lf 66524279136281)) (lf 53332555702301) (lf 3391803)) (node (node (lf 3691192343) (lf 954858784957300782) (lf 3691192343) (lf 3691192343)) (node (lf 116561454579844) (lf 747674507178983436) (lf 116561454579844) (lf 116561454579844)) (lf 16846250155) (lf 3539325)) (node (node (lf 2214830105) (lf 1080977167783411788) (lf 2214830105) (lf 2214830105)) (node (lf 114912858300615) (lf 9003001981259928535060) (lf 114912858300615) (lf 114912858300615)) (lf 112434676543674628493180980) (lf 79171280076816)) (node (node (lf 91277957943850287122169894) (lf 1004423672578670604) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327135043605) (lf 129749620686896) (lf 64327135043605) (lf 64327135043605)) (lf 16980549853) (lf 981880382318559256))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 100059182432280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384971431) (lf 1004396185324437524) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319253) (lf 1062947375842918450) (lf 134704470319253) (lf 134704470319253)) (lf 1007735)) (node (node (lf 85771370446980) (lf 7084333436405832597532) (lf 85771370446980) (lf 85771370446980)) (node (lf 66524279119913) (lf 1099000919389798492) (lf 66524279119913) (lf 66524279119913)) (lf 139103053766869) (lf 3375425)) (node (node (lf 12282159239) (lf 9150548926545760272430) (lf 12282159239) (lf 12282159239)) (node (lf 5839118407) (lf 882782497342357516) (lf 5839118407) (lf 5839118407)) (lf 7584194637) (lf 107212047581200)) (node (node (lf 6509830169) (lf 1080980466318344268) (lf 6509830169) (lf 6509830169)) (node (lf 8781650092566125265038) (lf 882796790993518630) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139104933028053) (lf 819734303461523472))) (node (node (node (lf 1122437) (lf 1135007169977434136) (lf 1122437) (lf 1122437)) (node (lf 4362477585) (lf 1004413778987139114) (lf 4362477585) (lf 4362477585)) (node (lf 1108007568553951430) (lf 891820485338775620) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8658067553)) (node (node (lf 26939175837705) (lf 7822203205952626606120) (lf 26939175837705) (lf 26939175837705)) (node (lf 11584834533905444192282) (lf 747672308155727880) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 106390194929471084095471648) (lf 3408207)) (node (node (lf 14698127515) (lf 954868679756480564) (lf 14698127515) (lf 14698127515)) (node (lf 7047012361) (lf 9002839847275296391180) (lf 7047012361) (lf 7047012361)) (lf 16175194343) (lf 819734300642705424)) (node (node (lf 88859811084653856798556166) (lf 963883576398102606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750395921) (lf 9002839863767970807850) (lf 53331750395921) (lf 53331750395921)) (lf 16712130743) (lf 1116971880478769168))) (node (node (node (lf 13355901063) (lf 117653516156952) (lf 13355901063) (lf 13355901063)) (node (lf 1387172460663054386) (lf 1004423675531460664) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 991317) (lf 8707800062571324244042) (lf 991317) (lf 991317)) (lf 3440925)) (node (node (lf 3422724115) (lf 9298239969427482083368) (lf 3422724115) (lf 3422724115)) (node (lf 138551351525532) (lf 74773770403848) (lf 138551351525532) (lf 138551351525532)) (lf 16443613413) (lf 3162467)) (node (node (lf 10805813389) (lf 9150449851752004452406) (lf 10805813389) (lf 10805813389)) (node (lf 1053962173196812426) (lf 1098955282677825548) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 132507192107217) (lf 702640713149677584)) (node (node (lf 10920724719606218145800) (lf 9298239996915272777818) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 133605092925651) (lf 909828284765110320) (lf 133605092925651) (lf 133605092925651)) (lf 136905708437688) (lf 783712100156669976))) (node (node (node (lf 11476787339) (lf 1117009263874179096) (lf 11476787339) (lf 11476787339)) (node (lf 9076653868811560468630) (lf 1004417079401119814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810525) (lf 3457327)) (node (node (lf 46732801155093) (lf 7822284274044454305838) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115624272032) (lf 8707800026287440527368) (lf 106115624272032) (lf 106115624272032)) (lf 7584161833) (lf 3424633)) (node (node (lf 1564833) (lf 954868680561950784) (lf 1564833) (lf 1564833)) (node (lf 51132727140365) (lf 7748461254658811691028) (lf 51132727140365) (lf 51132727140365)) (lf 16846315731) (lf 783705505100316688)) (node (node (lf 128655344099466) (lf 1004384090159480844) (lf 128655344099466) (lf 128655344099466)) (node (lf 64327135158341) (lf 936859778536783920) (lf 64327135158341) (lf 64327135158341)) (lf 14020102025499227619436) (lf 92365419511832)))) (node (node (node (node (lf 1597573) (lf 117653515960344) (lf 1597573) (lf 1597573)) (node (lf 1071961176664260774) (lf 1004411578487455764) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 882806689014251576) (lf 134704470204565) (lf 134704470204565)) (lf 2056439)) (node (node (lf 5301739535) (lf 9150368772665060474908) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023577) (lf 5460866824533992112136) (lf 66524816023577) (lf 66524816023577)) (lf 138553297944788) (lf 3506497)) (node (node (lf 1677893641) (lf 1080959575597514798) (lf 1677893641) (lf 1677893641)) (node (lf 1035941177349128326) (lf 76972793659404) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 139104396091621) (lf 131954482479128)) (node (node (lf 12953329821) (lf 1117010363385823308) (lf 12953329821) (lf 12953329821)) (node (lf 53331750412365) (lf 93465468076074) (lf 53331750412365) (lf 53331750412365)) (lf 1135043461982863572) (lf 837748701971038224))) (node (node (node (lf 13221601413) (lf 1116994970222805016) (lf 13221601413) (lf 13221601413)) (node (lf 32439284441139) (lf 122607894986800) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510272597) (lf 8707773037675025088580) (lf 6510272597) (lf 6510272597)) (lf 8657969249)) (node (node (lf 114908697059465) (lf 9297942731852075089960) (lf 114908697059465) (lf 114908697059465)) (node (lf 12550824107) (lf 6789167505832317108232) (lf 12550824107) (lf 12550824107)) (lf 1925349) (lf 3227987)) (node (node (lf 14698111115) (lf 116553870311476) (lf 14698111115) (lf 14698111115)) (node (lf 860229) (lf 882782499758440460) (lf 860229) (lf 860229)) (lf 16040943791) (lf 927820693310210064)) (node (node (lf 100617059360903) (lf 9150666037728258162766) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583965201) (lf 891806191687614506) (lf 7583965201) (lf 7583965201)) (lf 16577781943) (lf 9298086833846011674640))) (node (node (node (lf 92918464454791) (lf 136347495530520) (lf 92918464454791) (lf 92918464454791)) (node (lf 93696104730989123407855638) (lf 891820491177246788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794649) (lf 1062963868517335120) (lf 794649) (lf 794649)) (lf 3359007)) (node (node (lf 10403094675) (lf 95663954493486) (lf 10403094675) (lf 10403094675)) (node (lf 516155) (lf 828737105206640648) (lf 516155) (lf 516155)) (lf 2007269) (lf 3244397)) (node (node (lf 14832345237) (lf 1080963973644025910) (lf 14832345237) (lf 14832345237)) (node (lf 59928820162635) (lf 6789167512429386874900) (lf 59928820162635) (lf 59928820162635)) (lf 16175186128) (lf 756683905725431824)) (node (node (lf 101716168335497) (lf 1135043453861691488) (lf 101716168335497) (lf 101716168335497)) (node (lf 8043744303020015894674) (lf 101162049536048) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389615707) (lf 981870486713761816))) (node (node (node (lf 13624500363) (lf 1080981565829988376) (lf 13624500363) (lf 13624500363)) (node (lf 31339772813337) (lf 1004417079669555274) (lf 31339772813337) (lf 31339772813337)) (lf 53332555816989) (lf 3375413)) (node (node (lf 117108525670533) (lf 9150449847353957941294) (lf 117108525670533) (lf 117108525670533)) (node (lf 1614019) (lf 6272559594774731063308) (lf 1614019) (lf 1614019)) (lf 16040960235) (lf 3219847)) (node (node (lf 1564827) (lf 981890278326222912) (lf 1564827) (lf 1564827)) (node (lf 59928551661581) (lf 8117450179329202356244) (lf 59928551661581) (lf 59928551661581)) (lf 2007157) (lf 9150368766067990708240)) (node (node (lf 7315267597) (lf 1004403881369075724) (lf 7315267597) (lf 7315267597)) (node (lf 6241820693) (lf 990906273405468720) (lf 6241820693) (lf 6241820693)) (lf 139105067245805) (lf 95661001654296)))) (node (node (node (node (lf 1597579) (lf 136347495333912) (lf 1597579) (lf 1597579)) (node (lf 4362477615) (lf 122605479460884) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653250196) (lf 891813888269008952) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2023663)) (node (node (lf 11745239183) (lf 954848888547278876) (lf 11745239183) (lf 11745239183)) (node (lf 136901614297257) (lf 7674476113383164837896) (lf 136901614297257) (lf 136901614297257)) (lf 138553297895580) (lf 3260741)) (node (node (lf 1269787) (lf 9298239972726016966702) (lf 1269787) (lf 1269787)) (node (lf 581701) (lf 8117369110137863028748) (lf 581701) (lf 581701)) (lf 138554573168874) (lf 1116999921649516590)) (node (node (lf 417827) (lf 1117012562409111628) (lf 417827) (lf 417827)) (node (lf 7583965263) (lf 801734199140040746) (lf 7583965263) (lf 7583965263)) (lf 2023543) (lf 7600923328666862616592))) (node (node (node (lf 4765048839) (lf 954868679756480536) (lf 4765048839) (lf 4765048839)) (node (lf 133602945163411) (lf 122609505796144) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120967255) (lf 8707800059272789360708) (lf 8120967255) (lf 8120967255)) (lf 3293443)) (node (node (lf 114909770817673) (lf 864783493874843688) (lf 114909770817673) (lf 114909770817673)) (node (lf 16845856939) (lf 765686710423339016) (lf 16845856939) (lf 16845856939)) (lf 1990887) (lf 3490139)) (node (node (lf 10477894764999764770828) (lf 981901273039798324) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7047094281) (lf 7674755338759085572108) (lf 7047094281) (lf 7047094281)) (lf 8855513644349823500462) (lf 1080943082922508304)) (node (node (lf 1035923583082487942) (lf 1135023662652194900) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027440272) (lf 9003074050948594499626) (lf 14027440272) (lf 14027440272)) (lf 8121131113) (lf 9150548910053085855760))) (node (node (node (lf 92368171745412) (lf 113256140750872) (lf 92368171745412) (lf 92368171745412)) (node (lf 101717107859607) (lf 1004418178778546244) (lf 101717107859607) (lf 101717107859607)) (lf 104576584825608357357961242) (lf 3424553)) (node (node (lf 14161207443) (lf 8855256906177794457646) (lf 14161207443) (lf 14161207443)) (node (lf 1564859) (lf 7748515291257270468616) (lf 1564859) (lf 1564859)) (lf 6912794663) (lf 3457393)) (node (node (lf 270359) (lf 927843784262795322) (lf 270359) (lf 270359)) (node (lf 42336231399437) (lf 909808493555744788) (lf 42336231399437) (lf 42336231399437)) (lf 7852679219) (lf 7600815242275805528080)) (node (node (lf 3959808043) (lf 1004400582565707784) (lf 3959808043) (lf 3959808043)) (node (lf 1744981) (lf 909834881834975280) (lf 1744981) (lf 1744981)) (lf 16980599019) (lf 1134992876326060056))) (node (node (node (lf 42333143965709) (lf 1135026961187029016) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524816023607) (lf 122609505992784) (lf 66524816023607) (lf 66524816023607)) (lf 68725987057749) (lf 3424567)) (node (node (lf 954848892909928580) (lf 1116988373153185838) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1613893) (lf 666609717644263436) (lf 1613893) (lf 1613893)) (lf 16040943819) (lf 3441021)) (node (node (lf 1564815) (lf 9150666030031676768320) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929465414) (lf 8707800032884510294036) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 68727329300533) (lf 79169937899536)) (node (node (lf 1433647) (lf 1004413776973873164) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 1098993765584617520) (lf 64327672045637) (lf 64327672045637)) (lf 16980599005) (lf 95662612267032)))) (node (node (node (node (lf 4630618117) (lf 954863182198259736) (lf 4630618117) (lf 4630618117)) (node (lf 62125695688721) (lf 1062954526560845862) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116164807) (lf 9002956965054864048184) (lf 135804116164807) (lf 135804116164807)) (lf 1958079)) (node (node (lf 13892968591) (lf 8855392004271011168284) (lf 13892968591) (lf 13892968591)) (node (lf 136351858475176) (lf 7231790284410349322248) (lf 136351858475176) (lf 136351858475176)) (lf 778319) (lf 3391821)) (node (node (lf 6107389979) (lf 1080963973643681844) (lf 6107389979) (lf 6107389979)) (node (lf 7047094343) (lf 7674674273965792755724) (lf 7047094343) (lf 7047094343)) (lf 7584211023) (lf 702640708586242064)) (node (node (lf 15302197380) (lf 138546787385420) (lf 15302197380) (lf 15302197380)) (node (lf 6510223437) (lf 7674674290458467172394) (lf 6510223437) (lf 6510223437)) (lf 7986667575) (lf 9150449830861283524624))) (node (node (node (lf 13355786375) (lf 1116998268757737496) (lf 13355786375) (lf 13355786375)) (node (lf 133053390676114) (lf 14966128688) (lf 133053390676114) (lf 133053390676114)) (node (lf 8120885273) (lf 9003074065242245660740) (lf 8120885273) (lf 8120885273)) (lf 3326229)) (node (node (lf 936836693155233932) (lf 963862685677174824) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16980074653) (lf 882780298319101960) (lf 16980074653) (lf 16980074653)) (lf 7047258181) (lf 3440993)) (node (node (lf 10478164982626875768844) (lf 136347495694388) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 99740291233316286277107722) (lf 8117504218126684389388) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 62129454063665) (lf 6420169578360718196752)) (node (node (lf 26940786663433) (lf 9150566962934502342742) (lf 26940786663433) (lf 26940786663433)) (node (lf 16107839632) (lf 97863514603568) (lf 16107839632) (lf 16107839632)) (lf 113643749955258445950943288) (lf 9150666003643397701648))) (node (node (node (lf 9597722763) (lf 963886874261880856) (lf 9597722763) (lf 9597722763)) (node (lf 7010591510958326464662) (lf 1062957277017636932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9224371956933029675210) (lf 3457325)) (node (node (lf 7748434236364146507923) (lf 8855274920576303972398) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11806492703664705568800) (lf 7674737322161552801800) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16577781927) (lf 3178869)) (node (node (lf 86441664369572614215221262) (lf 105559559340096) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132727140421) (lf 81370840170516) (lf 51132727140421) (lf 51132727140421)) (lf 16443662547) (lf 783705503489703952)) (node (node (lf 129205167055019) (lf 1004423672310235144) (lf 129205167055019) (lf 129205167055019)) (node (lf 5704933397) (lf 1062957271447273520) (lf 5704933397) (lf 5704933397)) (lf 16846250171) (lf 864783491727163416))) (node (node (node (lf 86321394720901) (lf 1117024657037197336) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737953542185) (lf 1062972121699680338) (lf 35737953542185) (lf 35737953542185)) (lf 68725987057693) (lf 3440955)) (node (node (lf 5838675991) (lf 8855392014166615818286) (lf 5838675991) (lf 5838675991)) (node (lf 125357547602052) (lf 6567806579146423091212) (lf 125357547602052) (lf 125357547602052)) (lf 15772246187) (lf 3359103)) (node (node (lf 2214830097) (lf 1117005965339246668) (lf 2214830097) (lf 2214830097)) (node (lf 131405666967751) (lf 1062930883168501780) (lf 131405666967751) (lf 131405666967751)) (lf 139104933028083) (lf 1080943082922737680)) (node (node (lf 91277957943850287122169870) (lf 122604942589964) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785989) (lf 134148204068912) (lf 121510330785989) (lf 121510330785989)) (lf 16980484317) (lf 95663954444312))))) (node (node (node (node (node (lf 1106053) (lf 105557411659800) (lf 1106053) (lf 1106053)) (node (lf 131403384971407) (lf 122605479002132) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206597) (lf 7305793459875714990136) (lf 134705007206597) (lf 134705007206597)) (lf 1007727)) (node (node (lf 85771571798148) (lf 7822203199355556839452) (lf 85771571798148) (lf 85771571798148)) (node (lf 66524279119897) (lf 129757338239080) (lf 66524279119897) (lf 66524279119897)) (lf 121510733455517) (lf 3408193)) (node (node (lf 14429642887) (lf 981880382721572910) (lf 14429642887) (lf 14429642887)) (node (lf 127008023109831) (lf 909804095509233676) (lf 127008023109831) (lf 127008023109831)) (lf 8389501005) (lf 1116999919636250640)) (node (node (lf 6509830161) (lf 1117009263874179148) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 936839987327270950) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905641205973) (lf 8855256889685120040976))) (node (node (node (lf 13221568645) (lf 102259682131992) (lf 13221568645) (lf 13221568645)) (node (lf 7583834161) (lf 122606955855914) (lf 7583834161) (lf 7583834161)) (node (lf 1108007568553951382) (lf 8707755023276515573828) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658067521)) (node (node (lf 82209907429036952849072140) (lf 783718700582027304) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11585104751532957909034) (lf 8707610875103090622472) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 876645) (lf 3490127)) (node (node (lf 12550627475) (lf 105559559241780) (lf 12550627475) (lf 12550627475)) (node (lf 663621) (lf 7453367388276404027404) (lf 663621) (lf 663621)) (lf 16175194319) (lf 837748699420622864)) (node (node (lf 100617059377319) (lf 9150548944137946316878) (lf 100617059377319) (lf 100617059377319)) (node (lf 62127843418129) (lf 7305793452179133595690) (lf 62127843418129) (lf 62127843418129)) (lf 16577880279) (lf 1134986279256686608))) (node (node (node (lf 13356032135) (lf 119852807847960) (lf 13356032135) (lf 13356032135)) (node (lf 1387172460663054356) (lf 122607895380024) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 696345) (lf 8707854105766852788298) (lf 696345) (lf 696345)) (lf 3473693)) (node (node (lf 5570207763) (lf 819750793317351470) (lf 5570207763) (lf 5570207763)) (node (lf 16912957596) (lf 1062924286098276360) (lf 16912957596) (lf 16912957596)) (lf 15906676933) (lf 3228003)) (node (node (lf 14832378013) (lf 1080963973643862070) (lf 14832378013) (lf 14832378013)) (node (lf 8634058124478159274122) (lf 9003074034455920082956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507124990160) (lf 8855139796094808195088)) (node (node (lf 10920940896786848227336) (lf 9298276025712291807322) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 118211795902611) (lf 936849882931986480) (lf 118211795902611) (lf 118211795902611)) (lf 16712122552) (lf 864776894657298456))) (node (node (node (lf 13624270987) (lf 1135023662652096536) (lf 13624270987) (lf 13624270987)) (node (lf 1515577) (lf 1004423676470984774) (lf 1515577) (lf 1515577)) (lf 53332555817045) (lf 3506479)) (node (node (lf 46732801187861) (lf 8043645202929371578414) (lf 46732801187861) (lf 46732801187861)) (node (lf 565315) (lf 9002956938666584981512) (lf 565315) (lf 565315)) (lf 7315742795) (lf 3449251)) (node (node (lf 1826977) (lf 8855392024062220468288) (lf 1826977) (lf 1826977)) (node (lf 59928820162573) (lf 8707691946493453205524) (lf 59928820162573) (lf 59928820162573)) (lf 16846315699) (lf 7600842263873569800208)) (node (node (lf 3288686605) (lf 860278797688422412) (lf 3288686605) (lf 3288686605)) (node (lf 46734814781461) (lf 990902974870536240) (lf 46734814781461) (lf 46734814781461)) (lf 14020102025499227619420) (lf 1080956277062172696)))) (node (node (node (node (lf 1138823) (lf 119852807651352) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260750) (lf 1004413777510744084) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653364932) (lf 8707746009480191049784) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056431)) (node (node (lf 5301985295) (lf 1080949679992504348) (lf 5301985295) (lf 5301985295)) (node (lf 66524279021593) (lf 630578717843881992) (lf 66524279021593) (lf 66524279021593)) (lf 121510666338460) (lf 3522881)) (node (node (lf 3825410069) (lf 1116988373153349678) (lf 3825410069) (lf 3825410069)) (node (lf 1035945575395639430) (lf 1062926485121531916) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1135039063399416036) (lf 136352529055768)) (node (node (lf 12953329809) (lf 1135024762163740748) (lf 12953329809) (lf 12953329809)) (node (lf 62127843434573) (lf 1098971775351783466) (lf 62127843434573) (lf 62127843434573)) (lf 1117027414004498644) (lf 8855274904083629555728))) (node (node (node (lf 1220741) (lf 1135009369000722456) (lf 1220741) (lf 1220741)) (node (lf 92487031319405306755432466) (lf 107764957872176) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120885333) (lf 9002920942854914785348) (lf 8120885333) (lf 8120885333)) (lf 8657969217)) (node (node (lf 88520417976457) (lf 1080956277062271016) (lf 88520417976457) (lf 88520417976457)) (node (lf 12550824091) (lf 7231889363602151653384) (lf 12550824091) (lf 12550824091)) (lf 1990885) (lf 3277139)) (node (node (lf 14698373275) (lf 6443073588) (lf 14698373275) (lf 14698373275)) (node (lf 565257) (lf 8707745985290935238668) (lf 565257) (lf 565257)) (lf 16040911055) (lf 954842291477086224)) (node (node (lf 127005875364007) (lf 9150548947436481200212) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192721) (lf 8707773023381373927466) (lf 62128917192721) (lf 62128917192721)) (lf 16577650871) (lf 8855391997673941401616))) (node (node (node (lf 92918464454789) (lf 138546787221528) (lf 92918464454789) (lf 92918464454789)) (node (lf 93696104730989123407757334) (lf 1004411581708681284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967193) (lf 1099008059235991656) (lf 8120967193) (lf 8120967193)) (lf 3440927)) (node (node (lf 12013707411) (lf 1080959575597154350) (lf 12013707411) (lf 12013707411)) (node (lf 516151) (lf 8707691939896383438856) (lf 516151) (lf 516151)) (lf 1876165) (lf 3375473)) (node (node (lf 14832345229) (lf 1116992771199860790) (lf 14832345229) (lf 14832345229)) (node (lf 44535388921869) (lf 8707628896098669903892) (lf 44535388921869) (lf 44535388921869)) (lf 16175169744) (lf 6862945479326081286160)) (node (node (lf 12416524425) (lf 9298276037806919712880) (lf 12416524425) (lf 12416524425)) (node (lf 8929188018558074372242) (lf 1062950674377408560) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8389615675) (lf 85768349646872))) (node (node (node (lf 1155085) (lf 1117010363385823256) (lf 1155085) (lf 1155085)) (node (lf 66524279136309) (lf 122609103339594) (lf 66524279136309) (lf 66524279136309)) (lf 68725718605901) (lf 3424565)) (node (node (lf 85771907383428) (lf 9298023799943902789678) (lf 85771907383428) (lf 85771907383428)) (node (lf 1630403) (lf 666609713886167052) (lf 1630403) (lf 1630403)) (lf 16846266603) (lf 3375485)) (node (node (lf 1826971) (lf 1080969471202164800) (lf 1826971) (lf 1826971)) (node (lf 59929625468941) (lf 8707745989688981749780) (lf 59929625468941) (lf 59929625468941)) (lf 68727597867093) (lf 9297942718657935556624)) (node (node (lf 164933992316970) (lf 882810539720867852) (lf 164933992316970) (lf 164933992316970)) (node (lf 7852433477) (lf 114356189265968) (lf 7852433477) (lf 7852433477)) (lf 16980599029) (lf 819750793317302296)))) (node (node (node (node (lf 1597587) (lf 138546787024920) (lf 1597587) (lf 1597587)) (node (lf 3288719377) (lf 1062972117538930708) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 8707773031077955321912) (lf 1761367) (lf 1761367)) (lf 2023647)) (node (node (lf 13892722831) (lf 1080949679992700956) (lf 13892722831) (lf 13892722831)) (node (lf 136902151184553) (lf 630578721601978376) (lf 136902151184553) (lf 136902151184553)) (lf 794719) (lf 3342661)) (node (node (lf 3959660571) (lf 9298276001523035996206) (lf 3959660571) (lf 3959660571)) (node (lf 7047012421) (lf 801717706465624076) (lf 7047012421) (lf 7047012421)) (lf 138554371817700) (lf 138546787221539)) (node (node (lf 15369314437) (lf 1135026961187029068) (lf 15369314437) (lf 15369314437)) (node (lf 62128917192783) (lf 8707664936990316838954) (lf 62128917192783) (lf 62128917192783)) (lf 8121147447) (lf 7822284257551779889168))) (node (node (node (lf 9597689991) (lf 981890277923356696) (lf 9597689991) (lf 9597689991)) (node (lf 102266796662930) (lf 122609640030256) (lf 102266796662930) (lf 102266796662930)) (node (lf 6510272537) (lf 8117513256112264724548) (lf 6510272537) (lf 6510272537)) (lf 3457297)) (node (node (lf 720655664502898824) (lf 8855301938875533361192) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9224227823600260169882) (lf 8707628889501600137224) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1990891) (lf 3318163)) (node (node (lf 85837127537679366701088780) (lf 1080980466318344244) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 860169) (lf 8117477196528920117260) (lf 860169) (lf 860169)) (lf 62129722695761) (lf 1116971880478343184)) (node (node (lf 1035927981128999046) (lf 9150666041026793046100) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131955422773392) (lf 828760191729549360) (lf 131955422773392) (lf 131955422773392)) (lf 66528306077753) (lf 1080943082923098128))) (node (node (node (lf 92368641532038) (lf 1080977167783411736) (lf 92368641532038) (lf 92368641532038)) (node (lf 135802102669479) (lf 1004423676336767044) (lf 135802102669479) (lf 135802102669479)) (lf 104576584825608357357895706) (lf 3375405)) (node (node (lf 12013756563) (lf 9150404811357684154414) (lf 12013756563) (lf 12013756563)) (node (lf 1564855) (lf 882780300735184904) (lf 1564855) (lf 1564855)) (lf 16040911047) (lf 3482023)) (node (node (lf 221207) (lf 1080966172667281466) (lf 221207) (lf 221207)) (node (lf 59929625469003) (lf 936830091722620948) (lf 59929625469003) (lf 59929625469003)) (lf 7718199347) (lf 8855193839290336739344)) (node (node (lf 3959775243) (lf 1004410478170505224) (lf 3959775243) (lf 3959775243)) (node (lf 6241820755) (lf 936856480001851440) (lf 6241820755) (lf 6241820755)) (lf 16980599003) (lf 783718697226534936))) (node (node (node (lf 5167521805) (lf 131948912312344) (lf 5167521805) (lf 5167521805)) (node (lf 31339772715033) (lf 1062972121565462608) (lf 31339772715033) (lf 31339772715033)) (lf 53332555767837) (lf 3522871)) (node (node (lf 116558702747780) (lf 927837187193028654) (lf 116558702747780) (lf 116558702747780)) (node (lf 97926681115943859833552900) (lf 8707529812508821061644) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040943787) (lf 3473789)) (node (node (lf 1826959) (lf 9298276011418640646208) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929465358) (lf 8117513229723985657876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727329169461) (lf 927820693310439440)) (node (node (lf 26941189349415) (lf 1004417075508805644) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995510293) (lf 1062970465587003440) (lf 51132995510293) (lf 51132995510293)) (lf 139104664527069) (lf 927837185984806936)))) (node (node (node (node (lf 4630683653) (lf 100062001020952) (lf 4630683653) (lf 4630683653)) (node (lf 4362477609) (lf 1099000915765919782) (lf 4362477609) (lf 4362477609)) (node (lf 118211661586583) (lf 1062950674377801784) (lf 118211661586583) (lf 118211661586583)) (lf 1126035162746568894)) (node (node (lf 1187857) (lf 1116978477548699676) (lf 1187857) (lf 1187857)) (node (lf 1116998273120780456) (lf 7748299118475156291592) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1827035) (lf 3457357)) (node (node (lf 10537361555) (lf 1116992771199516724) (lf 10537361555) (lf 10537361555)) (node (lf 5436399625) (lf 8117396131735627300876) (lf 5436399625) (lf 5436399625)) (lf 7584210991) (lf 756683904919994384)) (node (node (lf 1867908) (lf 1117024657037197388) (lf 1867908) (lf 1867908)) (node (lf 7583965261) (lf 8117396148228301717546) (lf 7583965261) (lf 7583965261)) (lf 16712130803) (lf 9298023783451228373008))) (node (node (node (lf 11208351879) (lf 1135012667535654936) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579221) (lf 129757338239024) (lf 31339638579221) (lf 31339638579221)) (node (lf 794709) (lf 936857581124190278) (lf 794709) (lf 794709)) (lf 3424537)) (node (node (lf 936836693155233928) (lf 9150548923247225389096) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16980123805) (lf 909801896485978120) (lf 16980123805) (lf 16980123805)) (lf 7852630117) (lf 3473761)) (node (node (lf 10537361549) (lf 1135039055815114804) (lf 10537361549) (lf 10537361549)) (node (lf 1053962173398212802) (lf 8707800028486463782924) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 111225344864161882050265136) (lf 702640710196887568)) (node (node (lf 57727649128487) (lf 1117010363385905238) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 1062947375842476080) (lf 1728595) (lf 1728595)) (lf 136905775554745) (lf 9298239956233342550032))) (node (node (node (lf 10403029131) (lf 981901273039798296) (lf 10403029131) (lf 10403029131)) (node (lf 9076653869361651925158) (lf 1062972120760156228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9224371956933029675162) (lf 3359023)) (node (node (lf 1220629) (lf 9150422825756193669166) (lf 1220629) (lf 1220629)) (node (lf 11806492703664705503264) (lf 891787499989942280) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 15503777959) (lf 3309941)) (node (node (lf 1319067) (lf 1080969471202000960) (lf 1319067) (lf 1319067)) (node (lf 59928820162629) (lf 1062930883168043028) (lf 59928820162629) (lf 59928820162629)) (lf 16443662515) (lf 6715398548333900709904)) (node (node (lf 102266259726474) (lf 105012488110088) (lf 102266259726474) (lf 102266259726474)) (node (lf 51132995625029) (lf 1098986069003108400) (lf 51132995625029) (lf 51132995625029)) (lf 16846119099) (lf 92364077334552))) (node (node (node (lf 702640716170477700) (lf 1135039055815114776) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737953542169) (lf 1099000918718709842) (lf 35737953542169) (lf 35737953542169)) (lf 68725718556749) (lf 3473723)) (node (node (lf 5838921751) (lf 9150539919346505515054) (lf 5838921751) (lf 5838921751)) (node (lf 1026937276495052932) (lf 6789167508031340363788) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1941613) (lf 3383707)) (node (node (lf 6509830173) (lf 963886874261880908) (lf 6509830173) (lf 6509830173)) (node (lf 114912858267791) (lf 9003074038853966594068) (lf 114912858267791) (lf 114912858267791)) (lf 136905641320661) (lf 1134986279256490000)) (node (node (lf 91277957943850287122137102) (lf 1062972117002059788) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785941) (lf 1099008059235991600) (lf 121510330785941) (lf 121510330785941)) (lf 1139548161054703836) (lf 1080959575597105176))))) (node (node (node (node (node (lf 1138821) (lf 5100699672) (lf 1138821) (lf 1138821)) (node (lf 131403384938639) (lf 1004400583371014164) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330671253) (lf 7453367412465659838520) (lf 121510330671253) (lf 121510330671253)) (lf 974959)) (node (node (lf 1171471) (lf 783712103512260636) (lf 1171471) (lf 1171471)) (node (lf 35737953443865) (lf 134155384815720) (lf 35737953443865) (lf 35737953443865)) (lf 139103053766813) (lf 3440961)) (node (node (lf 14429905047) (lf 9150566940944269787182) (lf 14429905047) (lf 14429905047)) (node (lf 1035945575865442498) (lf 936825693676109836) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 110016824881924623630630988) (lf 116553870237720)) (node (node (lf 6510092321) (lf 981902372551442508) (lf 6510092321) (lf 6510092321)) (node (lf 1712209) (lf 1098969576328527910) (lf 1712209) (lf 1712209)) (lf 139104664461525) (lf 9150404794865009737744))) (node (node (node (lf 10000375941) (lf 954865381221548056) (lf 10000375941) (lf 10000375941)) (node (lf 7583703057) (lf 1099000916034355242) (lf 7583703057) (lf 7583703057)) (node (lf 1108007568553853078) (lf 7674755369545411149892) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8658034785)) (node (node (lf 79724190736521) (lf 8855220874082240544808) (lf 79724190736521) (lf 79724190736521)) (node (lf 11585104751532957909018) (lf 765686706665242632) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 106994141370981130044981282) (lf 3539279)) (node (node (lf 14698111123) (lf 1080969471201902644) (lf 14698111123) (lf 14698111123)) (node (lf 7047094341) (lf 7674728317161321299980) (lf 7047094341) (lf 7047094341)) (lf 16175194287) (lf 864770297587499024)) (node (node (lf 96218610196615) (lf 1080977167783559246) (lf 96218610196615) (lf 96218610196615)) (node (lf 7584096337) (lf 7674728333653995716650) (lf 7584096337) (lf 7584096337)) (lf 16577880247) (lf 927820694518611984))) (node (node (node (lf 1122313) (lf 6443073560) (lf 1122313) (lf 1122313)) (node (lf 93694038668630720082395158) (lf 1062972119954849848) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120868889) (lf 9003074068540780544074) (lf 8120868889) (lf 8120868889)) (lf 3490077)) (node (node (lf 5570453523) (lf 864786790262145070) (lf 5570453523) (lf 5570453523)) (node (lf 16913006748) (lf 1098953083654111240) (lf 16913006748) (lf 16913006748)) (lf 1941733) (lf 3260771)) (node (node (lf 10537312397) (lf 1116992771199696950) (lf 10537312397) (lf 10537312397)) (node (lf 44535388921925) (lf 747678905225494548) (lf 44535388921925) (lf 44535388921925)) (lf 16175186156) (lf 9150287701274697891856)) (node (node (lf 12416524455) (lf 1117024657037197408) (lf 12416524455) (lf 12416524455)) (node (lf 133605361361107) (lf 945857082320945200) (lf 133605361361107) (lf 133605361361107)) (lf 16712106168) (lf 85767007469592))) (node (node (node (lf 11476885643) (lf 981902372551442456) (lf 11476885643) (lf 11476885643)) (node (lf 35737953558581) (lf 108864469794886) (lf 35737953558581) (lf 35737953558581)) (lf 53332555817037) (lf 3162419)) (node (node (lf 83418980840616371454885892) (lf 864786792409727022) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 614467) (lf 1062924286098735112) (lf 614467) (lf 614467)) (lf 7315742763) (lf 3506553)) (node (node (lf 1269911) (lf 9150539929242110165056) (lf 1269911) (lf 1269911)) (node (lf 59929625468997) (lf 9002839851673342902292) (lf 59929625468997) (lf 59929625468997)) (lf 16309182643) (lf 783705506442493968)) (node (node (lf 7315267627) (lf 1004393985764278284) (lf 7315267627) (lf 7315267627)) (node (lf 64327135158293) (lf 1062960569982206000) (lf 64327135158293) (lf 64327135158293)) (lf 14020102025499227553884) (lf 1116985074618007576)))) (node (node (node (node (lf 1204359) (lf 6442876952) (lf 1204359) (lf 1204359)) (node (lf 1071961176664227982) (lf 1004418175557320724) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098995421161226388) (lf 9002893914660080746552) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2056415)) (node (node (lf 9731956875) (lf 864776896805077020) (lf 9731956875) (lf 9731956875)) (node (lf 106115288719529) (lf 6789032397843495747592) (lf 106115288719529) (lf 106115288719529)) (lf 1135028616763703452) (lf 3547567)) (node (node (lf 3825410057) (lf 1135002771931267118) (lf 3825410057) (lf 3825410057)) (node (lf 8486466157489704943750) (lf 1098955282677366796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1135039063399416036) (lf 138551552344088)) (node (node (lf 319523) (lf 119853210615884) (lf 319523) (lf 319523)) (node (lf 44535523155985) (lf 7305712387385840779306) (lf 44535523155985) (lf 44535523155985)) (lf 1135041812513980628) (lf 9150422809263519252496))) (node (node (node (lf 13221666949) (lf 105558217064472) (lf 13221666949) (lf 13221666949)) (node (lf 102816619585683) (lf 122608700391472) (lf 102816619585683) (lf 102816619585683)) (node (lf 5839167513) (lf 8117504248913009967172) (lf 5839167513) (lf 5839167513)) (lf 8657838145)) (node (node (lf 114908697043081) (lf 7084369471799921393704) (lf 114908697043081) (lf 114908697043081)) (node (lf 16845856947) (lf 7305676339897124077576) (lf 16845856947) (lf 16845856947)) (lf 1876163) (lf 3359067)) (node (node (lf 1286173) (lf 131948912148532) (lf 1286173) (lf 1286173)) (node (lf 7046995977) (lf 9002893890470824935436) (lf 7046995977) (lf 7046995977)) (lf 16040911023) (lf 981863889643962384)) (node (node (lf 819750800968704134) (lf 1080980466318442580) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 132505178595473) (lf 936842187961401386) (lf 132505178595473) (lf 132505178595473)) (lf 9150697582724241866934) (lf 9150539902853831098384))) (node (node (node (lf 756683911430455428) (lf 954876376337989656) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 93696104730988573316399126) (lf 1004413780731969604) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 991257) (lf 3522847)) (node (node (lf 14161191059) (lf 7822239238048180518958) (lf 14161191059) (lf 14161191059)) (node (lf 516143) (lf 7305793433487435923464) (lf 516143) (lf 516143)) (lf 7047274567) (lf 3408241)) (node (node (lf 8117288054694580748428) (lf 9150666024534118629430) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 51132458688581) (lf 828743699055116308) (lf 51132458688581) (lf 51132458688581)) (lf 1990771) (lf 7084306408210998558736)) (node (node (lf 101166412513416) (lf 1004379691844468744) (lf 101166412513416) (lf 101166412513416)) (node (lf 8929206032956583854226) (lf 1098979471933243440) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 8255135803) (lf 1080949679992307736))) (node (node (node (lf 1140957189) (lf 119853210615832) (lf 1140957189) (lf 1140957189)) (node (lf 35737953558569) (lf 1062972121162809418) (lf 35737953558569) (lf 35737953558569)) (lf 51133398229021) (lf 3359031)) (node (node (lf 116558702747794) (lf 95663954690094) (lf 116558702747794) (lf 116558702747794)) (node (lf 1663171) (lf 6789068428839538032652) (lf 1663171) (lf 1663171)) (lf 15906726091) (lf 3391869)) (node (node (lf 1237135) (lf 1116998268757999680) (lf 1237135) (lf 1237135)) (node (lf 100344827939109294114947084) (lf 9002893894868871446548) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68727597867061) (lf 819734300642934800)) (node (node (lf 164933992267788) (lf 1004410478438940684) (lf 164933992267788) (lf 164933992267788)) (node (lf 5704818709) (lf 1062963868517138480) (lf 5704818709) (lf 5704818709)) (lf 139105067180253) (lf 837765192095219736)))) (node (node (node (node (lf 873778601320824964) (lf 864791188308672536) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 7583703087) (lf 1099000914557960212) (lf 7583703087) (lf 7583703087)) (node (lf 5839151175) (lf 936849884542795832) (lf 5839151175) (lf 5839151175)) (lf 2023615)) (node (node (lf 11745222795) (lf 1116978477548535836) (lf 11745222795) (lf 11745222795)) (node (lf 105565532897448) (lf 8707493781512778776584) (lf 105565532897448) (lf 105565532897448)) (lf 778331) (lf 3162443)) (node (node (lf 6107144219) (lf 864791188308672564) (lf 6107144219) (lf 6107144219)) (node (lf 4765294601) (lf 7231952416195958210572) (lf 4765294601) (lf 4765294601)) (lf 138554573168868) (lf 138551552344140)) (node (node (lf 1376388) (lf 131948912312396) (lf 1376388) (lf 1376388)) (node (lf 53331750412305) (lf 9002812842170206535722) (lf 53331750412305) (lf 53331750412305)) (lf 7986896951) (lf 864770299735310352))) (node (node (node (lf 10134560903) (lf 105559559241752) (lf 10134560903) (lf 10134560903)) (node (lf 133053390700723) (lf 122610311200816) (lf 133053390700723) (lf 133053390700723)) (node (lf 991319) (lf 9002956971651933814852) (lf 991319) (lf 991319)) (lf 3522833)) (node (node (lf 7674566190327676371080) (lf 9150449844055423057960) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953542813) (lf 801715503818473480) (lf 12953542813) (lf 12953542813)) (lf 1089999768121016514) (lf 3375457)) (node (node (lf 10478164982626875817996) (lf 117654187327540) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1663051) (lf 8707773006888699510796) (lf 1663051) (lf 1663051)) (lf 62129722695729) (lf 1134986279256260624)) (node (node (lf 1035927981531652230) (lf 9298239993616737894484) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131955422773392) (lf 882803388063301680) (lf 131955422773392) (lf 131955422773392)) (lf 8121131065) (lf 1116971880478933008))) (node (node (node (lf 92368641532036) (lf 1117005965339246616) (lf 92368641532036) (lf 92368641532036)) (node (lf 135801968418983) (lf 107764958167108) (lf 135801968418983) (lf 135801968418983)) (lf 104576584825607806998102042) (lf 3391789)) (node (node (lf 14161240211) (lf 7822257252446690033710) (lf 14161240211) (lf 14161240211)) (node (lf 1564847) (lf 8707745983091911983112) (lf 1564847) (lf 1564847)) (lf 16040911015) (lf 3506545)) (node (node (lf 221199) (lf 1116994970223116346) (lf 221199) (lf 221199)) (node (lf 51132458688525) (lf 945837291111579668) (lf 51132458688525) (lf 51132458688525)) (lf 16577896691) (lf 9150341744470226436112)) (node (node (lf 7181131819) (lf 891817738707189768) (lf 7181131819) (lf 7181131819)) (node (lf 5704933445) (lf 990899676335603760) (lf 5704933445) (lf 5704933445)) (lf 16980598971) (lf 819747494782369816))) (node (node (node (lf 5167620109) (lf 136347495694360) (lf 5167620109) (lf 5167620109)) (node (lf 66524279136297) (lf 1099000918584492112) (lf 66524279136297) (lf 66524279136297)) (lf 68725987057741) (lf 3359035)) (node (node (lf 1237015) (lf 9150512897748741242926) (lf 1237015) (lf 1237015)) (node (lf 125358554259650) (lf 9002677717688710758412) (lf 125358554259650) (lf 125358554259650)) (lf 16846250187) (lf 3506557)) (node (node (lf 8191210140627507527822) (lf 113256140750924) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929432590) (lf 9002956945263654748180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 112434676557187077582389332) (lf 954842291477315600)) (node (node (lf 91276186993368266130636814) (lf 1004418175020449804) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327672045589) (lf 1098999263142838320) (lf 64327672045589) (lf 64327672045589)) (lf 16980549869) (lf 954858784151683096)))) (node (node (node (node (lf 9463472261) (lf 1080963973643681816) (lf 9463472261) (lf 9463472261)) (node (lf 3288670225) (lf 882810541734133802) (lf 3288670225) (lf 3288670225)) (node (lf 135804116164759) (lf 9003074058645175894072) (lf 135804116164759) (lf 135804116164759)) (lf 8658067577)) (node (node (lf 26939175854093) (lf 783718697629237288) (lf 26939175854093) (lf 26939175854093)) (node (lf 136352328261800) (lf 8707529810309797806088) (lf 136352328261800) (lf 136352328261800)) (lf 1827031) (lf 3490125)) (node (node (lf 10537361547) (lf 954865381221548084) (lf 10537361547) (lf 10537361547)) (node (lf 860231) (lf 828739304229896204) (lf 860231) (lf 860231)) (lf 7449731119) (lf 783705503086870544)) (node (node (lf 1368103) (lf 1135039055815114828) (lf 1368103) (lf 1368103)) (node (lf 5436448785) (lf 828755796904312874) (lf 5436448785) (lf 5436448785)) (lf 16712130791) (lf 79171280273424))) (node (node (node (lf 13355835527) (lf 113254932774936) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412501) (lf 134155384815664) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120967253) (lf 9003074066341757288518) (lf 8120967253) (lf 8120967253)) (lf 3375389)) (node (node (lf 936836693155217544) (lf 1116985074618466344) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12886425756) (lf 936823494652854280) (lf 12886425756) (lf 12886425756)) (lf 7315693637) (lf 3490145)) (node (node (lf 14832345243) (lf 7822284278442500816950) (lf 14832345243) (lf 14832345243)) (node (lf 981897982089117834) (lf 8707854071681992327180) (lf 981897982089117834) (lf 981897982089117834)) (lf 111225898279995991998988336) (lf 7600761199080276983824)) (node (node (lf 57727112241161) (lf 9150666042126304673878) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020455122562727954) (lf 882806686598234160) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16712122612) (lf 9298275985030361579536))) (node (node (node (lf 11476770955) (lf 116554675683352) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925142) (lf 1099000917779185732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9224371956933029609626) (lf 3408175)) (node (node (lf 29139004497941) (lf 864786791067549742) (lf 29139004497941) (lf 29139004497941)) (node (lf 96718788228421268019740704) (lf 8707754990291166740488) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1108016365720617126) (lf 3252619)) (node (node (lf 1319063) (lf 1116998268757835840) (lf 1319063) (lf 1319063)) (node (lf 44535388872717) (lf 1098959680723877908) (lf 44535388872717) (lf 44535388872717)) (lf 16577880275) (lf 6862972500923845558288)) (node (node (lf 128655344124075) (lf 122604674154504) (lf 128655344124075) (lf 128655344124075)) (node (lf 64327672045651) (lf 936857579513495600) (lf 64327672045651) (lf 64327672045651)) (lf 2072701) (lf 954855485616750616))) (node (node (node (lf 79174300680324) (lf 1135043453861691416) (lf 79174300680324) (lf 79174300680324)) (node (lf 66524816023605) (lf 122610311299164) (lf 66524816023605) (lf 66524816023605)) (lf 68725718556701) (lf 3506491)) (node (node (lf 12282159251) (lf 9298113871936450363438) (lf 12282159251) (lf 12282159251)) (node (lf 1026937276495052932) (lf 765688909446594572) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 68727060930637) (lf 3408255)) (node (node (lf 2214797329) (lf 981901273039798348) (lf 2214797329) (lf 2214797329)) (node (lf 8191291231262545068174) (lf 765703199339659302) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104664576213) (lf 7084369458605781860368)) (node (node (lf 91277957943849737030778894) (lf 1099000914021089292) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704470319301) (lf 8707691962986127622194) (lf 134704470319301) (lf 134704470319301)) (lf 1056891) (lf 1116988373152940056))))))
set_option maxRecDepth 524288 in
private def p18929 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19e232bc6f10cad1b1637e86c48c671bf431946af8dfa1aba350c6fd0d4119de37e86768cdf1bf433746998dbe1a62327c6e90c9d1aa637486a88c131c0430446c78dfe1822362c6fb0c11129e36384a68d871b14253464f8d86129a326c6c9094d056e327815a8c9719340ad46338c96056a001c633000500be017840705fd0a8e16582a2854f0b2c15342a985960aa222bc49708ad114e24b845286e7126c1b9437789360dda19dc2e706750efe17483be87d30fbc1f442eb85d6335a095c49d02550bf617582fc81eb127407a48b1839222c2656c185196132961778ca49947159c6564c9985de328a644c03b191131f61658c9898f30bac63e4c7185ae31e2632c48718c9116e0168c7084170b5c105438589420e121e8c49d08b50be617582f885ff0bac17f42f785d60bda1a2c2ef06890cfe177833e867b0bbc19e437f89420dfa1c1c4a10705097616a825c84c30b54130426385aa098a1e4c2f107910ad616982b487970bc41e8430d85e20f2a176c2ed061910a624f8428884f127c2134425893e109212dc2d504b5097e16a825e861f0bb4187430b85da0c2a183c2ed060d0c26176830886830bbc1a0434385de0d0a1e7c2f1079d108e24f842288c31274230445d893a117222fc49d08bd334e1768cd299bb131c6544ccd85e2333266dc4cb195d31fe24f8c7e99070b5464146ad805e1ab266cc5270a9518f6372863c841b06bc0da84d70419013e049804e8ca71b9432946738dca19ca3ebc5270a8d1b760d781b1000a1f5a31cc6390db9136e26d85c099af131417f4cd58a12142c25b412b825603d2103c61d040e05da669c04509ba0c3a65bc099012e005a457c21f04421e6240bc3d907e20fb45b4427585e209d23edc2d7012631e23ebc4a903351926347864885fb009417e442d888e10fc21688688dc7148c29084b685131b94371427784ee0a243ed82730fad0a261458279115d09de14682770512205a59cc35106d62ce261bc4cd196d2fce5b783db186d0f3630585fc84eb159c1e6426f84ea09ba4a1cbdd16be0f945f943cd81b20f3245bc2ef09f612da458c0230072013a13ac275050e09c44584275916e09d44a1426f90421f9c137883a99a3332c667c0390369333624e849f0791332e26d84d70c39332617883cc998f13ec03581e2998b187c2b785e4841f0b5c1074cc389960672660c20b197f14bc29584b6997b1f440388734954b043c0858aee925324a45528b2906a22cfa552c929154a0d3c5964cbb838e097c0db4aa586aa24a659b8b3506ce2c9248ec36306be0d346144917969e042c55c48059556042c5a5480398ba200c402891705162472402c27104f224a2401cc5d1026200c1398804933f00b407649919322267c2348996837b2a9456281bd15cd2e0e5c181bf17b132e616985590aba0ad225fc35706a630e200dc01b097e0bd2640c4cb0b1118e635a86388d2b00a40cb46818052067231dc2e506d204c464080e70d2a1a0431d4cb78062066a631c4dd18c5086e28e82cf043602240fd4cb5812602ea659c62505b532c624a862b075a128a4cdc5d10c39199e3748666817f1404281899a817302fc0b080b8995f00b40cd40b7812a02da656c0d907a1092e166824a885710ac21a884099570bb401f809b061d2e460c88193172108ce00b8c670466097a654c02903353296030833e9887127c0808017023a05da32ec6fd0cb904d624a84a3026a30ce35c86418de219022e8c5d30ba212da042c18d012602f2040c081000e0212171c2d105220b8a59ecb3d186632946134b3d98860d4c1a88b3c9887310c1b58b32994f0b441714ca586b20d4459343818942026c1c04ca380c20d0a650cca118660da459e4ca186ce0db45934c49967631241b58c2e993b12540c38c9d0946327e34586bf8d821afa64ec18705bd326e16681a10a3a07f40ac824c9933173c08d82a68bb70b4c2ed8c978a42187264ac49d05a6177430e4c938ace036411c4c918126063405a40e7847e0fe406180e6991f149c2a44027804e03b2646c5d70c39322e2fd8512991312bc254830a990f0ac40bb46cb8dbe1b2a642c143015a01f2641c5ad020e097a17dc00d000e0142009c013000e0bea640c4c1003a0fe417a4c7f8b5a041c2124c7d80560bea63dc16102be083c309826098f3149c10740f58baa1172077c0f5001203ba02bc05f00f9015602b800500a931d61778c7498ef31cc0764c7589f601ac1a04c73819603240bb4c71838e065a637c2eb098a0bea1c0c531070131b616b820c98d7128429883848dd712841c046978dd21a5a34ec6d50d391ab61758c6a8c6318c43564669899a0672328c6510dd619a2635c4c908160bf2104c2d7041131a617582fa8c6b1af428bc6d50c6904060808105002d144e28b84ab0a25319e08180ff002d31962ea812308b90dbe282807506dd318e02281b498c319dc37e86ec85bb0b2416e4c5f819a08e22c8c04b009a005a2c5c591095a162a62ecc5b18ba0a14136881698bb316c4a1826b1075316e13f826704fa208262cc441087e10ac4364c578a7614e460e4c159096266421a898a980f315c60a836b180d315e1ac8353181931561f983dd1835314e6298977873a0e9c1c9897698a7314c4cb83a90f41314e1cd839f07121e9a628c03d008205da1f4c3d707d22dd2627c18705b5) (ReplayFast.packedGroup 6 0x27960db800503392776258851493af275c4ee89e48c9719cc3254a4b896a16224eec9dd14ae35ec1898a6693bb35ec195831f1495275e4f28d8505ae0b5425481b7007235ec4eb44e789ce193a4ebc9d706420cd453349d793ae0c7c4ee4d8b882a262406b88429b1311344c44d87838e32ba4a3c84b1b0e251a20ac415182a10cc21d88469b0f09c413c895e9b0b00c46344d83889a26e26c0c8711aff10d44e047b38f661cd421a87b69afb17144014d7b85aa0b5c6bcc4dd008a06da6b8c03b05d9286e1d780bc94330b4c16b8d6693cb35c46b58d7713ca184416982d10d020afc265814d0bf9279650c8d6b143607ac4f24d7785a60b441604d6b85a60b441608d7505a6058c0b582d10bf635aa6bac4c70d0135c66b88d7385a60b4415f4d719ade0b4c016861105a20674263814b0bfa0b026b7c02d198535b616882989ad7053c15f4d698b661c026b3c05f03b9359606780f09ac7203c4068469102935860128c689abf132417e4d5d8c2e16fa6adc0230996066a6acc2d505ae00e40d745658596173436245618aca15826abc5cd0bcd1436278850c8a3f023428f4d558c26151a22ac6bf0d660a940a884549aa704b42ee845c9aa316ac131459b8b3603f41264d4f831a353614a8ca69a9719cc33d46c78cf21b1a6a4c64d0bd1351e566810b16c902960be80a4817f02fc4e48505132d31366a38c1d0b6e31326a3c5b30b72307a6a2cd4110ee350e21b88689a8310e422789bc9a7f112421e88629a7b112c22487d0988b112c6224d3b8a0217a23e9c4690fa534e62e5829a988b1124218886c985324a425f8c2906d6311206bc44d1829034e06b80d302ed34de2e68cb090fb34dc281887c9a6f141428088489a6b01dc3e04d33800a00340414d318302189413e82da871f0e3c3db838b0f510e3e1d1838f135134be169812102ed34b631585010b9611a42f3421b8436271a1d6c3ad138e1eec1cb89aa875b34b41d68399135134b63db83950f51343e07e8d0e828305046394d2b8cf21a12694c4f103c134660f0806300be02ea31ec677055118d61d3821b933a0e2c4d5417b82f61edc3dd83a10f4505ee0bd83a3075a26720bdc9c7074a2662088c5cf0435029608a85cf08d60aa46838136814301cc0bd83a319c618d4052409f822a0b2c0bd80a10266027c051864b0c7a0442050c6430c7e18f431980a10221049e68c81270469349e26185889a0b14c46824d199926346411b4d2589f2078a691c9c7089621ea690c1550551347e0be83a119c534762e585e69a37346c44e84811331346e23d8477112d34662b2845c9a2f00840284d1584120764633422f845e32da689c22b18f9126607e84988c13041c213449989320b2c2cd822b049619d430446ff8116022447b429b8c461bfa0d5c20f034e06ac14d4d11996e083a5decc9f1779341604d820e8437074c10d8d050551343e2cd824a9a1b0e04663893a9a17003c07646a78aea03945bc415b82b61a9a684c28f194d341e323867e9a0b19e432f4d01834a082c10486131a01340e0d2820f1a0305bc130493b813624ea175c02b05d533fe0b480bc85f3009417c4cfd89b20bb267dc641026d31ee0c38c7a99f3132c0cc4cf78956078267ac023157f131c0ce411f957e2f541978bec823b047408f859099e701ec6214cf1823a047c00b46b18d621a8a677cb0916060d3c5824ced86a62f6a675c5a50c3933a619c851f8a3e0dd22b0c5610c39339e28f81fa99cb00b40ce4be597ca0da41ab8bd297cb2f5c1a98be499c711ec31182a499c304542e682a899bf0824107852b03c532b62e7833908a91af604683768a831774230451782fa0eb41138071195a150435e81570a2e029266bc1a510053306004823899771abc31f46498c921be212dc22f04b532ce0f082b49963188c23b85050dff1bfc1524ca182a20aa264fc4c703313276091845e992f137417646018bee104a2a0c17d192d14f62a086010a790b7631682dc9937024c6364c97995a30cc09b46658d7e1992642c093102531ee31782dd189f327c1524c49822a04da5f9c1370db330cc152468d8d1a1b625c5c0770a0607c24a1c2a50d7e1b5a409c52718d91c063808812927714c463641fd8a3e07f2457c81712851c06225893a8d2718c434946ff8bce193636486b8806f062c6534035806a00dc0bb40038006193231bc0a50a7e18dc36c46fd8cae07c237dc023032d1bc65858bf903d22e2a377c52704151ba606c85670475081e16b82068dcb32ec0d9423385aa08ca36fc2d7198104d60be81348433086464d46d5902e2fca164c2c919391b066508c488ba7087445744bf86b212fa00dc36b003509de2e98c9684df09dc13746b5859232ca31dc01d0c751a3e0b18c7a8947007c64240e7803a039a16fc2c905bd07ee16781fa854b1254251424d859a09320d1c18f034507f616781fc83ef0b3c0fb424f859a093a124c2cd0491091e1668246845b0b2c15241ff859e07fa0fcc2cf03f1064e0c9822c892f0b2462742db85920b6a17ac2e505e9115624b845486eb126c1ba415b8d1e056a346c68f0d1919d634786748c6f1a3c31b46478d82191a34fc6c10d3d1a9636086a48d671b0435940038d6a000a369c6d50da5198e36a86628cb71b5432d466d8dca19b2364c6f10ddd1ac637886b08d371bc434d46798de2)) (q (ReplayFast.packedGroup 6 0x646b7803080b302d41db4031999a01b40b2816d093a2844506814f141e114401883d5113100c65068a11199a283c22883570c1e25fc24e8475131d006617e8a11141a100c50a801509161a44508806d02ca05b40a78403142a00542fb84c307a60b141ff8a0f0032281c1558a0303ca281200cc451018e1aac34c8059094a067400c80310af22822245c06d02ca05b40a78a0d142217dc354869707a60b141ff8a0f08a2016406384e9140e0aac50143ff87fe0cac5044403893e12742018a0f0ab60f2c21dc0091985100e27282e707a6016434b8691003628242648d8485fb0054205840305fa10ec6d481e909150336066823a88770cac51042fd8806102c24f849d05fa1ab45298a4f14aa114425f843a8d5b0cac00a448b893e12745378a8114f629741a984510877261c4c7843510890bf626185f71b3d0bae26582338046067200ac43b04660bac00a840b1426042c4ef84c91ac108ce175823314b20bf43568a1285fb0bac1198a590992005408582fd13bd11962fc848a85d70bac21dc23314b10bae21d849d0942119453989a313f6329453682eb150a0d5453f8a251b06277c05783b285d7128421d849d134627ec6528a6d098a0bac6b089df1b12360c53f49a3802a268c536835906ae2a1453f802f098a284c6b0810b13bd268e24e84a105fe369c19e8a8509560db46b08a7f1b06277a232c43b134627ec1a6836508c9268e21d8015093e185424e84a1194a29b41a58349150a29fc17583fb1b0616fc6b18a7913be0ce44ee8a69082e268c22689a49b1300546b1810b08a2284c2008a789b070054203810b142510ee6bf8015093e10ea6bfc49f0c2a16fc60a446588ca29b221dc43b1b11358e00a849f0c2a12742df8d631afe26ea6b1c49f093a10ec6c14ce78956078a512c49d029a12324eec49f0942368a119c233062629a242ac4a913b900be262802e90a312cc11c440188020c323e9c00d0dc919a630a85c48beb1274250806b09f60d12248c5f9091d11c62ae823a88cb369c5424233893e128419683090076277a00ac851002a10c44234015893a005411985df0922122c2388da714da11942028a5906a61f4a232c8510c2a12842324471846614145424415806219a2119c4a1082a2a142388a73046617d452c83b11b6a0eca119c015109a21442fc82328fa705344fd42ff893a128419f833d000e12ac17f45f5944a0d4453644718c320e1c2a284710bea211c1c688748beb0e2c1ca884888e31284429883f0742215220ac49d0942369c536841510e6216419c884c882b369c53680150bea214430a84a1082a11962df84650672214c219885688cb127443788510c2a16fc232441590a208ce30a85bf082900563e98a7f093a00541198470950f36a46ba814e9483132c3404a3b89e2078c003819c8fa71f4c5098da9150a29fc24e801508e2051c4fd81eb14751f4e0b28a7f093a0054238816d01ba053c54383f70fa608fc5208d750d02339c54284cd0bc2104443247d3893a358a00ac01514fe183c0ba816502da1f4c5098dab0bfa327c6ba81cd13f6053c51d80b513be04c4051871a9b571f4c5098a7f02ca05b42fb84cb150a1a044fd814f02620db43e34ce7893e12746d54c5d893e12742508307061212c40068344948b0aac15f480d84c60a623e9c60f1b5218e66b785fc8af30da417a4465886621c213ac6390af1005600a8465150e291453f8275048236ec50947cb90f2203c2b7887688cb29fc23287cb10f211b442347cb88d2119c426446594fe1274437887308ee211200ac01508c911c63e9847110de11ec439447188d611c443c446594fe09d624e880f101a119c403401594fe09d400a82338996339a00aca4502ca185424e87d309961a044fd81311426267c01685c5002200540078c810466329c62e427594fe09d45228165093a132c34089fb1ade284c09887cd0f9611943e485830fa209fc65387c49b67097c401427590a20af46d982750b02339e6b78ce684eb29140b8849f0c2a1284401825f04c209d46698a79082e29a26d9c2bd057629140b886150b06161c2bf880319ce097c074823a99cf05940b68681029d26e60468ce69347127c24e89b90942268c4c48ca51b65263624f849d130e11a44c64dbb8c1e15ac6d485fc9b73127c42d4db59b6a36de0ba8165098a358463c80b49b6b18642a34a25893a12846528da713f60dac54248678b9e1b1c68948518942127c428849d10ce210c6db8db5067227ec5428a6d03d231d45124db58942127c428849d10ce369c6da4db78942127c428849d10ce32946dac8431b670ce45364db1939e27ea2a7c49f093a153c2a889f71b5f033c1e5430d893e12741864dad819a267a666c55b19990c36067830c9b570bc46514da9898e33926d3c49d094213bc19e4da5893a17ec2454da380760c224e7c49f09420c544f8832f061200ec4e74cef8c4617a25f2cbe519dd36365768b5306a62d4264bc045192d1f4e3e587d30f99068e01981a280b301641ab8d8c92ff0ef423183d108a20d5c4bf4da188a225fa6cfc4f10a29367627885109b37210422689809b3313ec1a14d978022020a6cac44f1139155600f8082818f031c2aa83be9b2713bc28a4d91829a0afa6c7c451077d3636228833a9af7085411188e89993156c6644a678952067252bc4a90d01) (ReplayFast.packedGroup 6 0x17405f42078406183430c861305820b1c09081430d56081a4c9c899012602d414c815f031229141314991895e12ac30c889901260eb402f8083028634bc6338298931f12b4255861b0c1a0b0416381210286119c03c81e10d571aac15a498b8996261e30985be92ff16fc14f4975895612a430d86db016a119c04985329213088c10f88b49133024c1044897912e09fc13e887a912f1c0414588108e2f089410b88ea8e2b017c03f46db82ba05a405a46cb9876311c1a98b448d57034411c46a980760c2a353c5530187030c0c9469786f63222334c02d032d18e60c480b48c1f080c0ef41ab813206aa23fc4691a7111ae3108d3a885b11fc35344039ab233421f0c42d08050bfe23582fe818b0f84062460985a632322fac08d19d1178608d8cac892f05f4671401b85ca006a06ec62f092d006606e80188b6b1274632458982ba05a405d4577858215a616381210569153e00586e288b311641a140f398e603ca283c5ad0c11139e24284e689ff165412544e980be016c63644e78782117225cc62b09fe352468f445d82461172252c6130c1a15a4371416782ce057c0a7448f89aa0c2a1d5c61b0c26127c0828427073f00fc0bb439d873a0ea41d3839b0f410e761cf87b5073a1e7a1cfc3ab073e265a245c48b1366111443c448b887a112c4324475831202440bb431d891e11d42458323063911d6247847515a20c6c56a448f894a122c247831c894b11d4567448f89160ccc610431d863a30c2245c329065e0c5c61e431d86660c74611447588ea2b8418a8ada88eb0c9c1888adc88cf128404a8176886716c46a08d42882f061c0c08876880f05fc0c187b68807316443b8c59085e26f21ffc529096d0b2631782c887fb1404310853e87b3022c1cc851b06ed0eb602f81e2861b18342fe42ff822e0bf60be8136818b03146c742e9801e08e20c8c49f09420c1a0bac1cb199d05c602f81e082db0f741a78da0829336c44f74059898a31e2017c4cd0d01006600c8d7500b200640a4849d091a016400c802f080e00540b6817114c60c9c5264171893e128452b830682db0c7c00a402f8c3212842a383b08033016400c801513c605b46b789ff002a00bc4f8830d13ee127c30a85bf0b66105c1ec89ac805f00bc4fe801502e20ff44ff41718942127c66989e702da12e418689f705d2153c1ec81710db605d42d9857682eb12742ef814b091d05c6268818f0972193c0b284e513d217d44f9416d880e273c4f7402f9b6200bc4f74165832212e427340598c1e0bfc1d68639075a0bfc00c805902ca05c430c860f02ea05b40a386810d2a116c10782c7058a12ac256828f133e317c0088cb282e327e44fe85e11ade27fa0b2c16505fa132c653866902e21a044f5417182e218542c4855d1b650bf617e816513fe051c65382c685fb059465383ff0bc20bf44fe43ff93f20bf60a382c6817f08e415a4059875a0bfc30c8547005a005430a849d198601642e080bf05fa28fc51585b51396271423389a085fb059465382fd0a6e2a2452385b5044a25d217ec0bf093a270c21989c8817f2a0451b8a83148614dc2da89cc80b300b422d8ce5032e12ac25684cd039a0bf402c8a55065e276a02cc1750c32083c24e84a1067a01641ff8403017e14dc219c4671321100e537845114f50ffe4e182171211016624e8a31147a28d41aa8058875b0bfc00c80150c1e127c24e84a113c6129450a8a1109720eb450b85fd0bc2329450682e709ca0d5438a8717132a11445078ca3140e154c36186cb07fd0eb600c8a4113c50bfe00c8da91aea278a02cc4511329006600c8da700b2028e23a801480b313a400c8059002a0cac62e840280b317d403680150c3205d40b28615099a141c17f84070b7e01645138a8306da10cc2458d87195e31b42a38a3f143a073429b81f513c202d4051876880b30bfc03680150b66185428385bf0c1e101c2fe84cd002a18642a3817502ca12841d68d6100b10eb60ba8165094202ec1d68a711466178429b89cc8af315c44db450788160bfa274c019142a1274250833d09563392248c01101d910061d88a50818f133417b4019818e005400c8401005a0674266832b14b910261d88a6a880336a406340198802031c00c849d02961232200c0150032031c20381eb065628ba1fec14b093a102424843fb89e2078a186c3fd0619031e00c8a0d0802031c50483150029031e00a861508ca285c2748359142a36942df85b307f6031c20b8a0e88cb1274202846489d3005424f8615142e16fc2d98c148803100420a8a088803282c200801487ff0ffc2834401893e12841978309007627421ffc53714090066036816502da00641ff8a11141a053c20044a5893e128426884cf1402334c505440186ae285c00a86150b7e16cc200889708d6266223ac335063e27444ee8a0a87ff0064018847507fe0d5c6bf4433893e3052200c49d13250ffe018801907fe11d41ab8401002a16cc24e8a7d08a2263c24f849d0866261a245c5b30b72292223ac015066a0c7c4ec89dd14c1056e0ad837487ff00c400c8015093e185425085bf0d5a293c52f85b307fe1144529831f05fa2934259830688070c7c52643ff893e12746c089ba87a700e402942fd893e12746d74031802a0cd401840c7893e127425089bb134a0ce44c5403193b6277418f8a648033))) (q (q (ReplayFast.packedGroup 6 0x89c4a7422f8c1e081c17084cd0c26132c01181c90b8226ac4018a3312aa08ba4d5c6130b820e4c4d582251a4526ae41d8911889625ba117c4af095a184c3478261045e27a412e490b9222290c48549a3963607ac60c4911844a089c3aa877f04da1dc2266c2070c1e0b842664787844a089c3ca4755844a089c3cd44cd803e12bc25584a9099a132c0e48755009602bc05380ad0f0e14cc488813d00ba0afc4c7c1250b21244625784a90c3618640bb8911020e319c176806106fd24462558171095a18344c789c5140d1e1e05380ad003e26b405786130b8212bc254861b0c3214c44aa889913c605dc3c3805f100616440808a2f01a6244420789a2922326ac4df8303182630141938c108f0f12bc2558a211a011d560e48799003e273c00f87150411183e37d8206872728f462685b303d62c7a103c2e1040e0e4c653899f02be1d540e78613099617043078a370f0e253c0d28939119a0a143e9c911042a1eea3c3c227042e1dbc0d2876b0eb60a1438f476f8f0e1dbc390826d0e451dbe13c82850edd1e1e3c3870104d61cd2307c4ab0952186c30982030fa6183a3aac755072525d63ab822711811d564cf87690a6212a426684cb076e184c4cf85c10eaa28bc0cb800513f51d564ba8755043e1f94460828511591d563aa87bb051a1cca4bac22704421d5c38e82850e950e4e1c989f1039e12ac254861b0c26132c2e08a3f12ea057c0c482bf148a28cc51b87d385561f4c0f04a45834a080c4018a369487290c11182670f09290e4b9826d128128de51b8b2103ca2e8251fc9950f3128f659181eb183d27c61c989f1114d28de0f581e715f90e4e30980b90ba6073c26684cb0b820e4a103c2e1040e26ce653899f136528d639d871f01be1d6a4a7c94f0e02246c13c8810929f253c142826d103d253e4a7826b10f5289e60c81e71735081e17082070d291e663cc8225044e085c3b042078c26132c2e08029099a073c25684ab040e05c45138a33946628d45024a33844a085c5194a35946a084c13f8910946b20e4142897294671c5c3f88285118d28be62b8c190a6e305a1c9c31d008a123c2988799044a089c10b8392945701040da4a27944a079c5cf8aab065e2e62512cc1d159a0cbc6064a21845e0eb2170c8e905c12856505839b1427257410988f0940731146a088749227244c10a87bc93cf01744f3490980c201fa3b4c769044e085c11087488ba724242e98225044e1d3a4e7c09700fd23a60e686fa914f229c11282170442228245ac96d089620e2453c8e9116a084c45341b3808a06ca4e1c0971385268e4d1843f90ea10fc43049a3889a111c4d745798ade15e24c5cb7d03d62bda4bfc44f122125560b489cf0411252e096812305891da64a5875504221da24a5c215043e229a49cc733042a1ff2466c77b042a2332117c22f02de3452117c61b0c32184c0bb822f04c5242e493890184461dea170c98b0996133425684ab095218344bf81c7032a280c4d1890105c20a3c14a8975015227144f8853302e20dec4e882b5142624e44a5890b12aa08ac0e98b8f15520c8c5c94a138896112443d4a0d889634fa480c4cb1316268c4f88a0b095612a4299898706f60a642188a0d0a0e084c4804a07856a28066c885fc93471334265898b12fe071c5018a0105c2268a500c4cd0996262c4bf81c7140602e40ca84ab09521834500853302e2025405e815d03120afc15a8a07141628341098449122128362248972941725b4109890a940f12b41498d970471281649382131199280605c85311132280402f8a069407280c1dc85310f320a54502821512221ff4226890a8f3335ec3cc82130ed1280e2548a0305c20a54502821514161ff4225890a9407261c5018a058f6a11243dd4a03844625cc224896c92ff132c26684a90c26065c34a800512fe27ea474c21d042223a24fdca030eaa08444fd87689407085410f89fb114d242648485d30ea927de22688e693232814501498b93ee06540e3898b13220b841478a0d095a268c4ba80a9138a085c255860d142605c44e882b5142a2874270844f0fda1fcc3f785030456300a50ec7ff142f112c4864a158e0211244654a1393e2268a219c433136128461958ad6941b13342548a0c941f113c3804a0d842e089c506876b08921d9a506c5310772282e18e89e38a62278a4c8c98b13ee085c11382250726264438b8a09889e1fc24c8c195038e184c4c843938ec214c43cd8793072613841dc8c4b0a061e42503c3b1010602e2502c53b0a722dea501cb730a6e2dc2500c0930a6227fe0c483b1017927de1108217044e08940cb80050d2a133425489f705c225d43a489fb8a6227e618583b5876a0c724fbc6950e9e228405c89f18a620ec24f5c6130b89014e003800d00a527a607f823a93cf04f403e49a3895612a44d149e3891e0c1c00680990756337c158820893bf184c4eec5bf0531276e1bd80450615274602e813d0105273e158806719bd272615881e2938b186c30c8239046e0ab406881769387017c1044993829a104a4c8c991132526f615c823a93772d0c579823f162926ce0c58080935b186c30c814718ed25fe4ba818d12fd25d64ba89a582de02d24d1c085017a025429946ab86460cbc61242078c1a069410182070bfa053415f86ab0105267e0c68ca6932b14c41db46ab8022) (ReplayFast.packedGroup 6 0x15d409187f68d8b184c3f1843d0b7e16143ef43ab82f606f429383ab04221aa63fd847f88921ffa1d5c1bd0fc611243f341bd80ea05ec29383ab037a11fc10e8211148511fe22588a5042622ca0dec17b0a86149c254899f052206c423f82110092112c477850511d206f223fc613089611142df858511710eae227817b0a4e0eac1088a168757113c538413b8d520c1c1858005007e0eac4e880b48117187c2b689fa80eb05ec2938075011604ec109875a827704ec03a8771011701d409d817b0a4a149c22f808b08fe084c3a8876288ff1e4c1c587908117149c22f817f0c2611fc1098763089a022c3b5889f0ed911fe0c186130f2211fc3ce844d113e1e6a23fc6130c46141423b82a50d721b243a48cef0f3615ac2df445f8f2e084c3b3417f8e3e084c39341238c262712045c62f030211dc6278d3080eb04ec0bd852700ea088c10a88c680eb04ec0bd85250a4e184c3628223042a1fc447588e711c2237c03a889f11d901d61cb808b02fe183428c862300ea141423b888308fe0a9447286b70d72048c35086c906ea17a419b857508be121447146c5827605ec2938223042a282227ec487193904ee0bd813b095a12ac37c86c5070e153427e84c30a161ce4292838f0e7e1dcc3ba838b0ef10e3e1c787a28e7f1494293873f056e062c0ef8ca7051e08dc3a787430c3e1d4c3d3844d0e551d4e24d838b0f06165443347518eca0e2c3b3474f8ec61e943c48a790f011cfe3a7873f0e86187c2b786490e560e2c39847438f560e2c3dc473f8e860e2c39f474f8f3e113439446c582761ce436287010df21b1422787208d8b04ec39c874f0df21b143d18735080e1edc3a882b7057a1e3c69b87be8ea31edc39a84070f461d1c03b80df08f2134c09c87bf0c7e190415c86770d721e3c15281d3022a17fc154474b83a626b2324c07701be1922362c74f059e1be409d817b0a4a183428c874b0e561ca4398849b0c4e1cbc38d82b7057a062c3928737194e1d242e6828f0dda1d44362472f8c4e05f403b8479054a1adc35c86a10c821b2428f85f502720bf43a483370e5e0394089873708be120c396474b8df204ec0bd85250e960af40c58ca7051e11343d3879f0f061ee424d85950c3e1414433474b850a1d3c37c813b02f6149c255861301021d2c1478ca702be097c3a982ab03bd1d4e2638a368e97020429384ad095611343cf87430f0601dc06f874b0f720ae40ef82370f16074c1158afa8ea31654391474f82f604ec37c85270e3e149c3b3844d0e721daa3a6c59505991be610a817b0276149c37c874d0e721ffa3a6c21502f6149c44d86f9842a04ec0bd844b089e149429383b3121a15342618a6c8ceb0a1447788d111b21d3407c84ff0cea243c28285cd0df2187c531474d91a208ac46c474b8c3e15bc324c505090204e432485e88e93189c282856f08ee17a239cc613052a171203ac17f00e904ee0bd852702761ce43a4821d04221d823a4c7390e92084c3a74739843e088c10a88a0827701540bd852709561d2c09d821f04221c7c02487630e720adc15e81df0eda14142638ab50d2a079454b47398ec61cec04080df00ee19a4545413b80aa05ec292852709561f543a4875302760adc15e81df0e9a22ac0e987510712141439c8ab50a862ac239cc739066a2ec239cc4c50a861a765d7832f174d19160838262827705ec29387d50e9214943a9808d0e3a1d2c02a85190e72037c0bc80810ea20e2403b86451156141409d8a930a862a5a322c74909560ae40ef874d03a619a4575413b80ee0e242408505027618fc32286a10d3a0ddc18b83708fab149c10a87d50896229244fc5810b7d1d2e3a5821f04221d6a3a5c74b042a227a03ac07509a522ae45582150eb11dee231877a913711243fd48819386337a3a2c74511011ef6461821f0f7922364d5889b111926ae06f80e11269226e071889a90cf146415b82bd0f161ee42e685650ade26aa166c2cd10cd29f610b82270eb529ee14885c08e8b087c3a24975844225d2460c8c1043e1eea3b7c76f0d2d29e60e9822b0ade2e5a539c745042a2222538c44b117d29b630982950b8129a610b82270ed51d7610b82270eb9299611382170ecd05ee263817a94c715bc2f14a599072088c3994a57889221d24e3c44b089e271a363c6c70459281e503883694ab112c5104a5381f213fa524c17d189129163178c4f01b926ce07b89b294171ff4522844b1415291e06f8138948b085c1128a438896239a51fcc25099230fa3fec7fd042e08943f847fd9072084c3fe4a3392aa05da510c4491075281e227896e93f711f42f449f181aa05da4f4cc0716422c5c1a88b189347041c13044d381be268a0d1c4d30345278e0a6830c939f0ec405c49c58b0a16fa4dfc9bf15be0c4c56b49bf865a0c8461248ad8db20bfa3bdc94b08bd04e609c81510275190e2b786210c86191c14486f7198a17a4301877a8d2f1a5c45649b38602109a4d6c22b172926ae37685e28c9b11ec24b864d08d5268e23d8497186604ea3bdc5370b751dbe10f877a8d2f089c3a5460f8442089c39c42e199a632ac104422f86160264104420783660114298848e82f70b84103860f045e329c0af899f0c26132c0e485c104c226cc266817b0d2e109c1c987b3044e271c43d8435137d05ee30985c113460e4c0bd44cd8ede)) (q (ReplayFast.packedGroup 6 0x27c15c88dc851301d42278215087e060c3e987050dc60af43a385250f521edc28c8613071e11043d787a308f21cfc31f87b30d420a2234fc0750d3d1ad614786b5194e062c16246c780da1b6a35ac613051e08c4653815f04bd1a3e13c88c487a30d041e84447888e23e20c1c183087e085c112844f11d5139e0f38afe8307060c21f8217057a0ae422787011116237406f8115121a18ac4798135874211e403b8134830710fc34782170442183428c844f11521c5c0c1890c89331c0421f891500ea23f4370858b01c633945be4183933e1c0421188d504ca2454310844111fa126444588f3074201dc0c144998c420adc46e85cd0932240c27389071a5a3184689469f976607943408b448d2f13d40ef468f94d21134532443f80ea1a5c34785270e1632fc298887b0a5e184c21f8105086e21aa21fc527087e21ea347c6970d3e1a3c11288368d63003404c8cde8d4725b411187b48d3f1a8c03a869f133d1a8e34b868f0a4e21d434b868f044e1cc234fc68111d2324234bc44f0d1e14bc29880750c261c6465f8697020a350234bc68f089e11144d8468f889614bc29880750c2611243868cbf141a04146224625844e1cd2307c02900ad1216101868e8307060c269874f08f21b6439f42fd82fa0a9435d86b90ce61904126815505f90f0e24283c28beb1a5c110876e8b9f183c3a2453392ea2302252c7bd0442089c3ac445789aa276a1dec4b3096a14ca19cc3390236173c63e8457077a08a425245e382de02f22f0c16f01750a2635e8301051116ee275850e892b13d40b8447f89d61442211c28f133d0ffe29683fe87870f1c22e43ab834a0a4c0e7410587861094211810506150dd61478d0906e3069434742898786108a0bdc52b00ea14420adc45f042a239a091c5cd0246178a09dc22b0d8d048e37986f705121a942dd831f0d79045e2828389090201dc2f486f70d4a1a7c35e831306e10296052821f04221daa052c8a9042a1d5a03ac17b0a4a149c30683ab098e048c23f85870bfa118c241848900ea11f435a80a5042620c441787c5106a17d40be86a2814b1fc43f987c30ff218bc0c38077115901d6091847f098e18342c385fd0906118c0bd83ab0a4a149c28c82b900ea214c3fd884710de20a4046833907121784358837480eb048c263860d08fe161c15c8075031a267c2fe84890906118c0bd83ab0a4a149c25485190c26125431286f9059e08440528d4f051e1d3462284491a7a04ec213885710e205f408b80f7011a0ce40ad474d892a212c40c8807104a2114313874c814b1f743e087d90fc234d40e980a48df31fd43f987c30ff21fbc03b81170bc232ec17e447f82f60eac29386f908fa11fc109843d106511fe0bd852707561be423f847c8df305ec03a83ab0a4e1be442f87fb04221f8c6a78443888621da37cc17b00ea0eac293847f04221be46a78a0c8df310f43ef447f887a1fda091c17b00ea0eac09185271002084c108883d0fd2353c43f8453889221e21d5c17b0a4a18341d584530a1615341c3847f04261be42c385fd08c6120c244844b12b625844b5888f0bea05e4351c077022e33ec351475184fa1c023a1c06303c1114e1d5812308a6084c225897088a705ec2938742875705ec30984530756114c0bd87510a161532229c6130df2271437c807502f6150c1c3847f031a1494254860d0c261d4415e82b90b0e17f423184830896350409d8423077a1b143a98d95141e1cfc31f86a10d5e114a3a9c44f1381114e08b85f508a6173c4a947518246112c22789ca8e9f11344d046f98c261be444f874b888a112c22789b08df3048c245447f8df205ec09185270c261d0c2c385bf089611fa3a1c44b121d1ce6487844d12291be60bd85270896111447c46e78ada15bc40446e18dc223f42bac5750e011b862b7856d11911ad635a821310620e2c41746b58fea0e2c3f9462587360e4441f4585856e20aa28fc7e304221fea23fc44f1219115614586b48757153426185be824705ec09184c70a9906f622788be824705ec2938613070e06f41d5847d08aa048c109843d0b7e161441941238c461fc43f987eb030e141423b8123054911f63fd8213106d11561d581bd08aa084c5104455875605ec293847e875706f40bd85270756112c22a82130c2611142df858512c5115630988e711de232c31285051a621a143648455138a23e222ac47d0aea17a21d5c1bd02f6149c225844f12de084c48641bd837a01d40bd8543070e177c2928527095218344cf818d1a9e0a3c13283ab08aa214c3fd8877108e20743e5861f0a0a165428f85bb063e0cac09d8a3e8a3f177c37386e10d4a1b2428f85f50bd20cdc3bd886e88ab0e1c03a817b037a353c1d5864908ee1414311818d0a4a12a43098a0d086204ec224885710da108c1e088710672172c68e84550ded1926224884a875701d40de8d4f141e1be4282844b095612b40bd85270a4a01d41c38543037a353c4cf828f0bbe1834324844f088a35044d4873913620eac15b86a31a362274320873f80ee291a39cc94d03be08dc3a589568757147c2fa83370756270233ac1d306722eb2324c5df121a19d430f856f056e192444346f9889601d40de8d4f0d8b113c4cc43ab92960f0423041bd837a05ec293861307561b1410887fb087a16fc2c287f68247188c35c86c90bd2) (q (ReplayFast.packedGroup 6 0xfb41f78b5e89e713cc19e44d389a60d341af8c2a89a72cb41a38b3687230e44610831f18610e46195831318790e26269897707120e444bc451f8076123a27fc31306560c9461e43d78daa205c1f783d716ed134e4bb8997071325dc1cd8389134d12fe2628d6089030d3c59943f787ee2d7c1f98b5087ef0fdc1fa8bdc8893150c05c4437812602d20d8c4d703610e3631589430a7d0b761c689a8806700cc16e43f1951e0cbc58b43e797962efc1978ab880671a3424040038066000a1f1cb6116ce0f8c5b143e587ce0fe41f28c1a87cf303c1f38c0886670ccc54d8a9d07c62a82199c33307f20f94572433395b20f9c569432997ba0fc45a8416d96a62d645a8816d16ad0c9e0048d96823f047c194832706662aea194cac306522f62099c2fd026602f4233803e822f045c21b844911750f1e2948c99078d06f60de844908961f9a0dec1bd0fc511be2378aad15660c9c558446f8d3a0ccc23741238406048a21fc567087d126624c8be106262f6224cc31f06562f42246c48d15860cb45ec448d866a0cac55d431b89ea3462188c48d06362f641888be0891b2f545ef831517d9122e5ba83e316d5110e506874b0886217a16fc62d05bd1206316853e86370c6c1938bd088fb2a545958317166111be1948ba888db1a6c35c445f89fe05541534455890617f2039c18500e5114e4948c29097e0db41b48c2a80e701cc23c8bf2888f113442444298852005a21fc0d9079d10ce00f8050885b15bc2b887b08853186c30c80d113e1101e224880e87c304a44c743d187a214ec29b8ae287a32b8429c8ae6878f02541bf43c38a0e0b321cbc40f09190e3e008823a86ef1354183434182be269219cc6c5108d0bf60af85e2859f109c166cc451a890ab61f08a0d08650a262798340840b02541d8405d80ba016c0bb41f58c36186410182051465060e15e808082ff186c30c86970e86321a09dc0d5055a08d201fc03f0615048e27a81e0822f22fc21888bc813f019c0bb408b811610fc04f811710f6085c3ff4117811610fc08b82171135045e0458a57013f022c21f809f022e112428f41178ffe08443f3409f887e022c04f8117089211f208bc7ff042620ea04fc08b013e10fc2118117057a0ae409188210ffe1c043e8882b109621dc03b847903a604541158a491a0e0a8a091c08b013e108c08b82b9087e267c13282bd0892149428c861310a61fec40e880f108e1f34414838903a6045411582a30cf619fc33986a51a1e13fc35e89b310d1045e03a843f013e108c4cf82650a421494045860d022e1c3441087ff10ae21fc37188770722212c28a8505024604ec3e882b7078620ac34b8871067a19d209dc4770a0a188c0be849700ee32c435c86030cae07bc0fa82fc8247283443b411780ea10fc04f84230a4a022c30685190276045c15b812310b220543878879104620b424d86e30c4e16541e182cd10e5048e4cf82650a4a1464224861f10a61fec3e5881d108e20a42ca83890a0a048a08bc43f0116114c29285190892187c42987fb0f961f3408b8846827701d421f852102760adc34b85150916162c04586e70d3e283428288468277124c245858b01162834077885f0f9a10b4407413382ba33fa045c08b0306271a095c54f0339022e22785250116084c04f80750c2624440c6899f033a1a044748005016a123c0b78427188a3502082c5210a29022e0c1843f12fe10fc03a860d0a4a1484045844f0e2623dc3718105057a0ae4445870111ba05e406f811511e601dc099863f0cee1abc09d88fd0afe0ce44838483025504ee220890c820b113c082408b887e285c0458525087e01d4306813b13ee18a40c0828b089a23bc16d84470d161a0c359867711ea1c4444386e3078615fc48283390576236209dc07502f227dc314828b05b61a2c323844d088e1c4437185210a4a1834477813b11de118c237890502570f1c09583d0811710fc0458a1682b7057c2f0408b887e1ce403a815b087e187c22688e70302115434286c90116183447788870e22141437183c3120a11b468e408b887e23bc47c85050115056e21f844d02f2239c48784550d16191c477848102771cfc465409f887e027c07d815b042a085c39a873302761c8439882bd0e361494395860d0e520e2c397413b82b6027c10a82170e6601d438186e304221c7439a843f01f604ec38d817f0e6104ee39b861f0a4a1cac24d82cf0a320adc39287210d6a17340e987230b2a04ea0bfc09f02b6085439a82170e661ca4292872b0c1a0e2c397872082b710fc04f86a881f705fc10a82230fe1027e04f843f01f6113c0ad821503061f4c14487be860331846ab42898f6e188c20385250f460e3c23b8505054a1ae436482890e8e0adc6ab878e85131e8c3db8525071e101c03b84d30e01056e21f8183013e113c3e98105887e149403a87130dc6245429085230c26145447985050932041421c890281f7113c052409f887e027c05280fb044611340ad40fb887e027c052844d08bd0296052876b044623aa052c21504261e6a04fc183087e146430982bd089e1f4c29284070e020a24445876b11ee243403880df0dfe126c1cb809f194e057c15c88dd05960454099863f0d4218cc1bb80fb01f20c0448188d519061ba4214409f8ed6149447b849b014a1c0415e888b01be099414788d501f2) (ReplayFast.packedGroup 6 0x196c0f8806d008e1fdc0498899192200e410640478342011a05bc81b04ca1f7c11085010c42000c3e48131006e07440c682d11aae179c68e88270c06172442e849d025a0ad411483a50fee068412486710cae2e2c42040478a3a088428086f30dda1bd4329865d0cb61b4c0e1808d03e20ff4023884f00da0e1c05b4037806e06341718442822723a434a8c90810b140c420403780061f241688709103600dc432808510c2267c40482b904ca209c08a822b054619ec33e86730cc6343c42d849f0226092c1248159033e1f6c3fb81a10fbe353c08c81370c3a16a42d28cd50a8d04de28c808b03f504662f8854e822700dc432808510c2267c132881b10120ae4413822b00061f2408a82a30cf619cc687885b093e19f433182d10b2616544318d4f0fbe04643fb85270fae17c430e40859036021441388090456000c3e48115054619f432d884100ee140c0f74085806e0ae443240378262044c43086211036063400187c905a21c2428080850442085c3ef87f71a9e024c431808b10121654136845f0ade083c413819f0c8617a43798673049a054c0aa8037026e0f8436341318006055c3e440859012206c089886102621f7c28080030f92188413481ed0cb2195432d86570ce6197437a86cf02ae179c3018605043214fc3fb8387010a06344748ca682af11ec42f41319a9e218c28080030f9207b432c865b0cda1bd440485010bbe09b42b782450b1611ac5fe81311aea2c3a089c5df133e044c0ab8d4f1012218c2c5856f11d210545638bfb065e2f720abc7df0226206c0c680030f92055c3fb81a103aa06c45bf831b193e15220d8c1b10a9507561c383af109e217c4dc8665092d055e00187c919b2217c1c3849710821ae403b85050df904660d082470492056430381fe8227000c3e480fd10be188c0be847b19b20e1c15288410d7201dc282865703dd03f63fb82110fbe01be6a78442806f03dc07e8db902ed000e0c582bd10ca00dc43188091a9a329c17182b70fbe099440d8827045617340fb87f70006087c110872d10c23214420885f03a2141423b86230601000e15e8865006e218c0c58d4d0fbe329c13282e310360adc4138809045607dc3fb85cd05a208b40e881d503ae24ec427838b054e344c0ab815502a2044c08c885d093a0e94396800310c2149c636820b013206d425481988007126c11587070c42140428d829b073218dc36886d70d9a01bc33686730d4a1594121824707b2165c2cc857300050e96049889918da05dc2978a2a87170af4432803710c6062c6a687df194e0994171881b056e209c404822b03ee1fdc11681d11276213c33e865b0da60e2c43086210a02146c1cc81f107fa1cb4036838719690e2e01b886310120adc413818b05c6206c1158ca704ca19ec3398d0f10b60af44328d4d0fbe07dc3fb852718da082c0b78c63084d08b615e8865006e218c0c582e310360adc413880904561734116867d0cb607b40fcc505108107de2e682110342074c0fb822d0c0e19f433181f885370e944204037857a219440480371036117c15b8826806f00dc15e886510121b9c2d8858b051e1f7c15b88270b9a0f944308661043e084439687f7190a217c0e8884104ea11dc3a48505109e1bb41c5867719420a6a330cc9f032e1a545fe87d7000e2c3c0f481dd17190f961108501193e2ff20fbc5cd03a607dc0ab81590552352c126409f83ba018c04f41f783a617340fb86610cbe19cc33c8d2104990f8e1f283e28db31b643a8884a8db309fc14588068dab0d8c1b08b2c86bb13bc1a142f386ba0bca362c50113050c06180822c8d7b140c28289cc8a0f141c0d985368d6b168c12f466f8dc6151a316ca2d0c5a296c3378a1903d627b2337c62d14b628b40f38a1e8c5b0b4c0b1816b05a236a416082bf1aea18b2179c2f30d820d7c1ad8b3e8007063c001466b8c3231bc2a343bf8aa20efa22fc26d045617342b7845f0cd6090a22fc66f0cee117a359c2d70a5e187217bc4c905ed0bbe17784c30d6515060968540870702541c1406980d20d0a03ec02900f91ace27784b68d5f12c4288405b80b60184375433b89ca0cea354c18714891a862bd858107fd1a7e16a85a30c390f160358d98808b01141e2469d8b42170234dc0750a951a3662881b68d172e945d4832315590f1626e830a86270c4c56e42f185e20f1465b4575856634922b6c561046d158e2b685748abf158c2af861c8ab3025c63645578ab2155c30e46858bae0ad20fec0e901d632da06ec26704560374695822c811b02340fe46838b3e167425b467f99aa16742bd85c08ceb0eec68643998a360e6429f46478b0616fa319c1890c5b17ec0a744c18af616fa20ec41d00860bb2213c5a1084d09d629283af0a95039e26080e70aa609d2313c4d90c390dde64b820f0a620dda2f1c6270446178a313c6270f2918a611187ba8c4f08943d645e38f0e25922f0c75512e516e62dc8927044e1dc22dcc225120116de259803e87ef0fdc5eb8bf707f22d622b3c4f70679153e30685468a7b182c2df453b994e0584638453989c614f213cc27914a513f62ea84fc8a6f16b44d141b389ba06ca26bcbcb177e0c545e0420789ae081a1bdc37b091d134e5e68bbf06d62c021a5cb3d09a60d741b2834b1649111e22389968a5316dc2dc8bfa8a4702bc2a643298652))))) (q (q (q (ReplayFast.packedGroup 6 0x2c65b42db878e0e0a0bfc4f502fd0aa623b84b8823724ec170411182360442153c685057d0a962d1829685470a5402a421b933225ec1ca821a8537025450d428d8a86155a140cb0517a60dac5f34279865e2eaa13ac6cb167230b41ac8b2e84a714942a3424f8116151a126c4890821092e140828d0e0109261f48b6b07b630d2123c3d516d1002e257800b033909161988c228487182c2e1423d83163532116c3b319b108a604d8c6a843b0a442d1825f02be0b8a10cc4a9096619ba108cd05091e083a106c701089e101a0ffc5f110a907ee292851e83f311c413141f789d613b430e41f1914e174c045811883df32fc25b84f118d901ce277807309860bbc2bf851483db22343e780e51021075e2f585ef0825045e5018221022d07066828289038107562558a4a838331d4105419383260704138826b124d074e2ad83ce83a315ec2c084b68387058463641c19022099c41c41b18bc21d5431441a19482264a0c9c91b103e09f44a0418589b21684187417d9986171a0acc1cd1ab5055e03a819c82ab01d42dd413189e204c20a9c16f041d05462a98192827313a40414137800620ca098c3fb03be018c107412d8b42171208cc093041d014601180508227025429283af0dd503f62d0842481f316b432240f797fa2c3c0f48b8c81bb008c1e940b786f20112050c3c512760cfa044c4c918d101de07c864b04f1011e20280c68073011c43d86250142024c63681d1041e067c023887b00720b5c11087e7034a208404482bd133e0ae403b87d10e0209940e5882b022a08ac64882a309d219ec2ba86730c3a166c24f886c8113011c05b887a80ef02840498c6d03a2083c01c82bd133e0ae43e887011056045403b40478142151c01c80890bae011c41d80a104461cd43ed821d0fce06a416b870d19aa0276166808d893e33aa044c0471076088c39a87db043a1f9c64281d10111011e01c8047031a267c15c8113190a1f6c04981cb016a1f5c28483ac80ef09940cf859304aa208411582a31a960922023c039057a21dc39a821f0fce0dd415c8077191e00e415e8cbd0fa20ae441581150e6a21dc42583b308f2011c49d8a490bfe074431e863e80ef2084380882b045632f43e880a105ae17ec425808108f22c4c018856c807300e441d807704461cd2044c82b01121c0203bc87710960e6c43f8877011a21dc01c883b0126028410786a9043a335c3f3403990fe21dc050809d0e6a024c0c68c6d00ee00e42e6882b03b20adc3e88497070e02ec2aa80bc807302840498c6d03a2063443f887701fa03dc3e881190dda19dc01c838701ba0544154858480730284049820f031a0b5c38680bb017a13a403d803918860b3207bc0a1012631b40e8862308f6125c2f383870dea02ec32d806d03dd01de43b887f0d721b2403b87d101ee046643f862301fa02342f340f78b9a161203bc6b90d921adc33b86bb0ce6028404e8735012631b40e8887f10ee188c23d8ce1105603f468e85e710e204b403b80f681fb141442540f78142024c107819f031a0b5c30185cb10e212740bb80f7049e046203bc87f0142027439a80930e0221dc23d86b90c82083c0c6862305ae03f430185cb10e212740bb8131027201dc425413181ee1aec339819f047a093408cc82104a6267a07ec6c90c82179c2f281eb047e04e204ec877030a21fc113821f10f61f9c1d4809d0fa20adc41585cd01bb32c4425409d875221fc0978497186621fc3e8847b013a32f41ba80a105fe292409c88711056325438080e510c603f406e85af10aa1f5a06ec49d08f6028416b855f01b903f623d83c101bb150419b884b0746125c236836e816f089441d40a190ee02dc43f808b0a4e21ec2988857072a18ac24d860d0a32028441d83fd0a021b5c36686cf0d7e1a9436484971a5a1f4443882b71056355c2b2846308e6327422e8863066e0f041b9841910d902de05b87d101160af4050883a816f02dc0be808b0a4e21ec2988857072a14641c68503109502de23c884a814321dc29888570a4e21ec1ca8519082e00cc42585270a0621ea044c877033e06940448820811b11dc42540898456105c3178c5b01ba0b6c30186870ce60922039c41308b2103a01bc1070b5a320c13181a5053d000e03980370e5a02243ef821f00061f24038885f10ca11ec0408493161101ce01b872d01121f7c10f80030f9201c4046886100e6218c0778809016e028434a8199032e12b428584cb001226f44dd81c1037e2c0457c87d705221b7205bc0890df5028604487df000600dc396821f0f9201c434a8a8c81130234430807310c60a546a68161000600dc3848081108202243fb87d70a76204c0d4867f1b3e130c2e3408990be000c3e48479006e1cb4038808d10c201cc4318089042a028458488650bf217ec5368546811b217c01b872d00061f2442084790a2d01ce2d88442808f0e8c0394037831a011c01b81d1194e22640e38112808f00dc3fb81d3104e0ae443280fd03f20ae44328131008e218c373861f00061f242f486f50cb602da023cd4f031a011c0898ca6808f011c432803705721fdc0e98826808f000c3e48d4f0fbe00dc0e8818d008e218464280fd05c61fdc40d81a104ea213c046865f0cae02de42080770a0a07c2023cd4f0fbe00dc0e8818d05a21404110899f04ca0a4440d80b70dea) (ReplayFast.packedGroup 6 0x2a3a24bcb1703ca2e62249cb9d03ca2c72245caef03ca2d2a21ccda9098e0b5c340819d001211e421c84311a0231b40b4816108f6322c0a7443988f2131c0e3843888fb07bc185447b857e0b1c181868488f3131c6ce44778b56169c18d444d8b7a0ff40e8442d836211343518225085911d60e885c688e712ac1d6446d8362113c20c440f881e110a235c47d066a0c7c54841318262082a234c77f044e2502216c2270f2d1026204842d0f5e089c4da442d885a089c2bc8934885b10b43bb44098ac610243df8227139907b616b81e3020207b2204c5710ac624f4113877c83db0ac400c40038812089c44681ed0005066e2f88024809f008c0cd807507aa083c007804e88cb01d41074405842e231a021c043080911760b181730179084e1098888862f186c2a343158d56284213cc68b062a09e45574315862a0c5c55941c1844607041a54459878217021f8c3f1163d1156660819c84b7083c1ea816f00c6096c0f144358696088e21a8223044e2572218c52f086111461ec8546888b131c28641938326106411282270efe09ac3b844198832089452c44198e4e089c41c43c7850a09f420c42dd833e275c00c836f077d01060148093033e275c65484a9095601d42748c9b0106078c1e3804105b9110603a868087a30f440848990878f06d41e3836f003110f64178225109110e623f820a886b1e8411287908863184c03a808b09d616ec0e885c086e70dcc04644178a160a342f5841682ef0f040bb442b8822178a214ca13044a085c46f442787a60c6a212c4a9036d1066475821712e5105e10d831a8813102420b872101ca1c6a20bc0e101c61cf2204c72d0eee037c3a044078e021a3c3f5434580220f52181c30304710b9e27b8344800312f427282e708a2154436184a70d3218c400041258252049400b4405884233f21a6cb0317aa0d345e943118622147c08f440385561ba21f9c041007a0062010c02100610f7620183dd16ee0fcc5b443dd87ba0f7c5b7440389162de2200c06700310e7e2d18a7a8027004c1cf41ef802607ba146c01305190ffe009856c83ef004c0fb409f8026027a1fec0130d650176009805c87cb004c2af43d38026155a1dfc0130d190e2e009869e81e7004c0794361802611d219dc0130c110c0e00985608283004c0a042dd802634ba069c01301a500d6009803484ef004c13b421b8026332a0c8c013080505de009838a8147004c2ed4031802631da012c0130c3900660098176802b004c1cf830a80271ab40518013097e028c01886150b7e006400a8025032235a453b4191814600c430a85bf0c3200942a280150942064429a8a890b66086c31a82dc8323028c01886150b7e18640128545093e280a012c013004a128433583b08147004c00c849f0942368c52683030862112c405403186760642009c0a3002600c44f086ad05ee2752009c013006315ac1b04013802600c44f0840503210db60b884ab0d010c0e00c849f094224c41818936803300641b0c6150b7e0d820c8c1910029006600a801903230cac0c8401986da004c01885f900321014264858f0aba028c4e9436d802a1ab40098031032210146af4361893e0b3219ec43b0471028e19a80148033006424f86150b8a0b3200cc8e90032028c00a833b066a0cac4ea433b8026119401840a3802a08fc4f0832f082a297a00cc01901450bd60028d0a83230c7c24f84a1149a0cd46d189d480030cec00083be81cf08fc073401d8976007417a40138026064442380130322127c21c898886471b644af882f050a24820c8c013093e12746c583070322185432343078856210c220897c8323263421a884d08d22112019c1870065052625a84ad0a21004e0098149094206441a4834f08020c8c0098191029212841d8835706920c1a191c013029212841d88360802712742508da700260cf20c8c14909420644527835b081106460a484a107620d84535805906c627ca0a4c6190a8e18642a58191094212740a4833d06da0c8c527436d8322128424e8149067a00541b489f3076602bc19789d883230d3c1ab83490c32151c0c88d7513dd06462508059064627d20a4c36d029206441a48357069e2944183c05913e906461b684ef029229ac1b189f306b60164527414986da13bc2588149032229841b684ef029213c45118a31060e00542558c79062a293a183c1e513e505261b684a106ae0c1c0a483239b6e0eca183c36d00b20054258834f093e128418383b3149a02bc19189d486c30f4c1b0835514d50f4e537834914e90db625584b507a5004e255849d0942329419f801307ca29741b689ee87cb0d9c1b489fc87c310f422288468287257c112899c80af050c02b43db86da2f6a1cfc043073d00ce112803280d701ac27d81e0836706cc1c0804487b3184c2e041ef89aa189a005c00b03dd074600581d08433002c10c43d5801634421e9c00b0cdd07f600581fc879f002c67943c7801633c21e0c00b0d050ea600586a0874b002c214411d801604721d1c00b07fd0e660058cbe872b002c66a438d80161b7a1c5c00b13350e0e0058c4286e7002c2e8436f8016319a080c00b02010cde0058590802f002c00b431b801612da187cc9f0a8d0c0653487d2814331d405084f30ab10bce1c382f283eb175422a417f83ea05fa17fc59d09810bbe02f857485c3)) (q (ReplayFast.packedGroup 6 0x1cca08bc5cf094a046c06ec6690bea06642b780df0996262a01bc02b008200e400182d7186e00dc63180dd1a0a25540c581990952005206ec0cf05ae318c68282c50566065c002847c80a70adc02940cf8572014e0cb8199000e339a027c2e3052212141c5404180061a5201bc16908d500ae01580390fad00ae00185d3012600ac01b8639009e000c2e98093005600dc06e8638806f017c00185d3005601ec0c482d7012604f400c836f006e010400185d3005601ec02f818905ae024c09e801906de0bbc1f9800a8083000c2e98093041e0a5c4f540378006174c0158189008207c2015c0030ba6024c163802b019e014c2ba803704060e2c0c84037806e083a067c02b000603740f8402b8056000c2e98341019e045c16b85a3057e0aac15982630406009208bc003058e033c16b82bf052e076c1598139004a167c23a40cf800600ac01c8153057e0a7c1558c83022d00ae16382ef1a66064c015838b006f01d4199402b858e34cc0c982ef0006174c04982d7011607c401580b1057e0ac4067801880570b1c699805f010600ac00f8193000607c40d6831d032a0aac01b82ec832b000c02f8083003e00ac18e81f1198e06ca0c9c2ef0006174c04982d70016083c14b813882a70a741378c3702a505a60f58c37137d04e629781388073000c01c84790a160662013c327004d046e38e82270fc9036e2638514819f0964012400b843606d2001c0030a4e002c49d8c850766152a04bc16102d22a1a03ec4ed00e3176418d400b80e2000c293800b0a8e131c03e82b91475002e00180970fae131c278852705ae17c401283c108ee17dc2fd8da9082a0a640e781a90402002c1f2808d08220ab204bc00300fb1f5c01cc4c71b3d003e20e840e8007070c001807d001e10540e0803906ea127411e82b7057a073c0d481ab011631b40b78169082a00a45208681028e0b842568237099a036c02b840905e2046c0ab40579746079c60f4039800601f400781c10386065468081cf035200e402b8c6d0c1a01d41ec8399027215742bb405780ae025c20c81930215025e20a802d1ade07f40a582e10bc6064c067849718aa124a02bc0391482171a01cc5b9011606c46368039012e07b402b8d6f021610620f6c02900fd070603e80931936110431c4195882a000c03e893b0386071c10582090132123c0abc27903ce26fa03ec0230392055c105400f8006070c0078375093a073c0d4807d1a9a05740b08c6d00ea0f641cc813919720b1203ec99f082a022c636809700fa06aa007c00303860afc16385d7001e34040e781a90272326c63685b902d2025c15a807d030a171c02b418599720cf209cc08b0a5604260e883d8801f0b1c00181c7041601d41ee4003801e000c15b8139004607240844139801e000c11e82b7082a050c1ba81c3192206ac0078003056e050c6488415038e341408486b1000e078c25889f88007065400181cf00e307b4049809900a1000e0078195082a0dd40e181c9035204e430781c11ade132c0ce80070aea080c10082d702a6133401283d30782168445b81db192e31ac16283b918a617e42c186c1000601c40c241c1801e0dd40ca81c90272183c20a81c30b8e06ae26681528273080c64880290271065600782d7052a022c0e3820f012e15d408c81ab1a0a23a420a847d07660c72038c195044e01c444a41958f420f44394418595e62a2c1978af082ef2dec5b6832f153d054e1f881eb1449015e0d88393007309b413f8468801f00e420a81c3001e015c15d8cc702a6071c0d2819302ee1a041114177857612ac26583ad0889054e15d8cc7082a34140848029076e10d2084c19d095601d41a281e280af00e420a81c300ae054c0148d0505820764084415380ae0b040ec80390386341420a871502130ee40e040578582076c01c800f083216e40e181c7035206940d382010326015c0168029032a10f418d80e30bc611b42be844480af076415585b9082a0b5c0ce80170996050402b81091479015e0a08057029a034c1f1842a801f00e420a82bf058e0aac0ed82b3001e0014011819502ee073c6828153053211340c24153875611dc045815304c505de00781950072183c15f81db05ae06a4101842702ed003e01c860f057e076c0e1819d099601d40bb800f039a096c222400f833a01d4265817707aa003c6828419082a10b40c2c5bf030a0ed20bbc1c3038e06942224109887a08fc5ff81eb162100e604981ed021200e415d8639028711cc34040398212024c0f681c305ae0afc0ed8143005a00a40ca840d039e06a40d28203063605dc40183d30071103604981c7041e0f76045833385fe0e620a1c2bf03b2042404981ed082a070c0ce84cb00ea04640e381a5034e005c19981430b8e200c01c414381de033c2e3840d1006120c1c983c513d2050a199c07502710426049810903db008c0e484650339042604982c703120b040ec81db082a070c16b863900521104520814d028e07b408c81c7034e005c0698411192e10c421c83dd066604241f144458b8e06c4485839280730e4c01c844503d6351a222caa5151d10f657781eb16c910e64df84390a0a1b1221cc9b7044a25a2218c43d10fa26fa111c9e90445070e21c84c7033a001c222849d0862070c653449d838e0a54045820a888b111415c83fa8217122c402810b03ca) (ReplayFast.packedGroup 6 0x1041558af503ca2d3203bc769051e03e403f810100820a1421e402f8006005411382170ec61d9c39d83a1055202dc2b5839f060100ae006800f007e0b440c683410db6119c211802e801b003c01f8003001a1da407c8077057201fc080808704d60244015848b0196073a048c1dd03be001c255819c810f1d7406e4077800600343b4800f0a2600ac0e78d79082a048202dc7a1042a23c2015c003001a1da401f82950602113c08040159226089c10b876c801b003c01f818d0db60b441a08467005e00fc168818d0006003c1a0800d0572027c05a80910db6119c6a78415002a00ac03b811a8057003c01f82d1031a000c1a0800d0572027c20a8015005602d404880870db6119c270805b00ef05a423e815680b725444978849128a22544bc82cb022a08ac0bc849b00ed005600786db007e0634168834108ce000c15c809f016a02442f8847d022d003601f800f031a1b6c168834108ce00bc1628513007e003c0c680b5011e024436d82d10682119c0018d4f0116105402d81330e02046c35e8015024205dc0a9800d08fa00ac2ee82e704ea08fc1958c00802b105400786db007e0634168834108ce000c67280cf095200ac00a83148267003c36d803f031a0b441a084671a9e022c001805b082a0b1428980b5011e0244090800d08fa00ac2ee82e709c216cc13a8446823723cc10b899c820324e411382170e3d03e653e88cc8197339417a842480ff01fc07c40c9852a1162020c02d19ca36b407684ab0022032406581e100820ad207cc8cd1272037c539400d801a0acc23e40b7844e085c05b876d0ade1d6a06ec785042a234a05bc227042e1cec3b6864d0ecd01fe1138217146901760e784c713c9016e1e98c80805f003c01f82d1082a066425484c7002a0482015c02b09ce2d02015c1e503d62ec2009c2d1194e057c020802504ae0ad2007c02f007e003c0c18029001e279c0018769007e0b4438a80810a2601fc0c5823d0d02022c2548157002a0eec02d400f948200a401f82d1031a004c15c82bd0d2a1a046ba81431a9e12a40418027001e0172009c03f031a00a416880030a26274434084a9095605c405b802b01ba01e4080815700260bb206ec02913a200fc168869500061a0425480b7005612ac0b88d4f0a262904013800f801e055a05bc6951a9e00a40c682d105fa017404181470342110a02ac3f3035d00fe20a803f05aa000c3cc80dd0172229c02a8121026603e40e78c9708ae02dc2d68429007a114a07cc2d50f321b6c1a080b9114e071c149808b085203e415f863906c20df40b4847c81f30b542eb80f90d0a094401240f9801a0aac6a880f905d9015600188a701ba1e6401f84c7023606740038d2902a900fe20a80030f32037436d80b9114e04cc09c81211af2073c02a842902ea18e40b9837d007e05a40f74175857e175c3428c93030a36b40a9837908c20e5c229415382a60674002800910a20c2a0a9c4a9095a0ba418540558f3202e436d813900d6015415f82d30bae00341bd842908a600f40f782ed0b420a62006c005001a33dc0ce4139898e36a40ce8633000e0afc69481390d0904ce00180dd0f3202e408d8121058e18e41be83b0824326fc0f5846a82371b6c6458da9058e040e0c4814e81bb105401489d101ba0b5401480030f32046c0158103020e0dbc02f8d7502ae299c176411b81ba0b54014812100061e6418e800b033a35d425484ab026605c40c4846f057e1ff40f386851b5a046c0bb40dd882a00a44e881211482000c45387990052054c0e78d7502f60674255817102ae05d406e417b85a6184450041758056010c4ee40dd80061e6409080291aea0674255817102ae12b4254845d0266062406e41538006067c6bc89d7063a02c40a9815700be05c40ee84b105620efa0a9c19f13ae17c44e881528243000c3cc8029000635dc16082c7033a35d40178121031201e425484ab02e2055c099801301520f3c17641698be617542b3845282ab0b5436d85f1098e36a423f8633004a0afc342825704a2073a0a9c21b077d025e2fd80968273131c0a484548237037c08d82131121046e11282171105037615f832704721a12067c02d19ca12ac24881e080ab0d0431c8189057605cc04f403d8be60092015c0b101520062005ca05044a1012001c00b000600ac3778c851161000e001800b005600f40678054807b000c005802b0ba6326c44c860d00ea022c01e8190819f326c44c818d133e022c29782e302e9002e015893b00163214116400b8056000c00580dd041600e603a81988017000c0158039023617c4067817b0015046e08d802b0006174c64d889900ea14ac28880dc807300e408dc02b12761bbc022800301ba30dc66e811784f2079423540398056000c08b851301ba082c104808b02c20b8c01c40dd805624ec001804501b9045e01580030ba6326c44c8155040e037661b8156819f00ac16b85f10bee0e7c045820b18da00940b08255194d014e284850b0be2013e23b80248083182c157825e807b0e6417f82c1046215a2005c2d7041631b401e800a807306640cb84a900ea00140da820a8057000c37d802a806f0c1c4c0402b805600e401b804f0116151c01580370082013e10e839f05c6013c155818b0bda0b12020c02b0082324401c80030a66033c02984a50b9e045c10f822101ba))) (q (q (ReplayFast.packedGroup 6 0x45e1348820822b045458183db17ad045608a836706d22c3208acbf506d62c22087c10f05010236046829e82272c9c1ab8c26804f044c0138bd482270c941958bec809f0b54027410f821e33b4586410f86a20d64581410d9276331c11440f787c203da085c529179616cc5e7410589521aba01bc037060e262421788468203000c3784041870e0102073c3f901cd03ee15584ad09560e3c0f14075833e01d207cc00b13fd019e033834d17c60d4c58340f79302112c42040ed86de097a045c04118822cec1a98c2e8083022c02040dd850a259a06bc27f04fa218a06ac3390896192205fc0d5003100460088129017d028e14a82c280b308642a3852100b10106051891d0081033e28583730729032e06580d7019e02da06bc31701ad032e2a580cb0a99035e6aa821908a209dc0e840cf833e275c2858509082e1162065c5f707b1032605980ab003102de67a81ce81630af414c40a5854e0b1a03ac9d70435002e03a800b193d028e617891d1651027616a836f002e006406a8262811b0a942df408b86c60d241ad8b24810f000c08f4081872213fc18c824480ff16a426f407580ea153203ecd9b130901de27c81de80eb01d40058031986e00c203ac0750016356c4c3854680eb002c34a807506820ebc6aa800b0332065c254800506160b3a03ac00b0df5016e0018498801700e402d800a80b307444c3400b8072002c057854d00b2000c2a585250621002e01c8cf50015019e1a6835f068e2c12005c00b00731054018400b801623a40e4899f00ce00e44014071800603da033c00300bf2e245e681e9160100c6001848c804f0cc45ec400b8006002c20a848c801733d43eb803105a206344cf828f00be12540b88d670a9212c425582b7057202a463c80270015017e018899f031a151c0bf88e90681015e4c082c912b100c66aa803100d6044c14c82cd0786041c63f80450806098a018c54d0062017c0b88d670a4602c405484b10562073c01482dc806335542a6831700d6044c0188341039e01141674031882a0e1c035800303920bac018805700bb2efc1958bca80af14a402b89471096266429b80d680af2f946c68463021a015c43b4031816602ac026800319ca3224018814b17ca0c8c26b405798f62882015c10d021e2a62011c47704bd004e03389c88017002c0b882b1096a075400c8013083e103a009c31b0b5e09dc00582c4801b0f6408c400b85a6009405180708007003437d800b0006004c2a380750056022a00ac3c10b7d000e005800d000600542a3898702b227aa00ac24f0015000e02e800b001a07340118057098e022c0018ca700ee152a001c00d0046015c02e8003002901de0288161007614541d984ef070901760058013049e003402dc04d00af07340be4041868e2cd2005c00b001a000c02087990546003a020c00b0006353c505403f8bee130c0fb850e805b136c2e085a3036d007e03c83ce801700fc006800b0026072411984cb003e00b401c894e805b0e4c691401f842e00e40018a1d00060e4c203828504da1fb2005c01f007e267c01f801f001a02bc00980030ffa002c1e38a2f06da00b4513403f91d2003200fc00d003e000c3cc89e705f610cc16884a3006900e629b82cc805b000c50a401399ea0032007c2330996171a006c00d001e08642a380750a4a1054340819d000a0c2c090400f993e1054016800d0026142428582d10be217dc064808b004a0674002802f001e00b400982bd01020ae4001800d0a12077c08b402f83de0bb42d28394802700340168003007e150c0098295000600b4006803f0a86004c168802f051a349a009c855002500be20a84c71b3e00bc6ba8116805f2154006802d05a200fc2a1828f005e00942638515096a16bc20d8da9081d004e65381cf00ba131c0ae818b1b3e004c162402f89da036a016c00d000635d420a8da9098e35ac0ce8005000e34a401685f1022e07bc017839505da1494046402d8006131c0ce80071a5200240028da91ad610546ba82c1022e215428a807d05da12d42b482390b5a07da00ac0a5089e03ea007c00f005a1054090800f0db600340168317002a0d041b0854d06f6151a007c00d001e00b6006801503120a6c0018d7506821b6c016863906c2023c694802f082a045a00ac00d002a010401c854680830054006804108920c3a020c0150d2900fe2a5869b020900be23e81ff061500b60b181730169005600680150a8e01d40458d4f058e00ae17f812a802b003400a86db000611246d484c71ad6067400380091a5200ac4cf8d4f051e0c0c01685f1004a02741ca85a9059900b6162885500fa0ad2015c2c7057e11ec2848477067500560068d75001f11042a3400d800600fc007800d03160adc15e8513005a0b8c015876901f20054180828f0ade0244080828500ae35bc085402d807e003415e82b7000600ac3b480f9010e005411e830108be00b43c6821511b500b611382170ebd00ae01f800d001e0b440c583410db6119c4e7400d801e00fc001800d00561da407c828f005e0ae4048807f0202010402d802d050a0c0410e839f0aba10ec4de402d882a122c6d4802d19ca35bc07680ef13d212ac00881f50685010611382170ec61d7c3b3873b022a18ac09a402f807e0034001802b0ed20a3c0078513058a0054017805b0a0a01dc180821d00fe) (ReplayFast.packedGroup 6 0xdc403a400d808e006c16c8055003e000c03f8265001a027203fc07f1a0a06d40ab8bc480ff072405c401f8072006c0238055003e024c0dc804b009a02b407981c91a0a046400182111102270c0da83a505420cdc5c28bf117722f7c5aa80c1047e054432881a280eb01d440d82671011015602a803902e201fa02ac5c7088500360d2800d01ad007e02a8093003e000c44086b1042218e417c8498803f069c02a8093039218e400f8099021a03e204ec5c702b1015601c81c90312024c16c81190412184c0ec80390096013402a80a913be1704156407584fa09c448c406d80ea224a02ac04b009a0272023c8f908961fda00dc0b5026e006c22788fc8037011c6a786fb016a011c6a788c9001623ec0c6801b00060b8c15e82b7119e04ec47f88d7045614045de401b816a011c6a788a3031a037c03682e300aa006a06fc0b5119204dc44280df01de011c6a788a3031a0b8c34a805515da2a2c0dd8ae8816b011c0a0818d0126353c37d8695016905063a58136808f258c22581368087011c021413b808e04ea079c04701e5018e0238062826b011c0d84121808e067a029c04700a5006602380188237011c09a40bf808e02fa080c0470241007e023801e819f011c06740fb808e066a064c047019100f6023803c81d3011c23e4021808e0082071c04703ed038602383d281a7011c0a040c5808e034a01ac0470069030e02386e48153011c1c14025808e009201fc047007d01d609780751082038c403407581be0384495406b80ea073a00dc1b90df6000c0dc816300361a54585401b80da058c07481b9186e2e0c0628c9f17f2006c3488667020206e40cb8007033212ac334817f19f2058c07d81e3015201ac08d82a10185058e07481b9186e0cbc5c140c5818a0fbc0bf40c58372336c1f680c481d306e40748cf9158d03a65618169005203a40b28ac502c6154c2a88ab7158207a42018aa682cb06e464f41639586058c0bf8169005203a40dc8aa3186e2aec1fc84bb05ca13440c7801b0d22199c0b2864f154e139455e8cc703320a840d980fb156d05a60dc819682c706e433440c5958e06445c340a997022adc0df8bba803b007434980c4814f000c5e240a397da133c5ef409f8006029c0548415023d01de2938994808f000c023809f00ee28a2023c179008e29040bc809f145230dc169816302d60b5430b8169081635b40a78647014505a60638178813f09940ee407785a20742035cbfb0aa62eea021c06b013e01dc34b8043004904ee0058235027605a4068846683cb1224243843e803b0fd400e40438c26010a0f0c2930df5075e0058478805f185c017401f8312007a09cc5830bf902c6001802680ff3414095406980fe1162028c4c51b2500761a7801c809f01440e74015882a17ec09c81e500d2142c28485f10bee013c00a80b080d335cc0eb81e50a96002c1d9806903ca142c28481e107820b320f0c33b03c107962a1852500060c420ebc1c70273142c09c8ce503ad04e628481e5027201d405b41e59b52104a0f0c2bf058a0b440cd41df9b52151a0eec2d50c2e0b446be41a1834224b20edcbb716a208fc5ee41d58bf2170a0bcc00302f10616284801482c3168c2e14157839a00e206ec18502c209fc13e87fe81af055c0ea80d701b90756380828b1245004e1d68013029d04463bb88c9126624d4088891e82df090c2fe404382de010a0e8c2d51aba0a6208ec11d0df5049e6498d53024d072e5e48b4f16022efc5da863b179d070e29385ba825704ac1d841138df6044a0e0c6fb017106f637d80bc836b002c1c441b3847e1a9a0d8c543019d06be195832d062501a603480ce8067147401941ad829614f42fe41ab882a021a0d0cc7b1241067e0f782ec82ff2d6c0bf8a9882ab08d411b800902a9065604c81748327002c0c980b880ab0b4436d8c9100a9064e10280b4832306fc5fd418b834a3412075c149019903a654681bf15f101fe0e883c107f900061aa800080d314b403f400187be000200bc0eb01d2005a00cc06900320d720c2c70102c20a2c3f541838dd60dfc29682ec82ff06fc5a3417d808a0e040b9417b905e112c4ad41798c5a0cac51c417183961bea04dcd79127605c204cc3770132026c184417182e20114254822e82ef1ba4208417592760f141144173992e31fc6bc4171927601141c685b7041101fe182807e82d308dc1de83fe80d313bc0344161918e23ac14287f082bf002c0aec15d0a9905660af815904fe099c4a4415f82b224fc136896682bb094c1d941598e02248c139891880c7018c200415790c604dc13f880882a7000c5ae8b4903d22bb2032c1cf0225006603280188287054c0ab8143106d055e142827d12dd0556256819c82a71c04492828b101d050e13f8876827f17ec30041398afe161c18d413587ca0f22015c02b122d04ce19a8ace8087010c1c2412b80160eca094c47704c1044e0958113025104ae67c85c6825304a419a832d186e302a094cacb186e0cac5644113859a06f41068113049609a414188210786320c63f8537008a100c49d411794aa281a089c2cd037a0834283824b0506045a072c3e904920fac123408b8d820bcc36a8c3906ca2ca2020c041011604a408940e381ca038c3e3412986d21202090c145027e0062085c10b0e0102fe06880be82372d6c5fd823f1775)) (q (ReplayFast.packedGroup 6 0x1bec0184015808a149420d80128003000401c401381c603ec06d401180760482007c60b005d00161dd8004801323a401c4005882a009a000c8e9133e000c00088e9000a002437d804d17f2045c19585c701122f6a004c0090a0605ea004c00b1169001600188e9000200140048bcb066200140008009000623a45e280af082a134c06a400980061bec00581430646200c44b839b0a062fbc095818b00660372002c8e9001d0006002800b0a26000425f80b1015602cc010813e800b002c08281d70df6012c00280b7088600440db8009193500462d1803f02c10016221800b0a26004c00081e1057e002c289800101de12fc0eb81490df6012c02685d7002217ec0418125066e029406c812701a20d74064800300ce0012009c06f0df5003620a801a801314ac29783d90212130c0e1400780160054027400581ca0152000c00519f20002002c0010bee000c00080070b06004c00282bd1482105408a8009001a000400980071482161c0018415022a08cc2c182bd06460f9a006c2990b5a362a004c5ed0049001e0038013000a00040018a4109961054119819d022a00242f680e1004a16342de85a1005633240728840800f35bc0004005800235bc0008017000a157426583a2800b00040068019002e14b41d485310c260af4265819d000a001c061880c803317e40b34007801a001a00bc0011482005c003c0130002132c6b780030c1a184c15e82bb02ce0bac661806b039e00140038009024611c412f80c30a5601a4401805e802f184c00082bd001a004c15d80170b060a646b781c71986059c00481f8802f004c0068001002e330c0038019051213f200cc003022a00240e98d6f02ce039403e80fd006d005e17b8000802717e4000400d94820006009814b003a000400682bd002e1e6400c83bb073a007a00ec0130576000400682bd002e1e6424484870032044408581d50d3a16741e480c7115d005e000815d0bf6004e009800d0032000415e85df025e007400b830d02de105415d854702aa1e641fb802308260562011cbbf179e2d3c0738bb4802f003400e8019002e17c455f8cf5000a01ac0db8064803b105415d800300260fdc00e84c7001a006415e8d75157e33d40b380050012008c1268035047612d4094802d01ae00a201ac3f70d6a035c0e540238dd2320c12f80230b4e13bc020402980320f9a00ec013001a006400082bd0bbe04bc1e6830d02de105415d854701221e641fb80350d0200a4256803d177e2f245e78b4f1796039c5da86e9178e24242a8801d178500f6014803d1906097c07680d701fe0184208804189fa0f2a01ec6e9049a035a01ac3f702ce017c06b817704bd004e6d482bb028e000400c816f001a0af40098799082a024408a832300bd005601d81ce8027077c6d4830c801b003400c8017002a184c18685270a560aec01a8d0106e2069400980eb04b900d600a8019000614c42938001057a0f64401807718a62f1200ac00d007a00d400a854f0bf9005600c803d006a0aec00b80cb002a04c40d480cf055900f60068019002e340c0d283cd057604c201ac01900020af415d8035100619d41dc8c53014d00d600c85c6801b000401a8077007a05142f98487025624ec6828175032a108400640358bf605340a582bb0912121c231801900020af46478d0d18a60284063834b0006068400fcbf116aa09045e24019808200646ba89e30a8d006601a83870082105400f80430a8e1f5c001830d0a4a121c24484f3021e0aec048801880870af42a180530531010600083bb0069006623184150032099415e81a100ae22bc038815303ca0fe40ed4035882a005c0e68086803f005c000801f082a07342638003030a0eec08f401f802e006400082bd130e16fc02c83cd0b42121c244811b082a07341eb85e3091900666d481ad1b52052c1e682bb028e0af420a8ce508b612b4066829904c6041c00181151b15005e08982bd0119003615d806304020fec08085fc8003000400680af0071003620a800d0296000c00b863900020254095401780021bec055800d11d2034c02680f105760af40958da9002e02440e48d04802f045402f8cc30646090c09c400d801a040c08e86da801b12240008189057a064c09586fb057617ec2fc8003065200340f9804302ae017c2e380d6800306240008589017202ec01a8095082a005c0a785f301d2020200bc14b0312000405d808f038202e40268589006a10540ad80171aca16d400c80f68003027c0008079008e06240de80bd0576012c03d80a906120eb42558d61010100060c481bd017a01e40208047066e02fc5c880c50b6a0cfc025807b01520c240a6801f00062fbc0518beb17c62fa4520800117e1011e0c480468083062402081b5008f02540de80bd027a0534025809500f201ec0c48337015203140c180f519320b6c2588d70808302ec04a81b4803f06246ba80970175006604580190081006e0d7801b06420c7c56a401b8266308a006c00d003622e422587de8037002c00d8861089626ba00dc01b008e007c13d82871011011e0c3818110bd007e00d800305be1a24369801f10be0e9c0428538803f006c00182df0d0e194c02484e30389003600d8047001a000c00f405580da05b200fc01f05ee123200fc01f012605c402582111abe126200fcd5f00ba0bac520843704ca) (q (ReplayFast.packedGroup 2 0x12fc003805a80130034003c017002600ec008800b001207ec007800709ba325c0228015025a31fc0be81730136014468681d91a2e01cc221400f801e03ea009c1ab0023002400980170022325c0e740119ae207fc0084013802e150c00c8012800f002400340198b5204d406d84f1001216b404d80b6802f) (ReplayFast.packedGroup 0 0x1800700020012003c15f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18929 : (runProg 6 (evenMask 217) (s18929,get4 s18929 0) p18929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h94 h100 h102 h108 h112 h116 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s18929 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4965 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1167,Z6108,Z1167,Z1167⟩,⟨Z2171,Z7595,Z2171,Z2171⟩,(R u63 Z3234 63)⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z5070,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1408,Z6696,Z1408,Z1408⟩,Z2368,Z3613⟩,⟨⟨(R u79 Z551 79),Z5496,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1765,(R Z6947 u88 88),Z1765,Z1765⟩,(R u22 Z2768 22),Z3886⟩,⟨⟨(R u15 Z764 15),(R (R Z5798 u102 102) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2027,(R Z7307 u88 88),Z2027,Z2027⟩,Z3002,(R Z4829 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4989 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1195 22),Z6312,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2235,Z7734,Z2235,Z2235⟩,(R u63 Z3266 63)⟩,⟨⟨Z359,Z5211,Z359,Z359⟩,⟨Z1447,Z6747,Z1447,Z1447⟩,(R u127 (R u79 Z2447 79) 127),Z3680⟩,⟨⟨(R u79 Z647 79),(R (R Z5533 u90 90) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6980,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u127 Z2834 127),(R (R Z4737 u76 76) u90 90)⟩,⟨⟨Z922,(R Z5816 u102 102),Z922,Z922⟩,⟨Z2044,Z7432,Z2044,Z2044⟩,(R u127 Z3050 127),(R Z4873 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5022 u76 76) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,(R Z6440 u116 116),Z1304,Z1304⟩,⟨(R u44 Z2255 44),Z7799,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3452⟩,⟨⟨Z406,Z5310,Z406,Z406⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z6800 u88 88),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,(R u49 Z2549 49),Z3763⟩,⟨⟨(R u94 Z709 94),Z5605,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1920 u102 102),(R Z7034 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2885,Z4761⟩,⟨⟨Z990,(R Z5864 u112 112),Z990,Z990⟩,⟨Z2110,(R Z7503 u88 88),Z2110,Z2110⟩,(R (R Z3119 u116 116) u128 128),(R Z4904 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5039 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1392,Z6572,Z1392,Z1392⟩,Z2347,Z3539⟩,⟨⟨Z472,Z5456,Z472,Z472⟩,⟨(R u94 Z1644 94),(R Z6866 u116 116),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R u36 Z2664 36),Z3859⟩,⟨⟨(R u79 Z744 79),(R Z5728 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1938,Z7108,Z1938,Z1938⟩,(R u113 Z2953 113),Z4802⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z6028,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2143,(R (R Z7536 u88 88) u116 116),Z2143,Z2143⟩,Z3194,(R Z4932 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4972 u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1176 u88 88),Z6132,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2181,Z7646,Z2181,Z2181⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z308 15),Z5099,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1412,Z6712,Z1412,Z1412⟩,Z2393,Z3617⟩,⟨⟨Z579,Z5502,Z579,Z579⟩,⟨(R Z1813 u100 100),(R Z6955 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2781,(R Z4096 u76 76)⟩,⟨⟨(R u79 Z786 79),(R (R Z5803 u102 102) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z2031 36),(R Z7399 u88 88),(R u36 Z2031 36),(R u36 Z2031 36)⟩,(R Z3013 u90 90),(R Z4840 u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4998 u76 76) u112 112),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1235,(R Z6354 u88 88),Z1235,Z1235⟩,⟨Z2241,Z7744,Z2241,Z2241⟩,(R u63 Z3271 63)⟩,⟨⟨Z383,Z5220,Z383,Z383⟩,⟨(R Z1471 u30 30),Z6780,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u113 Z2525 113),Z3697⟩,⟨⟨(R u79 Z658 79),(R Z5540 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1831 36),Z6997,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u127 Z2846 127),(R (R Z4742 u76 76) u102 102)⟩,⟨⟨Z950,(R Z5833 u112 112),Z950,Z950⟩,⟨(R u36 Z2048 36),(R Z7450 u116 116),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u127 Z3061 127),Z4881⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z5026 u76 76) u102 102),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1363,Z6492,Z1363,Z1363⟩,⟨(R u44 (R u36 Z2259 36) 44),Z7828,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3458⟩,⟨⟨(R u65 Z434 65),(R Z5424 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6819,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2575 113),Z3773⟩,⟨⟨Z715,Z5636,Z715,Z715⟩,⟨Z1926,(R Z7068 u88 88),Z1926,Z1926⟩,(R (R Z2909 u88 88) u128 128),Z4769⟩,⟨⟨(R u82 Z999 82),(R Z5870 u112 112),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2130,(R Z7508 u88 88),Z2130,Z2130⟩,Z3124,(R Z4914 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5043 u76 76) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1396,(R Z6592 u116 116),Z1396,Z1396⟩,Z2351,Z3555⟩,⟨⟨Z492,Z5461,Z492,Z492⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6885,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2719 49),Z3866⟩,⟨⟨(R u79 Z748 79),Z5737,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1942,Z7131,Z1942,Z1942⟩,Z2961,Z4810⟩,⟨⟨(R u22 Z1086 22),Z6044,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u44 Z2147 44),(R Z7546 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R Z3203 u30 30),(R Z4936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4976 u76 76) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1183 22),Z6156,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2187,Z7653,Z2187,Z2187⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z331 79),Z5145,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1427,Z6722,Z1427,Z1427⟩,(R (R Z2398 u102 102) u112 112),Z3632⟩,⟨⟨Z586,Z5506,Z586,Z586⟩,⟨(R u36 Z1819 36),Z6959,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R Z2802 u86 86) u102 102),(R Z4356 u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5808 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z2035 36),Z7416,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R Z3017 u90 90),(R Z4850 u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5004 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1274,(R Z6372 u88 88),Z1274,Z1274⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z7751 u116 116),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3324⟩,⟨⟨Z394,Z5245,Z394,Z394⟩,⟨(R u94 Z1481 94),Z6786,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u113 Z2530 113),Z3735⟩,⟨⟨Z689,(R (R Z5562 u90 90) u112 112),Z689,Z689⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z7006 u116 116),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,(R u127 Z2852 127),(R (R Z4747 u76 76) u112 112)⟩,⟨⟨(R Z965 u81 81),(R Z5848 u112 112),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z7486 u116 116),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,Z3071,Z4888⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5030 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1371,Z6544,Z1371,Z1371⟩,Z2300,Z3500⟩,⟨⟨(R u65 Z446 65),(R Z5439 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6841,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2598 49),Z3828⟩,⟨⟨(R u15 Z726 15),(R Z5677 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1930,(R Z7085 u88 88),Z1930,Z1930⟩,(R u49 Z2920 49),(R Z4775 u102 102)⟩,⟨⟨Z1023,Z5960,Z1023,Z1023⟩,⟨Z2135,(R Z7522 u88 88),Z2135,Z2135⟩,(R u127 Z3151 127),(R Z4919 u76 76)⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z5049 u76 76),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1400,Z6640,Z1400,Z1400⟩,Z2358,Z3574⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5478 u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6891,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2733 113),Z3875⟩,⟨⟨(R u79 Z753 79),(R Z5749 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1950,(R Z7155 u116 116),Z1950,Z1950⟩,Z2981,(R Z4815 u90 90)⟩,⟨⟨(R (R u22 (R Z1102 u18 18) 22) u30 30),Z6068,(R (R u22 (R Z1102 u18 18) 22) u30 30),(R (R u22 (R Z1102 u18 18) 22) u30 30)⟩,⟨(R u44 Z2152 44),(R Z7551 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u94 Z3212 94),(R Z4955 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4982 u76 76) u102 102),Z35,Z35⟩,⟨Z1189,(R Z6238 u88 88),Z1189,Z1189⟩,⟨(R u44 Z2197 44),Z7671,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z343 79),Z5173,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6734 u88 88),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u63 (R u15 Z2420 15) 63),Z3665⟩,⟨⟨(R u15 Z630 15),(R Z5514 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6974,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,Z2806,(R Z4716 u112 112)⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R Z5812 u102 102) u112 112),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z2040,Z7424,Z2040,Z2040⟩,(R u63 Z3036 63),Z4856⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5009 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z6390 u88 88) u116 116),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z7764,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3418⟩,⟨⟨(R Z402 u88 88),(R Z5294 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u94 Z1530 94),(R Z6794 u88 88),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u49 Z2542 49),Z3759⟩,⟨⟨(R Z696 u30 30),(R (R Z5581 u90 90) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1873,Z7015,Z1873,Z1873⟩,Z2875,Z4751⟩,⟨⟨Z970,(R Z5853 u112 112),Z970,Z970⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z7494 u88 88),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R u44 Z3091 44),(R Z4900 u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5035 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1387,(R Z6560 u116 116),Z1387,Z1387⟩,Z2326,Z3530⟩,⟨⟨(R u65 Z452 65),(R Z5450 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1606,Z6847,Z1606,Z1606⟩,(R u113 Z2634 113),Z3832⟩,⟨⟨(R u15 Z735 15),(R Z5718 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1934,(R Z7091 u88 88),Z1934,Z1934⟩,(R u113 Z2943 113),Z4783⟩,⟨⟨Z1063,Z6000,Z1063,Z1063⟩,⟨(R u44 Z2139 44),(R (R Z7528 u88 88) u116 116),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u127 Z3163 127),(R Z4925 u76 76)⟩⟩,⟨⟨⟨Z275,(R (R Z5053 u76 76) u112 112),Z275,Z275⟩,⟨Z1404,(R Z6664 u116 116),Z1404,Z1404⟩,Z2363,Z3591⟩,⟨⟨(R u15 Z518 15),(R Z5490 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6918 u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u113 Z2744 113),Z3879⟩,⟨⟨(R u15 Z759 15),(R Z5793 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2004,Z7169,Z2004,Z2004⟩,Z2990,(R (R Z4822 u90 90) u112 112)⟩,⟨⟨Z1151,Z6088,Z1151,Z1151⟩,⟨Z2156,(R (R Z7564 u88 88) u116 116),Z2156,Z2156⟩,(R u94 Z3222 94),(R Z4961 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4966 u76 76) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1168,Z6112,Z1168,Z1168⟩,⟨Z2172,(R Z7630 u116 116),Z2172,Z2172⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z5091,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1409,Z6700,Z1409,Z1409⟩,Z2380,Z3614⟩,⟨⟨(R u79 Z555 79),Z5497,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u36 Z1770 36),(R Z6949 u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u22 Z2769 22),(R Z3976 u76 76)⟩,⟨⟨(R u15 Z765 15),(R Z5799 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2028,(R Z7310 u88 88),Z2028,Z2028⟩,Z3003,(R Z4834 u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4990 u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u22 Z1196 22),Z6320,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R Z2236 u108 108),(R Z7738 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3267 63)⟩,⟨⟨Z365,Z5215,Z365,Z365⟩,⟨(R Z1468 u30 30),(R Z6765 u88 88),(R Z1468 u30 30),(R Z1468 u30 30)⟩,Z2478,Z3682⟩,⟨⟨(R u79 Z648 79),(R Z5535 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1828 36),Z6981,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u127 Z2837 127),(R Z4738 u76 76)⟩,⟨⟨Z940,(R Z5824 u112 112),Z940,Z940⟩,⟨Z2045,Z7433,Z2045,Z2045⟩,(R u127 Z3051 127),(R Z4874 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5023 u76 76) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1310 u18 18) u30 30),Z6480,(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z7801,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3454⟩,⟨⟨(R u1 Z414 1),Z5311,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z6803 u88 88) u116 116),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,(R u113 Z2572 113),Z3765⟩,⟨⟨(R u94 Z711 94),Z5606,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1922 u102 102),(R Z7035 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2888,(R Z4764 u112 112)⟩,⟨⟨(R Z991 u18 18),Z5867,(R Z991 u18 18),(R Z991 u18 18)⟩,⟨Z2112,(R Z7504 u88 88),Z2112,Z2112⟩,(R (R Z3120 u108 108) u128 128),(R Z4906 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5040 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1393,Z6576,Z1393,Z1393⟩,Z2348,Z3540⟩,⟨⟨Z475,Z5457,Z475,Z475⟩,⟨(R (R Z1657 u88 88) u128 128),Z6867,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,(R u36 Z2666 36),Z3860⟩,⟨⟨(R u79 Z745 79),(R Z5734 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1939,Z7112,Z1939,Z1939⟩,(R u113 Z2955 113),(R Z4804 u102 102)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z6032,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2144,(R Z7539 u88 88),Z2144,Z2144⟩,(R Z3199 u30 30),(R (R Z4933 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4973 u76 76) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1177 u88 88),Z6136,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2182,(R Z7649 u116 116),Z2182,Z2182⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z309 15),Z5100,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1413,Z6713,Z1413,Z1413⟩,(R (R Z2395 u102 102) u112 112),Z3618⟩,⟨⟨(R u44 Z580 44),(R Z5503 u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1814 u100 100),(R (R Z6956 u88 88) u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2790,(R Z4112 u76 76)⟩,⟨⟨(R u79 Z787 79),(R Z5805 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2032,(R (R Z7408 u88 88) u116 116),Z2032,Z2032⟩,(R Z3014 u90 90),(R Z4845 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5000 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1236,(R Z6356 u88 88),Z1236,Z1236⟩,⟨(R u44 Z2243 44),Z7746,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u63 Z3272 63)⟩,⟨⟨Z386,Z5221,Z386,Z386⟩,⟨(R u94 Z1478 94),Z6781,(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u113 Z2526 113),Z3701⟩,⟨⟨(R u79 Z659 79),(R (R Z5552 u90 90) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z6998 u116 116),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,(R u127 Z2847 127),(R Z4743 u76 76)⟩,⟨⟨Z960,Z5835,Z960,Z960⟩,⟨(R u36 Z2049 36),(R Z7458 u116 116),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u127 Z3062 127),Z4882⟩⟩,⟨⟨⟨Z173,(R (R Z5027 u76 76) u102 102),Z173,Z173⟩,⟨Z1364,Z6534,Z1364,Z1364⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z7830 u116 116),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3460⟩,⟨⟨(R u65 Z437 65),(R (R Z5427 u90 90) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6826 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 (R u82 Z2576 82) 113),Z3813⟩,⟨⟨(R u94 Z716 94),(R Z5647 u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1927,Z7070,Z1927,Z1927⟩,(R (R (R Z2910 u88 88) u116 116) u128 128),(R Z4770 u90 90)⟩,⟨⟨Z1004,(R Z5871 u112 112),Z1004,Z1004⟩,⟨Z2131,(R (R Z7509 u88 88) u116 116),Z2131,Z2131⟩,(R u63 Z3127 63),(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5044 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1397,Z6604,Z1397,Z1397⟩,Z2352,Z3563⟩,⟨⟨Z503,Z5462,Z503,Z503⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6886,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2727 113),Z3868⟩,⟨⟨(R u79 Z749 79),(R Z5743 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1943,Z7133,Z1943,Z1943⟩,Z2965,Z4811⟩,⟨⟨(R u22 Z1092 22),Z6056,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u44 Z2149 44),(R Z7548 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3208,(R (R Z4952 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4977 u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1184 22),(R Z6160 u116 116),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R Z2188 u108 108),(R Z7657 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z334 79),(R Z5158 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1429,Z6724,Z1429,Z1429⟩,(R (R Z2400 u102 102) u112 112),Z3637⟩,⟨⟨Z618,Z5507,Z618,Z618⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6967,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,(R (R Z2803 u86 86) u102 102),Z4364⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5809 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z2036 36),(R Z7420 u116 116),(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3018,Z4851⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5005 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1277,(R Z6376 u88 88),Z1277,Z1277⟩,⟨(R u44 Z2248 44),Z7752,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3325⟩,⟨⟨Z397,(R Z5264 u112 112),Z397,Z397⟩,⟨(R u94 Z1482 94),(R Z6790 u116 116),(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u113 Z2531 113),Z3739⟩,⟨⟨(R Z692 u30 30),(R Z5567 u90 90),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u36 Z1837 36),Z7009,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2855,(R Z4748 u76 76)⟩,⟨⟨(R Z966 u81 81),(R Z5849 u112 112),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z7488,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,(R u44 Z3085 44),Z4892⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5032 u76 76) u112 112),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1375,Z6548,Z1375,Z1375⟩,Z2318,Z3510⟩,⟨⟨(R u65 Z447 65),Z5440,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6842,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2610 49),Z3829⟩,⟨⟨(R u15 Z727 15),(R Z5683 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1931,(R Z7087 u88 88),Z1931,Z1931⟩,(R u49 Z2921 49),Z4776⟩,⟨⟨(R u22 Z1025 22),Z5980,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2136,(R Z7523 u88 88),Z2136,Z2136⟩,(R u127 Z3152 127),(R Z4920 u76 76)⟩⟩,⟨⟨⟨Z262,(R Z5050 u76 76),Z262,Z262⟩,⟨Z1401,(R Z6644 u116 116),Z1401,Z1401⟩,Z2360,Z3575⟩,⟨⟨(R Z510 u90 90),(R Z5479 u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1712,(R Z6898 u116 116),Z1712,Z1712⟩,(R u113 Z2738 113),Z3876⟩,⟨⟨(R u79 Z754 79),Z5750,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1998,Z7156,Z1998,Z1998⟩,Z2983,(R (R Z4817 u90 90) u102 102)⟩,⟨⟨Z1129,Z6072,Z1129,Z1129⟩,⟨Z2153,(R Z7556 u88 88),Z2153,Z2153⟩,(R u94 Z3213 94),(R (R Z4957 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4984 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1192,Z6286,Z1192,Z1192⟩,⟨Z2229,Z7677,Z2229,Z2229⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z346 79),Z5175,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6738,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u63 (R u15 Z2421 15) 63),Z3672⟩,⟨⟨(R u15 Z634 15),(R Z5518 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1824 36),Z6975,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u63 Z2814 63),(R Z4733 u76 76)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5813 u102 102) u112 112),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u36 Z2041 36),Z7427,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u63 Z3037 63),Z4857⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5010 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z6392 u88 88) u116 116),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 Z2252 44),Z7768,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3420⟩,⟨⟨(R Z403 u88 88),(R Z5299 u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u94 Z1536 94),(R Z6796 u88 88),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u49 Z2544 49),Z3760⟩,⟨⟨(R Z697 u30 30),(R (R Z5582 u90 90) u112 112),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1896,Z7018,Z1896,Z1896⟩,Z2878,Z4753⟩,⟨⟨Z976,Z5855,Z976,Z976⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R Z7498 u88 88) u116 116),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,Z3093,Z4901⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5036 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1388,Z6562,Z1388,Z1388⟩,Z2342,Z3531⟩,⟨⟨Z455,Z5451,Z455,Z455⟩,⟨(R Z1629 u30 30),Z6849,(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u113 Z2635 113),Z3842⟩,⟨⟨(R u15 Z741 15),(R (R Z5721 u102 102) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1935,(R (R Z7092 u88 88) u116 116),Z1935,Z1935⟩,(R u113 Z2946 113),(R Z4799 u90 90)⟩,⟨⟨Z1064,Z6016,Z1064,Z1064⟩,⟨(R u44 Z2140 44),(R Z7529 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u127 Z3165 127),(R Z4926 u76 76)⟩⟩,⟨⟨⟨Z284,(R Z5054 u76 76),Z284,Z284⟩,⟨Z1405,Z6668,Z1405,Z1405⟩,Z2364,Z3593⟩,⟨⟨(R u15 Z519 15),Z5491,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6933,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u113 Z2745 113),Z3880⟩,⟨⟨(R u15 Z760 15),(R Z5794 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2009,(R Z7170 u116 116),Z2009,Z2009⟩,Z2992,(R Z4823 u90 90)⟩,⟨⟨Z1153,(R Z6092 u116 116),Z1153,Z1153⟩,⟨Z2167,(R (R Z7565 u88 88) u116 116),Z2167,Z2167⟩,(R u94 Z3223 94),(R (R Z4962 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4968 u76 76) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1171,(R Z6116 u88 88),Z1171,Z1171⟩,⟨Z2179,Z7643,Z2179,Z2179⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z5095,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1410,(R Z6704 u116 116),Z1410,Z1410⟩,Z2381,Z3615⟩,⟨⟨(R u79 Z556 79),(R Z5499 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1808,(R Z6951 u88 88),Z1808,Z1808⟩,(R u22 Z2773 22),Z4044⟩,⟨⟨(R u15 Z767 15),(R Z5800 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2029,(R Z7313 u88 88),Z2029,Z2029⟩,Z3005,Z4835⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4993 u76 76) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1197 22),(R Z6340 u116 116),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R Z2238 u108 108),Z7739,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3268 63)⟩,⟨⟨Z377,(R Z5218 u112 112),Z377,Z377⟩,⟨(R Z1469 u30 30),Z6777,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u49 Z2510 49),Z3686⟩,⟨⟨(R u79 Z656 79),(R (R Z5538 u90 90) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6993,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,(R u127 Z2840 127),(R Z4739 u76 76)⟩,⟨⟨Z948,Z5826,Z948,Z948⟩,⟨Z2046,Z7444,Z2046,Z2046⟩,(R u127 Z3056 127),(R Z4875 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5024 u76 76) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1314 u18 18) u30 30),(R Z6484 u116 116),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z7813,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3455⟩,⟨⟨(R u1 Z415 1),(R Z5418 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z6804 u88 88),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,(R u113 Z2573 113),Z3769⟩,⟨⟨(R u94 Z713 94),(R Z5622 u102 102),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1923,Z7036,Z1923,Z1923⟩,(R (R Z2906 u116 116) u128 128),Z4765⟩,⟨⟨(R Z996 u18 18),Z5868,(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2113,(R Z7505 u88 88),Z2113,Z2113⟩,(R (R (R Z3122 u108 108) u116 116) u128 128),(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5041 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1394,Z6588,Z1394,Z1394⟩,Z2349,Z3542⟩,⟨⟨Z478,Z5459,Z478,Z478⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6873,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2706 49),Z3861⟩,⟨⟨(R u79 Z746 79),Z5735,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1940,Z7116,Z1940,Z1940⟩,(R u113 Z2956 113),Z4805⟩,⟨⟨(R u22 Z1079 22),Z6038,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2145,(R Z7542 u88 88),Z2145,Z2145⟩,(R Z3200 u30 30),(R Z4934 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4974 u76 76) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1179 u88 88),Z6140,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2183 u108 108),Z7650,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z320 15),(R Z5112 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1414,(R Z6717 u88 88),Z1414,Z1414⟩,(R (R Z2396 u102 102) u112 112),Z3619⟩,⟨⟨(R u44 Z581 44),(R Z5504 u112 112),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1815 u100 100),(R Z6957 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2800 u102 102),(R Z4116 u76 76)⟩,⟨⟨(R u79 Z792 79),(R Z5806 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2033,(R Z7410 u88 88),Z2033,Z2033⟩,(R Z3015 u90 90),Z4846⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5001 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1260,(R Z6362 u88 88),Z1260,Z1260⟩,⟨(R u44 Z2245 44),Z7747,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u63 Z3273 63)⟩,⟨⟨Z390,(R Z5232 u90 90),Z390,Z390⟩,⟨(R u94 Z1479 94),Z6783,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u113 Z2527 113),Z3703⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5555 u90 90) u102 102) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6999,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,(R u127 Z2849 127),(R Z4744 u76 76)⟩,⟨⟨Z961,Z5841,Z961,Z961⟩,⟨Z2050,Z7466,Z2050,Z2050⟩,(R u127 Z3063 127),Z4886⟩⟩,⟨⟨⟨Z179,(R (R Z5028 u76 76) u102 102),Z179,Z179⟩,⟨Z1366,Z6536,Z1366,Z1366⟩,⟨(R u44 Z2261 44),(R Z7852 u116 116),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3463⟩,⟨⟨(R u65 Z440 65),(R Z5428 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6827,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 (R u82 Z2577 82) 113),Z3826⟩,⟨⟨(R u94 Z717 94),(R Z5648 u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1928,Z7080,Z1928,Z1928⟩,(R (R (R Z2911 u88 88) u116 116) u128 128),Z4772⟩,⟨⟨(R u82 Z1010 82),Z5872,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2133,(R Z7510 u88 88),Z2133,Z2133⟩,(R u63 Z3128 63),(R (R Z4917 u76 76) u112 112)⟩⟩,⟨⟨⟨Z247,(R Z5045 u76 76),Z247,Z247⟩,⟨Z1398,(R Z6620 u116 116),Z1398,Z1398⟩,Z2356,Z3566⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5463,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6887 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2731 113),Z3873⟩,⟨⟨(R u79 Z750 79),(R Z5747 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1944,Z7135,Z1944,Z1944⟩,Z2977,Z4812⟩,⟨⟨(R (R u22 (R Z1098 u18 18) 22) u30 30),Z6062,(R (R u22 (R Z1098 u18 18) 22) u30 30),(R (R u22 (R Z1098 u18 18) 22) u30 30)⟩,⟨(R u44 Z2150 44),(R (R Z7549 u88 88) u116 116),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u94 Z3210 94),(R Z4953 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4978 u76 76) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1185 22),Z6164,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2189,Z7665,Z2189,Z2189⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z335 79),(R Z5162 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1438,(R Z6728 u116 116),Z1438,Z1438⟩,(R u63 (R u15 Z2411 15) 63),Z3641⟩,⟨⟨(R u15 Z621 15),Z5508,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1821 36),(R Z6968 u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R (R Z2804 u86 86) u102 102),(R Z4617 u102 102)⟩,⟨⟨(R u82 Z906 82),(R Z5810 u102 102),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2038,Z7421,Z2038,Z2038⟩,(R u63 Z3025 63),Z4852⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5007 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6380 u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 Z2249 44),Z7755,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3395⟩,⟨⟨(R Z400 u88 88),Z5265,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1499,Z6791,Z1499,Z1499⟩,(R u113 Z2534 113),Z3756⟩,⟨⟨Z693,(R Z5569 u90 90),Z693,Z693⟩,⟨(R u44 (R u36 Z1838 36) 44),Z7012,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,Z2871,(R Z4749 u76 76)⟩,⟨⟨(R Z967 u81 81),Z5850,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z7489 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z3086,(R Z4898 u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5033 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1376,Z6556,Z1376,Z1376⟩,Z2319,Z3527⟩,⟨⟨(R u65 Z449 65),Z5441,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6845 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2632 113),Z3830⟩,⟨⟨(R u15 Z731 15),(R Z5702 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1932,(R Z7088 u88 88),Z1932,Z1932⟩,(R u49 Z2932 49),Z4781⟩,⟨⟨(R u22 Z1031 22),Z5992,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u44 Z2137 44),(R Z7524 u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u127 Z3153 127),(R Z4922 u76 76)⟩⟩,⟨⟨⟨(R u22 Z263 22),(R (R Z5051 u76 76) u112 112),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1402,Z6648,Z1402,Z1402⟩,Z2361,Z3579⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5484 u112 112),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1737,Z6899,Z1737,Z1737⟩,(R u113 Z2739 113),Z3877⟩,⟨⟨(R u79 Z755 79),Z5752,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2001,Z7159,Z2001,Z2001⟩,Z2984,(R Z4818 u90 90)⟩,⟨⟨Z1130,Z6076,Z1130,Z1130⟩,⟨Z2154,(R Z7562 u88 88),Z2154,Z2154⟩,Z3220,(R Z4958 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4987 u76 76) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1193 22),Z6292,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2230,(R Z7685 u116 116),Z2230,Z2230⟩,(R (R u127 Z3263 127) u128 128)⟩,⟨⟨Z353,(R Z5188 u112 112),Z353,Z353⟩,⟨(R Z1445 u76 76),Z6742,(R Z1445 u76 76),(R Z1445 u76 76)⟩,(R u127 (R u79 Z2443 79) 127),Z3675⟩,⟨⟨(R u79 Z645 79),(R Z5519 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1825 36),Z6978,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u63 Z2815 63),(R Z4734 u76 76)⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z5814 u102 102),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u36 Z2042 36),Z7430,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u127 Z3045 127),Z4858⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5011 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1291,(R Z6396 u88 88),Z1291,Z1291⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z7779 u116 116),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3434⟩,⟨⟨(R Z404 u88 88),Z5301,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u94 Z1542 94),(R Z6798 u88 88),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u49 Z2546 49),Z3761⟩,⟨⟨(R u94 Z705 94),(R Z5585 u90 90),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1918 u102 102),Z7020,(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2882,(R Z4754 u90 90)⟩,⟨⟨Z977,(R Z5858 u112 112),Z977,Z977⟩,⟨Z2083,(R Z7499 u88 88),Z2083,Z2083⟩,Z3101,Z4902⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5037 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1389,Z6564,Z1389,Z1389⟩,Z2344,Z3536⟩,⟨⟨Z459,Z5452,Z459,Z459⟩,⟨(R Z1630 u30 30),(R Z6853 u116 116),(R Z1630 u30 30),(R Z1630 u30 30)⟩,(R u113 Z2636 113),Z3848⟩,⟨⟨(R u79 Z742 79),(R Z5722 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1936,(R Z7093 u88 88),Z1936,Z1936⟩,(R u113 Z2947 113),Z4800⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z6018 u116 116),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2141,(R Z7530 u88 88),Z2141,Z2141⟩,(R u127 Z3166 127),(R (R Z4928 u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z294 u86 86),(R Z5055 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1406,Z6672,Z1406,Z1406⟩,Z2365,Z3594⟩,⟨⟨(R u15 Z531 15),Z5492,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1762 u100 100),Z6934,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2753,Z3881⟩,⟨⟨(R u15 Z762 15),(R Z5796 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2010,Z7172,Z2010,Z2010⟩,Z2994,(R Z4825 u90 90)⟩,⟨⟨Z1154,Z6096,Z1154,Z1154⟩,⟨Z2169,(R Z7566 u88 88),Z2169,Z2169⟩,(R Z3224 u128 128),(R Z4963 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1174,Z6120,Z1174,Z1174⟩,⟨Z2180,Z7644,Z2180,Z2180⟩,(R u63 Z3241 63)⟩,⟨⟨Z300,(R Z5098 u112 112),Z300,Z300⟩,⟨Z1411,(R Z6708 u116 116),Z1411,Z1411⟩,Z2384,Z3616⟩,⟨⟨(R u79 Z557 79),Z5501,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1812 u100 100),(R Z6952 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2774,(R Z4095 u76 76)⟩,⟨⟨(R u15 Z768 15),(R Z5802 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2030,(R Z7319 u88 88),Z2030,Z2030⟩,Z3008,Z4836⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4995 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1198 22),Z6348,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R Z2240 u108 108),Z7741,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3270 63)⟩,⟨⟨Z380,Z5219,Z380,Z380⟩,⟨(R Z1470 u30 30),(R Z6779 u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u49 Z2524 49),Z3688⟩,⟨⟨(R u79 Z657 79),(R Z5539 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1830 36),Z6994,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u127 Z2841 127),(R Z4740 u76 76)⟩,⟨⟨Z949,(R Z5832 u112 112),Z949,Z949⟩,⟨(R u36 Z2047 36),Z7446,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u127 Z3057 127),(R Z4879 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5025 u76 76) u102 102) u112 112),Z141,Z141⟩,⟨Z1362,Z6488,Z1362,Z1362⟩,⟨(R u44 Z2258 44),Z7817,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3456⟩,⟨⟨(R u1 Z426 1),(R Z5420 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z6805 u88 88),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,(R u113 (R u82 Z2574 82) 113),Z3771⟩,⟨⟨(R u94 Z714 94),(R Z5623 u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1925,(R Z7054 u88 88),Z1925,Z1925⟩,(R (R (R Z2907 u88 88) u116 116) u128 128),Z4766⟩,⟨⟨(R u82 Z998 82),(R Z5869 u112 112),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2115,(R Z7506 u88 88),Z2115,Z2115⟩,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R Z4912 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5042 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1395,(R Z6590 u116 116),Z1395,Z1395⟩,Z2350,Z3553⟩,⟨⟨Z484,(R Z5460 u112 112),Z484,Z484⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6881 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2707 49),Z3863⟩,⟨⟨(R u79 Z747 79),Z5736,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1941,Z7117,Z1941,Z1941⟩,(R u113 Z2958 113),(R Z4809 u112 112)⟩,⟨⟨(R u22 Z1080 22),Z6040,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2146,(R Z7544 u88 88),Z2146,Z2146⟩,(R Z3201 u30 30),(R Z4935 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4975 u76 76) u90 90) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1180 u88 88),Z6148,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2186 u108 108),Z7651,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z328 79),(R Z5144 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1425,Z6719,Z1425,Z1425⟩,(R Z2397 u112 112),Z3620⟩,⟨⟨(R u44 Z585 44),(R Z5505 u112 112),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1817,(R Z6958 u88 88),Z1817,Z1817⟩,(R Z2801 u86 86),(R Z4120 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5807 u102 102) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2034,Z7414,Z2034,Z2034⟩,(R Z3016 u90 90),Z4847⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5003 u76 76) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1273,(R Z6364 u88 88),Z1273,Z1273⟩,⟨(R u44 Z2246 44),Z7750,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u63 Z3274 63)⟩,⟨⟨Z392,Z5236,Z392,Z392⟩,⟨(R u94 Z1480 94),Z6784,(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R u113 Z2528 113),Z3733⟩,⟨⟨Z671,(R (R Z5556 u90 90) u102 102),Z671,Z671⟩,⟨(R u36 Z1834 36),Z7000,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u127 Z2850 127),(R Z4746 u76 76)⟩,⟨⟨(R Z964 u81 81),(R Z5847 u112 112),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2066,(R Z7471 u116 116),Z2066,Z2066⟩,Z3068,Z4887⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5029 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1367,Z6540,Z1367,Z1367⟩,(R u44 (R u36 Z2262 36) 44),Z3467⟩,⟨⟨(R u65 Z441 65),Z5436,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6839,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2597 49),Z3827⟩,⟨⟨Z719,Z5650,Z719,Z719⟩,⟨Z1929,(R Z7083 u88 88),Z1929,Z1929⟩,Z2912,Z4773⟩,⟨⟨(R (R Z1021 u88 88) u116 116),Z5956,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2134,(R Z7511 u88 88),Z2134,Z2134⟩,(R u63 Z3140 63),(R Z4918 u76 76)⟩⟩,⟨⟨⟨(R u22 Z259 22),(R (R Z5047 u76 76) u112 112),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1399,Z6624,Z1399,Z1399⟩,Z2357,Z3572⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5477 u102 102) u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6889,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2732 113),Z3874⟩,⟨⟨(R u79 Z751 79),(R Z5748 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1948,Z7136,Z1948,Z1948⟩,Z2978,(R Z4813 u90 90)⟩,⟨⟨(R (R u22 (R Z1101 u18 18) 22) u30 30),Z6064,(R (R u22 (R Z1101 u18 18) 22) u30 30),(R (R u22 (R Z1101 u18 18) 22) u30 30)⟩,⟨(R u44 Z2151 44),(R Z7550 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3211,(R Z4954 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4980 u76 76),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u22 Z1186 22),Z6168,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u44 Z2191 44),(R Z7670 u116 116),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z340 79),(R Z5163 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6729,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,(R u63 (R u15 Z2417 15) 63),Z3661⟩,⟨⟨(R u15 Z622 15),(R Z5510 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1822 36),Z6972,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2805 u86 86) u102 102),(R Z4620 u102 102)⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R Z5811 u102 102) u112 112),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨Z2039,Z7422,Z2039,Z2039⟩,(R u63 Z3031 63),(R Z4855 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5008 u76 76) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6388 u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z7758,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3399⟩,⟨⟨Z401,Z5266,Z401,Z401⟩,⟨(R u94 Z1529 94),(R Z6793 u88 88),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u113 (R Z2540 u81 81) 113),Z3758⟩,⟨⟨(R Z695 u30 30),(R (R Z5573 u90 90) u112 112),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1871,Z7014,Z1871,Z1871⟩,Z2872,(R Z4750 u76 76)⟩,⟨⟨(R Z969 u81 81),Z5851,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z7491 u88 88),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u44 Z3087 44),(R Z4899 u112 112)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5034 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1382,(R Z6558 u116 116),Z1382,Z1382⟩,Z2321,Z3528⟩,⟨⟨(R u65 Z450 65),Z5447,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6846,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2633 113),Z3831⟩,⟨⟨(R u15 Z732 15),(R Z5703 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1933,(R Z7089 u88 88),Z1933,Z1933⟩,(R u113 Z2940 113),Z4782⟩,⟨⟨(R u22 Z1032 22),Z5994,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u44 Z2138 44),(R Z7527 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u127 Z3154 127),(R Z4924 u76 76)⟩⟩,⟨⟨⟨(R u22 Z267 22),(R (R Z5052 u76 76) u112 112),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1403,Z6652,Z1403,Z1403⟩,Z2362,Z3589⟩,⟨⟨Z512,Z5486,Z512,Z512⟩,⟨(R (R Z1759 u100 100) u102 102),Z6900,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u113 Z2743 113),Z3878⟩,⟨⟨(R u79 Z757 79),(R (R Z5792 u102 102) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2002,Z7162,Z2002,Z2002⟩,Z2986,(R Z4819 u90 90)⟩,⟨⟨Z1150,Z6080,Z1150,Z1150⟩,⟨Z2155,(R Z7563 u88 88),Z2155,Z2155⟩,(R u94 Z3221 94),(R Z4959 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4988 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1194 22),Z6310,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2231,Z7687,Z2231,Z2231⟩,(R u63 Z3265 63)⟩,⟨⟨Z356,(R Z5208 u90 90),Z356,Z356⟩,⟨(R (R Z1446 u76 76) u90 90),Z6746,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,(R u127 (R u79 Z2446 79) 127),Z3677⟩,⟨⟨(R u79 Z646 79),(R Z5525 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z6979 u116 116),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R u63 Z2826 63),(R Z4736 u76 76)⟩,⟨⟨Z917,(R Z5815 u102 102),Z917,Z917⟩,⟨(R u36 Z2043 36),(R Z7431 u116 116),(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R u127 Z3049 127),(R (R Z4872 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5021 u76 76) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1298,(R Z6400 u88 88),Z1298,Z1298⟩,⟨(R u44 Z2254 44),Z7796,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3451⟩,⟨⟨(R Z405 u88 88),(R Z5308 u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z6799 u88 88),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,(R u49 Z2547 49),Z3762⟩,⟨⟨(R u94 Z707 94),Z5601,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1919 u102 102),Z7032,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2883,Z4760⟩,⟨⟨Z980,Z5860,Z980,Z980⟩,⟨Z2108,(R Z7502 u88 88),Z2108,Z2108⟩,(R (R (R Z3118 u108 108) u116 116) u128 128),Z4903⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5038 u76 76) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1390,Z6568,Z1390,Z1390⟩,Z2345,Z3538⟩,⟨⟨Z471,(R Z5455 u102 102),Z471,Z471⟩,⟨Z1631,Z6854,Z1631,Z1631⟩,(R Z2645 u116 116),Z3854⟩,⟨⟨(R u79 Z743 79),(R Z5723 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1937,(R Z7094 u88 88),Z1937,Z1937⟩,(R u113 Z2952 113),Z4801⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z6020 u116 116),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2142,(R Z7532 u88 88),Z2142,Z2142⟩,Z3177,(R Z4930 u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),(R Z5056 u76 76),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1407,(R Z6692 u116 116),Z1407,Z1407⟩,Z2367,Z3595⟩,⟨⟨(R u79 Z550 79),Z5493,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1763 u102 102),(R Z6943 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2767,Z3882⟩,⟨⟨(R u15 Z763 15),(R Z5797 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2025,(R Z7293 u88 88),Z2025,Z2025⟩,Z2997,Z4827⟩,⟨⟨Z1155,Z6100,Z1155,Z1155⟩,⟨Z2170,Z7576,Z2170,Z2170⟩,(R u63 Z3232 63),(R Z4964 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18929 ok18929)
