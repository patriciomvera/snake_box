import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s35563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 134153707094086) (lf 57349)) (node (lf 303139) (lf 702640710196887568) (lf 303139) (lf 303139)) (node (lf 120410953392339) (lf 1008911876090232884) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 891820491177246788) (lf 7852679219) (lf 7852679219))) (node (node (lf 9740061028098951421956) (lf 102265520676922) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 8633913990596238000266) (lf 138546787024920) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51133398212635) (lf 138552290541646) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615707) (lf 801715503818375176) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570256915) (lf 1080956280485314600) (lf 5570256915) (lf 5570256915)) (node (lf 11585104751532957909018) (lf 963886878959517724) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876069) (lf 1099000913752653832) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 972886377069330444) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361547) (lf 981886984287633466) (lf 10537361547) (lf 10537361547)) (node (lf 47834057990151) (lf 1008900880973856812) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943787) (lf 134155384815652) (lf 16040943787) (lf 16040943787)) (node (lf 3326247) (lf 1062957271447273508) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3162467) (lf 15838576732) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 8264916043329066860560) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117112149942421) (lf 1008926169741606964) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 1062972120760156228) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 963859940119330832) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 123159530176536) (lf 131403384938639) (lf 131403384938639)) (node (lf 1567320846489067610) (lf 981901280824475726) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727732019293) (lf 111059801817096) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15944596496389) (lf 116561320181804) (lf 15944596496389) (lf 15944596496389)) (node (lf 16980074669) (lf 8264916056523206393896) (lf 16980074669) (lf 16980074669)) (node (lf 16443547845) (lf 122608834625548) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 9002776801278559600660) (lf 3326211) (lf 3326211))) (node (node (lf 10478164982626875817996) (lf 1736739) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1663051) (lf 138550008840236) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 14966669354) (lf 132507057873069) (lf 132507057873069)) (node (lf 3522871) (lf 97867675353126) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3309933) (lf 972886377337913414) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 954876380364521488) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 65426915254343) (lf 14228602938) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 1044946171204460618) (lf 2023543) (lf 2023543))) (node (node (lf 1140973575) (lf 14228676632) (lf 1140973575) (lf 1140973575)) (node (lf 133603213598867) (lf 8043555121041219354652) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555800609) (lf 8265123247394833252438) (lf 53332555800609) (lf 53332555800609)) (node (lf 1056887) (lf 8560262102494514708488) (lf 1056887) (lf 1056887))) (node (node (lf 1677910035) (lf 963877534318641198) (lf 1677910035) (lf 1677910035)) (node (lf 1581247) (lf 102265856147496) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 882810540257738772) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 9002893894868871446548) (lf 3457297) (lf 3457297))) (node (node (lf 1319063) (lf 16913031292) (lf 1319063) (lf 1319063)) (node (lf 1663173) (lf 981880382318608430) (lf 1663173) (lf 1663173)) (node (lf 7584211023) (lf 13154115652) (lf 7584211023) (lf 7584211023)) (node (lf 3195205) (lf 108863060230186) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 3309943) (lf 11208351879) (lf 11208351879)) (node (lf 32438747488267) (lf 11274616856) (lf 32438747488267) (lf 32438747488267)) (node (lf 9076798002144061472918) (lf 138551351017536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577896665) (lf 765686706262343688) (lf 16577896665) (lf 16577896665))) (node (node (lf 7600842263877932630150) (lf 981874339434151964) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11437512784544503480342) (lf 954865386053386268) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 106994141370981130044981282) (lf 1004396184519131144) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056383) (lf 129749620129804) (lf 2056383) (lf 2056383))) (node (node (lf 10330320810210796666888) (lf 131952334995508) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1614019) (lf 963886879764824104) (lf 1614019) (lf 1614019)) (node (lf 16175145129) (lf 516132) (lf 16175145129) (lf 16175145129)) (node (lf 3522845) (lf 13153894436) (lf 3522845) (lf 3522845))) (node (node (lf 4362346525) (lf 1008923977362178134) (lf 4362346525) (lf 4362346525)) (node (lf 131405532717255) (lf 8265069182209072152622) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 15839256684) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342667) (lf 129754318340146) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155655) (lf 3244381) (lf 129755928952906) (lf 155655)) (node (lf 1368227) (lf 8264843985735028801552) (lf 1368227) (lf 1368227)) (node (lf 120410819158163) (lf 1736756) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255332403) (lf 909834883244310596) (lf 8255332403) (lf 8255332403))) (node (node (lf 79174032212100) (lf 89619861536784) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926403964965) (lf 981890277923356696) (lf 59926403964965) (lf 59926403964965)) (node (lf 138003407855819) (lf 16107864176) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 1062924286098178056) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 107213926858796) (lf 12013707411) (lf 12013707411)) (node (lf 16845856947) (lf 1135023664799907868) (lf 16845856947) (lf 16845856947)) (node (lf 7047258149) (lf 14965571596) (lf 7047258149) (lf 7047258149)) (node (lf 2105537) (lf 1062977062656868364) (lf 2105537) (lf 2105537))) (node (node (lf 14698111123) (lf 1135009371618508858) (lf 14698111123) (lf 14698111123)) (node (lf 12027736546106338197510) (lf 7896026213243641315372) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 1004400584578973734) (lf 1941613) (lf 1941613)) (node (lf 3326251) (lf 972888576092618788) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335443) (lf 3309923) (lf 134156257230956) (lf 1335443)) (node (lf 56628540153895) (lf 116557896646672) (lf 56628540153895) (lf 56628540153895)) (node (lf 134704738771093) (lf 102266795671606) (lf 134704738771093) (lf 134704738771093)) (node (lf 1675407238955417700) (lf 1004413780866187334) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 909820593553129611) (lf 92369915805720) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1071961176664227982) (lf 1135026961187029016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1567320846489067548) (lf 8265105228598277226574) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 14020102025499227619420) (lf 127552476479496) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10182836931263069331474) (lf 981891932693938220) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 16980123805) (lf 8264925063722461151272) (lf 16980123805) (lf 16980123805)) (node (lf 7047274567) (lf 122609640030220) (lf 7047274567) (lf 7047274567)) (node (lf 3227913) (lf 111060607123476) (lf 3227913) (lf 3227913))) (node (node (lf 87971467575444) (lf 14362894422) (lf 87971467575444) (lf 87971467575444)) (node (lf 12175256455500754599946) (lf 981901278542774316) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177957) (lf 1004410480452206634) (lf 16175177957) (lf 16175177957)) (node (lf 3473723) (lf 118758396592166) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221666949) (lf 3408241) (lf 8560262143176444936274) (lf 13221666949)) (node (lf 1384489) (lf 8265105194513416765456) (lf 1384489) (lf 1384489)) (node (lf 65426780905495) (lf 131953878499386) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 115455097012306) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301723147) (lf 138551552344088) (lf 5301723147) (lf 5301723147)) (node (lf 1089973376418857106) (lf 7084333436405832597532) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12987084341976450662432) (lf 9298167939321234718810) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007727) (lf 8707908112678497615880) (lf 1007727) (lf 1007727))) (node (node (lf 5838659603) (lf 426019) (lf 5838659603) (lf 5838659603)) (node (lf 1581121) (lf 7600923341861002149928) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 909808494965243924) (lf 1908841) (lf 1908841)) (node (lf 3195157) (lf 9003056024455457079316) (lf 3195157) (lf 3195157))) (node (node (lf 1269911) (lf 1008919577168183374) (lf 1269911) (lf 1269911)) (node (lf 15839346884) (lf 7084387489496965791790) (lf 15839346884) (lf 15839346884)) (node (lf 7449731119) (lf 13556768842) (lf 7449731119) (lf 7449731119)) (node (lf 3342661) (lf 11409260586) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 102816082665643) (lf 11543085080) (lf 102816082665643) (lf 102816082665643)) (node (lf 189122443157590) (lf 1008922877649223744) (lf 189122443157590) (lf 189122443157590)) (node (lf 17248985321) (lf 972852292208394248) (lf 17248985321) (lf 17248985321))) (node (node (lf 1224988445433233416) (lf 774711505823563816) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12282290327) (lf 8265006121918684200988) (lf 12282290327) (lf 12282290327)) (node (lf 1876163) (lf 14966390792) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 11408850956) (lf 1958111) (lf 1958111))) (node (node (lf 10330573015638421454856) (lf 12215148598) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1613893) (lf 8265105207707556298792) (lf 1613893) (lf 1613893)) (node (lf 8255283307) (lf 107764957872164) (lf 8255283307) (lf 8255283307)) (node (lf 3473695) (lf 14496235556) (lf 3473695) (lf 3473695))) (node (node (lf 6509830169) (lf 1135026963804553306) (lf 6509830169) (lf 6509830169)) (node (lf 1695889) (lf 12214255668) (lf 1695889) (lf 1695889)) (node (lf 1657395039200723052) (lf 16375513183) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3457359) (lf 115461874925636) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 127557442535506) (lf 1106053)) (node (lf 29139809902597) (lf 954855489643282448) (lf 29139809902597) (lf 29139809902597)) (node (lf 8043744303020015894674) (lf 16107044916) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846332147) (lf 1004418178778546244) (lf 16846332147) (lf 16846332147))) (node (node (lf 92368641532036) (lf 89619861766160) (lf 92368641532036) (lf 92368641532036)) (node (lf 15839109290) (lf 1736728) (lf 15839109290) (lf 15839109290)) (node (lf 999919527894007962) (lf 131955757547606) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16980598971) (lf 7969741112153366380552) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 878304193461829676) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 6715389554328785485864) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 1564684) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 882786895388770324) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 13087801408) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118211393151111) (lf 8265006130714777223212) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930605) (lf 1004418176765280294) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457327) (lf 1062968266563715108) (lf 3457327) (lf 3457327)))) (node (node (node (lf 872488965) (lf 3260777) (lf 9003056040948131495986) (lf 872488965)) (node (lf 96218610196615) (lf 105562780467216) (lf 96218610196615) (lf 96218610196615)) (node (lf 1098997070630109332) (lf 14228570166) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1675407238955302964) (lf 1098987173548294214) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 80999653353768227677749252) (lf 10939170840) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 63225878454323) (lf 92369446043676) (lf 63225878454323) (lf 63225878454323)) (node (lf 778327) (lf 1008923978503028822) (lf 778327) (lf 778327)) (node (lf 16980599029) (lf 7969795155348894924808) (lf 16980599029) (lf 16980599029))) (node (node (lf 117108525670547) (lf 1135014320024813612) (lf 117108525670547) (lf 117108525670547)) (node (lf 138551351525532) (lf 11274715176) (lf 138551351525532) (lf 138551351525532)) (node (lf 7986798631) (lf 127550328922124) (lf 7986798631) (lf 7986798631)) (node (lf 3195149) (lf 127553281785876) (lf 3195149) (lf 3195149))) (node (node (lf 778273) (lf 15033983072) (lf 778273) (lf 778273)) (node (lf 14698537163) (lf 8265123224305089069100) (lf 14698537163) (lf 14698537163)) (node (lf 16175177901) (lf 1004421475568648234) (lf 16175177901) (lf 16175177901)) (node (lf 3375425) (lf 134151559610406) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 3539313) (lf 8707908156658962727000) (lf 2617319431)) (node (lf 57727112224777) (lf 10469212184) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311441748119) (lf 1135023666813173818) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023639) (lf 122610042765400) (lf 2023639) (lf 2023639))) (node (node (lf 9731956871) (lf 89620667072540) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412501) (lf 837755296490618908) (lf 64324987412501) (lf 64324987412501)) (node (lf 843877) (lf 122609103093823) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 9932275724) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 113260637044788) (lf 12282159239) (lf 12282159239)) (node (lf 1441222253865320480) (lf 9298023796645367906344) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282160193960349040680) (lf 1004421474092253204) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375385) (lf 972868784883023908) (lf 3375385) (lf 3375385))) (node (node (lf 1237135) (lf 117661972848726) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339913230) (lf 8043645202929371578414) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194287) (lf 14497079384) (lf 16175194287) (lf 16175194287)) (node (lf 3260743) (lf 9002812842170206535722) (lf 3260743) (lf 3260743)))) (node (node (node (lf 22541129293831) (lf 3539325) (lf 22541129293831) (lf 22541129293831)) (node (lf 129205167038635) (lf 864786790262095896) (lf 129205167038635) (lf 129205167038635)) (node (lf 14564384981) (lf 8855446067257749012544) (lf 14564384981) (lf 14564384981)) (node (lf 2007273) (lf 6567707497755597504520) (lf 2007273) (lf 2007273))) (node (node (lf 9731956873) (lf 92363473453096) (lf 9731956873) (lf 9731956873)) (node (lf 9076653868811560468630) (lf 14228357148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 1004410478170505224) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 13288128524) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 116561320263734) (lf 3959660571) (lf 3959660571)) (node (lf 1459221259480481796) (lf 8855446054063609479208) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255266891) (lf 111057050353700) (lf 8255266891) (lf 8255266891)) (node (lf 3195173) (lf 16375513124) (lf 3195173) (lf 3195173))) (node (node (lf 10805813393) (lf 1135030259721961539) (lf 10805813393) (lf 10805813393)) (node (lf 1974417) (lf 12482723892) (lf 1974417) (lf 1974417)) (node (lf 16175194349) (lf 1004411580500721714) (lf 16175194349) (lf 16175194349)) (node (lf 3227987) (lf 129755526299716) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 127557845188696) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 7084324422609508073488) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 119311307530437) (lf 119860995244084) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880243) (lf 122608700588100) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885787659) (lf 10939924496) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 16107044888) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725987057755) (lf 138553095848026) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 8707628889501600137224) (lf 16846250171) (lf 16846250171))) (node (node (lf 1220629) (lf 11543273516) (lf 1220629) (lf 1220629)) (node (lf 12953542829) (lf 7600833269868454576168) (lf 12953542829) (lf 12953542829)) (node (lf 16443580645) (lf 107764957872140) (lf 16443580645) (lf 16443580645)) (node (lf 3260675) (lf 1062930883167944724) (lf 3260675) (lf 3260675))) (node (node (lf 51129505521677) (lf 1008911880586788928) (lf 51129505521677) (lf 51129505521677)) (node (lf 963883583311200390) (lf 117659287601196) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788191944845590572) (lf 1062972118746890278) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3326259) (lf 1062977062656868388) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 9003056050843736145988) (lf 1409392645)) (node (lf 100617059360903) (lf 119856431841296) (lf 100617059360903) (lf 100617059360903)) (node (lf 1761367) (lf 138550679928886) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 972888576562495562) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887652997285959254020) (lf 286744) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 92487031301390908245950482) (lf 8264898035527627112476) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1827031) (lf 1135026967092887642) (lf 1827031) (lf 1827031)) (node (lf 17249050861) (lf 7969903241739952013320) (lf 17249050861) (lf 17249050861))) (node (node (lf 116558232961156) (lf 11677319203) (lf 116558232961156) (lf 116558232961156)) (node (lf 532543) (lf 1080956277062271016) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 1004396185324437524) (lf 15638257863) (lf 15638257863)) (node (lf 3326221) (lf 7305712375291212873748) (lf 3326221) (lf 3326221))) (node (node (lf 188431) (lf 16107724912) (lf 188431) (lf 188431)) (node (lf 14698504331) (lf 864786790262145070) (lf 14698504331) (lf 14698504331)) (node (lf 9298240007368016167084) (lf 1099000916034355242) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3506497) (lf 1044926379995136038) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (node (lf 15637749897) (lf 1134992876326060056) (lf 15637749897) (lf 15637749897)) (node (lf 135804116066455) (lf 117660629778496) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 1099005865245966440) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 10940022812) (lf 13892706443) (lf 13892706443)) (node (lf 65424633258023) (lf 981870486713958428) (lf 65424633258023) (lf 65424633258023)) (node (lf 942183) (lf 122604673400840) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 97859890610188) (lf 2105535) (lf 2105535))) (node (node (lf 13745439023113) (lf 119857706909748) (lf 13745439023113) (lf 13745439023113)) (node (lf 565315) (lf 119858042454056) (lf 565315) (lf 565315)) (node (lf 16175145191) (lf 1062972117538930708) (lf 16175145191) (lf 16175145191)) (node (lf 3391773) (lf 909820588183601188) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140627507527822) (lf 123159530725472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893197967) (lf 119858445107246) (lf 13893197967) (lf 13893197967)) (node (lf 16040911023) (lf 1826908) (lf 16040911023) (lf 16040911023)) (node (lf 3195211) (lf 115460666966066) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9739988966106397196292) (lf 3506559) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204361715851) (lf 105557411659800) (lf 129204361715851) (lf 129204361715851)) (node (lf 1794139) (lf 117661569302606) (lf 1794139) (lf 1794139)) (node (lf 1908953) (lf 9002677715489687502856) (lf 1908953) (lf 1908953))) (node (node (lf 3422724115) (lf 11275624488) (lf 3422724115) (lf 3422724115)) (node (lf 1581225) (lf 131951865233436) (lf 1581225) (lf 1581225)) (node (lf 1925283) (lf 1004421473286946824) (lf 1925283) (lf 1925283)) (node (lf 8657969217) (lf 753676) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959644171) (lf 12483584058) (lf 3959644171) (lf 3959644171)) (node (lf 15369543813) (lf 954858790057263148) (lf 15369543813) (lf 15369543813)) (node (lf 16846266603) (lf 6376095780) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 1044932977064558628) (lf 3326245) (lf 3326245))) (node (node (lf 15100813457) (lf 864770297587499024) (lf 15100813457) (lf 15100813457)) (node (lf 63227757748243) (lf 1135009369000722484) (lf 63227757748243) (lf 63227757748243)) (node (lf 1153054011731837160) (lf 97862910967858) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3359063) (lf 118760544075846) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 118760812511306) (lf 90117)) (node (lf 319523) (lf 7084252365015470014480) (lf 319523) (lf 319523)) (node (lf 133605092925651) (lf 1080969471201902644) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986896979) (lf 891820484734795844) (lf 7986896979) (lf 7986896979))) (node (node (lf 92918464454791) (lf 105564055560256) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913991695749628042) (lf 12214255640) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 104575551798932480008470554) (lf 14363033686) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615675) (lf 882780298319003656) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 1134999476013858856) (lf 5570453523) (lf 5570453523)) (node (lf 11585104751532957843482) (lf 981901277469032476) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315726437) (lf 81370235961356) (lf 7315726437) (lf 7315726437)) (node (lf 17249050817) (lf 1044953867785797644) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550643867) (lf 1008908582051905594) (lf 12550643867) (lf 12550643867)) (node (lf 56630687883271) (lf 1080958476085526572) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250187) (lf 1004396186532397094) (lf 16846250187) (lf 16846250187)) (node (lf 3162411) (lf 1098986069003108388) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3195235) (lf 16375513180) (lf 1204363)) (node (lf 1368103) (lf 95667175669776) (lf 1368103) (lf 1368103)) (node (lf 134704470319253) (lf 1080983764853276724) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 1098986074036666436) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 981874338628845584) (lf 13624270987) (lf 13624270987)) (node (lf 855780147877691534) (lf 138552693194776) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1567305453124927516) (lf 1008922878588747854) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 70926889558109) (lf 115457848393736) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 29139004497941) (lf 963864889196724268) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980074653) (lf 8855211866882985787432) (lf 16980074653) (lf 16980074653)) (node (lf 1099008067021611204) (lf 111057050353676) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3350935) (lf 97866467393556) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875768844) (lf 1736867) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 58829979639883) (lf 954876382243569708) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484331) (lf 1004400584847409194) (lf 16980484331) (lf 16980484331)) (node (lf 3359035) (lf 107763280150566) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3342701) (lf 8560262138778398425162) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 981901276663726096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48934106488855) (lf 117660227125306) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896983) (lf 1062972121162809418) (lf 7986896983) (lf 7986896983))) (node (node (lf 3154255887) (lf 123158389325848) (lf 3154255887) (lf 3154255887)) (node (lf 837769598262853778) (lf 8264916049926136627228) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12986944728738600517664) (lf 8855446079352376918102) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1056879) (lf 8707836055084459556872) (lf 1056879) (lf 1056879))) (node (node (lf 1677910023) (lf 1008913530592428078) (lf 1677910023) (lf 1677910023)) (node (lf 1564859) (lf 954865386858692648) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 882786897200971796) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 9002902902068126203924) (lf 3490065) (lf 3490065))) (node (node (lf 1319055) (lf 963883580894396494) (lf 1319055) (lf 1319055)) (node (lf 1941707) (lf 1008901980485484590) (lf 1941707) (lf 1941707)) (node (lf 7584210991) (lf 14966882372) (lf 7584210991) (lf 7584210991)) (node (lf 3227973) (lf 111062083518506) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 58827831894059) (lf 116559507161112) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798001593970114710) (lf 8043708263219759530048) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 9126903816) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 981891931620196380) (lf 1187857) (lf 1187857)) (node (lf 12282388647) (lf 105563585773596) (lf 12282388647) (lf 12282388647)) (node (lf 1892581) (lf 9127321608) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 134148203511820) (lf 2023663) (lf 2023663))) (node (node (lf 84628054144109948558278664) (lf 131954482479156) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1630403) (lf 981901278274338856) (lf 1630403) (lf 1630403)) (node (lf 1080992019110461608) (lf 1564708) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359007) (lf 13288128548) (lf 3359007) (lf 3359007))) (node (node (lf 6509830173) (lf 1135024762163740739) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092016033906830) (lf 981901278676992046) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084186217) (lf 15838576735) (lf 70926084186217) (lf 70926084186217)) (node (lf 3359055) (lf 134152364916786) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155659) (lf 3277149) (lf 134153975529546) (lf 155659)) (node (lf 1400995) (lf 8855139796094808195088) (lf 1400995) (lf 1400995)) (node (lf 133605361377491) (lf 14362001460) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 1004413780731969604) (lf 7718199347) (lf 7718199347))) (node (node (lf 756683911430455428) (lf 734172510832263184) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403964941) (lf 1008911876090232856) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410684874907) (lf 16913170556) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599027) (lf 1098953083654012936) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161191059) (lf 819749701120606252) (lf 14161191059) (lf 14161191059)) (node (lf 12550758555) (lf 8855446047466539712540) (lf 12550758555) (lf 12550758555)) (node (lf 7852630117) (lf 122606686879756) (lf 7852630117) (lf 7852630117)) (node (lf 17248952513) (lf 765693303332306964) (lf 17248952513) (lf 17248952513))) (node (node (lf 12550627467) (lf 12885426211) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504384708614) (lf 954865387127128108) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930667) (lf 882796792805621798) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359023) (lf 972892974139195428) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3342691) (lf 9002893911361545863218) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1134986279256490000) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 134704470204565) (lf 954865387798216758) (lf 134704470204565) (lf 134704470204565)) (node (lf 1675407238955417652) (lf 1004418178912763974) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 15944059559947) (lf 107213658325016) (lf 15944059559947) (lf 15944059559947)) (node (lf 8781505959233624260750) (lf 1135030259721961496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826911) (lf 9298122896727891165262) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227553884) (lf 129751499767816) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10182836929063844724740) (lf 1008900885470511148) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16979959965) (lf 819747494782468136) (lf 16979959965) (lf 16979959965)) (node (lf 7047274535) (lf 118753631862796) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 115458653700116) (lf 3293449) (lf 3293449))) (node (node (lf 270363) (lf 14631067738) (lf 270363) (lf 270363)) (node (lf 12175328513094792527882) (lf 1008922876307046444) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507057823917) (lf 1004411579963850794) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506491) (lf 11140825126) (lf 3506491) (lf 3506491)))) (node (node (node (lf 107762072748165) (lf 3457393) (lf 1044953867785830488) (lf 107762072748165)) (node (lf 22542605918217) (lf 8265123208911926280208) (lf 22542605918217) (lf 22542605918217)) (node (lf 103366625961301253300994070) (lf 138550948364346) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798700558169410289718) (lf 122609640112210) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5301723143) (lf 878294296783290396) (lf 5301723143) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 95667980976156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101272225) (lf 9298240000213807661152) (lf 15101272225) (lf 15101272225)) (node (lf 1007711) (lf 9003074032256896827400) (lf 1007711) (lf 1007711))) (node (node (lf 5838921751) (lf 1335348) (lf 5838921751) (lf 5838921751)) (node (lf 175926223028256) (lf 954868685393625128) (lf 175926223028256) (lf 175926223028256)) (node (lf 62129454243881) (lf 1004413777510744084) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277077) (lf 11140382756) (lf 3277077) (lf 3277077))) (node (node (lf 1269903) (lf 1008919579315667022) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 102266258800686) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 14966931530) (lf 16175194347) (lf 16175194347)) (node (lf 3162439) (lf 127554758180906) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218878664843) (lf 116559775629336) (lf 96218878664843) (lf 96218878664843)) (node (lf 189121973370904) (lf 1135023667215827008) (lf 189121973370904) (lf 189121973370904)) (node (lf 17248985305) (lf 1062924286097981448) (lf 17248985305) (lf 17248985305))) (node (node (lf 1224996691971784716) (lf 878296496611885096) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16577388711) (lf 8855301932278463594524) (lf 16577388711) (lf 16577388711)) (node (lf 1876131) (lf 1004400582565707784) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 972870983906312204) (lf 1958079) (lf 1958079))) (node (node (lf 10330573015638421438472) (lf 13087719478) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 178127595151426) (lf 9298122875837170237480) (lf 178127595151426) (lf 178127595151426)) (node (lf 7315742795) (lf 107758515421220) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 753700) (lf 3490079) (lf 3490079))) (node (node (lf 4362346513) (lf 1135026965952036954) (lf 4362346513) (lf 4362346513)) (node (lf 16174932113) (lf 927841584031383604) (lf 16174932113) (lf 16174932113)) (node (lf 1657395039200723048) (lf 16376389748) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3490127) (lf 118760409858116) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 129756465823826) (lf 1138821)) (node (lf 55528894308389) (lf 8264898028930557345808) (lf 55528894308389) (lf 55528894308389)) (node (lf 8929188018558074372242) (lf 16912449588) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 1004421477313478724) (lf 16443662547) (lf 16443662547))) (node (node (lf 1138699) (lf 819744752043212816) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 14362001432) (lf 1433647) (lf 1433647)) (node (lf 1126021967331868826) (lf 138552827412566) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846315739) (lf 747672311108517896) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 864785697394393132) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109995) (lf 6862963506918730334248) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564517) (lf 778252) (lf 7852564517) (lf 7852564517)) (node (lf 3195139) (lf 891794094777729044) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 927847087293972544) (lf 1286173) (lf 1286173)) (node (lf 127007486173319) (lf 8855301941074556616748) (lf 127007486173319) (lf 127007486173319)) (node (lf 68726792429613) (lf 1004421475300212774) (lf 68726792429613) (lf 68726792429613)) (node (lf 3506479) (lf 1098997064119549988) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 7453376426261984362564) (lf 1409359877)) (node (lf 127005338443943) (lf 8265006115321614434320) (lf 127005338443943) (lf 127005338443943)) (node (lf 9002984002601856041108) (lf 117659958689846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549875) (lf 1099000917913403462) (lf 16980549875) (lf 16980549875))) (node (node (lf 9887580933094851559428) (lf 13086654488) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 32439284424723) (lf 954855490448588828) (lf 32439284424723) (lf 32439284424723)) (node (lf 778319) (lf 1135024768069632086) (lf 778319) (lf 778319)) (node (lf 16980599021) (lf 9002812823478508863496) (lf 16980599021) (lf 16980599021))) (node (node (lf 117108525670533) (lf 878301994572759086) (lf 117108525670533) (lf 117108525670533)) (node (lf 1135012671697289372) (lf 116559507259432) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 6912794663) (lf 129757338238988) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 129752305074196) (lf 3244301) (lf 3244301))) (node (node (lf 221207) (lf 16107044899) (lf 221207) (lf 221207)) (node (lf 15772278987) (lf 9298140892434703007788) (lf 15772278987) (lf 15772278987)) (node (lf 16980484325) (lf 93464864456746) (lf 16980484325) (lf 16980484325)) (node (lf 3408193) (lf 7305793449980110340134) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764803079) (lf 3539315) (lf 9003074076237361938520) (lf 4764803079)) (node (lf 11342766217) (lf 116558701756440) (lf 11342766217) (lf 11342766217)) (node (lf 119311441649815) (lf 8265105217603160948794) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023607) (lf 1062972122102333528) (lf 2023607) (lf 2023607))) (node (node (lf 11745239183) (lf 107212853116956) (lf 11745239183) (lf 11745239183)) (node (lf 64324987297813) (lf 10469408796) (lf 64324987297813) (lf 64324987297813)) (node (lf 876645) (lf 122609640030271) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 891794094777597964) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 14227628084) (lf 14429642887) (lf 14429642887)) (node (lf 1441222253865320480) (lf 113260972589096) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1621353597059760168) (lf 81370236551188) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3424537) (lf 91265639432228) (lf 3424537) (lf 3424537))) (node (node (lf 1564823) (lf 119860995244067) (lf 1564823) (lf 1564823)) (node (lf 100949364644899552838074382) (lf 113261375242286) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943823) (lf 14967046232) (lf 16040943823) (lf 16040943823)) (node (lf 3293511) (lf 8707836073776157229098) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13745036271621) (lf 3359103) (lf 13745036271621) (lf 13745036271621)) (node (lf 129204227498123) (lf 11677319192) (lf 129204227498123) (lf 129204227498123)) (node (lf 15101272279) (lf 9298167925027583557696) (lf 15101272279) (lf 15101272279)) (node (lf 2007257) (lf 7231790284410349322248) (lf 2007257) (lf 2007257))) (node (node (lf 10805715081) (lf 819747502097350696) (lf 10805715081) (lf 10805715081)) (node (lf 12953510057) (lf 117658213859356) (lf 12953510057) (lf 12953510057)) (node (lf 1892515) (lf 909801897895477256) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 13556596748) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107144219) (lf 1008906383028650038) (lf 6107144219) (lf 6107144219)) (node (lf 1459221259480481796) (lf 9298167911833444024360) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7181262891) (lf 122609103093796) (lf 7181262891) (lf 7181262891)) (node (lf 3227941) (lf 882803388063301668) (lf 3227941) (lf 3227941))) (node (node (lf 12953329821) (lf 1135030264486920288) (lf 12953329821) (lf 12953329821)) (node (lf 131956429406352) (lf 927843783054671924) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194345) (lf 1004413779524010034) (lf 16175194345) (lf 16175194345)) (node (lf 3277139) (lf 134153572876356) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 129756868477016) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 94567664025616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 134704738771155) (lf 123159530176564) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846315731) (lf 1044942878508122180) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033271307) (lf 13087408144) (lf 5033271307) (lf 5033271307)) (node (lf 96218744414351) (lf 16912449560) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332555816989) (lf 131956428636256) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 97865662087176) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944596496403) (lf 13087637548) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953542813) (lf 954857690277183528) (lf 12953542813) (lf 12953542813)) (node (lf 15638241477) (lf 107758515421196) (lf 15638241477) (lf 15638241477)) (node (lf 3285391) (lf 91269397528596) (lf 3285391) (lf 3285391))) (node (node (lf 51129237020685) (lf 1135012670153392192) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035941177349128326) (lf 119858310889516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314358828) (lf 1099000915765919782) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3424565) (lf 1099005860212703268) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 9003074065242245660740) (lf 2483134469)) (node (lf 127005875364007) (lf 123154966773776) (lf 127005875364007) (lf 127005875364007)) (node (lf 48934106587207) (lf 1008922876978135094) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549845) (lf 1004421477716131914) (lf 16980549845) (lf 16980549845))) (node (node (lf 9887652997286160605188) (lf 1335320) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 92487031319405306755432466) (lf 9297915703657241051164) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1827023) (lf 1080987070099226720) (lf 1827023) (lf 1827023)) (node (lf 16980549869) (lf 8707773004689676255240) (lf 16980549869) (lf 16980549869))) (node (node (lf 954848892909928580) (lf 11678277678) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516155) (lf 1134999473396023336) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 12819005460) (lf 15638257831) (lf 15638257831)) (node (lf 3375377) (lf 7969795161945964691476) (lf 3375377) (lf 3375377))) (node (node (lf 778255) (lf 16912449571) (lf 778255) (lf 778255)) (node (lf 15772246155) (lf 11677368366) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 12819251250) (lf 1957999) (lf 1957999)) (node (lf 3522881) (lf 1062940778773053478) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134560903) (lf 3309941) (lf 10134560903) (lf 10134560903)) (node (lf 127554691580040) (lf 774711497837576216) (lf 127554691580040) (lf 127554691580040)) (node (lf 9076798002144061571270) (lf 119859653066816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 1099008066416705644) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 13087506460) (lf 11745222791) (lf 11745222791)) (node (lf 65424633159703) (lf 100066027552796) (lf 65424633159703) (lf 65424633159703)) (node (lf 942187) (lf 122604673597448) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 107756703219724) (lf 2056439) (lf 2056439))) (node (node (lf 48929945346057) (lf 119859854393396) (lf 48929945346057) (lf 48929945346057)) (node (lf 581699) (lf 123156577386536) (lf 581699) (lf 581699)) (node (lf 15638257833) (lf 1099000914557960212) (lf 15638257833) (lf 15638257833)) (node (lf 3440925) (lf 972870983906312228) (lf 3440925) (lf 3440925))) (node (node (lf 1318945) (lf 123159530987616) (lf 1318945) (lf 1318945)) (node (lf 16040714439) (lf 123156980039726) (lf 16040714439) (lf 16040714439)) (node (lf 16040714415) (lf 15570821224) (lf 16040714415) (lf 16040714415)) (node (lf 3244363) (lf 118759201898546) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740061023700435124228) (lf 3539327) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6862972516324592599178) (lf 426008) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51133398278219) (lf 119860592590926) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153056760913527000) (lf 747672307484622856) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 5570207763) (lf 11274838056) (lf 5570207763) (lf 5570207763)) (node (lf 12886393000) (lf 138548935098396) (lf 12886393000) (lf 12886393000)) (node (lf 1990851) (lf 122604674056200) (lf 1990851) (lf 1990851)) (node (lf 8657838145) (lf 15570108428) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107127819) (lf 13087752250) (lf 6107127819) (lf 6107127819)) (node (lf 1026937276495052932) (lf 819749693805723692) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726091) (lf 14966030372) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 1062947375842476068) (lf 3162407) (lf 3162407))) (node (node (lf 15101075617) (lf 9663873040) (lf 15101075617) (lf 15101075617)) (node (lf 12470512453668972421186) (lf 12885426228) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1990771) (lf 122607492628530) (lf 1990771) (lf 1990771)) (node (lf 3424599) (lf 13288308806) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 13556744266) (lf 155653)) (node (lf 352291) (lf 85771570872336) (lf 352291) (lf 352291)) (node (lf 118211795902611) (lf 1135012667535654964) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986896947) (lf 1004411581708681284) (lf 7986896947) (lf 7986896947))) (node (node (lf 92918464454789) (lf 1335363) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417261) (lf 12482723864) (lf 1417261) (lf 1417261)) (node (lf 104576584825608357357961242) (lf 14631469146) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332411) (lf 972852292208590856) (lf 8255332411) (lf 8255332411))) (node (node (lf 10134659219) (lf 1135014319756378152) (lf 10134659219) (lf 10134659219)) (node (lf 12550824107) (lf 1008922875233304604) (lf 12550824107) (lf 12550824107)) (node (lf 7852597349) (lf 12818087948) (lf 7852597349) (lf 7852597349)) (node (lf 2105585) (lf 1062968266563715084) (lf 2105585) (lf 2105585))) (node (node (lf 14698127515) (lf 1008913531397734458) (lf 14698127515) (lf 14698127515)) (node (lf 12027736550504854511682) (lf 100067101294636) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250155) (lf 12819152934) (lf 16846250155) (lf 16846250155)) (node (lf 3260715) (lf 972886377069330468) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3228003) (lf 129757942218856) (lf 1335435)) (node (lf 30239724216359) (lf 864770297587728400) (lf 30239724216359) (lf 30239724216359)) (node (lf 134704738771141) (lf 1135026961187029044) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329415221) (lf 1099000917779185732) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11476885643) (lf 1008895936393117712) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664260774) (lf 1135024762163740696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12839492374438441861148) (lf 1135023668155351118) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366109) (lf 118756383326216) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 29139004465157) (lf 963877534184423468) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953428125) (lf 783718697629237288) (lf 12953428125) (lf 12953428125)) (node (lf 1892455) (lf 122609103093772) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 107762072190996) (lf 3178761) (lf 3178761))) (node (node (lf 10537361557) (lf 1736771) (lf 10537361557) (lf 10537361557)) (node (lf 50033081278475) (lf 8265069181109560524844) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726061) (lf 882810541734133802) (lf 15906726061) (lf 15906726061)) (node (lf 3391803) (lf 108862791794726) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 9002983996548232970314) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 1008922874427998224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834326425623) (lf 119859250413626) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986896951) (lf 1099000918181838922) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301739535) (lf 131952334995480) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620322978) (lf 9297933718055750565916) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 106390194929471084095537184) (lf 9298167937122211463254) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056863) (lf 1044909887320719368) (lf 1056863) (lf 1056863))) (node (node (lf 3691192343) (lf 102265520603188) (lf 3691192343) (lf 3691192343)) (node (lf 1564855) (lf 8264979106917989695528) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 1004410478975811604) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 8707836061681529323540) (lf 3522833) (lf 3522833))) (node (node (lf 1564833) (lf 963883583041880142) (lf 1564833) (lf 1564833)) (node (lf 15906463941) (lf 1135002771930906670) (lf 15906463941) (lf 15906463941)) (node (lf 7449960527) (lf 14966898758) (lf 7449960527) (lf 7449960527)) (node (lf 3260741) (lf 115460130095146) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 1008898681950502936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1777753) (lf 963886881375436864) (lf 1777753) (lf 1777753)) (node (lf 2023657) (lf 882780298318807048) (lf 2023657) (lf 2023657))) (node (node (lf 9346855575561) (lf 1008895937198424092) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388631) (lf 954868684588318748) (lf 12282388631) (lf 12282388631)) (node (lf 1925349) (lf 12818907144) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 11140382732) (lf 2023647) (lf 2023647))) (node (node (lf 10330573015638421454868) (lf 138549404860468) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1663171) (lf 1008922876038610984) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 1826852) (lf 1925227) (lf 1925227)) (node (lf 3408159) (lf 13556596772) (lf 3408159) (lf 3408159))) (node (node (lf 2214797329) (lf 1135024766928781398) (lf 2214797329) (lf 2214797329)) (node (lf 1843407) (lf 8265105211006091182126) (lf 1843407) (lf 1843407)) (node (lf 13577380161132323242088) (lf 15839518828) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408207) (lf 108864805060676) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 286739) (lf 3293533) (lf 118761349382226) (lf 286739)) (node (lf 1466531) (lf 756683905725431824) (lf 1466531) (lf 1466531)) (node (lf 133605092909203) (lf 14630469684) (lf 133605092909203) (lf 133605092909203)) (node (lf 111830139851395719213236274) (lf 945863686705791044) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 92368171745412) (lf 756694357259911184) (lf 92368171745412) (lf 92368171745412)) (node (lf 59926403915789) (lf 1080969471201902616) (lf 59926403915789) (lf 59926403915789)) (node (lf 138003407855771) (lf 119861129461846) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599019) (lf 91268592222216) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 878301994438541356) (lf 12013723795) (lf 12013723795)) (node (lf 16845856939) (lf 6420241649148895789096) (lf 16845856939) (lf 16845856939)) (node (lf 7315693637) (lf 93464864047116) (lf 7315693637) (lf 7315693637)) (node (lf 17248821441) (lf 9932406804) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698111115) (lf 12886237248) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768159698950) (lf 105564659515436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792478765) (lf 1004410480183771174) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408175) (lf 118753430536228) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 9002902918560800620594) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 954863186224791568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1098997070630109380) (lf 105565330604086) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1675403390463279156) (lf 122608834805830) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 15944059559941) (lf 94568939094040) (lf 15944059559941) (lf 15944059559941)) (node (lf 1466419) (lf 6346436651858344083484) (lf 1466419) (lf 1466419)) (node (lf 794719) (lf 8855419053356566134862) (lf 794719) (lf 794719)) (node (lf 14020102025498824900700) (lf 134149546344456) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10182836931262867980292) (lf 1008913530458210348) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105565599924380) (lf 837761893560385576) (lf 105565599924380) (lf 105565599924380)) (node (lf 7449927719) (lf 122610042732556) (lf 7449927719) (lf 7449927719)) (node (lf 3326217) (lf 118757188632596) (lf 3326217) (lf 3326217))) (node (node (lf 270359) (lf 14631329882) (lf 270359) (lf 270359)) (node (lf 12175328519691862294538) (lf 1135023665873649708) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980517101) (lf 1004413778987139114) (lf 16980517101) (lf 16980517101)) (node (lf 3522875) (lf 127554489745446) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1062968266563747928) (lf 1105927)) (node (lf 57727112241189) (lf 85765396856856) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311441748167) (lf 954876383183093818) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023667) (lf 1062972121699680338) (lf 2023667) (lf 2023667))) (node (node (lf 5301985295) (lf 774708756574732316) (lf 5301985295) (lf 5301985295)) (node (lf 29140480991253) (lf 954858788983521308) (lf 29140480991253) (lf 29140480991253)) (node (lf 17248821409) (lf 14965792804) (lf 17248821409) (lf 17248821409)) (node (lf 909407) (lf 81366276538380) (lf 909407) (lf 909407))) (node (node (lf 12282159251) (lf 548916) (lf 12282159251) (lf 12282159251)) (node (lf 175930450911294) (lf 8265006128515753967656) (lf 175930450911294) (lf 175930450911294)) (node (lf 1621357445551800420) (lf 1004418175557320724) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293461) (lf 801731996492808228) (lf 3293461) (lf 3293461))) (node (node (lf 1564827) (lf 1135020366734786638) (lf 1564827) (lf 1564827)) (node (lf 12322848423038629232654) (lf 105564793733166) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194343) (lf 14094426194) (lf 16175194343) (lf 16175194343)) (node (lf 3211591) (lf 129753781469226) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 1008900880973791256) (lf 129204361732267) (lf 129204361732267)) (node (lf 189122443157528) (lf 8265123235300205346880) (lf 189122443157528) (lf 189122443157528)) (node (lf 2105589) (lf 666607514057605128) (lf 2105589) (lf 2105589))) (node (node (lf 1224996691971784712) (lf 92362466721827) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 100617327796375) (lf 9298023790048298139676) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925351) (lf 882810539452432392) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 11945787404) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269787) (lf 927841589735833654) (lf 1269787) (lf 1269787)) (node (lf 178125514752004) (lf 8265123222106065813544) (lf 178125514752004) (lf 178125514752004)) (node (lf 7315742763) (lf 122608700391460) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 15570108452) (lf 3522847) (lf 3522847))) (node (node (lf 6509830161) (lf 1080987068958376032) (lf 6509830161) (lf 6509830161)) (node (lf 1974497) (lf 116560446799924) (lf 1974497) (lf 1974497)) (node (lf 1657395039200706664) (lf 882810542271004722) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3539279) (lf 13154091076) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 134154512400466) (lf 1204357)) (node (lf 29140078338053) (lf 774698304234946576) (lf 29140078338053) (lf 29140078338053)) (node (lf 8929206032956583854226) (lf 116562057609268) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662515) (lf 107764958068804) (lf 16443662515) (lf 16443662515))) (node (node (lf 1006739467) (lf 837759150552727568) (lf 1006739467) (lf 1006739467)) (node (lf 11142112669538808283150) (lf 14630469656) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1126021967331803290) (lf 123159932829786) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846315707) (lf 9002758780282980319240) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 11543085091) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109979) (lf 7084324435803647606824) (lf 138001260109979) (lf 138001260109979)) (node (lf 6778560549) (lf 1826828) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 972858889278357524) (lf 3219847) (lf 3219847))) (node (node (lf 51129237069837) (lf 116561117970467) (lf 51129237069837) (lf 51129237069837)) (node (lf 127008023044231) (lf 113261241024556) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429734148749317144620) (lf 122606687322150) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3522863) (lf 127550328897572) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483101701) (lf 3342697) (lf 1044942872669552708) (lf 2483101701)) (node (lf 100616656707719) (lf 14228258832) (lf 100616656707719) (lf 100616656707719)) (node (lf 1098995421161226388) (lf 123157516910646) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662549) (lf 945866978798223434) (lf 16443662549) (lf 16443662549))) (node (node (lf 9887652990688889487364) (lf 100066497314840) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 63225878470707) (lf 7895963154052764991516) (lf 63225878470707) (lf 63225878470707)) (node (lf 1843423) (lf 1008926177526284378) (lf 1843423) (lf 1843423)) (node (lf 141304224719085) (lf 9002893888271801679880) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85771907383428) (lf 864786790262095907) (lf 85771907383428) (lf 85771907383428)) (node (lf 138550948757660) (lf 981877083783725096) (lf 138550948757660) (lf 138550948757660)) (node (lf 16040927463) (lf 122605478903828) (lf 16040927463) (lf 16040927463)) (node (lf 3260685) (lf 134150351650836) (lf 3260685) (lf 3260685))) (node (node (lf 221199) (lf 16107462768) (lf 221199) (lf 221199)) (node (lf 13893197963) (lf 8855446056262632734764) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 122606955757610) (lf 15906676909) (lf 15906676909)) (node (lf 3440961) (lf 7969903258232626429990) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617434119) (lf 3178869) (lf 9003074085033454960744) (lf 2617434119)) (node (lf 15637749927) (lf 981870486713761816) (lf 15637749927) (lf 15637749927)) (node (lf 135804116164807) (lf 113262583201856) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 1099000919121363032) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892722831) (lf 837759151358033948) (lf 13892722831) (lf 13892722831)) (node (lf 1387172460461588500) (lf 927827290380206108) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 942181) (lf 122610042732607) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 1062930883167813644) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 14228676660) (lf 14429905047) (lf 14429905047)) (node (lf 1581217) (lf 14228455464) (lf 1581217) (lf 1581217)) (node (lf 1621357445551800360) (lf 122605479362580) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3490073) (lf 11408850980) (lf 3490073) (lf 3490073))) (node (node (lf 1564815) (lf 119860995842138) (lf 1564815) (lf 1564815)) (node (lf 13893198023) (lf 14228504622) (lf 13893198023) (lf 13893198023)) (node (lf 16040943791) (lf 1564764) (lf 16040943791) (lf 16040943791)) (node (lf 3342663) (lf 107764085456946) (lf 3342663) (lf 3342663)))) (node (node (node (lf 22541129293829) (lf 3383707) (lf 22541129293829) (lf 22541129293829)) (node (lf 102816082649227) (lf 100059182432280) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101272277) (lf 9298239982621621616704) (lf 15101272277) (lf 15101272277)) (node (lf 2105577) (lf 7305577260705321746440) (lf 2105577) (lf 2105577))) (node (node (lf 87970662170760) (lf 837761900606865448) (lf 87970662170760) (lf 87970662170760)) (node (lf 1581239) (lf 119857237147676) (lf 1581239) (lf 1581239)) (node (lf 1990891) (lf 1004413776705437704) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 14093533196) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959644179) (lf 1008913531129298998) (lf 3959644179) (lf 3959644179)) (node (lf 15369674949) (lf 783720896652492844) (lf 15369674949) (lf 15369674949)) (node (lf 109412288176133265261412394) (lf 122609640030244) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3260709) (lf 891810587452260388) (lf 3260709) (lf 3260709))) (node (node (lf 15100813469) (lf 1135039060579942512) (lf 15100813469) (lf 15100813469)) (node (lf 1728595) (lf 116560715268148) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 1004418177570586674) (lf 16175177961) (lf 16175177961)) (node (lf 3293523) (lf 111063962566726) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 134154915053656) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 954857688666570768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311307530389) (lf 131955623329844) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846315699) (lf 1044942872669577284) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885902347) (lf 927831143100301328) (lf 2885902347) (lf 2885902347)) (node (lf 131403384971431) (lf 116562057609240) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718605853) (lf 138553498501216) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 107761266884616) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 29138736029715) (lf 927836092177694764) (lf 29138736029715) (lf 29138736029715)) (node (lf 16980123835) (lf 7895981175048344272936) (lf 16980123835) (lf 16980123835)) (node (lf 16443613413) (lf 122608700391436) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 93468420816916) (lf 3293443) (lf 3293443))) (node (node (lf 10477894764999764770828) (lf 13825761358) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1035945575395639430) (lf 123156845821996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091627) (lf 12819185706) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424567) (lf 1099008059235991588) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 7969903275824812474438) (lf 4630618117)) (node (lf 127005338427527) (lf 131951059927056) (lf 127005338427527) (lf 127005338427527)) (node (lf 65426915254355) (lf 105565599039546) (lf 65426915254355) (lf 65426915254355)) (node (lf 16443547861) (lf 111057050501194) (lf 16443547861) (lf 16443547861))) (node (node (lf 1171471) (lf 1597464) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 94568469331996) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843297) (lf 1135030265627770976) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975724) (lf 7969939270536971042824) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 116558702747780) (lf 11677491246) (lf 116558702747780) (lf 116558702747780)) (node (lf 516151) (lf 100066832859176) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 14966489108) (lf 16040911047) (lf 16040911047)) (node (lf 3408145) (lf 8560090972305744085012) (lf 3408145) (lf 3408145))) (node (node (lf 86441664369572614215221262) (lf 16912769148) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 116559909912622) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 14966734898) (lf 7584211051) (lf 7584211051)) (node (lf 3547567) (lf 97867943788586) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3342709) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 92362466721816) (lf 1400875) (lf 1400875)) (node (lf 8191327264458147414166) (lf 123158187999296) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 666607512983797768) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 116559172567068) (lf 13892706439) (lf 13892706439)) (node (lf 11437260579116744491030) (lf 954863187030097948) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 876579) (lf 1004393985495842824) (lf 876579) (lf 876579)) (node (lf 2056431) (lf 118753161674764) (lf 2056431) (lf 2056431))) (node (node (lf 48929945329673) (lf 123156241842228) (lf 48929945329673) (lf 48929945329673)) (node (lf 614467) (lf 131952670539816) (lf 614467) (lf 614467)) (node (lf 16175145189) (lf 122606686879780) (lf 16175145189) (lf 16175145189)) (node (lf 3473693) (lf 1098971775351734308) (lf 3473693) (lf 3473693))) (node (node (lf 2214830105) (lf 138552693194787) (lf 2214830105) (lf 2214830105)) (node (lf 13893165199) (lf 131953073193006) (lf 13893165199) (lf 13893165199)) (node (lf 8855513644349823500462) (lf 15571083368) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260747) (lf 11946131506) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9740061028098481635332) (lf 89619861889040) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8633913991695816810658) (lf 119852807651352) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51133398278171) (lf 123159127523406) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056315) (lf 765686706262540296) (lf 2056315) (lf 2056315))) (node (node (lf 5570224147) (lf 13087604776) (lf 5570224147) (lf 5570224147)) (node (lf 1531963) (lf 954876381169827868) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 1062954524547579912) (lf 1990819) (lf 1990819)) (node (lf 2105597) (lf 15838576652) (lf 2105597) (lf 2105597))) (node (node (lf 6107389979) (lf 927843788759089210) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 11543150636) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 127556167467044) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 972885277557686308) (lf 3211559) (lf 3211559))) (node (node (lf 1008911880453062800) (lf 116557896417296) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12470512451469747699730) (lf 116561117970484) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986913395) (lf 1062972119552196658) (lf 7986913395) (lf 7986913395)) (node (lf 3211609) (lf 127556637229126) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 90119) (lf 3195229) (lf 127556905664586) (lf 90119)) (node (lf 417827) (lf 954848892573417488) (lf 417827) (lf 417827)) (node (lf 133605361361107) (lf 13825065012) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332435) (lf 909834889686761540) (lf 8255332435) (lf 8255332435))) (node (node (lf 756683911430455428) (lf 113260637044803) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 24741897609229) (lf 12885426200) (lf 24741897609229) (lf 24741897609229)) (node (lf 104576584825608357357895706) (lf 15034122336) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255266907) (lf 74772964999176) (lf 8255266907) (lf 8255266907))) (node (node (lf 10403094675) (lf 94568939159596) (lf 10403094675) (lf 10403094675)) (node (lf 12550824091) (lf 1080980469271363612) (lf 12550824091) (lf 12550824091)) (node (lf 7047258181) (lf 6375637004) (lf 7047258181) (lf 7047258181)) (node (lf 2105569) (lf 1098997064119549964) (lf 2105569) (lf 2105569))) (node (node (lf 12550627475) (lf 1080971125435793466) (lf 12550627475) (lf 12550627475)) (node (lf 12027664488512300269574) (lf 954863188103839788) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772246187) (lf 14966636582) (lf 15772246187) (lf 15772246187)) (node (lf 3309867) (lf 1098987168514752548) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3260771) (lf 134155988795496) (lf 1597579)) (node (lf 30239321546759) (lf 9664102416) (lf 30239321546759) (lf 30239321546759)) (node (lf 119311307415701) (lf 1080987063388209204) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329300533) (lf 909835982755938374) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13624500363) (lf 1134996725959720976) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 1008926169741606936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1567320846287716380) (lf 8043744299713359953998) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 14020102025499227619436) (lf 9127559176) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10182728842672787832836) (lf 981879287706239020) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16980123821) (lf 95668786282536) (lf 16980123821) (lf 16980123821)) (node (lf 7986815079) (lf 115455096930316) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 108861583835156) (lf 3211529) (lf 3211529))) (node (node (lf 10805813397) (lf 1736899) (lf 10805813397) (lf 10805813397)) (node (lf 12175328519692063694914) (lf 963886880033259564) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104396091621) (lf 882798991828877354) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440955) (lf 111061815083046) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3375473) (lf 1062960569982353482) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1135023663994601488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 65426781003799) (lf 123157785346106) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986798647) (lf 1004421478253002834) (lf 7986798647) (lf 7986798647))) (node (node (lf 3154239499) (lf 138549404860440) (lf 3154239499) (lf 3154239499)) (node (lf 1089971177395601554) (lf 783712100559470620) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12987084341976450695200) (lf 8855446081551400173658) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 1062924286098636808) (lf 1007735) (lf 1007735))) (node (node (lf 5838675991) (lf 105564055535668) (lf 5838675991) (lf 5838675991)) (node (lf 1564847) (lf 105564391079976) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266164902) (lf 1004411578487455764) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178773) (lf 9002983966861419020308) (lf 3178773) (lf 3178773))) (node (node (lf 1826977) (lf 981897981551394894) (lf 1826977) (lf 1826977)) (node (lf 1941701) (lf 7084369475098456277038) (lf 1941701) (lf 1941701)) (node (lf 7449927727) (lf 13557555274) (lf 7449927727) (lf 7449927727)) (node (lf 3293509) (lf 118758665027626) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 864785690750451736) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53332287348761) (lf 981901279884951616) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023641) (lf 891787497707765768) (lf 2023641) (lf 2023641))) (node (node (lf 18143082815497) (lf 1134996726765027356) (lf 18143082815497) (lf 18143082815497)) (node (lf 16577388723) (lf 8043645193033766928412) (lf 16577388723) (lf 16577388723)) (node (lf 1990885) (lf 9127583752) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 972868784883023884) (lf 2023615) (lf 2023615))) (node (node (lf 10330573011789929414664) (lf 138551552344116) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1728707) (lf 1135023665605214248) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 122607492284452) (lf 7449976939) (lf 7449976939)) (node (lf 3440927) (lf 14093533220) (lf 3440927) (lf 3440927))) (node (node (lf 4362346521) (lf 1008926174237950042) (lf 4362346521) (lf 4362346521)) (node (lf 1974479) (lf 837769590141796404) (lf 1974479) (lf 1974479)) (node (lf 1657386792662171752) (lf 16376127604) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3440975) (lf 111063828348996) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342685) (lf 14093615186) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 92368640737296) (lf 29140078370853) (lf 29140078370853)) (node (lf 8929206034056162730178) (lf 15033172020) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577896691) (lf 945863680263340100) (lf 16577896691) (lf 16577896691))) (node (node (lf 92368641532038) (lf 774708755769425936) (lf 92368641532038) (lf 92368641532038)) (node (lf 15906218155) (lf 13825064984) (lf 15906218155) (lf 15906218155)) (node (lf 1126021967331868874) (lf 123159664394326) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16980599003) (lf 6567788562548890320904) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 837764099630121004) (lf 14161207443) (lf 14161207443)) (node (lf 16845856923) (lf 774711498374479912) (lf 16845856923) (lf 16845856923)) (node (lf 7315693605) (lf 122606955347980) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 801722100888141844) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 12885450816) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 954868685662060588) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930661) (lf 1004413778718703654) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440943) (lf 1044953867785797668) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1089541) (lf 3211625) (lf 9002983983354093436978) (lf 1089541)) (node (lf 100617059377319) (lf 954865385248079888) (lf 100617059377319) (lf 100617059377319)) (node (lf 972894631594852500) (lf 954868686333149238) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13724936101522781798452) (lf 1062972120894373958) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 24740957921293) (lf 107213926793240) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439284441139) (lf 756690502795198492) (lf 32439284441139) (lf 32439284441139)) (node (lf 778331) (lf 981902380738756694) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 7231925392399170682888) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10182836931263069331460) (lf 1135001675037114412) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 138551351525548) (lf 864783491727261736) (lf 138551351525548) (lf 138551351525548)) (node (lf 7986798663) (lf 6376095756) (lf 7986798663) (lf 7986798663)) (node (lf 3178765) (lf 9932865556) (lf 3178765) (lf 3178765))) (node (node (lf 270351) (lf 15033720928) (lf 270351) (lf 270351)) (node (lf 99740291233317385788735498) (lf 8265105209906579554348) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091565) (lf 1004418177033715754) (lf 139104396091565) (lf 139104396091565)) (node (lf 3350935) (lf 129753513033766) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3506545) (lf 1098997064119582808) (lf 1543577607)) (node (lf 57727112241161) (lf 864776894657298456) (lf 57727112241161) (lf 57727112241161)) (node (lf 135804250415315) (lf 1008922877246570554) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023655) (lf 1099000918718709842) (lf 2023655) (lf 2023655))) (node (node (lf 9731956875) (lf 878296495806578716) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412517) (lf 819740897712701468) (lf 64324987412517) (lf 64324987412517)) (node (lf 1153045214564909216) (lf 122607492390962) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 115457138689183988937637950) (lf 765693303332175884) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 1597492) (lf 14429642899) (lf 14429642899)) (node (lf 1441222253865320480) (lf 8855301938875533361192) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282160193960349040680) (lf 972858889748545556) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326229) (lf 891803990382395428) (lf 3326229) (lf 3326229))) (node (node (lf 1826971) (lf 1135020368882270286) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339945998) (lf 954868685796278318) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194319) (lf 14966997074) (lf 16175194319) (lf 16175194319)) (node (lf 3227975) (lf 134151828045866) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13745036271623) (lf 3506557) (lf 13745036271623) (lf 13745036271623)) (node (lf 102815948431499) (lf 95661001654296) (lf 102815948431499) (lf 102815948431499)) (node (lf 123709622509781) (lf 9298140903429819285568) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443580633) (lf 81372987424776) (lf 16443580633) (lf 16443580633))) (node (node (lf 1224996691971768328) (lf 92369915904040) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135801968418983) (lf 113260167282716) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 882780300131205128) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 13153894412) (lf 2105473) (lf 2105473))) (node (node (lf 1946378259) (lf 927848737836482614) (lf 1946378259) (lf 1946378259)) (node (lf 1459221259480481796) (lf 9298140890235679752232) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960523) (lf 122608834625572) (lf 7449960523) (lf 7449960523)) (node (lf 3178789) (lf 15838576676) (lf 3178789) (lf 3178789))) (node (node (lf 6510092321) (lf 1135030262339436640) (lf 6510092321) (lf 6510092321)) (node (lf 1843345) (lf 1135007169977434164) (lf 1843345) (lf 1843345)) (node (lf 132507192107241) (lf 1004410480989077554) (lf 132507192107241) (lf 132507192107241)) (node (lf 3162451) (lf 127556503011396) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 14496268376) (lf 1335429)) (node (lf 55528894341157) (lf 6862963493724590800912) (lf 55528894341157) (lf 55528894341157)) (node (lf 8929206034056095482002) (lf 1135020364117164084) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 107758515617860) (lf 16577880275) (lf 16577880275))) (node (node (lf 1812045835) (lf 864780748316999696) (lf 1812045835) (lf 1812045835)) (node (lf 11142328850567594852366) (lf 15033171992) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956382669815962) (lf 131956025983066) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 93467615510536) (lf 16846250203) (lf 16846250203))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 94569274638376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906709733) (lf 97862910623756) (lf 15906709733) (lf 15906709733)) (node (lf 3227907) (lf 1044916484390027284) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521685) (lf 981890282822516800) (lf 51129505521685) (lf 51129505521685)) (node (lf 1035945575865442498) (lf 14228488236) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314407980) (lf 1044957720237375526) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162419) (lf 129749620588580) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3506539) (lf 8707908145663846449220) (lf 4630585349)) (node (lf 127004935774343) (lf 117657408552976) (lf 127004935774343) (lf 127004935774343)) (node (lf 1098997070629994644) (lf 131953610063926) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 139104664576213) (lf 1004418179181199434) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9887652997286160605194) (lf 105564055535640) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 63225878437907) (lf 8043537106642709839900) (lf 63225878437907) (lf 63225878437907)) (node (lf 1827035) (lf 1080983771564343386) (lf 1827035) (lf 1827035)) (node (lf 17249050869) (lf 891787499184635912) (lf 17249050869) (lf 17249050869))) (node (node (lf 116558702747794) (lf 864786790463569966) (lf 116558702747794) (lf 116558702747794)) (node (lf 138551351410844) (lf 1008898681950601256) (lf 138551351410844) (lf 138551351410844)) (node (lf 16577798375) (lf 1004393986301149204) (lf 16577798375) (lf 16577798375)) (node (lf 3293453) (lf 7231925398996240449556) (lf 3293453) (lf 3293453))) (node (node (lf 778267) (lf 16107044931) (lf 778267) (lf 778267)) (node (lf 15772377291) (lf 9298167914032467279916) (lf 15772377291) (lf 15772377291)) (node (lf 16980484269) (lf 1062972119015325738) (lf 16980484269) (lf 16980484269)) (node (lf 3473729) (lf 8560262118987189125158) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4765048839) (lf 3228021) (lf 4765048839) (lf 4765048839)) (node (lf 128104447402121) (lf 1008892084880637976) (lf 128104447402121) (lf 128104447402121)) (node (lf 118211661586583) (lf 14228652096) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 129749620613212) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222795) (lf 864780749122306076) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 116558701953052) (lf 1499191) (lf 1499191)) (node (lf 876647) (lf 105012487356424) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 294924) (lf 2105567) (lf 2105567))) (node (node (lf 963870385950048390) (lf 117660831105076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2105537) (lf 117659019165736) (lf 2105537) (lf 2105537)) (node (lf 1621357445551783976) (lf 1062930883168428052) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3375389) (lf 801734195516096548) (lf 3375389) (lf 3375389))) (node (node (lf 1826959) (lf 119860996104282) (lf 1826959) (lf 1826959)) (node (lf 16040714443) (lf 117659421818926) (lf 16040714443) (lf 16040714443)) (node (lf 16040911055) (lf 778332) (lf 16040911055) (lf 16040911055)) (node (lf 3162443) (lf 111062620389426) (lf 3162443) (lf 3162443)))) (node (node (node (lf 22541666230281) (lf 3473791) (lf 22541666230281) (lf 22541666230281)) (node (lf 129205167055019) (lf 102258474123288) (lf 129205167055019) (lf 129205167055019)) (node (lf 123159866687700) (lf 14228766798) (lf 123159866687700) (lf 123159866687700)) (node (lf 2105561) (lf 8707529810309797806088) (lf 2105561) (lf 2105561))) (node (node (lf 1204243) (lf 11274616867) (lf 1204243) (lf 1204243)) (node (lf 1499305) (lf 123155772080156) (lf 1499305) (lf 1499305)) (node (lf 1925315) (lf 1004418174752014344) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 14496235532) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107127827) (lf 864793393975787578) (lf 6107127827) (lf 6107127827)) (node (lf 14295801989) (lf 95669054717996) (lf 14295801989) (lf 14295801989)) (node (lf 16040960235) (lf 122610042732580) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 972875381952888868) (lf 3309861) (lf 3309861))) (node (node (lf 12953329809) (lf 702640708586242064) (lf 12953329809) (lf 12953329809)) (node (lf 50033618214931) (lf 981886979388424244) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952557) (lf 1004421476105519154) (lf 17248952557) (lf 17248952557)) (node (lf 3342675) (lf 115462009143366) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 15570108508) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 8043555114444149587984) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 134704470319301) (lf 138552693194804) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 1062957271447494724) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 116559172468752) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971407) (lf 119860995244056) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725987057693) (lf 138554572243056) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 108860778528776) (lf 2072701) (lf 2072701))) (node (node (lf 29139004465171) (lf 116559775817772) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550774941) (lf 8043555127638289121320) (lf 12550774941) (lf 12550774941)) (node (lf 15906676933) (lf 108858027065356) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 6567806583544469602324) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875818004) (lf 13826023502) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8486466157489704943750) (lf 131952938975276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177963) (lf 11409285162) (lf 16175177963) (lf 16175177963)) (node (lf 3506487) (lf 93469628776486) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483200005) (lf 3260781) (lf 7969939304621831503942) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 138548129792016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48934106587159) (lf 954868686601584698) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135041812513980628) (lf 122609103241290) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1140973579) (lf 113260637044760) (lf 1140973579) (lf 1140973579)) (node (lf 133603213631667) (lf 954857689471877148) (lf 133603213631667) (lf 133603213631667)) (node (lf 70925010313305) (lf 1135039061720793200) (lf 70925010313305) (lf 70925010313305)) (node (lf 1056891) (lf 972852292477452296) (lf 1056891) (lf 1056891))) (node (node (lf 1237015) (lf 13087653934) (lf 1237015) (lf 1237015)) (node (lf 516143) (lf 8264961092519480180776) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 1004400583371014164) (lf 16040911015) (lf 16040911015)) (node (lf 3440913) (lf 8707664924895688933396) (lf 3440913) (lf 3440913))) (node (node (lf 1319067) (lf 16912449603) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 963865983540690990) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211047) (lf 13154902084) (lf 7584211047) (lf 7584211047)) (node (lf 3178821) (lf 107763548586026) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 32438747504683) (lf 864783491727163416) (lf 32438747504683) (lf 32438747504683)) (node (lf 9076798002144061571222) (lf 131954281152576) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896681) (lf 74769206706184) (lf 16577896681) (lf 16577896681))) (node (node (lf 13892968591) (lf 116561320050716) (lf 13892968591) (lf 13892968591)) (node (lf 11437512784544503578646) (lf 102265050841116) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 942115) (lf 860280996443275272) (lf 942115) (lf 942115)) (node (lf 2056415) (lf 127550328438796) (lf 2056415) (lf 2056415))) (node (node (lf 48930482233353) (lf 123158389325876) (lf 48930482233353) (lf 48930482233353)) (node (lf 680003) (lf 138549740404776) (lf 680003) (lf 680003)) (node (lf 15638241449) (lf 122606955348004) (lf 15638241449) (lf 15638241449)) (node (lf 3490077) (lf 11945787428) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 138552693776508) (lf 2214830097) (lf 2214830097)) (node (lf 16040714383) (lf 138550143057966) (lf 16040714383) (lf 16040714383)) (node (lf 1974385) (lf 15838576703) (lf 1974385) (lf 1974385)) (node (lf 3293515) (lf 127555295051826) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740061028098951421958) (lf 94568939282476) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8633859947400709554314) (lf 123151745187864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 67626206978123) (lf 131955220676686) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615731) (lf 9127100424) (lf 8389615731) (lf 8389615731))) (node (node (lf 3422773267) (lf 1008898686447255592) (lf 3422773267) (lf 3422773267)) (node (lf 11585104751532957909034) (lf 8265069172313467502620) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8929278100447367282850) (lf 1062972116733624328) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 16375513100) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361555) (lf 116560716128314) (lf 10537361555) (lf 10537361555)) (node (lf 56630687948871) (lf 116559775694892) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943819) (lf 129757338239012) (lf 16040943819) (lf 16040943819)) (node (lf 3309863) (lf 1044942872669356068) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 1008885487810838544) (lf 1335331) (lf 1335331)) (node (lf 12470512453668770955282) (lf 981890277923356724) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7852679251) (lf 1099000916571226162) (lf 7852679251) (lf 7852679251)) (node (lf 3277145) (lf 129755660517446) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p35563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd741d443ad86ba0eb21d3c35d074d0ffe1af83fe898b12b426244c3895a130a1bdc36106f504de25b8136a29308248a4514d86ce45328c3c1ed22210d4e37d8352a23b15cc88e50ff8c3e43fa852c359214942c628790b0a30b07d426750b780be42da851c20d2145437619d90dca1970d6c86550e3896e438a09ec3470279460e28d907c854b0d1c15242ab868e0aaa1f1c4bb07c509ee105827a84ff082c13f427d841609f2247c4b7091d0efe1b283bea0cf083483342f1868a0bc2207c367081d0c5e1a18316848b0824122424184120902123c209048d0a061058280a0c3028483042c3841a0b0a163c20d058d105e1b3841688230d9c208423f841208fa1cec3630739118e25c846288c312e4230445f8972117a165c20d05950b1610682c485930834164428384160a0a1cfc363073d0e6e1b1839a872f0d8c1cb439986c60e6220ac3670829116e25c845a88bb12e422e4497896e125a249c4b70925124625b8490892b12dc24a516786c6459a8a3c367228d44ce1059132a13f12e484f50d5841a43522cbc2090b2d443e07c82b9221e04b28c0c16522ff205c3a9c8630ea50a9e11f82450a7e0a9a8becf710d4a3daa8bdc10b027545e603b8eaaa2ef075c37647658eca06f23cec8630f3945d603081d8a2e717442fc51718c5a0dc48b7c7c710b545b63a6885aa2d716742d384fea2d31bb415081d8a2cf01a42a2839ea2cb036c06b802c86e30d641b8516389e20084121441386ce104a8b0c34701a604f28afc1e122bb05c40cf515b83c6207c0cf87618f7a1d828a8c1ef22a1132625684c886f7011c1bd51598b9a172c27f515780ba011404351558da61b6c35e515386b20104095911906e1104e30f81150825454625686fb098a43841a8514f8ada0264270826510561e263d78788a29b042c20a514ba28a452602e8244a28f12dc25c840ea28b150c29f86ec8573081c15c514386ce042c20950d98dfe43628a0c367082544fe29480530aa601f489ec8330e572044395513b808a023289cc3630a720e6a89bc2090a760902845c0c3067a170c37b90e50bd61e2e845878aa26b030c14c42d98a62181416c84e104561c8c41551338b0e029c14042a9868e0aa2898c5070aa544be152912d8bb2175427f512b887611aa1b6c35906d944a6102809904cd1e0e1458782a24f141c1b85125a10e1cba891c6f10d5144861a186110c2a0c5a88fc03d06e54476102809f04cd0dce28683728f0714342b68359040a026401e82670f060dca3e3c8110f8d1d36408874ca2370d640cd90a5219e44663e4874f8f5e1d3a88bc4ed09de1a72834c54520d144562e1833f01860a5a424c86910d62122889c5c30b2217a21a7c6f5069d444625686f7098d443e3cb8746a21b43bc37e86eca2170d8c25d84b9073d442633286750dd9441e04f82648f2f21943cb51059e4a05747f55103a206144c287903aa2073e042858f82a2033d841258fa2a1ff045420b42df867a0b7a87ec7270f810d4e19c835286df00dc1b750fb8f6243e643a878aa1ef3c341258f1aa1eb2054879c86b0eb143c684587e2a1df1a3434584fea1db15fc2ee42438412090a834c20920d143ae0da80eaa1d305cc24350e78b8617aa872c5c3044a0a62871c693080e124a870c7b91037207440d50df867a0d4e0f78352a1bb1a240be8300a1b70d0c34c90d98b961bb2267c4b5099d435e25b83430d361bb286ac61f022a0b1a869c0d321a307dc07a50b589c242d42cc50cf85a203e409650cd8a12087a865c53300ae0e2a864c0a509e613c42768283030e00b2863c07b218b1dc4393c8670e4d430e34886eca1831bfc35e50bf907a1dca3fcc68f0d791d463fc88750ea142f61289058a1771a942cc50b98e221efa85bc4e909c60e6a85ac83910ca2082859c6a50c5d42c6100803b051a0882857c30b03b142b61b7859921571f0c41ec85f10791e0e85587828e371c6c42c862e8faf1f5c855c8650f7d42a600d80130111429e3eb88650edd087601e8205050e145410e50a58a2201041b950a38c3a1a6c16450a18a260b4c110509f8cba055422f509d825a1d2e3ba88450e95426e0de880310d61d9284cc7d710ca1cba334c65f0cd21bb284bc19b0175166e2148090827b174415441378d1e124a048c13d002a04da047c0910022023a2cbc53b04aa0ba4032824489a7166c2698596a12b423c09a50938ad61662848c4ff0bba1844376508f820e04140ec508d868e0a9a82ec4bb0bb60f8a3c0c20d20b91c8e39187808fa720443e9508b90ea211a3e5c8650fad1c4638887caa1131f2c432882ca10f21943c150858f9a1f623f9c71b0fe520be29483888e2b1c5441747cd8e2a1f32841c71f0f0d42062cc907f8fae219441c47df8de217aa3bec8670ef90a8e1a382a28e3f1c7c3ef507d884e41ea3bdc8650ef541ee1b0837aa0f314ac2a950778216107409d507581de41ce40c8741909a1d02838c14f02a600b2837c151029a00b2836c68f030a124a835c0c301d941a6034824486a30ce41a8506782120b1a832c083010a00b27e6cee9051a3f32831ced71ede0a2c7aa506184120a6c13d505f851a3bfa82ec1090c2a0b1a82dc5050c514166100821c857f082427782bf048d415e030806503b1397682b8e5d006200d47664e5da0ae39b401d8e5ca0af00cc01c803f1cbd) (ReplayFast.packedGroup 6 0x1b24867526d80a214ac88d4759893e1d62935c26b2119208e38a8822a4d3100484f52678a8a01a41ce526582ea0c02931c269232f037c8cb52618e721f2292fc26700a21c743c34839823e20e292ec55324b71c543e05259808a449c01652578ea61ed41a852558a820e72929c42b20f549460f791b0a49f042409c51dd84fe09ec2c391dc8ff7119c0a384c908961fec40b524d8d1a0a02925c803102949268dc8352a48f01dc076524586a20684921c75f0f71490606280eaa47f47cc1b8523d82fe0604832520f82e2483a91dc5c321ca1e2e3c585e8a47305fc0c0802c85db0bb416352378e821da291ac8030fc948ce42385e8a44b170c0618813103243e43a0884b222a489407552318b3248be39c8842a45b1954376522b8b920f3a914c6190dd9489e2e48296a44b0a2c2f452238aa6488638a8770a43f1ee440d84c8a43b017c044521b8186170c8895219818603aa90bc49f242b1bcc263521385c60a8a908c81910961d0440990f90186170c8738861049e03b2907c683060548362be827ca417148483d52098dea481e1a886ab240b21143d9520384be0c0a398c0b90aa61c5439852018d1e471e0c291c6a34b46942f451ff8b120f228fec4c922fe05a28fdc1330351463637b918d230d478637c91e0a3f30a8c15485d5050147de3a9873ea3eb1454021836b043e47ce3bc87c8a3e341cc26451efa1f21cea8f6c351234605a28f5c0cd07a1191e24f8646a3671a6c24b483982de067a323c1e3015e461c8d98819036a1d0407545ab8b5613fa2e3c68302e20cec24f86f303c612b440988150f4643cc42283030602067c0d086ab0d52425c04c856d0c0203e42ca8839210e1e5c41082650572191c2e38826a35f17048d751e98186479e1a891b901d50b0634a818705820c5a8f2c5c323c1478e134908ca3c346f48efd1a70bd147760c78494a3b743cc3b247618ec221c28ecc17d0d120c0a775ceeb051a3f4a8ebc1a10eba03aa8eac17d090d474e1d88490a17342e41c451d1a31a131a875d0eb0341473e29d8242a39b061424a51cb8b820f3a8e4c173093a1a0424351c7876212528e2c6bb086d470e287828d2162470685f8598a367078c8d943b5876a02a28d0c68310e6170c12f884721f21e8c8d08296a37f0ec4361c18f0d3612522f6c6e308c1179e2f686c30bcd46f60f091bb8df20d428dcc7430f7146de069908ca36b1bec1a851b3a30e43d40d051b18df60d4487084c6a35f03141e751ad909617aa8d5d16f0c6146a63478494a34f1eec42851a5a33a13228d1c7550f7146860da8302a33f131c8cec81b109d466e3f1873aa333174484651978bb642328cac5c905311d763a0875ca3271fcc3e251918d021212424c8490d55463e262918d8d56462e4228814a2d3461c8a7d07301d9452e1278f6ca26b1e243b6512f80ee02bc077512780b2016c0ec511b8e3a1daa83ad075230d444e07585e90e8b1d1442851078036021a874c51122e1437e06280eca1b33d842888f70a19f212c2f450cd8ba20a923d6c7ad103d42ee12e8302a167045430f82c8a15b3aac2868e9ca143004400e813aa12f1aa428586aaa0d70d1c8b4487b840a453a43cc35921590a9e10482a685b3080c16c4877868e44ba43ac209229521ce378911290d700e484b48698a1642ca433c50b2175219601b912690c71a3486c4861867e44d21a7c339069d0dce1ac837286df0d641b7485f8082446a42cc573220d214e25790e8905f0d6c417484d807e428240ec2012199204637d90de900b010486742198402086214bc33f052d099e102826684cb081413243af86ba0eba3dec1eb20d5131e25684c6870b0d6c1c2438b86b60e2a170c33d05c108ae101822a845b080c1164299867e0a6214ac33f05290eae1ae83aa85bb0cf416e42ff86760bfa10fc201043d086e100821a8443080411042bb840e0aea1a6c33906990d2e19c834a86d70d641b543fd86be0ff21c3c35b070d0e261ad8388871b0d6c1c643fb86be0fea241c4af0905121e2578486879f12cc1e747678f7a1d9a3ddc7bd0f751eb63de87ac8f431ef43d047958f7a1e523a2c7bd0e8906f640e81bc8ebf20743af47eb903a1faa3d7c81d10091d0e40e87428eab20743aa400f8f5e003a3bcc7af0ef11ce63d787388e5b1ebc39647998f5e1e6238ec8110e392036408880c8e6f204439b47f590221fd2425c84d10951fa642687e88f2321343c8479b90c61e6a3fdc8630ff521164358868900721ac40147a590d61e92413c875104d1c8643a8720900321d440047e390ea1f8a3d1c8750f4520de42288589017211440547ff908a1ffa404c85f10111f6e42f87da8e67217c39947fd90ce1ff2410c86510411c3e432870e8fdf21943f746cf90ee1b3a415c87b0d9d20a643c86ce904f21cc367464b90c2192a306c8530c1915d641b857489c3209c2704825904a1382411c82309c1208641084e08edb20ac270476b905213820dec76b03791da63b481bc8ecf1db40de47638ece06f2390c7630379003e390800e8e3b1c7400747198e32003a38bc717001d1c4e389800e8e1f1c3c007475983c612b4263881510d61d640b8819f10d21a0c354881310ea1e8c1688300a3130f541df430186760c02181c33b060512162578484889712c422543cd89660f321e9c4b307a50f4625983d08753)) (q (ReplayFast.packedGroup 6 0x48fe0ae807ca26f48fc11050bf8ada166272cd13110661f1c1b54799906e20fa3b6c2bb0f321db270ac47b07fd380639187c89bdb0d0c1a2933e9b4b008c1614d8586860d149484d41851a416268cc56d10cd33f604d847b075933b685f859499af335c9c88d631b0a09241288dec99af4e449c68e591ac6142482c876f0eee1dcc3e58737107a33b49c68cd71cb2358c9c885091a220f046e38dd5212615ac9654ced9bc20f1c66bd38d1cb2358c9c885091b0a4d8c66b825120b21ddc3b887c70e2a4e4c7008cdf8a52154a66bce591ac64e442848d8506860d141a38d1920b233f4124823f04824c3466b801b09da33b4141837119be1f243e1856d01321ce441e931c9a3339646b193910a121ddc3e383710eee1cdc6c28d1919da369402e80b50172038c70a819b253635026f6d30d19c933f66b193910a1244dc6c29059044209246f6930d19f94e369c68d629cb3358c01d8d1099af396466b5397a68e41629cac09b07554e4e6b1803506e14e4689b8ddaa10b42141d5538f8f0e1cdc99d51379b0a0d141a38255226d4e366c282851c3636741438d10a70b1a949ae537b8d4a21e2703c42b0271369604c809b1b4a4dec7035383806e0dc487e807aa26b15cc89a911ca6cb1f0438a9130a6bf421c1334e1b86860d141a3827d26be09ea6bec72b1c1935a66be85090a0e35a26bece1b0a2a35f2718c7c50c02388e41b862c9c1b014c03e4deda6c60d0c1a093811c6238046b48ded27060d6c10082cd1c464e1c6a0851d0d7639649c6832f19da108c142828f006a014c7068d1926ca36928f9c8370c5138c66b183430682010c9c293871c621aec197828523e502c604c80b0a71b0d141a3863f09de091c9c5c011003a04e272cc253261938c69c3804326c638c472c93898a5249729c3c249261d4e169c082cf1b754e0e6b482cf1bd94dc61a18345068e08fc120801d26e14e061a18345068e4dfe16282c309de0074123537d813202d29bdc343068e4de62c380a705054dde01a82cf10394dd698f88689047208c2a953738ae60eaa9b8c4ef05954dbe28282d126251f463f987d0a6db1424911881ca6d7144c167821ea18b431482c5369896603340de53678f9a1c4a9b2c0990206416438e8776a6c70d141a393618a8a01a4123535f89da006c123535d8a1e088485f9092a597026c96580b8a487490c0cf535b81364d3a9acc52907094d5e02f839ca6ab027c2b983aca6a7026c05c5351812602e29a7c7770e6e02e29a6c71b0ee94d2e1a183452693045430f82caa30701248c15347a66e02d29a2c79510554d0e3c88768a6830d0c1a3920ca67f1854162533da45e02e299dc09901714ce60118138a66f1ccc3b953358092494a990d321043d4cce3e38370a663066c56b532f8a52014c1c5474b807e04ac3a5821ea65b14a48985143889a450a995c53907394ca6305810307f94c9e0858138a64b1484212837aa4a71484929532384424c86316931f906e1dd298ec3430682166405c869f2637064c198531988564c5e024907aa62b14841bd53138c0218b2988c61322994c3e1a2834105f54c361a283472617017411f53098b8617a2983c33b0d06209a982c6f923cf07ac8f35303808647ce1b591f320b14c06277839b08194bfe1058209054910362068462a5fb1c142b085f8a453187491446ab8d061aaa935c02d22ca49aa97dd08d055209b411984fea457033491552f98da61b8c2fc528d89321a0437981e3251a485a97bd0fd06d94bd60c7869b09254bce06780d100594bc63839184a5df46e41a852ed82e21a0c18052eb8cb60bc2974c6f30932131a973c7ed0f760d4a972c707099d49060f69240a5c719240a582e0a5c31e743d352df893e2d9a96ec51506e11ab68c586ac9767127465e4ac59df60a347b64ac195822ecc24d8ac49583126424f8ac0a5b73da480d828d1ded4b662c886aca5af055423151fd83d247f252cc49914b14b5634091d0a5a707a40b4505f9ee2417c8144b89828a051c5c441138226043c0ec52d1808e0232967c40108b54b36009801b01194b2e24e83aca593079c1a752c78686060c0ec42ed830a0edc24a42bf857e0bb2962d1fb252e00b28b7c51106e245bc31452c3850e358a1dac0d907694a060a59280a583097c8ec52bf834e423a95ec30325720d428dac25f0d1205f48da92bb86064ae63d287b2a4bb49741b852b78afa09fa8eac68923a94ad60f591150df243e43d88350a5671a249375233904e48ca875c1df0e861d7c87552b1818a077c957d217255b41cc07552ab81b608e41545237a46e03aa954c40108bd4a7694e818905854a9e028822aa507176c941529da1aa4a7416252a58b0a0a02951c12303ba067a950c6810d5549c6938819ea53f0b3c756529d8c3a124a94dc04501114a663f48818a52f05fc09881a8a52b0abc86e5293855e0c02948c10905854a3e0aa8460a51b462c354528b882e10d28e8c6f323a14a268b282a8a4ff49fc20086db09254a1e1b3836509214a1636e82a8a507037c154526f84be44549378302a503192416f527f8802124422f83b920e149f61dc927b831a125293cc045011249de00e8134a4eb1bc40ef8591015e444a939c7670fd947de8fb8160a337466c07647618ec20682938c75f0f5549be3d2878c8ec71d4c3b1518d8b221bcc8c3918d1032) (q (ReplayFast.packedGroup 6 0xb0a351c7c10e2a455a0a4c4db1bb238646e1803d1bba141c1b887bf0fde11ec1ff80f70f96026c1d487890ae615ac3e087150f8a202c41b87c90e72159426b84650292442c8ab8ceb19c233fc3518305051e004c14051578a0e09442a9510b813638fe232806d008a1a8e31486a3026a064c05984a31c5b03140f68ccda3e203b20a4c4db1bb238646e1803d1bba141c1b887bf0fde11ec1ff810107f6052407b87cb01360ea43e2880b106e1f2439c8465095638b402286290d4604d40c980b3094603140f684c9102633343904e2d9bb2370c01e8ddd0a0e0dc423d809b0f821c543e288370f921ce425a84b719b6325426d84d70c52154c24f8a9500ee02ca006c47b06ba33f43ee871f0fe61dac00683fe8e330d743c481030e31386610e94009bf701146dac25327b5333e25c84b727b115c602483cd8a3e41ea10ec21d1bba34f46d783cd0ae2386401e850727aa392c04d83710f7e1f2c3f78ccf075a4c742b98dfb275636d2667cccf27aa392c1ae8e2d0972320a716c3f70e1e38fc716843b0196394271fc04d097212ec1cc4ccf840235ea2b8c3cd27aa15c423d8dce93a715f42dc4571a7aa373c1e483cd0ae212dc25c8caf13a612ec650851d01360d7435d8d6d0c7e00ec27786151bde1e2408187f7001e01341c0910b1c0915c625d84b7194212d465a83c90a3a16241e6809b0c4612ac283803d06e21efc3e487c50f961fbc39c880b19fa1e2426d857107fe03f40808e3f094e02cc34f86f3018a07b4353863f10de185466781bc9c7f12d425b8cb50792064c24f86bb27f5384637b846523490f369ea8e371c16141c01e83710f7e1fbc8ff8e430a3a0f3498e8df30c2a277635d863e879b390c01e850706e21efc1e684c08aeb0f3c3f58574898312d464343cda7aa38dc71f847d06be334425c84ab0976126435d8cb313ba32941fb80c90ce638ec21f843b09821d9c3f683cc9b5f148498b421d843a34f23c4c47b2639153638a854c843b377421584230852455c6d78099040a08747288e4b1c7e38641af85730a0e00f41b887bf0f92421c3f78789283e37ec081860b07fa003c410843b009a14948858e2c8f130bf489482871af508766ee842b084610a48ab8daf013208143c48e371c76382c283803d06e21efc3e487ef0ef2384426d94251ae608741269422a84b108c71b835f085238ec25c84bb02060ff4007843b009a0e647144e118fde421c1af8099040a3844a0f8df30206182c1fe800f104210ec0268525221638a2708c2fd22520a1c6b947898ae65094708847b19fa1f843ee87890fe64c746f7941f05fa44a41438d6ca84b15cc283803d06e21efc3e58cfd1b9d507e30a913182120b226d7c4b9097636a46d68daf1b6236d4283803d08f60dc43df87c10f961fbc38a8cfd09ae136c1fd843b1b56459c6af8d83049a44c28abc42b0792108c2158ddd22ae35b46bd8d751ae6141c01e837108f61efc3f7931d1ace4eae30a81092755455e211842b1bba12dc284803b283e0a3c6ec942506e21f2439c877920b2092412682511b9e372c8ab8b9aa84b12dc7088e0b08f62e6a8abc09b08f602d467d8d9501c6455aa11cd8f1be650861718780a83f00ec14285090afa147425b86bb0b72177c6e18dcf1b9637641b8847b0f82303438a820f0aad50768c9931ca72714549c9541b8c2a4eaaa0cc28b267649841b9541780ae14cc1c4541588f62bd238cc7f30e311c5e38b87db2751504e20e93d2a823051c0f484670de64604262540f8ad61fc43f987db0f8a0eb40018372a81b10448a3801509ce41eaa05c41f27a950262908425262d501e25c84bb2799501638d87c4a807071c0e784b70232066c0d4847b1605500636b86e50cf54ffe21093d2a7fb10641bd4d19851634629cdd39b0f914fee25a84b7161232e424d8cbca7f312dc25d93f7814e161c1df53f58c2a0b22065c4b5097211da064c0c901961c3a9f9d2050d4d4fc6182832ea7db12d425b93eca7df12e425b93d0a2db12e425b84bb072e0e64276801b077d2aae024842702712aa68b6862e94ab29545558aa7093e2aa2555c49b093a2aaa9f6ca9f1542126c5295227819a489a9f5c5ad07e51ff63fe87c0a7d31be42e093e783d64f968d68350a7c71bdc8c3919da33a17aa9f0c7330e2d4f7e25a84b9191d4f7637c834ca35b46b43db53db80ba02329ecc10b082d20c641b8830a7af0b8c17d5333a66620ca9e9c4b9096e4f4a9eac613228d4f4e0858410a7a30d9c87f53cf85a6087a9e6c05f07314f2e3809184a7932c24903c4991605296637a8681240d295652a8a5914ad496e20f837aa1871bfc8614551a4b615429e3c113083645029e2c5050c594f0e17e82809d3314ec9d0484d851a2132740c2871d3139c673882cf05a239b2738ce7105a63a029e0c4db07fd4efe8f987dca77b1a9431453bb8dba123a9dcc30505c60b0a9dbc3fd00120e2a9dac68f091d4ece2778244a763488482c53af813602d29d6c65108ed4eae18282c8a753026c9d253a78a52014c1c453a58ad60eaa9d1c56d051644a29d0c2e304894e7e29592a68efb1df4389539d85c60b1a9cdc74f02554e6632e92d6a727010c1105081813615ac84083aa9ccb00ec01a8e64a723464c1b852dd80864b729c6c34f26c71c843d8524583c2491298ec1030c160ffa965c51d0c7d) (ReplayFast.packedGroup 6 0x1f143ff87c90e9e334c6de93ef2256373a669c0f9059a337409348b9897212dc222c613082d110e0a480c900ba370c6e2850700820dc43e08715097212dc2218613082e005404682492659110e3398dd30ce6046421784b50972120a064cdc30ce6141c02083710f921de43a78119096a12e40648445088610bc241cc8308ce321a222c4b9096e0d9c87f844519f237dc6bb82cd23fd111625b86130972105c07b836721fe12d40ae8ceb19b60b3409693d91815110e3398dd2819319cc6e28dc30a0e01041b887c90e5a1d3c3df8149096a12e425b84bb15262a4454a8a8f152e22e46c18d8f019203dc07d80f91bea0e0630a939c81930e041ad84ab024e032438781e302e60e942218cd519f2391c03c8445015648da221c4ab088610ec669909b0905363e25a8a97096e2a5454884b900820dc43e4874f0c46184c20b80f7024e18ec9468a9a9b07046425c84b7093610bc093861301ee105a6bdc03f213a087a685d3c916093376684819b1af505262a493df1b2a33746c6937b0a0e0dc43e487390f7e1fbc3e581491b224edc685819b1c86363c9fc8d8326760a1c6ae4e4388f64f0467e4cdd8292364466e8d931c7e390c2128d9b1b2a14142ff8d0b07820f1c6c78d990ad60032721ccdd0196364a0a4ccdd1b2605246c6850726f605246c684b9096e0d9c87f8d891c86106c6cd82d10c0245c2721c1491b1a12e425b836721fe36249ea91471b3617ec168917099bb371436b84b90dca152423293ab1b1a4f7c7218cdd02ba2a44549843b1b22107c33d53ab8a924eac9efc0fd1a154eae9d58d94a76f12e425b80fb01f236449e88d88a757046425a84b9038e073c25b93ab191a323c24d81a915e54eae9bd8dc50a0e0dc43e4874f096a12e425b843b1b220d9c87f8d8901f24edc9ec93ab22a54f6623393c38246303a9dbc0f9025a4eae1668d5ca6f7010c6ae4e439b8a046425c81c7039e36547218d9b0a42496c68581a91b22066c21d8af2a6ef10ec23d8c8ca63f1f4c3bb4dc5897212ec6e291671b0d4c7620d93d4a4e71e5c1038821057615949e15257897212ec8b38dc4a44700741634e3f8a52149471f4db5808e36d28ffc251043d47c698f821e9c871194721510b8c760cda3a4c7270e9142f601f812aa0eb010c8b84e438c461b5c37285490cf538fe6e284b909760e5a70cc25126ed36de126825119b933a61288ce89b431cb43ea4d5588464f4a6a2c2e30589343e02183709a0314a485a4cff9a1e4fe46924ce183da41d2668d25702c91e0e721847b1c991db6081860b0ed903f607e8d648d470d6468c90ab223d03f607e8ddd0d461e0c6ac93f90fae00ec2848cd119fe13743bb87c706de3382668c50927f21f5c01d8cd120b21ddc3e3837119c30f047104cd1849a37ec6cc47839a7a33442b680fd27f21a8c3eb803b1bba14243c18dcf27fe4f4c6e184231bb24dec6f547838402142401d878322da37123c1c35f0ada14a41e08dc31bb221e41b886a50f7e1e0c6f5882105fa507c3058dbc99a303f4417d3f91b411f5e14682871b6d1a8e07e93f90d460a1c6d046a38076377428487d70f920dc435147d7896e03f425d857b077e008c049801300761ce405c8193026a34f2351c0fd078a370a343c1090269171691190588aeb498405c454d8a9a1f0226ec50921790fde2849058874715f4140421d8bbe0fca07ecddd043a03f46aa8d4b0746356c6aa8d450a0a00f41b887bf0f96026c26e83ad09b60fdc25b83f5086a32121fbc505007a0dc43e28837097212dc6a6836721fe0fdc69f44dd8a0a00f41b887c5106e12e425b847b1a9a0d9c87f8d3f0c020fde31682cf1a690e8e6ad8ddd0dae1b9433d8505029235342ff83f71a8e14a41d143f7897212ec1cb8525074700341e3856b1ab1052625c84b70832503207ec21d01fa1b5c25a84b90dca19ec213847681fb376410e8ddd1c32504c6e183590a0e00f407e81491c6e39142ff83710f7e0e8c41082011ae50e8e25c84bb0a5614a46c791671c5105266ee8507029200f467e81998fae0dc20a4d4131b9d03f66ec821d1c32370c01e8ddd0a0e0d64a0984d701fa0dc43df87c90f8a1ce441b880b029233dca038e2b0332015c6fd8d908333504ca038e2b0e2238dc04d8e4f09ba136c387882f01ee0e8c8854149a82600f428383710f821c548ab8d7481fb136c6ec821d1b8600f46ee850709560dc43df87c90fde1ce40a48cd11c8a1a8c67a83f707fe002c00480fd020215d42e280e7033203949c182511ae5066693983ce81cf00f40cc80e7016515d625b84bb18f50fde01e850706e21f0438a87bf0e22135c25c84bb07ee4e9c71491671b1e093c2a943f78d0e00f428383710f7e1f2426e835919c24f7c1fb8575097212ec1fb8d01001e38a402891671b1d338601e850706e21f1441b84db093218a2351c21d029239146ec8e191b8600f46ee850706e21efc3f7871109ba136c1ac86a30d0e501c7148ce11c7e0fdc6808575819202642e283c90b1215d271fc4db09ae4eda680c3f707021c3a670d4071c52505c6fd8d8e8d4700f428383710f8a202c41b87c90e721efc3f784b709760ffc00580f71c7e31ea0a4cdd9043a370c01e8ddd0a0e0dc43df87ef0ef6136c26b857308f61e241ff800901ee05246dc8dff1b021a8c6808dfb1b360934115830505ae)))) (q (q (ReplayFast.packedGroup 6 0x43cca3f8164a4e34bb40b892709c8b175c72254b383ce52caa58c471296152ce0918cd0a963100ca57c45f08b6054c1cd54ad86ce0d8c22d54ab841a0d9c30f84fea9530b0c3104b9988ce2e62457c8ad115e13fa496c92b125a13faa53d09f05f552961688f76a947082c1049440957f2afc53554a1a0e2118266eccdd0985525e230949708b5527e050827ea3db051c8f647658f4a1d929f0c3a124550bfe34182fea2b71e7416f4f7984fe028407a4f3da7c202e25bfc30504f906ce0aa82f082c7048c90b849f102e20543a990f302c606cc67d46ad893e1ab490b4abf957e048c5bf4f17a2b6131a509c1e903ca284a745cf3d1e2e3de47cd4cdda1ea33726d0c053265e368403d4e719ce23a2a7bcc2d105a63de2393c6f70e4d52760df8492a93707c484e5499893e4542a4bc14f08291c9e0a291fc8e271c9c3895495892a123c0c491409e731bdc2644f179e7a3c5a789cf391e25524ea2781d8a92314a49b6548fa11e055a3b1c76302c91e7e37a91ec8eab1e7c0a28754a91b04440ec548b831e061c20a54898d4a2e82a43c03509ba014c86347558eaa05a2a42d3d92907007404454638222518aa2ec03b25424df2001c03b00064a8699b90589d6719e4a2e476182e61d849504e7982460582738ce711cf20b347595481a8ca1252853d0a7075906b601f905882d7100497a416782d606b40b3547f8366067aa3ed133079151ee86e8b1ea5b30b4c6ca518b893e485c8c592d88347127c90b90f503451d663798758a8f30e6c06d82a2a8ef061c832547580ca09128f6c1e723d951ce1688f0a9f0f119c64d4f7586ea148a789cf871e260b447ba5471a1660bc2a37c05b08c551b60f492d4a8d72a642338c90a8d3063c18b546780d2090aa2cc06528b13a2e7388e8aa89f072ca2782a2a8cb063c0c28334a8c70c1c1645461882a118aa2fd2cd04fd51763398522a8b7017402d82f09e9b0b447a647d38efe1f4c865545985d20912a2bc03710f151560f7921ea8a70f6c034839aa8a300cc741544f861602948fc544d86160a028c0d1810991512e18e82c8a893074407a521f8df6487c1a9544788ea0fcaa22c52b24b92c7602993828177044c20b40b79642296c2338b1c800702ec00180b6a887017c89c50fda1fa0dbaa20c0d3054550fe14e85dca87b06fc0e580f4a8770434163543980be0e6aa1bc601057703e415d45518aa20dc2a1ac3db22a550ce0969431801602e2a17c1f101e90ae607c82b8a4470b8c91193a0a78f0a7413e476d86be1db238cc2070e314976283925ca63b4c749e3542d88ea4b9289ac35d226949ae97f926aa5f744b497d512f83be44ba43dc28b10f521e62868878a05b07ac81653bd8a164ef296ac49925a94c0e28a9302857f019415f542b958a409296cc6f125b1479637c91e4a3d307ac8f44875a61a21d2a14c50d06d545c629a9170a26f044489b4e1583da38526cac5151b29360e24d8d82a3ff14248ff4d4180763502861c34321852136100884ca84f00f41b85369867e4da25d9c49b176550960f59218a36307b48d850e5867e4392a00c28b2801106e32e841a89bb00d426e539f849e4e7a92dc52124b539960218e64881b19542065143883a450aa11c1e1069d485e0f19216a23f0d6488f4859840a2162988c423262141b623a92f09b2f12dc83641498292365aa0ac20d0416504e197833703060c5aa06c50706dd500604c856d04c94f7e2888370a7b3011409c5253808a494a947c65d251d4f2629a85370dd94f06263929907a14ede20093ab830a124a980c69326014dee0338398a63307240e081a8a60306142058492a5af00740a79300a46f15fc1df51718aee145c27f51538a7a0e6a818c06303b140b61a590fb10c13d260f880d103b13d0e07c8d7a9e733ce416782cd1e853ce679c82d320593cf67a4903105a63cf27a4c2cf059a3d228a3ccd70496339289bc1cf039a43fe91482c8a13b12ec06a81d8a137079c0b2441ba5ae055420d84609ca307840f581e713ed392e40487f09c8b174c27f4e1581864ab48c34dd38b221bc42f44dc3818a17041e84db983f61c342674595a75215ac1e5821d0b29365602191369b231b5436e86bc9b1f1bf433d4d8382e6337267dc1e3033d33ae0f692e899bb078c0d04cd59c8a4fe46dc42b98c020ae2669c4b5096e325457a849f193122e616982d11acd03260e381cf0a9219cc064940b117234b472380fd023206a42a480fd1ca2066c25b83c1282a38ea45cc0c9281622e472580c90a424c646e2843b1a7a032445c81491b6a12e467d815d152522e66e280c90a92334c21d84b9038e073c66a8af30352046421580fd117211ec1e08d2499ab10ec25a84b9096e323424d8c8e99a70324a058149038e073c2a48d2901fa066c08c81a91b6a33dc0ae8a50917312e425b843b195d110e07d8e14819303246e184431a79219621d93288887141c6e2814906b637ec22188330f8e343c4328cda88874cb46748d64819322e42218dc30a0e19cc0648df701f2454c1668d768193110c0a480c900ba370c3398dc50a0e01041b887c10e2a1efc84384b709764fbc30a8e471aee03ec100915304a60b8c9d0823f058e0b14276932d0526008c18283bf041e36c442c8e3a9173110c6e1850719a6454c07b80fb1172373a669c4431b863714283804106e2) (ReplayFast.packedGroup 6 0x4b4c8d18352ab8b468c8dd55c388ea36e2ae0c6f7298551ce37e86bc9db33b341688ed89eaf51cc7ab55bf83e206a2adec6331b1d56ee22b806707390206328846080ff0204000807eab73138c27394af292e105400e839aab6f0e5ca7a95b58a821bb2ad9c5c10b862f4aad8d2670552176ca7a55afa5fe00b48b2805d055156b610482aaab57005c00f808aab5307ac76255a786ca0d841e455a589c641ea222c437088a10baad1c1eb06a14cde99b933a869b1724915834d05314d16259833f0b924d1414c55a18b720f2288dd11b0951531627994c49237245c48d802cab3f13bca73559d89c613b42dc476183be02bc3b0559b8af216e2accc6dd0da217e2a38c155251e427ca339470ab2f15742ac90eea57b097c37c85c32b2e0a5c0d781b52579565e3c690f90f4a1ec418181ab2375477e913922b069b1fac3c9412f81923772094c6f923be0d32002c12f000a04a2acac5390ac5564e2bc9108ab2307240e880a8ab1f1bdc3798c74ab1b2dcc24e8ab8ab173bec1438fcaaac700cc1b842bf821a0afa8dac1ef236950fe2c0943eaa9b1454ab154f18b1253c2501c1e5140552f632a94bca3d717248f553c78b024f1a96bc65525ad47fe01a91fe9a83143c6a0546f8d1e4732a33c54528cd10360a7840c85db1a5c176527fa50e49fa91dc33f2475467602f946e9e73467479c45ef8bde5532ac4cc9b192e126c57c5063802a00740464fcda0c655b47e682871df9561e29a851b0ac556165358bab08ce2e9a457c4ff115e24b42338922ab07005c00f808cab03017c8a9557f8a6a1772abecf69203209347d4557b98d22b9424d8c66aaf305a48d1834aaaef072424955758942446e40487c29fa71444020911a9f733bec1268ee49dd73bac7e94f5381a603d2743ce871ea609441258fb8aae714fc1205525aa4a46ea8cfc6f7233e17a2a1fc53f287d55c65c69251173955be5a3925116b53b062848053218d3a467608e91049a3a12ab6d06305123f3273ed0251d5609447b74e619cfa3982775ceeb1eb60a2c76e4e7d85160a3473e4fd39fa63c141438f90aad714f41ed85dcaa4b469ca924ec59d8a46ea9b9d52918b93b168d3952a9d27027c9b94e879d263a1c1268ec4a3573b5c786819b1ed5446e8d583709f2b015c88d4f539f2a093c7a955698a223e6a7a7c05100a63d3aab3c513205155962849054aac714342838f98aac314242878515206d557e29f8242aabb14acaadc24d26d9436686c85130a2a3fcaaabc6010c5d452e7d68ea92aae39fa7d6cfad22963d2a7d6c25104963eb258ecf63163a3d82aacc15d1e5d555e128824d1d1955562ff862ea1db092c8765553952e29a45438a8514e646d454a55519d4a3ea4aa7c24b1ed133760f18cdcaa9b14d4aa5c5170ac555267f78d951ed9551e7528f6904a24062730ce610512397a740ce6b1d023a22775c2891dd543b602890ecaa8b143c2818f8eaa870a74a7250ed8a1e431e01a90c7043d0f861f090ecaa67454ca99801d08291df607d877caa830104874553f80a601447d2553d851a4702a9dc03f1ce554e6287821ea46315b41458099246202d2a78c50d2205295e52b94f0a33b1bdc8ce51ad8df246b48de5299a53248aa622c17302e23112a9bc6f703d24692a9ac7a90f22489aa78d50129e11da64258768aa671b8c29e94af29e954c60f781e7152d54be0f381e114a133ee0b9849b19f5517677b90191ed23f1c284945caa5b3fac9818f68aa571be42f455298dee4692a93c03b26d9549637c85e4aa47469c8dd545d850e517252bd50103ce078452b4433822a10caa90c68102e61274242550f8dba061ca4683168f5b042c31046eba42e1eb490746e98dd61ba42c082832a1e02840ec551f8fd64f82a8ed0a904b5546e2d894ec8457015c11555198382133a5f0c0c501862f826d0ce711d1636847894a0383ce0774501527183ba048c938550589322b9a8bac6eb0dd254148ba8246aa2f539c23153c18de64f02862d0c500f95456085842caa2742cca0f842ea4e30abc938548d8dd61ba4086948caa2309bc0545477831651daa87c0a529f15436106811120c9542e27984f90bb93dee29e839e9e333c641688f7aaa1318541634f3f859e3cfaa83c50d1639541603294dcaa07101422f550183de078c0f48a4ea9ff304c6078499181953f60cd8002a9f71bac3749094a9f3160414154f789363212a7ac53d072d51260e09448a9d7138ca754aed95da126c6374c33828e051461954a1a95a5282a79c291063e0a0aa78ca8b03ba2ba2a6cc61529b153be09a8434a9db082c14854eb89ca1772a6ec6eb0dba1ba436a94dca9271bac374829d053e524a857c6eb0dd2533ca4f90aea9d3044418382c2a9cf018c1cd54e58b0209faa71c2af2501538618d8b40a9bf02940ec54dda28a091a0d1c1e30345536e216810b02695366a558432a9af082c106899728d225daa6ac01b0735534e09f82f0a9a305cc0de54cf8b0209f28fcc01b01b647e2a66c05b02ad532e18e8c48a993246c48b84fea8a714f4a2954c78a6a158aa62c01f0735530e0f684c8a98313bc27a85dca97f1b7436a94b8a8ff1bcc091849f28fd18de2d68636a97b100c22f54bb830a438aa5cc5ad0d7952de0e481368edb081c3b646378dba1b5431b86bca96b15dc2dc547f83ba131440b88150ea6)) (q (ReplayFast.packedGroup 6 0x23f410795a72d4611241f685b10056008401380191382246c4cf89b1015e4ac2224c1df041e569c2c482f92d4613ec01584e9004e13dc2dc8319051e258c34e8191130a234c4678448930b008427484f1003212d40fd870d0116158c8a5824528b25ad24b1c36506ce4a1c24781cb0dba4232224c1df06c60d9c4e589f3130a12cc06285c10de20cec0b885e9109e211c3f581bd260e370c09f864108925a7a467c8cf139e4b544e348d393ea258c4c3875913d9233e2e0919f093e126c4f5420f85f2569c2db96a509f600ac35d944b041e233c46948e39fba408c1678f6a91a700ac1b0801906ce53bc49048cf815e0d941b38eff1dda3bcc77c8ef51dae11ec167895a841f0d941b388cf1196238c469820f1ed63d9423d8f66ad6b0bac83556b38d065a12b58c5c12a515abe057820f1dad171e90b87590b8d5ab60918f22a46b3ef477682871ebd237e46f849f13b5214e8e5923510a552b632894acad57097437556a9826a10bab53c65108e652b2b52c36506ce4ed2b51c5db06c60d9406f83e2ad430d8c1b285cf07c55a7e23189e0a0bb0614943497186c60d9c0a2814712e1274606f905c92e325c49cc89d0ad3b4ae486e569ba97e17e2b4cc4e309de1564b21569787aa0f22b4acae318c21bac61e5693a572508a8a9d28322a60aa2b48c61708295a3ea32968d861e445ab45d37907915a267e688e8aa23062ca88568795621d645a04f1783c6126c78b5685893e078c8e8568387d24f32b40d59d2cff0fa4a1c567d83660beab3dc5410ca24d5ab3cc585061a0a0a7a0c05f25a13cde79b8f40acef147433d56758aee15e43764f478a3a3cee309863e9e2b3d1c78a82cf1e7559ce2da85a509fd59c689684ff0afa4232b37d2a506ae1bb2ab0c14f2cd955363098414aa071944a814f81aac255347c085031efd1d46319863909fd112e0a3846702d21d44225439f8a8219441cf566d8ca2117ab33c57d2ccd59ae14792b6a5c313d4970566980820dc2b33c3a304fa0284154566581a60aa2242c1730909598e0f1849b098d5986b1195c6acbf2c5c50d807714d106ce32e81b2acbb3f8c1668f34a6cb4d94a064f419e823e0a9c7d38f2745596e1388699062d4b861368876a5030abc94a92e12501596638084ce87f3014c1af87110e1e0fe499754d187aa57923fbc35f00a610ec00787f707f935f66be8776a3730f2c9d343cf818a078419c84b323764fa43dc94d10f6e212c3dc87eb0e861be40f595c90b82031428183cf01d615ac05780ab0b3241fcaf840e9a37203a2925c171034112160f1849b2222492c242548789ca13d431f522d84a2521a325c4b92459102638e864a83130624204849081df423c09c40e981d206bc0775657867a05143b356558dea05cc24e9244aca70314982519b818a466c6e14487898e492c24352bba37a05c495d56518d8e0c02b27d5e5251d59361688f70ac97141c9c154df81a6510484681d90bb251d2428c4e309de18fa3d0c7a110a147de13d80a129bd47be11280c30b8621848f780eca25f01dc0f2812323ee44ba912c6f7244a5702b24c55b0abe13faa47d48f03b1498601e8371205749840594f419e6e40ac1668f40ac8f1434283851120a955a62839568ab5b082cad656458ba21bb2b21d1590bf133b62878ced1a8159060118013026958fe1479340ac7b423c9ec563b83ce07ac4ff5639862a44dab1bc20501321c3ab1ac43508ed58ce21d90ca9f2b080c7ca5631897212ecb0f555588764cba8f8c51323e25552ae6c6f50b225734094562f8c76363ab16c5ff07fd58ae284825109ba488466f56298e1617e2870d5c121c246eab13c475099d5896328845aac4718f431a84feac430d1c2ec86ec994f11cc653561f8a720e5ab0dc18d2c3515eeb0c857b09294f0e57b93c3152d0ef6b0c84ff077a12529d5c6110c264eaab0ec52120f6005c27f457b86ca14742bd561b831200b2205c40b0caa52ba24bc68f092d46ce0c791b2ac331a4c34b84feac2f12bc2568c948a6f14dc32a84fea43b011c90e56158092108483d561383361f74b08c80b094515ee2bd84feac1f00f40cc95fa875f12cc257809f0ae60ebab06c7052c17194433d531fa63e4d62b04c2d323fd581e3e2836aac0b1ff423455fb896612bcafd560385a60012b00c4af096217fc1fd4e4b895e12c42ff95ff1c960feaaffc4af095a57faafec4af096217fcafe8372abff1a9425055fda3260fea9acc4b309624d62afdc09b075157e625995f7895a31f2afac053070d0276843809d04ce05d438755f3803a08d416155f18ad60eb2af7c77b254d57b624f91b0869b03341a655eb8c6618e472255e9868a194c37645ab8c821b8c1708223055116862d085aaabcb01a4af250578aba156427f4f73a0ae091a79bcf7305a60b3c79b55e794f601dc51355e58a8a0e6aaf1c65908c14a9618692a49ee73c441688f72abb7174409e95db0549578691482c4a647144c99155df956201dc528461b8036035c122813c8c2f186c30b86ecabbb1954376861b08c5576e06b8280abb314ec122460f8c22183c37655d783be02bc0d055d58d220c5aae9c131026645928cac0cd232957462e4822510c1573e327864d09fd573636486a6ab9716bc97e55c98b8217a2969c1eb25a5571e32884710cf54bbe0f5807725a74bbc07651a380ee) (q (ReplayFast.packedGroup 6 0x23764ec88dd093627524edc1e70115272e2e091e0938307ac4af49b981be176cad649b18cf2269a4d4c93b25fe082c10482a3038626a44d149ad89fa13ac27c84f3299126a636a9626934f452c12d88f8933f09642b149918b8238424bdc2cd0339059e091807702cd25c62c494ec91831274460496f8de21644353496b83ca01dc0b04955aca20b7a4a7c47508610d860c78360927f060c1974933802e007c044492d85f2023a486c2bd062d2416226926691fb07bc475c5c10115237e12782511ea1236e23880808cd7119c4e546618cc219ac37648cf8be217dc30748cb993a2bdc24e8c94917b14ac284824d0aa522ae28a85071ed9226e37186d50cf5204632785468f3f32146208c83250230c23c7c1c30ecb072c0d44763a4a22fea27dc0190d2a1a6482b44f18a663e521b3c2cf26450d8e0f181e103be28ca1b0c20d04161a6c18b420f83c2077c44b408b8df24f92015c0190c6a18f497d402183ce571484d4019929e22f401084f10116237c00c820f13220d9c0f486f7005605140a38933234a1624ad3402b85f207a446f9181023247f47ad916301c601b427d802b06c20d8c17a82c70cf219cc7898f371d16452c029964a86cf13c44d840198032022c46f836106ce1be4a2a81e7125a233c6688ec5023216444ed89f30c7610d224bc1ed24350fae37b89e48033237c3cf89a713623df4107899105f2458c1f5801911d50fae17c88df064a0c9c00c88cb120a51fc455408b917a26e41f5893f011602f406696a1133d022e27889b1095a253c4aa896b028a07a404589c1092e1d9446d449792de237c091876302da05cc24b89ac8ecb253c4aa896b12de0d9c1918d9712f626b40be87652529022e27889b1011625c417c899089e3269c01043eb9372237c10794551d01009e38291728043255427d802b058e237c0138fda8033237c0108019011a3c84486408b9372022c47e8f1f004225542788245199a25ac44d83eb22c2267c49f80cd0b92089414c878f21f21e743d892e3102226a4b5389b0999b008427882450032083c4b5893f044a0234746408b92aa25ac47e8f1f12aa237c00c802101c6022c48684f1048a13ec0158673199a083c49f8225058e253c74a8e7b059e3a3a666c8df00320084071808b121a33344d889a788ea269a7bec8df28a93c8633c914a9e3f3c841f889b892ab0bd417b899112aa3c841f78f1e92ab0bdc00c8021011a0bdc17a899106c60d9c9cc88df121a19cc33c88fd22960b8c4aa8475136222f44d486fb028e47f24aac02b003204e473889549eb7226c03b88fc9e43226c47e807711793c7e46f89b12a62487a740c3ed1361333644d81eb11be1bec2648ccd1032267c3a096a30f7a24fa666c0c5199939867308e809e170ce40b9938c92cf00dc4e347138e2601f2499c5c10b86259cb51893293eb422466f49ed824633ea4f2c1e9230127860f88f5293bf3c2c78f82cf1e41275e0f692249397051c84d49c583da453a4b8c8df22a2126424f89ad20ba236a4b7c339067e27d24b3c36306ce25bc9cc89c4928305dc8c8493386c60d9c49993991281237e23294ad11bd1e9e8ad87a692bf170476248df91be11948cf846525e226c2236c46d12b71ff41b649578dea4b4a4a1c29106320a0a498c6f90bd524b62e085c313965a8c4a1492180ee47ba484d2432b45237e4d48467117923261258e9a91831a0437a86a89167026c01d8515050e15cc1b8935f0f7d13de95c92ec89d302bc9224449a2320db21b2cf691f8e0a1c77b4217839e1bb210ac0430a2a13a2013c027042a0d841b38955295a10bc31d89570232259c22488b320ba41b44ad89ed12bd0856013836106ce10b44aa402786ce0854013900c842b0d94801402786c23fac3cf8027042a085c1b887bf0fde1e2480b44e9a7221e22013c3671f160d947c48d7706c23df43cf828509d2009c27b8dd11f1a43f43c488c10fe2503c21687db1f224d5435d8f5b0cc619b42dc966b254a5912461c72f0f9633f2460c36506ce275cb52928720ba123c4ef81bf0da2133c46f479f89f613a427b84f1233e1e7c9e5832b065224b4a2a89908f3f13ec274836106ce1e7c31f906d085e0464a5688c1126227944f988c9064a051c0f489910df63342460d05d295a243403688c113220c9418d82f51211230637a945513c247b4461479f86c20d9c216890d00da24844ef88c1064a25c43cf8990a33f11244d351778d760f22851d0a3091d43f61b283671f1211ec7c549f5841e24fa4f6c4992821243675289ed06ca400c1b3900d129e27d47ed82f712d60abc486847b202d27d627d802b05ee0b1a4f6c02109e223f47b4954f04a23ea480c93a10ce23f6c80e82cf129d27ae16790e8939f145482c49c7a1fa01f2115c5330455261e2c4956c892f0d941b38496841f083c4c880210032434c17c808c930b11dc9d6846292eb0794923496385d60912494c145067a476c9514925828e244623391fc921b0d941b3897b236626b23aec75d1b05233e1b18367028a051c4ba939913c1083e44d8991041e0ca417c88ce921324a44848911121a4a0449248d39f9a246a467d05d068e13ec010802709ee13c446785d10e160c9418d82810d3a576c846824505d645da467c32509d213dc1b083652b41083e1078990889300ac1b0801906ce5aa2107c8db05f2) (ReplayFast.packedGroup 6 0x8ae9288896835706aca8d89b48357027c4da82fd066a42244d6409f84560ca44de822b06360c944da95eb127606ac04f89c91256260c4ae825f244e1e343d282ff055e25ca04fc31b064a064c4bc899d0d061bcc256893b067e083410485c9013e1e4c414922704be0c0449181b31216574417c88e88603192417a890a813f24ec2e486830de607b425680c3067e206c3a187eb19d6530c92090df245647ac018805306021cb4220882b0f2a027a396d0cb071614bc9a2430186ba026c49d81ff0faa1f3c39c800f0fb602e40ba93552a6a480a0d5c93b067e0834104889d114a223c44a889109661724379868304be489c3c9878d0f22206c3f587a50d9e47ac17f9203055e06ac44984c903662282115c9b52bd624ec115889d114a225c25985c90df651541a992510f721ec43f5922b23d60e8418088a70932227c451818506c2124444a840111424c1a180c93b06460caca378895111e46d4451422b927608ac391830113de2724191832b130624ac12f91df244e0e843c6946f0f4a4b044f3430184160c044e6832b20ba2472180c93b0df647a41a987b90e861ef401887b121f21fac92894550326172491591eb244e465404d830108fe027e396809e8603014c1ae83530f761bec0f684ad1276030c19f81ff1056110486587d50f9e003c3ed935502ee39ec18089688e4724ec4c9899b06460cac4bb891304be477c91383a10f1a51bc3d292c1132d08ae47f89af131a1bcc0c9893b041a0824a2a835324a247a43dc87b109321d0c3f590f90f7a027c4b681b3117e119c4e1409f806224ec104820b245647ac9139195013e4d543f087230e7208ac05c8fad0bea3f3247fc93b12b226644e486f52b461ee43d8874321f21ef4ae8806d11fe08244bdc56104b5256649d86f312b251541a9925123d21ee43d884990e861fac87c87bd00622674396d22b23d6489c8ca95d126aa1f843ec872d0f9a383423390ca92b307b449d899312b225dc18f83611226265c97492d51026206487c8741244e0a2c920495985fa1a7ca8d832e91a33b5c4bd8eec8bfb24ec2e484b311a2077c4b2833f066e0cc44a3828505fa0d8437a942312b21ee43d887b30d02127452c87af0fd643e441388450d52142c8e491eb244e14bc2fe90fc926724cc12d55eb87da26d2aedd1a11129574e0e681c50351277628e89dcab9f0614adf55c58a3218faaded2cb0cf6415cadac5170b7140c603390308ec312743b04407880e10b2ad7c0af23cd56b692c81a8ab4f49f401655a183e2565e91c81a8ab1f029c2c3827eaaf303740164169837205a2ab6c4b70cd24554376556989322d62a5bc401296e4aa28b8d62f0c7644248b88d90890f05cc0f18486a2d307b48b4412b88b64a3c32a82c680030004004812aaa9f13cc29d853900d600b2a86c7f90321540e1878330a9df11bc26781c125511f4e024810b084204e22abc7d304551556309841f228113462ab84d10aa948fe019923ea9b314f4ada4019803259c23a8c0190ea1534e00c9672a9930064b4c528980324a22970c01925c152c600c9660a95b0064b2454938032588aa3bc0192c3915ee00c857a877b00641de544b8032586229bc0190a6d503e00c9642a7cb0064b0d53a1803256ba9c8c0192ba548e600c9238a71b0064acb535f8032573a98ec0192bd5415e00c90568b4300642d048af803222ba97fc01928ed48f600c923ca5f70064a864e45803239128b8c01922e149ae00c926aa5e7006497952e380324bea962c019258944b600c912ca4b3006492c516b803245aa8acc01922b121de00c8876a21b006488650ef803243ba848c019212141be00c906ea0e30064838506580324192016c019005913fe00c84fe9dc7194c238947092ab1ed43d8879d0f46255276cced91dc54ae60a386fb122121ae43586a50e6a1ce441b88430c5e4ace26d8866a55b59347af4f9f9f9609347cf52878ce2092410495832295491e190832b11a9491668c87992779490e01f83678c020d9a7a6c20d04120b4c7a642b385661c3a09bc137066148960f39578a43f24ec4c689af236a26aa10bc1cd042d486e2388156a2b7139c8ad4fc784923f1a498c5c3126147be01e836c881713bc20550e183de4382857d493215d453e326914e921b061c48649cf8086273a8f6c4712a05451e8a38d62a3b71444a1351a58a2a55a28cfc7012c4d46060f7963aa2eb07ac8dd51658c9a56f28b1c6fb2b1d458600c8293127645928adc4ef29b1058e0f18162a15f1604857514f89de52c2356c6f30d5944d6309931ca1fb081489a4ec184a23b0287dc53f22e9426e1668fdca113082c82ec5ad1f9940360be92b2892f1bdc24b4fc7803e082400b808722953df6014801702693d6e09188889e430d4c87d82989cf712b449d833f041a082437d83530f721ec40de8e7b104d1e2e2e186f70f16445278fc25f12f13a5678f849f1d293c7e470849911c93a5624e89e69d1f12749514e818cfa1a0434194d686031ec487c87b9067e030c0f5886105b606f2131c30104c60c0a73dc64129a5384695684c6999b00f499d49a9913226a447c42d989d613cc2b1426384c60b624d4c077117525ce17a8972927724ec104820b288226a24dcc2092295228622088a0935324ec4dc89a907e6082410590cc93e7575419649d98dea568a4eac0c525a5))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c2898fbd1e4604d40c98eed050e4cdc82c426380ee098a16dc20d013d098e104914b0a9224ec46288b70b8607ac0454087803e005c17c808709d608242798563229623e210ec21d250e23e2130cf2f21363daa10ec01f0412005c044867104b506860f680ea824b1bdc2f5409f9cfe4a7c74d405580aa027c25e821c823f42fc83f9354813b163c2c885c303da030c3dc87b10e8643e407680eb222a0a64018824f013214ac39840558342049449d811f013e01542e1809d11ae239cad485890b2253b4466409d824a0b6c18f82850342047c04f80551276030c2e181ff137a26344ce89791176221437895a9260a568c259868325de163c2c587b1256a40b496987a3260e098401880510172098c04e872e85b7049404f85df09d613e410585b9041f3f344d641a1824a015446c831b064a027c2ef893b09d613cc17c85631f8e240c47491a111e9049602a812506522362092c11f00aa236434f893b013e170c014801f004a082c00b832b0e4656a42c488d2823f015404f893b1116227408f88a706520c8c1958723112a223c12f92bd23be19f434483a1239a228a08fc11f12760c9418d95db111d047e49d85c3112e047c44785911d8a079c444411f912e24ec2e1811f0f6e212c4b8952a823f4b24444405592760a4c04f85df2a16170c012801f01c2015408f889d114a225406681250342229c378820f1276224417a8893055e4bb43d482f90f224394446420f82e224ec06684b3041a0824107889706a21ee43d8936921f24c1c09f82990c820b6c17888928343223c0b8887d032624ec2e1820d03fe1a7c193820f112e22447be91ad0df247941a88f5b0a061ee43d8875f0fd643e40ce922b23d6489c2b98529246242d401d82b11e1d04960b884b51276170c8d0825f114e477c913870107421e3487c87a50f62211c18191bd0d7e19f434488970bd2228c1a081fb0b12123c3768db90d7a113c89a411f813e015408f81df1276030c09280eb0e7643e488a893b1e3e26b2092c029003e009400b80af1235047e0928327013e263449d85c3023d049604f8055024a26740c98029002e06844b282f912064a1c09a8301118d068617c81a086030834091822b9e6a3c8c1678f0c8343177c0d088f52b5606ae16c89b8834324ec37880c30b86007c00b82f5010e06844dc85490bd6213c423874321f225d4ae888b48343064c0148017026a083447788f311520abcb56412580aa4c6a08fc9712b51015602a811f064226f208fc029003e009400b891b013e015408f81df1276030c1b080af24324c1439e90f3024a27a40b98965033a048c4634125841a082c18e95d502da23444a3411f9276082c4538321063a223c44b898723c9015602a889100aa1a7c0c9893b013e170c0619275120e0c642fe895080ab027c378836105fa24ec2e1811f024a030c0ef9275123a21fc22084b302e61a0424e91d710a602ac02a8dc3115a068495141258de224ec451888f0d0212742c8884910e5047e04f86f106c20bf449d85c3067e0a1418c820f023e22744518897096603340b98681093a29641a888530b1e1ee43d887af0fd643e4413919123d6489c2978124823f0d8408f849d1355047e49d80c30de20d8417e85c3023e220c4c989971d0212cc0b98853074a01546e181a1254622da0d0c6f11276170c19f87570ebe43e4400882710de44548c8852f212e049630190fc80ab05cc49d80c3067e07fc3f287ed0fd243cc40187950ece1b3c41c81a123220a6402a853105b602b430184470811047e49d80c30de2170c0ff95a9260a568c2c580ab015a1ee43d8875f0e861fac87c88390f7a445414c805122521e1c38e835b1b86221a04fd5eb136a027c0d58125045626bc142893b018607b41808555023e0c9c18c894512fa26242e4849f242e4f04409881521f21f8c879922b10724ac48ca80ab015a220449d81ff00ae1c743c3911d244d047e0f684ad1276030c19f8883132625dc2e483610642265c4cd85fd02e6126c90b86f31d02047c96a4555927649441a9849f09361ee43f5855512fa26244c0897f24561bfc2d7868f0ff20e841e4841f091d15561b0832113d10c0646a924706c20c6447388d71d2a4942115c1250356027c4da95eb0602155446c81ed127608ac22080af24321d0440c87b7242e0d4c4cd89770d22535a115c49b0456494448945559276030c495898311ca2664057836103be56bc90c89e70dde1bd439e817313de43cc34881a10b5a237431d86bc860304940d5809f2bd624ec180892b130623940578361063a077c90c89e713de1cf40b98e95090f43ccaeb4301813e04940d589b5041607b418088cd11aa0d8418e88e111ce261c96a430183da1c2c49d80290602110405792190e761d043f18819242e121c4be8989130248ac34783a1091e25fc20085ad0ff215541e4448786c20c744f44441921e0d84493430183da12b449d80c3067e05cc24d822b121e247443f831d0b9224bc48392170de64b54340811fa7824a3440984871e2e15ac4138627023d08ae0f6893b015e1d7490c41258356027caf5893b067e222c44e887d114a22540f184b3019a17241b088a302e6126c180888f04560c744538891242e1bcc96a868127824a3440984871e2e164c2c68827023f18947a683a5024a047c2978f9486030d84451849b0632) (ReplayFast.packedGroup 6 0x32c31385fb089653c43528d9b1c4a14cc68787bf095720842b5856d19a9112e0cb8d650886032c31385fb085a0fd472d8e2108fe010c4f544438dae1b7c35e80cb096a12e42218d5927fe109c7268e53087612ac114444381960d6c10086d70dbe1af425b850f0896109c20c8d5b1a6e353435285330bfe32646a6847b1a964fe42218d3888971b5c36f86bd096a12e42258d5b1caa4ffc1148e4f087612ae25585e98932323a255c4b9096e3232225c35b096e1a941148d931aa214cc9ff8e470bfe32643d293f91b62110e3c182b98ada42d2114c4b5097208a466281af154908a625a8c9d08ce2a6a0cbc1971b0235746bf850b04061a94114844b057235cc9fc8d5f22da35bc1ad8533216a0a2c68442b99b02112c1018d7f08860ae2225c5ff0c0212ac6ba4443897212ec2928533072e35ba15cc35d04523604285876b10421fd442a844310d235d49f78640845315ac2b68d7327f2357a0cbc1970a1e144c72d41979bd604640a480cb032e0fd433c8430832f361c16986d70dbe1af40a485e91bca1a9431881190196065c33c843127de36f2113c4b9096e37cc9e88e36832f0b4c01f885d0ef20884144828510b61d3442a87970d4a092c10080f90c020ae409690bd0452089c0cb844b0e1e024c2fe444b896a12e41ad89e3089627c22fec4b70976208493985650ad60efc6d645e985a600fc10f8775106e18c4352931308ff12e425b8dfd27a239320a4c14908fe37aa255d3ef1acd11fe6ee85fd097212dc6b28d15049a03f40cd82d31af603e407d87cf1b7906be2338c928197032c0d784b5097212dc3ea85e900da11fc25582f92af61fa40488d3d02462c1495c8b0088ff11fc3f2812f1bba200e1268d648bd31f9423f812f1bba13043ea87e51bba38fc2f481af096a12e43f480911a7a048c5828b0108ce384c9b28cf88fef3774260812e8fcb19c423f45e9819617a43f287e908fe4f5469e83c10fee057467b8cf5280633623fbc47f27aa391c71d94031a591fa60d793ec8fcb4c5423f44ab835e12d425b84aa8bd336bc23f44c1844636dc1278cda89572acc5b2849b16c511fe36b86df09561af41e1847e895706bc3f493fa88ff16240d784b5096e12ec3f493fb0b5a1f942608b0515fa2c0c583847f0b821c8cabd831d15c20cec25d8afd0b8212d458286f709722c0425592330c920bd456e44c1835e1fa49fd85ad0b1212dc260849b03c632dc37b84b7097232bc2f4884f103613242338a9e8bd312dc25d8ca10b821bdc2f447e9835e12d425b87e9240e2c123f4c4b5096e127c24e8cb48fcb06bc69284b50fca2c140cd80911a951f9625b94f7035e2bc23ebc5c10dee46bc87885e88fab06bc25a84b71836306424d8ad6835f071c0e781af03511e56b4e834a8cd703142e08591222510f601f955a8603144483a41af8f2a19ac1428301087a06bc3ea85f50b711f56180843d03ae071c276859f08fa1b3e4cf80f488fb12d425d83f2887b3f349fc83d3a62e0f220d7c3290cd606bc9e984b7097616242d683d31942319c3968cb687a7373c6b28d1508f60a1c4178dca8603145c28d83c927f23f320d7c4b507a632f421e8c690dea04640d784b9060110f625a84b9196212dc65a831b183610f462741af896a306c25a81af18d20c6c62784b9096a32c425b8cb5087b4a0417a8c3a835f12d425b8cb527a60f4c65e8681097232c425d8ca309561bd40d78cbb1b9e11f421f843d07e2291221ec339018a27640f59362835f0ce425585c1035d0f4e25c84b5196212dc65a84bb19464f4c08c866b0dbe1b5c25583230652313c634833b0d121f5435e85ad1976170437c87d7035f373c23d843b087a209c36787b10fd20d440d783d28faf12e425a830199620c0455047d58d761e0a180c1e7060119ae33584b7190919ae25a81c7039e1f543eb87e5175a0c940d48c6b097232cc08c83530f6a1d4c3358aa28fcb071c0e781a906560ca45c784b50faa1f5c08c84b9174e0d4c3da87530cd629aa3ebcbab065632f23eac49909811f3e9e88dce8f071f3c3c193f90fae35fc1458d5e8f071e0c14687ae8f9f34cc6848d29051211ec67f47af9ae611ec6ba47a99c9e0b3c6fa478d8f1a39523d2ce3b08f6391a3cac1c7039e06a468a811901f91e4640584a68f1b0b3c6fb4787828e27923aece4f05a635d2398c6411ab634d41678d3e8e5b1704391c1ef1d89190645c8dff059a3602313c437199e10b22fec5050a1236022d0c64f0c9a1b8c2d092fc8b2718ec8aa458d9e320b4c79f45558b3e16a427f45318b4616cc9af452f8026441a227d467251d111e63c8467151d0db6020836c888303ec1fe44098a221a94a028372825704ac0a7845c874b241c1928946813b1edc42586f10b8657b4984809d0bd50b6e90f8978843b02bc957405592960154ad5821d13520b6a02ac055041215844994301828e3342131c1731d1d07feae386d1276d015602a8898810f3b5c77682cf1dfd0156043821d00aa007c00b808905b6098c45d820d005213ac27c81ff0416005c03983011ee23d547af82d10c023c3409a81931dae3dac9228f6f078e43647b0836b0f8a1f0c3998837267618a4142869f0b710c06039806f06023f8c7e7965d02723bfc811828701324c0c7f984270842407480a81030e32182c3fb900b07aa4002180c073059e)) (q (ReplayFast.packedGroup 6 0x1a3c0c848e9a0364b6c77b9003202e3da480e803b270913ee1a184fb0dd9239e361833091cb3da479682cd1fb51d1e07d819b007211f43a3812c8fb74b4400f804700ba00741f895872512146c2b184ed01e60f1c47286710fb52396079801b05220a0c1a1830b10051f6e00e801b0fb60d0438488030faa0c3cb4783292a191f6e33a87da8daf026c36b48259ee23d947b78f4b1ed63d9c10184aa8fb713bc02e805b003a0bec1a292eb10ba200c18a82c889c342cc36193d08957142c2b5835d08f617fc41284e10fb61fcc25548e1a7ca0ee405448dd831600b246ccf1505a60b3481748d78772124246ac49f09322bd20c3c18b030e00b222cc45924a9234e94c921691a31c142b09172919f036406783f2919b07c441548c78a2e5652462c305216522fe1ea91669173019403081d8916f045430f939c916b00f430082d121d122b62829078829b4bac0a68416900b201488c93de915301143d448a786820bac1748889114b02940ec48a39ee2409c1288eac91430a3c5bf489f853a53e244ec1d924721ea244cc4231e8d03260649030912f0324a6c4895819256b2449c0c922e1224606488ce8cc30324330488f81925782446c0c92ce9222e064969091130324b3748878192523a077c0c901dd221606491f691070324a6f48818192588243fc0c92c7921f606495dc90eb032487f46178192185a307c0c90c1d21be06495b690d303247b948638192564a42ec0c92bd1215e0648f4890a703249e448498192430a418c0c9245120be06492be9057032496341138192044a414c0c924b1200e06491268fef032483547f58192218a3f4c0c922891f9606488748fab032488447d181924432334c0c90cd11f3e06490da8f5f032484847a9819242523d2c0c9211d1bb606486ec83b303240ec40bb8192185c05d478d94c62d942338b608f070324818839a8ed7032410486af0d6a168c8a284fe8ebb141431688310aa51d2638384732c151cc62be828f04fa1b96ac786c2819303246ec46df807a43a21a6c22506991b5e858864180764d1a314c4ef09ce158a313c1731e2d17f662c8467150d17a651b846713f514ce029963689830a3498141978a3a065a25cc05d096f095474c44b5802249da23fcbff18021264602447d8f961fbc721436da7360db2221c289217d08a621d96330fa24ca20a4ca95152e126454d412f852209c419840c98192495c0a440fd808a04d2065c2f5026a004412240c981fa052436b86e5025e19ec0a4812f01fa12d425b82550a76110c2b1847d29fe032c0a482e3019214ec12a9291025e03f4221856308fa18a418d82fa8197032406593ff029204bc29d825501fa110c2b1847d1aca12d425c84b70f1a1ea4114843b0bd23232065c149025e03f4065842d27de17f40a4812f0a76095407e84430ac611f423f44438196139c28d8626819303f406580c91bba112c0a4853b04aa03f406584b5096e0dd42b1867108620fd422194ff08fb1b7c36b94b8819303f40a482230dae1b942a480c90cf5112e3388436844f14ec2b141cf993a071e0d78a9a825f088c338812e81fb052406581c7039e112c07e82531b6a01746fd808d1a7a10d48fd83f50886089c68a40fd8292112c06580fd084e1b7c36b81c7039e06a431483c70d7903f60a486791bba088c6e280fd08fa141c1b587c10e2a336c674932c88fb19e46ee850706d61f0438a8e3f22ae359207ec6790292112c7128cf11ada377423e82d301fa347223ec251006a38fc9b6444b844619bc0974149829219cc2258d5d08fa501c6b78533029235dc2608d6d0c823774283836b0f7e1c44b198d751aaa34d4020880324b91306225847d280e35bc0a4940b1aea10ec25c84b7191a0f043d7447d889635740a480cb096a12dc66d805108fa35dc2608d6d0856502c69a8d7501f600cc0ae863b0ce229543fb81930d9f01f43a481268983112c66d8d5d02921b3c71f84c126c91b3e3388ddc8897112c6ee86418ce20522225c1490896032c08c81c7039e18ec0d4862888fb19cc0a4444b8292032c2a48d3d085603f406488bd10661f1c96e8d1c8893126455b41d78082112409641978afa1aec14785b8829305240cb844b08fa145c06586790c4e13bc0eb4629896a12dc4658cd30936126457d41d783ae071c1f886ce897700ec991447d88fa052425d80cb089619e421693ef0bfb37ac6b282cf1b7912ee0cb85ad08ff12d425b94fe88970f1c0cb4443896e12e439893d10eba3532113c19b15a5065e0a484b90976089c0cb961f1c65065e1138d65032e05242898443089658c46a38e2f27fe1a9471585ff0c52215442b87cb0fde20f423f8e2908f612aeaf8800b2c5911fe9fc8dab1a323482225c4b90976587c7024443844e052425c84bb08861a94b0f8e2e8887359428980cb1a1e1f1441b8369044e052420484430cf210b2221c4b909764fbcb0f8df08813144c1679556844f35940cb81490886112c255867906b6032c216862707ea4fbc2fd82270a6636646c68d8900860b3c20442278a2608041138d0f1c4237bc167862f10aa20842b5856d1c164fe46d442278a2608043df87c5104220dc31782cf08fe15ac2b6822727f2368a255c149032e3594221835b0402032c6cd8e5b1c4a14cca788d0f0f7e19e431385fb0955112e0a48679032e3594221835b0402) (q (ReplayFast.packedGroup 6 0x425611d813ca123187ca4590b2a11f00ec9cb50898c2e117a83fc321050541f608881d8a0f339ecab7506ba0d6317283ac2f9066141ae64e88cb2411417616192d7058940c664e8af718ba5a4c818504b8c463c5e37a8f16a0632bdc9078c46a05f41c422f502ba0963e34820922d1d7d3fde042906520e2044c2314fcf8dfe53242fc85cb0ea2226a7e3c0a505053eae7538fab04963daa7dec6e905213ede089888a9f5b59e41484f95a2b21bb27bec0f301e20762325c64b0dd93dce9c687d49eb71c14a6449478232251a7a6d48d058502c601e80b09e9348844e74f3fa6be359c35786ec9e770c241624f219172090a78fc24d1e353c661848874839b06140e648cd866e23341974e9188ca4a3c5cc4d598d1e1bb246fce9111be3edc1258f8e839b073410b81831ab13c5e9f98350973329a45cc8b9c93e727cc19b4187a472061a78ac45708593c3e11182410fd3335c3f44edfa6f63b7a784cb8d28aa2e72770c1b328ce4e6276fd46725d60e5a74cc97d065d3a561c789b8889f113c0d94e8f8dea1a9c90292c891ab1254465c8cb11aa2bec24d8c989d03571c238841f2cd939ee5af8b5b093e2ac272dd3e50921395696f8ab29ca700f481591ee85970c5408882ca9c9f2adc0ec4e4d893e2bc2723cab114c22d7c598947f16b5390e379918e9b0f215c6c34aa3953e2a8424c8aa29c7f0b1ca0949b9900626e271dd52f241138de00d92b690fb21f4af184fe9c67141c2a6836a8ebb18043ae4e2f8cb2151a715c147244938a677f8e259ee20a1c7e74e219f723b5a70dcf611fe60b3c7ea4e13a18e3d82706c34303b1382e8808e9c9c0b3bbc7b082871f7d37fe0668f20830f061c1994daf9b5e405a6fed139072e0044238907a9bef161413e44f186b613c25a8cb7328aa2d424cdc0c9133607626facd111bc20a346b1430b811a4b34401830b04f537ceb2781b29be3315ca2a8c869bdf35346f58343112e37ac18587828c37186c13e4deb84fa09ec27694d49bcb14ac169843c8e8f1d1c7864dd9850a4d046ec4ddd9ed247d47f54dd99b3a4b0c6884dcf8a0e140c7f84dcba5e650ba6e2c5250a5614a41cd8fa49b7b01047864db79dda0a347f04db18a1e559a6d7d5591d4d36b68f884091fb136ae0f28a089b5307442cb82a89b47157438285590cca1f4427d832e9b370294a264d99814e0f2213bc277060a195e32b82f0997b183c65e4d938a2e0d043848665111a16e435988530ac5363605282809b132d143418b7293cb14ec45c89e48a2b144428a94f11f3932ee18b86951975361e06792c49b030b040164d7f88a252a26bbc6950d3252b26bacd910fa135ce29c95e299b70d0c37687cf8f9e336a6b7c6e703a611826b6c695062d295652a88849acf4d7c33d46558dfe19543764d65893e54126afc6bb0a3a357644685b89a9b16146a64d5b8d3651a26acc88d0d39355628e88910c7d354627c84eb0b712ade00d8ab68cab225c1ce865522d53536186827c838b07140ea80f49a9703241ce4d47917208fa69fc6db06120bc269ec7e910d134e670d81c3293e13b44344d378ba216b4b144d358ba20a4c49d83470b3a1bfc2d386b31a67195c3764d2d868e0a94846806119e934a603082448b27164cb174d2581920e62453c355114d3486025802c9a3b2d1ca2a8b5a9a2b1bf442e4d0fa73211da684c04920f933fe14d82f099f31744149893b068e1c1467bd35f0dd933d63f48244825743540954cf1822e00b2676c6db2cee33a2675c45919d315e466dc69509fd192e325865909fd336699984d091b33c5446c94a51f25335627a828099a70c341974ccf83d227e2662c6210226100c0ab4cbd8c2e10d265dc69909fd301637e87f88cb7225c1cd46578cb6195c27f4ba7a7ca12525b0c293127617642ea949311352d5e37e829312762c1633188810ea1160e2c186ec9607520c9d04b0188a2188257ac6630cda1bb2570d66705492b762be84fe956f008c0ab4aa9852624ec1a3857d053a26aa552c29312760d1c140907114a9298e41781a7034a26e252cc30b014a0e8a52ac30b03b117f62fe8c5c93e31acc35c86ec88b3199c33b86ec80cf019c22c49ef873250e422990c903b127ae83292f3015104b6554812c93d3321ca7b8af093cf151c87749638a86258a4f2c2452472278e83781d8939b11c493349c980be57948a949ad8a2e15f44d649c387860f8a4dec4d70aa526e60ab81d8935b16e41a3829d0a7626a24d5c5b913534d7c3e8499f8c1e13fa4cdc453073126661f38396932f4b3495b49938fd2091a4c4c1090059251e4a392ac9307148420f8f3a930327f45148123140d25fe4bf8ee10a063b7a4bfc5090a1e3c224bec1f1030606a24bcc6fd12ef43bc35e497389ea0b123a3cf651ed63d9c3a38ed692e340848048efd0e8e404a4aec95d0eed25b6838846292d34f942494965a896123a4aec0390e9a1cdca194959832207624a8c4ed050508669a7821892970c2c148494785a659724a2c513007e4f3a499c03b254224aa497d07108b922862be88a0925700ec9d747db84b21f6a493c28d0dad248e32894ae923b0a342b58cec92370d6c1af8ff6922715ac853490f96ae2d6c2338a60921758dc397490390620b1a47fc03b06cd23e62c183be891b123410b48f58b261f42479d44b09291f6e3ed808e91df) (ReplayFast.packedGroup 6 0x75e2c48fa702522fea05dc2f5068a19dc22c80bb2b9e1a3c34d833080af112c02b40b7a3ae08ac6db8e3080af023c1f48261279a0fbc21b81d720c6560c07980f1261e015c4dc842f0792122c22240578cda198c9878f8105ae0bd487f83c9088a02dc2bf828505224a1c12e805684c3194404783e9086e075c987866d1f3e50e4276842f079210048c441d78896418c8b884370c7618f41e1842f03ae111423c86c3216625620ebc1d7011e10dc21783ef0c76418c200918b08360204a849319119609828c5c08f086e10bc1f4918aa4e745b492e90fca31750e4200863b261e19b493941d7811e10dc21783ef078618ec311906323ae45c493b84452b9e1b0c56990b3181e3044609918b03ad49de0478437085e100431d90632b06475c8b8930f0cda4424ace828524e6106ca8481d6a4e703cc0788457112e5a340ec4e0daa121854088c111021a3834162509b85a63da27d2d0fd22da23941b887bf0f821c443f7871521364974996852b1f4945068a487e509c613b427792c90791426e9398f631e960c048658613087245027cfd2cf079215fc1df4e218e8a57224acc959050a566ca404959a3ae4b1c0eb90fd0a0e0dac3df87c90f961ce40cb909b12b23b5c7108f6a92b33e7c4ac509b9e524d5478e4f9f859a3bb4710c19b22ad256684d8f2e90bf0d041aa831912b10c067b18f6710ca3d7a116c3051f99015e96383a123ae10bca4981d7091214943f490fd06e249743df92730e221dec7b18f4b00ae08b48ef9416816f0bec3298345060219b42bf8f8123ae18ec2179493091222043f4958f1f9a02dc42f8e2106e21f2439c833703264cec7cf8f54a1ff475c87f8f691e5a4d14166957d05c63f6a180d2771b1e0c0421b93f125c54d1680c8feb1ff222ac9c453338a0e4cb401e9332a66f16dc148832126f14c8e5488c0902462bc26acc7031ab14c6e970863ea61b226c481822a916b08ac45a530bab1e0c649bc52e39f9a0a44ac252e1a982183a2c1d25d1ed915fe2bf8582a5bf10dc5aa448389062a4290fc285243d4b5e47c923710b9481e1a29206a5930efc347863ea3af475c020803d1da10c06964830112ba43f2964c301128e440471848bd917a14249d85259a4b23db2903cdfb240e0bc2715cc57190638ac54852c7a2da5522961c88128b21fda95fc6b124494af61348330a55f2e64abe945ca55b459489686dea547145c1135207808a481c34352a19eca3f5c167900aa53f18e43e84433821210ca94cd0a705913c7e1268f1f1f614a363a9896aa51316142c08af4a50f429c9fa5277a5b643c293ac78d2a5944767b2911d1ea949ce1268f1b059a3e8292ccf3105a6409a884c66d221138c686c8e310457251c115487d8bda21f292bc9711e6549560408b98a48f32245488bd5226a315a922c1c307c534ce1a28d32959b1bf46b34a5395ca294c58391351599490e2458434a32309b48c85233a32e44cc4e8495d80862572914c5291ec5463e27684e50ac53ee637696652cf13e9e62f945519351b5e7dc918f049a3ee436b8fa6887b335c6ed843d1ac538c68648d9506e23dc47188f5ea31f1b5c8034fd387de2e626dbd0d92202417c88390a50f8a20dc9898db71ebd12ee02f943486030c047e990c91b2a463c25d4fd3a202417c883954109b23f4a912c6db0da219ea7e9d101220e0104880905f220e15348748fd30c0216447f052218dc61b743108e44a43f563c7e6520f8b0e0f2287fd2db21fd481e0f888289e7f14240014407880e534a36fc6fd1e7d12ee25d8ed71ee21b7c7b044bb9b2a3bbc25d8ff2887b14ac126843d26da481601d8ed0a40737644f851f78b8654da8f6c4e70b71217e42f8fee86033db47f790271fbe180418051e9a25a0aa28ebceef00723c924aec03d1dad075eaa481d71b2a14247778f251fda066c4ae41d79dae3c347b08f6b0336075a42fcfa3049a3d82402c8051ebd1cd67b88ed710be3d7a153c80b0e690176986805d2616034c1535191847613fa8c7cf710c023d7a8b8c3f1011d45b67988f6d059a3f7a2a6c5070a99420e42c908326a915362a68370a2d70734a81515ba51e5614abe8b1aa213198c44694929c6714a471948b5a2123b5c7b08f5f1e1a22d47b85109a2123f947f78fa31dde14a41269526a2af4cec05c914581363f0a884d1091b2913ee38284fa8ed716cc3b5478788ce1e1a015d119005522260f088888033446400c513583ce444a69cc29b1a71201602088048887143c221512989ca4b82893c03d28313cee27a915a91af44649714877a23221da30ec61d1e7506360c688d68aab449c2aa42cb8c3a0b2a52cc28f14b1053e0a791eca24f0fc402a5119a9460152785c5a70b3a0fc402a84fe8fd3088c3f4490983be2422494c1dd125122262578f0a89bf0d0444443f989be0fe2441c3471105444e2e18ec499a3079c668486385164e3a32ec65d28e115de2bb886292bb075c7b08eef12ba08820ebcd9503ae03e47af510d9e1a3c741438ed0a21338148fa8fb9050e3e7a21ec52b08793c7e1698f1f1e61441e7b08ff1051a3bba880cf0d1e660a3476850ff9ed236547f5436d80820db287ecf251ec20b347ea50f19fd63cb47b492d92039436e7f98f6105a63c92864cff31faa3d849218f24a18f05c495150c3950e048c57150bd85220a0c853c3050521)))) (q (q (ReplayFast.packedGroup 6 0x4dc60c2849085974dc416553c18db61b8c32542cb8482351c16587e8a34f469c2f353bb858a53044474f5981363d62658c6db0dc61b9c325411182220b1a627d17120d2274261dcc3b1962313c9408cb4a76f0cc486b88ca91df09043f486910446335c120823f1a8e1fa400d801d11dd4ec65979455166d4e8600d83a2843b07b410e52afa55e2c5a9cec2ed260213fa995c01d2655229605088a494ab527c52a539b821221d28d9cd5b2b1e46ca9cbcae518ce1274635538f940e290c24e8a46a71311dc32d8462a317193c8c553858742274265ec471197a4a2a9b1d1f51dad4d560e1939103514d3e348832ca68f151c66d5345962a515459049ff83be27fa4fbc1ed03c627da224c49f089142265ad8b47156242245ac530da5ea0cc2844c49b24a114de6b984ff0a6e4222207c617081d4b8e752901d1fb63fac7b4803706cd4b5e59b8b3b155e1bac59652d1ac4a120a966c13124d518ae947862aa593146c98b495b803a256a963c1c3099d4af65078b4716a627045ae52af941e02bc55852778b0a1a72921c7e91e41481e42f82c680cf019c1f151ed88560f228e7c6f70c4d4676116832ca10711ec84151718bb645c28c5c651073945c606f82aaa2b747d473f495b8036064445c446b92b611aa1b6c00906d9454628d8226a2933aac73f828d1cc501e601b8078a283168c27f46318b021614334462ba8ea118226ac63109aa18aa3b0c5910de21d8287fc1e7237543263128820a123115c44e47a19172473a2f2c3530f662114ae642258b8608942f287a105c141f60d288b8a0c7499c84f906908b611742a19474a0ab170ca9450498a36565281fc0d3293d3f4642f82c89eaf0b1c86a95609b6f40fc916904893bf3d5c643443d93be10f416682d31fa11f4632987d0961f19b43078db695472a8c2338b0e972751545c947d1a25a1f427d2c4f523d93e7e6308c5d0932316a7aecc8f192612646464f57a2a2315a2abc43b0aad3d0660e808b17f93c7ea3989e79b22279a715d511005936f628990548fa302ec3e84db78d3a2bd2699c2e5060e0762659c6b50d5e34ca657c5db1ef52c3e6598499195d26e64878e4692b34324718822b1b2a36f2488d44b092523a637386d90cf522d616494c110e9220e9818f2490bf043483e46d78a8627c4ace45c58b9a151a246cb612cc9122e17d87070ca619ea21ecf571eb9106e94494928617147444686af0b7102ee11d8810811b14242e2405ba57a0a4202bd2cd00ae418c07e808f01e60114046805b068201760d2880280b7015c83180fd011e0114046805b2b060bec32981a5240d015e02b92d100b6418c02393db078e1f6c04780f301e245c403683ef07820fa402e8465264a199c33b830b05f60d04246822b017610f454840bb8682106405d8291064a3ee49dd885e8177038c05d848b161d0c2e02e86770cce023c1f483ef00ae4b44079834528b6200c185841b08ed0c2e047805700ba0bd4992846507820fbc02393db078e1f6c8b884190615122e92b86d70e8d0c2e7d38d1d03ae49642a58f1f1049075e607945517f502ee7e690af1f71017602b92d100b6560c02393db078e3d0404780f10102017417d83410e12075c290837b0c6a47a405d82912512250a05dc0f301760fbc02393db0fb6038c18592ae81770f1c02380ba83af023c02b90631e824b4402d808107820fbc1e387db261a02dc47440bb850a0c2c7e640b7981e29ec2338c0a80bb015c7a092d100b602041e0808f07de418c07983450ca6516c40184e100ba0c1c9fa405da5a2194ca2d9063008e4f6c1e38f410fb6226c21893a106f6139427390bd059208b48ad4057816e19cc047906307d20fbc05b805d00ae475c33686711f02075ca8482fb22820d0405d8fa5181102ee02f9435216e196c30786b10c7d02de02b808f07de01741f480bb0916418c07991710cee0bec1a080b7091b0b1c161890329d2530418288828177122c8b8806d05f61c2454880bb1912321c6418c330dee2442245c34503ae11dc0aa8f7d0ca619dc05b841b868a42448ce9399286a58e432d40bb8ca219eca21812b016d017605d86730176015c04783e9083645c433682fb068227740cb92e100ba510220dc08f00ae0fa41f781d68177015c047917100da02ec831841b07de119433b82fb06822a4421e822b058e0b0c48184e706320c74a5a443d98362fb43938c1c883702ec02b808f07de0fa41a2847702aa3df420d958127324244225441b8cee0d140aa8f7d0ca6418c07980f108b210f49cc95e5083606cc3488874887b12347db441ba2e2106cb4040bb80ae023c8b883ef07d2418c05d85170ac613bc21e82c7089708ac604443d868a023c02b83ef07d202ec8b885170ac613bc2f79583231e4d7c33a87d508361accade441ba0c6475c1428f191c6102ee83181d705f60d0438480ba83af01b417a81d71522321c64184671c55075e1a28155213e37cc8488f7c81774c34604405780ae19cc04783e90176015c831847101e603c48b880b703ae0b1c16184ef0d2a0d0c8a489b906225104a60845883af02ec0478057068a02dc1f4867705ca3df41e4924325ad02ee02b867900ae11c404783e9279a0f0c21a84e1045610f483180f301e245c405d89b914b2017445a40bb88e210d4270822b08ea119417a80bb0b76075a130c6c32165) (q (ReplayFast.packedGroup 6 0x43f49f74d2184b6088c66b88dc921b096c1118cd704920c5c2db822f294a0b04142889911ba10a442b929722112376383940725950b0618b85b7045e529428e828f0b12465c160867305f64af4978914b06620b8c11d8239197633a4486945b0316024469042c1868e0a3c12d82310466534c339910925e20cc404891210582012c46e422f862e0fbc117550ba29652e2a82d3ed297108be11785a50b6a529418b85891c56491aa38d0d5045538ae23a94d6845f0a3c18b82850b12465c11792bd21b2452c9f6895d06e21f2439c82fb091651c423a82e3010e08ac04881930786455a117c28f062e465c2db94a50b12096c118822f0466534ca82947108ea11cca85804b051e0f0c265959706620b048b08e2aaa1716d4048831f034a0f0c479879eaa0b529418b85b50b4a535e3838d66a9ab07e47a954b994c22d1c5ae9135164d053627793d1029939b601b80411cd952661058233053a26a218bc28f062d4f4e9e98c8aa8d30fcc1e189d0a0ab4154601544384b60bdc9b053ed9ec23fbc1288e9ca59b04cc966527585c64dfa42bd267213e4d8218bc3170ce6215c18b84651be1278e6098bfb181e5264569485793c65124a1e81c5062e11942c493ed009652940eb822b2886215c7d38a5724e9510ea2088b708694fb64f18317050a10742db94a51e2e0cc497a8e00a4eb51a4a2149e393c649d418b530f97fa515460d527588ca4fb2878cf7126063fca7a3d1972bca21dcacf82a29e773b5c9818eee93c7278c339831693c752a42c48f3b063e278c21a90b304564fba4f1c055026204cc0d281a713c6096c1118cd7117200b41da83f293c7015417d930f07e603641da89e29e7716dc14283311e760fca38cc0530e313cee8df8e0191961e3617383148cbb38049cf43178b6e0a1418b8f3b063e49d4a8294d90b121e344288f4713ba185432e825b05ee091c9b0806508ba52e232ec2fb0cba53523c6d4d721e2542c277878d04b60bdcaf982468f1b0bec32e82e322961e32a85d0b31a8a0b148a5825b213e1e32a82cf3b232e27841f954df8f1e423293ac5b7062e3cec18f8285034e0694a6f9274a5c71624923444f990e120c2275275a4ea21444ee866d0c224b8c9ebc25b29ee088c66b52e385f619741a292432296530a93ac58911d249d412482f729ee4a4429293e50b06386a93ac2fb0cba4b8c8a59274a5c74f5c24192e2a9ef096c17b8868a9e332845218c67138232daa6fcf3b034e3d4ca5454d784564fca79dc5b7062e0cc479d8f4713ba448430a81c92cda535aa5cd4b927c9535e04894d5981252e624188e49e7716dc19883170122012ca5282850b12226c79d824904b60bdca5c936127ca436c92c93032452160aa5cc2330462534c160926a9e770c5c04882fb08960b8c6e5d14b16a9113ea2a8c56862f5294227825b0446335c18b804b1b9610dc8848545046e5684acb83f30386535a6e5c3171cba012c227825b0446335c12485b7294a0a142c482f720ea372c9f28f3b0a4a160c87e943321b53cee142910929a63cec7184dcb8466528c16094d2862f113c12d822319ae529418b81a7026204cc0d288b9005a0ed46e583f2862f113c2db94a5050a0cc425a82f704b6092418b9361048e4a5e292858320d73fbc74e8f612c563f9218bc2f704b6088c66b8b610466423488481cb244a0c5c86a842c889f113c835914b252e0c7ca5c485790ae5682a5cd4d505f54a5e2db94b5089f113c02594a529724a5ca6cd43d2b7d4a5ea54946707e6535c0e1929701b1535e21b851d0c6a270e72289c2a9730bec17185b7294a52e2227c5b7294a113c8a5906b05f616dc83c831f29ab1974a61c90f1a3941ae5b082a4889f04649eb94c3287a113c78bc1310266372a227c2fb0b12295c1988d5b28b60c5c227867d244a41ac3118f16a9870bec174930f2986069c0988133034a22e444e94c981b20fcaa61d3d705f652e61988d5b28b6113c4dc88cb05cd516e9878b61211a516c0e59225062d52d68a590788f5b0a9443b82a30dc61b748b081090f5941f6111823f19ae41f2a54d19707e541f683e90a0a94b08244d3458392ba4c0c2c154a396c24584846548f87861b0c46583159ed64c0c7f642e79ed6407c1288ea6842f0b941738315042e0762a46c7c10e2a22b2a38cc07144e2fec4e08c109c77295c465906b1c7606baa34cfa728aa41545e6545ba2120bec2a280baa89b519c11f957300c20f8aa21d44318b91e1e24f8a510f0e2bca78bd1631e2e2a1c3c38c589e2f515478b81c6a8872f6c8f28af6a8671e0486a842ea833187c21653ffa7fe1bb206cc0d92af147c601891f09787515461391131785505e29595eea8170bec84f8482a80f0f949704e2f871e38baa02cbbb14f630445138be9166224860f28920a7df2eec6088a2727de2feaa01c5c302513d065fe8f4103d628a299cc01326714ffe3f485dc960f31dc62b8c8927d228d2572cb072b522b929fdc0a920e14fe6289934d04414fce5148bfd177a30749f7c1eb22254fb66438c571912438451a53e594f62eec608913517f50c560ec83151fa14f6e83782f0a7ab46942898509207132fe6308bdf193e44d454d4a4798d632fc65289c1148d469e8d391ba9cab39545b253d3893232129e7ca9116aa01dc51a53c18da64f029e4c22320d2335c23086d310f9) (ReplayFast.packedGroup 6 0x2dc4c6808501e603c436c85b50b124f94115820d29d2217c1e189ea8db304d408287a929f61b9c36c8786931b02dc4968a470b6a02dc12482850b124fbc17b898d1ad22b94115831f05852b9694d805d834e0172523c5b5016e09242db828524f20bdc2c4833127ca08ac86a9247129e523a2dac0b704a60a3ca20892d016e094c14782a50daa0a8c0e1944125060fcc26781cb00b24a6c0d485b50786176488c88f30b7609242db82850b1211d418a94f1148e4e3c24e8ae49ad30054a414d4ba7aa46947c185051efd34fe2958cec9a0b3d8c9818fe499d70d0c6754ced8a0e396225dcfef26063db21eec0b7097633b405b83dd00ae0be4b3d867701c609242db828501e603c4b4183c307d2114ca628787247a3df41478cbf9b7e35a49818cbf1a0933b605b83dd00ae094c124805f050a162404480450ce624b417b8d4b08e234fc6764d4b80be0224022802f002a4d5c27782c71c6122661a182c287bb0f7425d80b687bb352c05b805707ba021402f85b701e216941e183e9287253149e68851029e4194a8888992b4241d244cc89901fa59b49b881d3161d352e05b805704a60f74b3280b700ae021402f80f301e20fa4a6293cd05f223a49718437212210b269fc28f045d33b686c93f321b64964878930319da0daa692c319058933b6a468f4a8f0f0cc41a1878687bb02dc496805f0b12015c044824904a60bdc00a802f008a16d42d28d250cda54241ee83e5099e50e40e18525139234fa1eec0b700be022400a805705ee16244968253008a16dcb3d85b50b4a3494a84866d005e092402a83f307ba4a0c676831f2ba62c3c376944b0a4a34fe93993e499db0bdc02a907503fa0d0c37695031d2a33b2692c05529ae10dc1f99283248d33a684d8f2c84371804167821a997f00f41b887c90e721de405a937d139e3d6210dd34d0435263666b8dbf1bb6358c6f38f49115924ae84e8d248f4308bc9b0479f84aa089a3c3c1d92a061bb2324c1b31dbd13862168f4d082d08be8cb822e880f56c406d80df073108be7a395e509c651e205bc22f0cf202dc97880b707de16dc05b822f0a2e0a3c38385a51b72101c2f7822706620bec42e95191a7d101e02a851704aa156c83a834319d21f5420383e50bb9101e38392c705450ace75a82cf1d5d08968828e9c838f3dc47d8824b1d590546237928a816f16dc1178151016e4344192943d068251240fb909d01a244e405e90d30b12071c33c8080838f19e41a082f90f4226e433882f52aa23eac24184370232071c64e8c9b186a2f6c378923a816f05441a0822f0cea199444682f90cf20acc2db88c70c5217bc3ea80b7259e0c6434e40b7845e145c0a882f9044e18a419282f50b6e15242c489b9016e327454b8c9b186a323c1478c330de2192443b822517b502de0a882850b6e08bc33c82f9064a0d0428b8227080e02dc4dc85ef0faa0bd4338861d128e3eac0e3c4bf0f0e071a219ce931d2d101eaa8952c856708bc0a88055068216dc28b828f06320c9433c866505f202445aa88c70bde158c113804b2aa21f5424191171ae65894a5084892b210546117867902a1071698190da80c7018c0704151845e19c40e2851705f60544a2483c3118e158c113928f25d61384216940b1be1054611781c50b6e0bec1a286750cca19c428b82850b12015414782b321b2231c31485ef0ac64a3c3ea916b298619f4aa88e0b090617f44ae837123021f2439c815108663c620a8c483016e4bac04381c102a2101c2fe8331276e356c9048e3b1535101e0c9935125890ace11792a3038b08bc338828f045e09542db85170b120acc0e29449287a510433a866505ee156c44693e5197e0fa42ee87d5080e0c7c0f8878308c21e7c45dc93b136a263489a88ba8f3f50f4adf83c311e63c5c3cf44078cfa162483a8a57276e33a48e889ae85670a3c1178255049216dc2a482850b12015433a82f70ab6534ca5493e52a5a3d3c18f9247080e24ac21b842d062a06940d392910c2e100c7cf8f5d1a960acc2dd91812a4a3e1a7a7c249291e41d27a6d515086d271e4ae916e925736fc8a393031ac50ace70d90d912ba4c0c73f8f4f138d08be49583ef045e0bd41594869a2961c36171822a85670a14117892b064a0c6417c81fb0e1a0accae1831903f61c345aa8f4d22960b1430c88689e9b0c94048822b0ce636e2159c341129a25245138b3117d22b4c5f8914b1a424fb44ae88ab1b2a0dc473f8ed71ebe1efc03880ab056534869bf888f05423d32495c22f064e0c941aa83190682162469090d3287a0be44958ff922960bd46a34ff996be5a1c5ad4d21845e0c9418c83270b120be417a892b1a42452c83483f328d20f0ca264d2194c22d7c59e8ab11cf649c45a0492b9826303c56996b317e121a6a74861d25864dfa2c1c29d24d50c5ea1e886885833d1ca33422f862e0fbc18b85b7045e0a3c14285890582160ca82950b0ce64bc419882fd12ba22ac1b887bf210e0bec2c482e312560f0c9f794b922da44741288e6f059a3a6a495c2fb05c6519c4ae88ab06e21f2439c87bf0fde19cc25e858911320f0ca5c892b06023da2495c90d08da24ac74f8e9b10ca3a8a495c25100ee3bec4959006921b3fe480c962b1d49160e18b85b7045e529416082850b12092412d822319ae243469082f70ce64424a1985250b06))) (q (ReplayFast.packedGroup 6 0x53646d09443050a3974a1e822b1c620f041d281d70b26489424a94fe83af11940eb4da18522096c136826906623dd4a4c4be3a9b20a4472e825b0492038c5f194d504d20cc41f495e528e648942328477087236840eb4be3a88653649458291050a5124a1e825b04460fc41f783e907820e9494688e717c54a368d4915528e6363cb3c868b08ee008ca30528b8a460a4412d820905ee4a2c119826d04d20a744d48330a5170a441f8928b26c2148c148944904120fbc9468271061a4d7c22c8461090623640eb528d9bfe0cc2945c3e9287d49ce8d4959d11e549c67e882f0a4d704a49b9525988f6047a619c031007239ba4f3c6bd22aa279a549d23b0791052e6198a9302962a0a923c081090548ee3fc88f90d7948a6182898ca1db3a947bf8f691f5243b480d42b3a6060aca904c0a525120a02903c5231acd2e56287953d1a81267e290866d2512267a4e5cabd173e2e344e58b94a3d3225c1ce51a598ae49446434fad819e3eb2881c4ef28c64baa6ffc5b7266e0f2265bc399072e0044ad24ca1813657c228ac51522052f8e6858bb317c632dc6508cb5272e170c6ff51a38bba27c28c0d4eb298d45ae64e945518c140ee9a786bc93d32bdca2a8ae293bf27a44ef4311814a0c4466a8fd088c7291c231503990be45aa81bd647207640e42859036a077140c282903a80f300dc97b8078a2e359ac4f9516ba40e530444c515b9aa25a228a0c0b1052144a628e863b224b19b43318d5c9ff3499c155917129e93e6e7fc8b3086171b6c368830a95172a2c5ad4137a5ea04da7cccf9d1f32142c7cd4f9d8a1214142818f9c9b6336c47b785031ed91a5e97a913305021a5c2474dbd868250f48698d4692e7429c4b990bc90d7142c435421f843e54e46de511d866e426e196869128e52b0e1e3829095832b045615091981a126c5694a8b96b2126c5584903a302240a519d181151607945194d659fe247d47b74b6d893a127c5b649ff83ba27fa545d18112062a2a576cd6515d922ae4558f610a123fba82ad58b1ed910160118405205d40ce7b691f51fdd04ae947812a9ff710d411581152b4e4f427e3ce6f125f24bc7564c27a8e210d2402c22b1009300e283836a944b309c6018c01144a54a2613d4550252309a7c3c5a30c953e0ea9f9382999f4d8c777490383da333a44cc89912053dfe80e8fdb059e3da27adcf5b1fd93c968ad8e9c900b20147b08f251e863f52402d1f5100a3dc27add1f51ed53d268b28d8f0c9e16cc7a44f59834a04d2694d1991a520a927a7d55106ca54b27a4c055228120168fa88051e1939461ac835b2065293e7288a4e9e8f22349ff4ca9895a12c42598ca89e3344841984c239846020278bc3c71dbf16c405848818ea24d7c4404ed98fd2091a678d23919e128965128c00921b24347b44e4f85063f1c0508e4e977304e49938bb89d6b051c8d14e958aea509a72cc3c3092138ee07d8d7a80131cac004807c8cd71bc433540bb8bb202ea717d11923d116fe36885be9beb175c7174d59868235626eccdd91be934e60e58d389bfb13cc7ad4d93a23244a2579c58115e52626106898895bb082c56e49b580aa0fc44da490180aa0fc44804cc583a233124f7c05f13dd35ce2f789a893cb08244f24d6d85f2364a552caa504fd27ae04289ea81970be40654d258dfa55b25dbc5391bf909de10582768af714742bd45bf8dba3c622dec5bd0b7e2082561cbb7176212745614cbfa41a0c744e94cb18d861a3c93e83a2984707240e893fa84cb026499d912504c9086601d821897272e4c5da4c19ab3a3e9400c47618ec230625ffc133026200b25dcc10508c529b6533945514d927de0f489f695e70a7ca4f4ae5a25a423253ecbc3177241546004a478da632c22bac03d0ae928960f68a2493871b4ca8c498d90be0b0a035c7e900d5258637c835125de1ed40dc928c925f0b4c73f48dd98462ffc53e9135178122ee69e825a91630bdc12d829d29b921de57b8af308ce29423c3c7871ded1ebe83489d128991e1e0ae8e628b6b3c6c1698f4a8b4b17fc3008fd8874b0e9480f4583878e02c221ec2310b050f761678fde874b3a9c7b5962b1ff502de085892e816302dc058834384b2015a183cd25045502c605b805705f2162445d80b1060e02dc1478285247a07c4041808501c6092407883c32b7e27ac0828cbf113902c62db80b10662169418380b704a60a3ca2083dd0b1203cc07883c307d2544445d83310686147412990650cda198ca8788110f5d0c1e05880b704a609241ee85b7050a0c1c6b4828f05ee54243398589074a4bc4a3493e523ae43f48b69303245249721d2c0550a3a16241988343074a291ca4791d721fa45b446e925d0a4a44221d2c8770546072c6b6430780aa147493c929b1ad201649ec863520da270c1f940b185f20bdc183831f016e26340798083010a02c410692912b2d02c605b898d051e0c1c0c980f301060214071824907ba0a142c485b50162565c49d83a5116244d44b040b1887a3a2c7898f37265a20cc41a87370ef2273c0588ed88b6b0c1c0d2828f016e263407880f3010616d42c483c3015222ec96292468db31944a5043078b6e0cc41a1898d016e1e1c36c82e5060e3df236cc5890b6a291c2db80b7131a021407980f10db208aa523cbfb18222b4c8f28bba8f0f16dc1988343051e) (q (ReplayFast.packedGroup 6 0x21fc04287a90f4a0bdc0419415113a07fca66431787e20c5c5438c5f18ba3e7c60d431787e254c41a587b50f6e1d4c425816115362a644398a7283ff0d0c0ff86511b1e1d2418b4d818ca24354ab08d8f1f4a0b1a66ac2c3058a008c66a4d4b96fe08aa65fc7a51eb2221a1dfc4f9004a0efa133c56d04cd15de2bb95b496472c8c58f8aad239e2c8260dc1e902c245fc8884ba79d9e3b541448ecc90cb21948c992dc89ef13dca114b73aa4624c25b7c28f13a52db61f88c5e84e716041398fb892db19444b64b6b852209bc1984b69a43e0f2220acba708292ad655a8ab916e62da42008b6c956b2ad424f849b16d610045b74ab5956a2aec20084489803145c4d44a25944a19546fd957d2a5928961a1952d2aa219c47f58f691ba236547bf84b705c622dc08494e9002222e421681a702751956aa3952c8c971004a7784cf0db65272317c03b20b1173e01a90c4882f176c1478c0114b2533c45083c7063a0c8c5c982bb851e58fc60086b30d72105c35d825d0b120aec6a585db11420fa41f2822b177a3074514878b1835105e2be820b0b9e192c20b92b7293e006c32a83e2882f101c4e842bb851e300452c91a90d721acc35d857d2c7e082c21a82bb0b9e185c20b8f0b0046225c65f42bb851e300435d84350d661a7c1058d4b1c8a176ca6794e5144a17ec30f840305fa004c00d8ffb12ba43641b887bf0f8a1e5c41b862f1fc60aec79a4d4b851e3004b1f8d3d8416341629889f0997f274495b4a25851e30048e284650d7610d410585890b7639142ed861f197e0fa41f28f371449105e30b864b082d30061f389d285a30b44a1b45af8b5e02c239ad1f50e6a3daa5c4c38f08c10c461888ea8963b3f7c74d82511ebd0cf619e8339185929b657c8a0515de27045714287850e3a5a4f4c2eb0481258e6448c5718ee270451a49519dae398c1288efa917722e44b14799a89203d4069888489ab40c4a2a9694819b31f40668bda84731a9426a87992125061e149893b05d208e40c381d88dd33dac8109005124e3be2324d4670c910c460ae8f3080330c4437486650cea22342ad825500320be412483f101c60fa42c183c72b6a468c069944121b250bc25a832d22720c1460046e980320c441f782f70dd2168c35985b30d7225444f481f1034a22ea4f4c31107de0fa41f885830dd2168c35985b312a20be46c0825a92a3162417c83f101a644647a992ad285e076c23284590b7627a47d391e126e51ba618883f10b060bdc17c959d14da0cda18bd5711a7a2e72188c2f705f2006408c8b1d03e20fa40d28f5307de0c5c2ad86790cca19d4a24878301020c44195831f0dd10c4629e8fcd14d22e2418843d3977211da18bc9510dfa2c740f88f53003206941f482f7285e0c5ca7b80cf1b0e138c91d83d292a3254417c832f00322c740d28d049a7b2e8424c8b9a9a7329ec6078c1329fe5044605431197320c42682c1f11ea60fa417b942f062e096ca7b80cf1a72361c27184ed09de4c5c83383c91ab60efa4a8c019163a07c47a981a5285e0c7c067829112a253da58ec2f90032590488e943d07d22c7412a855b0cca19d41488e311f7236443744b1d803202441f49641163a1bf491d8fad0b252c7617c8331003244741f4828507de0924071825b214e57947098d4b163a34f4682809f2a0e386a58ec0e31639384e3e992f511960e925c9d64122e129b60f88f2486230fc45368311172501ee03d913d19bd3006709809f1f06386a0ebc1d714fe079c6004d87a89250f40f88d87285d0c5e27983169f5b109c1e44f879c0a43647098f83013d3d1e2c2827e93271bb417589929e4b3d4c18b4ec190f23dba00cc2f91d82006412a83f10ab619e433286751d320fbc792858913e222342dd943d2b7e0fa41e3832d234610dca2083050456306c5fe872318393c96a1e95bf21353a6674c83369d8300641f8858329da0fa4a1e82550ab6157c33286751c6235d43744e3185220fc4853826f04d2596c2ee8fb88dd30a44a24907503e250bc4f086e91f5a1f52709cf252a7e3e0c709477d88ca2434ac2435f86be1df26d0c2f9066d29e635c86b31f0d14f66a690af0dd90f8629e83e08daf317c57c8c972caa327a0ebc1e903de29e200cc1d707e2368412d943d2b7e0fa400c82f305d60b8c19b89f1287e27ca00cc1d704b60fa41f88da1287a56fc00c8d8103ee0c5c87d86d69b0308241f883370d721acc2988f468033075c1f88da101a6446412d83c7046608c4869942f287a012c1e18337065a16cc5548019015236026d0c1d707e2160a18bc31704b50c4601083eb17210b96172831103b11b963728d5a83af0be40eb4b1da0663c9458e91f51d823f9269ecf6f204a3aacb158ffe921b19446c748f5a44a51ca0ebd44904b6075c171861d11ea24340699473119924360eb825b05c61874a1e890d03f21c1c69e490d84b6075c45b88f524ea510c1169449121a236c5f1cb991e1124364c2845d2b0a243247ac25b0522536485383312be6351437e88b11061075ea24943d03ae23d4069942f119a0cb44f9830d28e523d617b81d7287a096ca2188f503f203d469c95bf13e523d6115944904122df47e68d4d1a72233437e89930fd2006c13f954309ca116404092db11ea120a0ebd43d04b653645f182f71b42075c0fc84750e0e489469e41d797c6) (ReplayFast.packedGroup 6 0x3f3490186bb0b660a843d6462f8db614c42f6c5ed0d790a9e1f283ef0ec2008c00e93cb0996064c380832301ee35a413d87a501c20a4c08584bd0d3e1e0c11782a68a6700ec9ad862e854f246c252890b22ae1cbc84382a71fea3f0c2998ea0854f2164153490b9df23ba477990831de9129601d80351cc50a9e77484a500760a9c8ab4783a54a2bcc37644a59f8a3f2423d84a484f70d1c66b8d1104f600ec6ec8dc719ca36748ab835d00a2242a3b0d3cb03261d84688803b1bb2371c04d8aab01720f246df87390d761f248ed8de68ec30ca41f783ed27961e0c1e487610b761624556c47518ae28d4ad48c8894a7446c1b8478395564f2a3b0c3ef00aa34141e445eda8120f220d5c1ab19990c5e99d81aba45e42fa033c1d100cd000e271851d0a3e16a40018059062e06ac6dc83f30bda037c2ed84371e9a032c15445ed862e0f0c02c85a9035636e41f989d101be16cc1a380030a3a145c27384e30bda56ec3b0948b06aa07623b0c2f90bb60bd462787af2ccd17b62f6818d0d2e465a2f6c9d10bda0bd46c084068bdb02445cb822b183e3074514876115ad0c5e0d585b30a3e016400185a90a3a145c2718db905f2023c18b84b50486452c9578a0f164e2d745ad8e7b1c290c5e21b8b5515e22e5c60496af146906ae2d98003066d016602c85170a3a0be402b82f503ee147c0d58dbd229506ae13992de80b3147428b88e900b2000c28e851700320bec912889b1a2a0cda02cc0030b52147c28e851709ce162407980f100ae17b44548253086e226c17b82a90222294c1158bfd183a47945de400380b216cc1f783e9078606ac0f8851f0a3a145c27584e709c617b43c180f1030e015c0ec81a9027e0414197889513d61b0c13a811900da0c5c001478383e2006417d9225239a50f43c1928f09c22c7a2f6c51d0a2e23a20d5c05903e213ac2f681ab035124ae17c805683570be40d545eda87a061e91e805680b316a428f851d09ce0f0c0c38059155a0d040f9831b1b723f441f98b19039206142f68437089517b694d892b00be13842f683e29633200c58c40598396070c02c8b19a53606a2556c5a909ce145c28e818725e20fcc2d980571ad242a41299283256e2ab4163922528252ab60c3882b85ee015a0c3caad0b52147c1e185b30a3a145c27584e709c6061c41592f107e520ae1f2832f0d862c7c21b8f4d085a04cc27081a701b22c64415845713a12c7e8d293d3190d2c660c193d6830f2ab42d4851f078616cc28e851709c61624474832f03061b0c58c8b1f28b2061c173848b07e653fc591822b034e3c82591c3e501be53fc41581a70455061e5a38b5d16622d5495e940304563d3409987af164e069c8b08186963f452c5a38b5d141e2d645aa8b5f257a07aca01906d25aa4a0c5944b1991920c148a58b4716ba283c5ac8b5516be4af40f5940320da4b548cb8b28955b16a45568db907e60f0c4e880df1632499c18d81f30682147c28e822f0746296400980230352076478a8138963336e4586d28307e52ab655685a90a2e096c194914b16ba2c9c58b8b5f063646845a04aad8b520f0c6dc83f305f20bd43d7496d84be1e2a495c0452909085e10b81109193139c271922290e7435497a929c8fdb0fc402a8da28fcf4a94a39453d9ebe23247d043eb905649c2096c22319ae082494f40f98c0203e4096439f80ae3a920d5c27303ee0d04192831b00ae1e641cf81ab0262015c0fb83f105ea36f48a58d6d0cf23f346dc95852aa106ae02b81f701ea09cc0ff83f103550e7e02b81f701ea035406880cf21a609cc0ff83f1073e06ae0d592f2873f262402b8029021604c4770907d229644e44b6427383fe0e7c139814f16a90e7e02b81f701ea0fc409a92f3064a0ca4105915a84e70e7c25e811905ea243c139439f87de2d6a1a6c41d264d09ce1f88a6116ba2cf45ad814507d507fe02290d3002207dc1a09449287a42740ff834d05f21c2417a80911b7a09cc1cf914b0cf21994aa8853d1f9a44e446d8fd2873f09cc0ff809103ee1c2417a82f9069a011407a80bd068250f4a24909d21a6004408c887306fa0e7c29e8fcd14b62c3458c8aad16220cfc25991eb03ba05143f387ed0ece1d4c0b9817102ca2c7c589846521ae4aa47bd487383fe0244022944911b609cc0fb82f905ea36f41a690d307de004c071890f10e609fc45acfcd162d21ce27a906710e6487c58b4873808a47b47d690ec84e707dc384804505f20bd46de834d03fe0d048698013064e0a444a1831904e619948a583ef1f350d3617c801307e20124058804521a64adc0ff8341287a07dca24909d01ea005408c870905ea02446de8d6d2252571c439831d2b8622d48a58341287a07dca2483f101c60f0c8d4892b069921ce022914b07e20124058811901c63e94ace833520ce0fbca738d5b069b3e1c59141ff86820114a1e81f721a60fc41948133064a0be40ff959d0aee3c846e541ff808a04cc0248325068250f40fb9449213a434c17a831b0f320f247e683a1170e2de45d1834d1635000e02b82f7049203cc0788083010a094c1f880e311d248943d287a9032607fc2c194ed05224194053922910e632fc328800290e73be44718f6b200a249c81040038522029c6d880e307d20f243e994af0a4a209410080031dea3bfc77e84ab1de507fe079805701e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ae28e8cb281b306144da9201238e0ec41f283e7193e1b749b8818919361bcc1f483f50802036451e8c9107c607b41be87fb153103660e191fb01b115d63a8947289ab18eca39447fa47a50f2225c3191f7909ee024842122f5090e6668b7c832f2c5c0ef866b162e2d4c32383e516b503f60cb847301f9065e12186dd032d090e38085b3268215f41058243241a1a4467b42438b6603f49a0820b0996090c0cb869121de0e8c11d8a528487599c348819683f307740ef81e113f1065e07e84cb268201642c48459032e0c7417a8a530745065e2dd8aac821f19e407ed34100b215f410585891b72043c0e181f501fa16cc38083c707ca065c2a481f9135a4a1442988810faa35cc2dd847f060a092486c8243096a44e44e58a6d04ee027c70d8087015e3e0a13bcccd199d090e21b822b1e8107e69a0857d04164834abf869110a630020cbc0fd078632c41f283c70e0216cc08781f5038236e40cb934100b215f4105858904fe483400d80232c821a4432d887d088a258a0cbd3410afa082c956410facb203f600189d280b30a3c02c89d3021e03f40cb83430afa082c35c8d6680b30a3c07e8058821f03f4147857d207e43446cd819701ea07c41968305021e09fc5c98013078e2c8c225410f8afa0a3c81f90d101ea070446685b303e20cb40fc810f053a09da0fcc28f0afa40fc8689341032e075e00c82fa821f0aa411d8aa881fb0fbc1218761048603cc02b8083078e07e407e80d3068e075c0cb96650162454c37186dd0b663604087847f07462ca417980231afe294a121c27b048603f213dc1f904f603f414e83471a7911fe2db832c84f703f4b3290d308ca17bc8a58d1c84870d1c0cb801883f30a3c07e834703ae11940cb857d2b6a274c28f81f90486006417390d31a39090e8118f6b1fda015c042824923ea238c16986871e5d07e61e1857d01fa075c232825d03f21b0c6c684950dba2b843b090d309a907e60eb88ca821f03cc0698347041609d497f90651fee3df408787a52c6903f60eb81970afa03f414789d304fe4834ac7851f0026008c36183ef03f2517c12488cb1fda3dac81191f505a604d479741f98afa09fc00d959d2b6a4d040cb8575003207dc12194b481fb16dc2be827f241a065c01181d703f203f45bf831d08ca16241f78a57045629f20fcc4650afa09fc0eb9641032e483418e857d0b1215d40ed81f91a9629f20ebc1d70b6e09ec191920c84f709ec0eb85b7268207c4191882b0f3109ee0eb832905f6034c2db934103e2082c7a98187010a020cadf8a6308e203ba0ebc57d03ae0a3c6cd80d3285e034c1a395bf105e07c41058803105244ec13a82f9065d075e2be828f03ae527ca1741d787de064c232819701c615f42c4828f16de2dfcb35920d28be140428f80930e620c6c124827b03ae3d6c5e1847e9b3b082c97a93791cb536060698e2e9a0b0bdca844295a1f20a52672c0d311ad1d16b208988824b03b43a28124999b289c0578ad2989f41fc148491381363504489856b051a14cc24e8b94983f092402b4c1b80a64d9c9974bbd9ad2096a5dcc6810932390a1a0c32d066a0d044f84b8791c6403c77c90231d4e47c47b54b7984b60bea5a7d22107c52d267b58ef9051a408259ec42701212cce599842706f6138c1f793ad08ee0114b3f8bb8966735a455542b78d0a0adc9324adda8920bc2209c12b08250a7e14f82908c9b1c1433d864f0c9a4be42d48adc956f02843c14107820e3d6252fc3f1156e297a594c57d114a0a02591d4db086d085e41882169633093445e4ad79566048c5994ab7969e2d345a481e92d61296631d843094a72adc45249e98db61b4c3f489e88c5b17fc316471980621c624c6d3c108b5246e12a915092170124213924e90b3147489247ad851a53f21b6c04520ed01e61b680788ec3094c02b462fa16606ca310d0b3273241722f6c8b92bb115d62be8f7881d303a48ba4531a25a53e2075c0eb034228ca208c63329590a9e9c6959882ff3fe44e840f782fe10446c88701064603dc9e584cb035244dc35e868d054e0cac7e6822b16f9104633993ca854f03dc9e584cb065606ae6cd81a882ff03dc1e395d307da0ca4191832b07ca0f0ca3793cb09960fbc0d4931902fe29640e580550b66168c35d86b308ea11cc298841113e206aca608621242626320d5c05509fe518c29f9103172e0bec702910d0456092439a40f781ee0f0c07b83c101ee06ac195832322650a861f293f683570a849e584bd0d3e06ac33788aa83573f340c981ab054e257452942a79f9a3bbc7f88fbf1ec242fc04c803b267906ae0c98fed20423f240d58ef8854312f434f8193054212a440587c5107e0a9c2ba8ff31fe234647df4575a23e476c81442a79dfe3bbc288836a8543064c7f690211f92449c77c40f7865603da13dce1b24c2021a07bc0f704f651bc19193cb0d3e0a8435886b30d1a1a2c1e48fad229a460c99c8f9905023d947b58f6f1ece49647aa42a18e0203dc13d93cb032617b41e386bb1eca3b5c7b88f61013615d48ed427b84f60c8c9e5870105421af47d6868d26720a047e642a184f60f1c86c819301ee0a841e3836b1ec10a863e2880b097a1a7c2548f6a84f74f2ca04917681ef1c043b080232796132c1f78055002a00740c9832301ee35a413d87a50c5e1e0c1f280e1054e) (ReplayFast.packedGroup 6 0x86c1854dd184364a222bfc21b0afd373610d92e09abf086c6af4dcb84363ee26e3c21b1f6d371610d8f7293e3086c4f84dbf843644226ddc21b1ef9355610d8d548dbf086c36f499b8436266a4f2c21b13c9298e10d8a628cb7086c32d4cf5843633d257ac21b15e9116610d84589a8f086c6a349a9843626a24d5c21b135522e610d88b893df086c4f7489d84362272454c21b11511fee10d87fa8193086c06448978436225a44ac21b1129224e10d88929123086c448466184361982447c21b111d223610d888c9117086c44548878436221a077c21b01dd21fe10d887e90eb086c43a46178436185a307c21b0c1d21be10d886e90a7086c4294831843620c2417c21b105d044e10d81129007086c40147f584361fd2334c21b0cd11ea610d87a88f4b086c3d246ed84361bb20ecc21b03b1320e51a8c8718ae2a4464184831d6a2d52685ca35172e02bc5784cb9a5521004abb4cb580ee2a1a5d9cd0b176632e424f8cb483c7127c0f1921721ea492a6dac05312cd368e10d94c10c2d35b66b68b9e84ef09dc5be4d8d9c0a443439ac22b0e6933366668b969b0b3f3455f8d7f9e1a3c9c798962b1cdd35ce0e895169adf086c45282829adb02bc57c4ccd946a32246208c85201a2f52496c3ef03f724b417c81fb285a03dc51a80911ada33340074d6d9cde2d5403b8a908ed7086c3b54d6387622742673d12d236d334637a8cd08fab086c3ea47cf8db61f3a671c4cf07e51e0eb2082808ed318e43198ce48e470abc4aa470b84361c2c09e80d70f0518ae24f92508adf11c432892a88a9b086c98d44a984363ab404f82d3273639ba253c0af1cc50eae0918c08801f003c0c98ea71cc6066c0488e6e801f0eac1e3800f1d390eae5788eab07560fbc1f683e501ee28d46448c7719162a442c880c50de207945cb80ed064a1d0462b87b706a10eae7538ce3190e2bc41d584991916129c1948c5706a6515419187b108ca310460487a325824a548ec8bd518620974117928e894f322c1958b9687572bc464283ab1916129c673880b1d3a42b4b0343ab85da338c9808c871d561a7c3528ead075632242c88b97064a398c62b88512b8a5154a3b86511cfe119474e83c9098234ec12494d10c550eae64383f107ce28d463b81ed21be1d043db835318ae1c2cae282f905ea45ccacc8b551e1e452a007caf10b120f0c7538e631d4200f48f7809b0f7e1f243e28e530f96202c071800f07560eb41d484d707960fcc2ef85f50a9a3aa21d5cc871cc60f0c750809b1d4e162424c8c8b27d60ca42d683cb18ae32241d5856f0e45003e4d289a1097a0fb425484a319122a4437887690282050c0074ce7878e0cac7558e631cfe0a345cb4ce388ee120c75247699d56339c67183c307de0f947508a3518ee120406281e50ed257226a5c4d50c761a3c34584e09a7b0ec41f14d3b8492015c8a54a55843629525e7c339067e2f3a692c03b0a1e0c5a688c2d319ef144c85891c30eea136c38d4cd7843602c442c4ab788e25892138c26904e255fa527cdc526c9280e2878509204923a606181a0917b07cc17d4717813615ac9364571806a092c45e400985a60022126c35d01361c5a0fcc1f91406293a10dc24d1bce19c410d8d3b1ac609346f38ded1b760b3401f8cd72aba376a126cd63043634ec1698513049a376c2b889450eea2adc41b8dcd26964c4c6dd457199ee1f6c8a3424d9ac6086c69d82d30a2600fc66b824d103a1dd455b88371b9a4dbc9a58dba8437358c9c38dd91a2236146dd8cf7266a379c474821b084e15c46f086a51ba934466c28dbb1a2219c447f8de69a432144b3f4cf7a70e37646b193031b7d291e523902e8d9f00cc0ae86ce999f066c7634a01949a2abc03b8a00824f50c40934ccd93022a4403b8ad6915b093c4564cc58c02443a11cc50b047132f6aef8a0480f7014c03d4cb3867e4d0c8724cb185d2351a442c3f1173a29a45cf91f716ed019eac788851bee533c03386ec980319445cc4bc387e20b0ca7493bb021a427214cc5c305312ede09182d4844f089c73787db1785089e60082491a763cbc5db8f3121ee082429d82270cca19e42fa86711aea3ccc79a86a5196210c46454cb18ce222dc1158c129803146c5e1cf31176f2edc78643c59e1a0f145dbc24904a2147e02b8e6e878b2e4c797851f1e663c344898ed0851f3c3460f828f264a3cd428993fd1e5617fc768803b26410a3e79793fd1e564c9479a822b068636d47988ed11e3614ac28985ff008e2edc79983c51e5200342b98f1d00b20c14450828f23f202225dbc20109562e4e1e08f28801300fc4a2874b00121dda5c4d561213e0b1a55bc775106e0b4c3164881804a2202489c50f122507560ea8ab696df01247034531841614c245dc1e706a105fe06f817e8dcf1b9c45d4405802a1012594c51b176d28ce7a391dc93ff1c043fc40678dc6019a32cc6591711192e237864a920728cc25e89028dc3078c4ff45bf8dc216fa572c35d1ca101661f88058955b0fc402a822319ae1bfc7ca4aa3848a13bc10484e315ca08fa536d3ad271127e665e843683a7074c66249cb897a2a8a3e8c28523390d161a287d0868f0d1c95649ad87e235b2470c209279123361a394989103006c470487d9ade21f2414d2031f991fee3478d248437144c10d4731a7023482343c20b2321)) (q (ReplayFast.packedGroup 6 0x583c2f2836d05a23c5c6f48d031a5e12cc25784b1095a1d443df87c50e221f2c3f7880b07520e9cb0084a1000e135c693869f071a0ebc68f45e586da0f1c78b8de900063704288960f1a5634bc2f28d310bea197c3a8d2dd1a0d179625884ad08d21ff4601436d85a20f1c1e18f171bd2348c7048d491c7a12bc25691db0f7e1f1438887ef101658042518e3503261d4471385e519e60db445d475191fa476c3df87ef2c0238d434f803d075e1d4471c43afa286113427789991f490b461e383c31e2e37a425784ad05a20ebc4b74751896212b43a843af9bd23c5c1e183c7129e1414168960f12ed0b4625984af1a36348c85287bf0f2e1f2c1d783a9074e3434049856505020bf418282d11a2d253e4a78d1b1a4634c428b85f5214a34bc32fc7bf0f8a1f2c40583af0cbe343434f89d2929f12bc256894f12df38248528e3d12de1f124a7c94f12ef12bc25695fb2c26385a4b7c19b2c21253e288960e91fb12bc256957523b522ee25884ad0a2200f41b887bf0f8a1f2c3ff95fb08d238e23a8d60527bd1d263bc880e8cbf12bc25684a08bcb12cc25895f48bb302648a244098d4a10222eacbfd18ca319c61f9281185d15d62d3859d0dbd11fe0968bd4868b152469d412d8aea0d14096805708fe197c1f8893b07de16dca2483e90baa364cb32914b0dc61b542ec94c70ea21fe433c95b9090655422eacc872bca515423292468aeb04b432f83ef190e2a4437d80d300ae50bc45d87b91036322c90b8af088ff04b45aa434587e2322432f83ef068a07bc0f38aa0868b197c8dd87b710960fbc5cb893b17aa321c1f48c7728aa170447e84650906374c2a4865119160b866c786330c7244b433892bf15e904b632f893b17aa11fc1a285750c46034c1f88c8915222e5c87f87b50f661e7442282f7186205142d586710ce6096c111823305c21b1c4b78c8b22ca18e4896812c8aeb1d84b3285d50dba2e5c31183f119120fbc6438b570bca322a227c52705c10d1623f8bd50cbe24ec1f7834501a60d2400c80850ec203ccb3282a30baa0cb413a8aa5089d0d16069942f247a07c406981d903e2034c1a2931888ff2f54069893b08fe15d43b08bd50cbe0d2400c8769287a0cc4134912125960a422bacbd50cbe0d2449d874901a60a8c13480592cca176436e8d930aea0cc23a4cbd501a624ec23fc1f108fe0d14adf465f97aa315c0fb80d305f2015c07a4631917233d21a2c0ef008a03d20a6cab316ca2d2c3158b6681b70fbc380814d01b61d242db805507da197c1a2958708231ac43764345882218c414840db829a1d2419080db0c7641ec00a93f500224c5431983ef00aa24b438086730cc6133c1f283c1037e07040e191a92a9a59b465b894f05f60d1417886b12abe264a4a7c63305ee235c3588ed904b5236e28791c120b1222e1cc8397003a4fd49754749829a036c1f7805501ee24b43808749099e0f941e083c7037e4cd48d486b1221618cc3388af5262a41eca99912d002653946c247959ed2406c77b90171226400a3a4c6730299087e40e821e8b1b015412d921d13cd0ae620c888a829b0f1c38086bd029a24b407b8691065a0a1406d83ef00aa25dc292868d0cfa36443fc869f05f6156cae58e2b057105361f7858d0a9224b41f683e5029a2c1a2c6c7010d7a0fb449680f70d220cb414280db07de01544bb85250cfa36443fc869f029a0ae60fc809120f6302462b8af1134231045488c89134a005409188751e6a140495d8e8b0b1a18047ce82b88ad339dc6678e6a829b036c1f780550e020fb423a919f078e164c17b81c10ff21af44bb853b0a7218a446d869125d644c40a6894e8a03315c642879518810f167458e712c563c4a135d1ff006a35f210dc8a5254904ee07c8b1c81b716cc38085210d7a28a41f2892d0d2203dc19683ed1b221fe41bc837509ce13941f7869f01b60a0c0119299111604ec11590a90789036e2d987010a421af4514892d0d2203dc196837906ea146c1f7826b0536036c69d808904b6086c5a3426b86ea03dc04885b30a42364415487010d7a09ac115840f85c61872135c70109ce0dd42d985210ff245546c886bd145215a420782a9125a1a4407b832d04d60f941f6837907de1a7c56b8d45078b148428d850116061d241e28f308e931d249988b8696073974113895111460b9c58e819b01f12b5e6c88b02945324b42d985210e021af434880f705220cb23a4ca29183a2ff4b298c148ad3146c2908749080d103e2078dc70996525a10dc32107de0fb45ae85b7052209741958b410d3e2984048805715ae3b447998f0d1cde2e5465e85692575075e10d81d69963086c65840678436019a5e1c21b1785390e10d949a94a7086c529405d84360172452c21b114932fe10d8cbe90b3086c42c43eb84360faa2bbc21b0aed263610d898c8fdb086c3f645ed843617b253cc21b14f1006610d80189c63086c8f442e584360b9210bc21b042d34ce10d8d328f33086c3cc49938436264a6c3c21b1b0d38be10d90389c27086c9144e078436468a6bac21b1ae9267e10d899e9bdb086c904441b8436106a6f3c21b1c9d378610d93fe9bb7086c9cd4537843614da207c21b081d27e610d89f894db086c5364dd98436490a587c21b161d375610d8fd092b7086c4ad4631843618c242fc21b10bd357610d8d5c8617) (q (ReplayFast.packedGroup 6 0xf4c1de8a590cf20bec60f8868885328645108a17143e5a741a943d386462e2c15690b321ba365c5d443bda8f62c4a1c6c32b16f90b6e9e7800e83030c8c0c0832b03e20ca407b82db285e50f43cc80d301a2033c0d4838d17fe0f1c99a8fcd259201248aa877d00324d1469d954728ce0f4a1c6c2db285e034406781f1287a06a40c0804913121f4c19583230f32512407b84f309f213ac01484fd078e2aac5b78fcd22aa241c22f88af1efd0b6e0c0832b078e0b6c1b2c20b041d0b6e0788057010602140c083c7068607c40c39597071a20bc8aa8aab1b1d06060c081f1065203dc1de942f289250f406a80d301a2033c19583230f3210a42c486b90d66168c2d983c30cb646a422a845d06ca0b6c5ff887d09051176a1780d101a60354a24845d1b0e08244d8445d87e229b46d1914c88ab2214226c46524a910a67e68b970dfa18ec54943bd830207c402b80f1105e021409c8083010a0d0c37e882b0c76571c65f4181ab7e0caca1e818100ae061c12492fb0416245c7e6910d1c0a1aec39a438da66a06a21c3c3e715dd0e16ad781b509d10db66438e4d19150cce17b889884af064c40241bb8a72248cb0f41b78d5e19a20d8c035049641620bfc17f036206dc0dd83a7071906ee1b6817e836f12840bf41b18ce6095a0bfc4af095a32540bf84b307ce57da0bfc38503760da412b8387050a06c48df83b107d20f2402a851d061649cc93e848f03960e8c3098e4507c60e5c0bf84551aba1c24199417f8d9606dc25884ad18a62924661817f24de2f921cbc51d0d6a168c44b84fe83630e1c14283851a2612cc2568aff077a0f0c1dc81b105160e5c34b8d9e877b0e1c14281bb06d2095c1e4830b072e123a1c3c387096612b41f48c7c870f06ec1b48257096212b41c383f307620f2428e83bd175e1aec2dc86510e1222321dec3f303760da41d88edf07910e1e0dd83690d9a12cc2568387174a2ed45c88a2107620f242c495a8836306c41de8d12870f0e1c1d883f2877b355c0cd8e56870f0e140dd836904ae188c36586c5095a0f242c485b7070e0ef46658c710d4e21c43dd9422877b1b348f082570c461b3436586c5095a31cc35390cf10d90e1e36684ad14122c2cad48ae8870b344c0dd803d04ae064cafc83e907ce01541c2851d07860e1c0c29273050a11346e4438784ae0e1435d85892bf20f9c1f486230d9a1b2c25786c5095a331c5258cc92b521a9c636886d064a212c6e98bb0870b57e40dd8369095e12b41c283c88363095c0d8838703760da41d783c883630e1c1de81b103760da412b93b5091e0f2430892ca83630ef40d8838703760da412b84230852123c24886db03924aa465483e723da3b7c18543bdac2e06c61f28257077a10a40d883a706d906c61de84b3095e095c2148db918c60e1c36681b123da0fb42c48ec519590ef61f2838703760da412b84b3095e12c41e483af0e0e02449b88ca723090e1e1c383e5077a02441c38707096612c48c2847318f10ef612b84af095a108c21483bd08d215ec1ea845b08ba1b6c0e48493192915ee12b842308520ef4afc8469896612bc23183d518f60e9e32586d3074d118e22d89c308b90ef61de836d896612c41b643bd895e12c42568ca9076233021d7c4230c2627721d3c6d1197106ee25984b1095a06ec647836d87ca31e20ddc36d074e350c68981bb075e385a0ddc3a704ae12cc25784ad03760ef464a8c7d135e4eac0c283d5071e15ec1e443bd86da17920ddc36d096612bc0dd81f50352061423441bb874e380c1b693191a26095c25984af03761b142568c9518fa26bc9d581851c8606a454b8a3b038607cc62e92ef077a147428c8e1f1c3a35ac98f8d40877b0ef472284ed0cb20f8c23184890cc10e9e1b68257096612bc25884ad0a420e9c1e0865f192a31f464789af275606141de8e4503520e3c922465f874e17960fa81a9030a128625984af08d30f9463d444dabf642649a943a79a2611341d3819b1bad11361e08d492bf61f743ff838d04ae12c4256842508d2353a1d7c19b074f12cc2568aef07ca2bda1b6cdc1266a095a13dc50706e1095e6898de906da142c12b803d2bfa0dc43e2880b2bfe392412b8de904f60db21c6c4b3095a321c1f28c7684f700f428583710f8a202caff87c90ef21efc8438d7921620b3c6fc90b3118a0bf49d18db284af0db46f4827b04ae0f041c68119074d0e366f4836d04f6095c1e08e3d2bfe203442d880b107e1a941c68d4908424b247208d71051a4acc82d43a79ae238f46a495ff0e9221321c6c27b06da37a41c68e352c021fc440495ff1c790e361e082579bd20db41c6827b1c120db412b8de9096612c470b86a52bfe202c41f8d191b4e0e9c15089ff076232ac2008ca4874f585c1d88397896612b4654840119450e367078e4b1c2d09ee6f4836d09664ea43ee880b2bfe385c25993a90fba202caff87f32c0239246bc84b327521f843bc873900760a3442693531aa6064c13d4387895e12b4afc8385876232521b6c2571bc50b4614684dc84af0f1c1c68de91e2e0db42f28d1b05a2350cafd87dd0fb21fcc3e682572c02383a12bc3971c06095c28b93591c39095e1cb8e03096612c49ac8387070a432c70e80530a4a362c2fa856304ae33ba1cbd143089a0ebc27784f509ce13f41cb83db13510e361b68de90a22) (ReplayFast.packedGroup 6 0x561a228c45108ed157e5be8c130b2230422a1d6250c26525a270c42d0c2e13822a0c63d281d14c636d86511c6114be25283668a030a447e68e908503186c14043958a820e54202802c89fb0a4418f968a89f30d7c92b44e98662429c19b44cb80920f22259c0352a7512c623e872f26a512be4189298895b07f40ec405d80ba04d2250c05312ce441c2e744939ec239fc6da8f62891f39a475c8e851d86244c75f4443a156110a15ec023057a0a0a0abc6b70d761ac431c848f10ba124c14886b10d76135424786390d6e21740ab84938c2a0c14a0d80230a61123e35886bb09aa19cc99f8321060a123c7758b96891f1ac435d84d50c2a19cc86a943b2cda123c1f78482891f1ac435d84d50c2a4cfc19082c70f022e5c18280f91ad2398451a8af1152202bc0ae8ba688d3135423b445d899607f2214ce9d260639fa208c4111ec23fc401a88da882300dc9818ec0881b4c0c7b743d3a0e657021c6c3f100aa45620c0c293127644b207cc18107a603e4338838d00aa3f3c33180f703a64c741f943d38ce603e21c6c6bb01f10d7e7f08f6f059a3cca0bfc17f19650c8e0bf8928857705fcb2b42b982fe4c1a0dec17f0379095e0bf8720843f05fc3b3421982fe209a0e9c6b70821055e7e68b9682771bfcb4d40f982ae16cc2d686fd03a6199c446846501f216240c0832901ee240c17b813b00aa0f1c1e183f30576465c19189f114fa55ac722822b184e0b0c206847683a7074c0ab81811e91074e07c815703020ca407b890305ee04ec12481930cf20c8c1e391c521b2201415688730a01055e07c818100aa055c07c818111ea199c12b838d03a61bf402a835f0b19074e6c880f905ee0c8c27382c5071a095c19588f5027609240c984590d1e074c12994df04561bf434f91330fce3974049802305721d1c10f8775106e36b477f905f04310e366c8832b01f223d433386fd06460bdc09d8459111e37dc115882916f9095e19588f51d66199c07c818100aa095c0e9835f846635d212bc32301f20bdc0c08257058649d45de4257a06e03e409d824904ad074e6c882a50552035c3f3413b81f2060402a813b22aa074c0ab8d8e83a706040e980f90276364497e818100aa055c0d281a706460cac19480f706be2aac213882f07e6037c9eb84e3262d0d7e37e87f91b224bf4481846502320f24899835f071a0f640ec813f1e12554c7d38021146231744eb8bcc871b1bf4a23933924750d7e6c8835f2119074e02e929a82af157c2ad86651ae904ee0ab81310b66168c1e381810b5e04ec07c8055065203dc34f8323034e069435c86b303b2074c00d880300ca054c1d1825b26be19e444985fb17c6117471441d380aa4a6c1c6825b295a0bdc9af929103a5055e2d985a30b5a0f1c0c085af027603e402a8323034e069435c86b3105e21fc0ec933927160e8c1c6825b0546214c17b8157273a33321c6c25505d21fa4948815709fe4d7c5808d66827716cc2d1818100aa03dc9f583df26be27c207cc32b071a015c07c818106520f4c09d82fb077a597c1718e7f1d3a452c98143d3878e0e32177d65f013d03e61c6832b01f20ca417786e30daa1b7419181a7034a0f4c0e8842915e6074437182fb05e2042489885fb027638a4371869f1b1e2aac22ec9c71c0910a63fb8dd887a703e40d281a70dc60e3419480f703b20bec174813b1b1e34ec2328d1c85df0ca417d82ef071b0cac07c8329034e36441c68fcd05f6345437e821b05d2124a1c6c0f91b22015c195818106520e3409882fb1a2a16fc1ded65f1d5a39fc74d88ff1cc50e361c680570656060419480f716362eac5c78a1d06a61ec43d183d3013e01dc535435fa32e035c91d40f981f204ec19482fb01f20d7c38686790dfa060402a86bd054e454421b8c0886bf03e4194867905f60c8c332931905e242cc84f8a59030203dc641413b8d6617bc3ea40f98dfa03e4191832b030203dc1af813b241a34d417785db07e50bbe3598d148277015c72e835f027603e416b83bd0656364435e905f2202124c38682ee86bf04ec07c83bd20aa015c1de910d1c520b5c1918e5d05de08ac38682d30b6a42cc76b8f551cfe080c2958f67013201441af92a685df0c8c19480f70d3e064c5978b37165a0d4c3d887a30852331422e413b81f20b5c1de83230656064c69d870d02764f1c714910d00ae397466282e3163904ee07c8d3b05d60cac19183bd01f234ec177870d03021a7c0c989f10dda20a46d8905f22021a34140852f1cba04ea177c2ef10ea1bb44148023249911767f18f231ebe144c4a28d7b0eea0adc38d442986462cb415690b321ba365c59a40f9865610a436e83bd06461a7c0c9845d0fca33d49e38e5d003a38a482a910d0586141411580f9246911761de832306560ca407b8d3b117a06a40c294e9289e1282214c3bd06460cac0c0805501ee10a422e84690d1a123a250c22b165e2cdc5968b35236a2c92249c6db1a9a0754154448f877a0cac7e688bd035511a607b818106560c8c1de805508521af422ec88f0b121acc4f8822b08aa34ec5708b37141a2ce4596896d164911567878543048a4e8469644298bf227c42ce85a726bd0ef61c6822b064642cc1c6832b03020ca41de8b8f162a10d4b2f822700ae24ba1dec0f7065206041958323055a42cc6cb8429071a07ac1a587b10f46)))) (q (q (ReplayFast.packedGroup 6 0xfb417a8057035634a444781d504ba161414290570a6e0f3430b8407096a57640e6823d2aa2071c2978f4b1ece08a47b1423da5ae243c7bf41cd9fb614f448740d7820e17443f6810707e201542e8866509f6371419881070ba21f540e683f100aa08f495592cd079a16148cc81cb0386035c96243cd820e0fc402a85d10ce2073438290570c2e10c211ec1070ac20bea0e6c10707e2158409ec05705b5041e38285d122e60f34083870522e60fc402a85a91b7e167c6b341078e0a45cc2d8870522e60fc402a84ed09c6359c311813d0ba2162408383ed066e0bd417c806715622d6c3568b5e827b174422a83f100aa1c148b985a926be041c6b3860f039a0f7ca498cf9077a04f48cc9095047a08cc45e82fb06364b148fd911724fe294a22ac7050b3e45ca1efc70522e617441e6c59f07e2015408387050b5235546b343bd83964d520d5c5f30ac20c9417a81d50faa18740d5415388be116c0a99138824b07b4092430f8a1e0a3429942ef8072066c25842e5a10a4e9a122c48126d1090e4fa9554842f03e481d41d58e0a15742ac87d51a521f3c2c28280820f15d47e74067820e0d541248057229619e438484cf0492015c083914b0cca085c0c7870900ce075433c8671048a1f54152861d0492015c8a595510486074406a80d122723f3422642458492015c8a583df025a0fca10bc1070492015c8a582450c3a17cc3ea4067820e092402b914b06aa1c2403382450be6085a122c24900ae041c8a5866508ba17cc0d5c3f10bea19c402b87d51a9a3f341de4067820e092402b914b0ce219941aa8245061e0b9403382a30c5204b40c781110485019e3848e13025a0fcc941806703565012172c05707de0b6c172928305dd0c3e083824900ae452c33c866506aa1c241e684cf061d0f364f88576861f041c154824900ae452c3ea8d4d06aa1c2410b86710492015c1aa80f50487092402b914b0a92090a122c1070492015c8a586791b720912177c3e523010916124805706aa03d400981070492015c8a586710cca0d542a483f3231e18a4941827f0222063c121cfcd0492015c17785dc83f7539426f41ab86361ea4115418f8aee145ca6389f0820f092438483550b9e063c8348057020e177c1f885d1035645cc1e38a2714f64fb403b8e9f1c6614020d5c5ed03f61f52083c30f04921c241aa81ab020e173c0c78057079a090c00d88b903f6519412285770faa48dc8a883c8848b53fc173424384920d540c78057048a36f412143cd8e120d542e78209063a186c1e68cf52bb24afa1e6c0f9047a256c3fc954b08a90c3e0838db88357173c83485b52465041e124870906aa173c187818f00ae19e43398b1d114618040d581fb19ea1164008829d020e157c23a8b7d1f9a44341e6954127d9157e0d582490e120d542e781fb08b2176c18780570cf22c7433988a30c02063c6de855e8b9f173c07c88ee83f7072c0e486dd043642320d5c2490e120d5418780570cf22c7433988a30c02063c8348d471b7a06ac91981fb0abf092402b870907e645cc1e393ed12ba43a20fdc24906aa06ac45c824500ae36f40c783ed03f603e4121d59d0492015c5138a7b0abe45e20fdc1fb066906ae1aa82490636015c6de86790486063e124870906aa06ac18d830f0c62072c2f2818f045518c6124870906aa0c3c0d5831d063608242f6863111721a6434d8245031e138c1248057163a08ac4518091059e38ac4658f6a861f1874a748630831f0924384835503560c742e7831b00ae19c4339818f0c621a6c17392e51195063e33986630ce20c7418d83550492015c384830f031e1bb45b082e725ca2eca0d5c35504921c24398864b01f2197c11585cf049219c402b86732a8e0d543b286730cc619c407c9069041206ac008801b003a22e4a508ded25ca4664a5188591f9a56120d5c245154613b40d5465f84921c241aa864b01f241a410481a50c6222e43738d47048a445c32f867310a24b3c9c888868cbf09241aa87090c96069445c863100ae17b46a390d3244a197c531847105b5197e104824900ae4e4416d464b8e62082402b833511de186c115809f096a179467a906101a61acc7e6965e8c37198c0e986330c7244b22f2c4b52c8233d49528aa28487090c4a844558cf6226c91284548bbb28545bd8b8116ea422c5c145b58f5e0c742da91970b9f09046a3968f1e1d16d62c38d9b061a18c22d7c2411a75169e01e80370086397a22ec70b21990b96ae183f284ef07ac0f28a66832f088c69d413596ba2d7c5078ab1255e065a07ed2b700b2004c1e388a10d76008c07c8135045603f4124827681fb4adc00980590afa527c01180f9026a09f4348801b01fa0c7407c82fb0ce60b9468a86790456557c69d8b3081fb265c2be827d0d2203e495b80a50036563c105800308ba0bec68a85f12abe03f493990890bde452a22ec57d063a09f2172c2fb08ba0b922cec109277100262828251001115ee01f82d3128a4db43ba84d9106e4f1229ac1d319a62bd2143ce7f2292398c02c82868a03015c754412d8cf20fc41a186710032463c29a857b07d217742808293086e04b2280c671068614d41f88019231e0fa42ee90d303ae0fbc069942f0c52552ca24857b0dc612d4a1a850105e244c43e890a70b1b11347844501853a3f342808a248af719c41f883430032) (ReplayFast.packedGroup 6 0x974022804902321e342ba8a250d86073c43b83a1093e46fc63e91df17b500860c88291026e005400981190cee199c01096790c621bb42c0894329e60244305859b08ea15d2010c6790cee0644142804522e6008419281ff0122182c23a8407074a0f344654021852209a433c84650322011400980110232016c0d281a7004222c444f829f1a7607645a38b5f14c204fc66840218322016c0d381a50cf219dc8b98667052204dc1428045002a12bc010840708a6076414d81d116f1008600b801300222ffc022802104b634ec5aa4021834e069400b801300222ffc024846521b2011408c829b05d2076417d813f0492124c62b8021191106461488137008a012400b8013002203e419382a104da064475986790c16199c6c889a9080e02ec78f823305f5064609b8291064e0c84008801300920114150826d002e1bf490384cb0dfa03e400a8013082236a43ea868f11f2064406f83e907ca12b2208c5db0ff248da150c3210dfa1a7c1488285189e59e4a7c85650a7a264c12d8d3b08222cc42548e7e826f005c009860f0522374409b861b189d04de14286710092183c02286730f1a0a4400b864b083637f4211813323da193c6dc92e5054206fc09b464f91964bd41d8833103fe0fca325c6730092183c1488dd1008a004c048831f034e53cc9788f5301ae0f241f983d707622c3a2c2cbfb18222dcc5dd4095a1b2386c04f80871d2a056c04b8095037914f62c085850fa9128629e82cf038d124e2509303092512867b08e9d1fe23f9428784a08c832d340108b7085d30ba414d81d883a3074467f4631a53213d485e460f80923b7a305c4710121166e048859b083a301498645ed8dfa1ac458245e587d24fda2eec64f0ab217122ebc5a71cca3a0c0188eda8ba7024407c94868b9f226c2e985d7292515d646588e31a71158e2b185748b6b40ec19b45759e1a00e476b4563807e4812297ca871462317462c80770de62492225c6d909050d5e94d825a8647206c97442738f4a419407a41f78d064a4a0bfc0d502fe0c94139832305f2015c17a831907de0d5c0fb83f121a23c5c6de90d3019e34ec8c7894286af0c9c55c8b451b122cfc0ee833b02e2086c0a290d10f5602f40de432382fe0fbc607427381aa05fc0fb82f900ae0bd4868944921a60fbc6de8f17019e2994148844b229659e43ea417f81aa0be402b82f5064a1c2418c817f04e629845418323150909ce17c8057064a05fc18c8709064e09cc5af8c390646312a139c2f900ae0c940bf83190e1209cc56d8ab115be0c8e157831903ee43440698dbd178614f2139c31928fe127c23284670eb230a46218c410ca2434405e81d106464aa4622417f86320be41f88b3117d2304453d8ad317e205140f4817121a202f4069817f1775086e0b8929281ab035417c82f500ce2c5a06ac2f900ae035414281f7289250f4869879906ae086c8578a55060a37643ea8d3b04e63744297455f859a39ba06ac0d51f9914be1158b3081ab24ac0fb80f501a2035414283c7050e381417c82f5135a019c6de8a4f20a905260a48b5b2ad22d7a0a4c0770291145e0c490a28a0318540ab863e896f007457a8b6129b900260ae8008811300c4281871680d301a425b405d808a022400e804500b913e632e940c836f18cc2d985a300aa391427f876b036e2042258c7af1a7512aea80836315d1115e7b782cf1fc1115626d93f887bf035c2b143cd9ac60fca1cbc1a5034e07621b3c0431cd908f6020803f28a108a61f880192091011e73f8ead06ce3a6a012c0570fb63bec76b83c71dfa092412980251dca4c9477f8ef9008e3bb4043860104522ccc7684229a6ea2512023ced712163794768402584923bc477b8047078e3bf41e08024808f094c77282490fb63bec2948ed71dda011c768857b1dfe496c1148ef4808f3bb499a8eff010e1d72012c7db1df63bc42948ed704023bcc77c80251da24cd477f87d309563bd2012cef71de23bcc77c857b1dfe496c30a812b28c63bd42489376801b0f1c02b800d072e3bf44c380a5050a48741e08ef30ad61f6c77d8ed70a12094c772852b00be033c8a983e91b763be41cc8deb08ae011c17e83051dea3b4477682cd0ed900361e383c1004a0034804828d1ec9003602b825300be4874067915307e21f6c1e380f307d20e64a1c84ed0a4a0094142942b1f9a2d2452a827d1bde2dfc22b91b306ae00347b78fe1202613e423d925320be0b3c46e400d851a15ac2818f5f1ece182c0064025a43a0fa485b837b078e015c1f7809301c6092411e802506163daa1cbc093047a015c12487db12fe3b5c1e08ef31df2011c76881ad0ede1dcc3e5883d2be2424c23d86a51dea496c77f4047a672015c9298eff04a63b9410187db1df614ac2108ef509560f0477940258126038c02b825304921f6c1858f6d1e96140c295802500723c34215842107822092012c0570492038c049830b019e009402f8047016a1cbc39c87cb10860e5c7aa82912462346434f8f71085656844408ac0872f017c05280a71eca0fa46dd856b0732115c67e8f66861719046a0423da43a038c02b82490fb63dbc77e8a03211d07566998dd4839b1bb4184887483570c2c35a860f072d049e39b874d0336049a083c43120f5035e083855d0ab2158438285d107e201546d48dc50cca19c43ea84fb01ae)) (q (ReplayFast.packedGroup 6 0x359c42e8a6116be2d1c311867d1d1d03d62fa818e81ab0fc42c1817f00b20fc406a40e7886e11fa06ac3c701aa097c16040b18bde17d48c780b12b6a1acc3ea40d5831e4154702895d01c6035402b80e7050e2d7454c8c5f04a2254417381e71eaa50341a580990f7e1f243dc87cb0e720f0c1f7881b01663d9464d8fa70ae60eb425f966281cf016406a80570b12039c0699197211a03d41e385bb03b604a41918c5481cf016406a82c104be063c82a8057050e1624a3382810a9609444a882e71ec63d540298099078e3814a0687bf0f921c4439c838901ce257c191c58907de06dc4c88c5c8503162414042c1831e035402c8589288234eca5c4281968e500c593418f878e19e4463818e84bf015ca2483ef07d257942c6422f8dc227dc6d541fba4d63e9a0d4c0cf29e5043e11183448143028405383e2809724fc0d4401f836e0f0c09a8edf05ee000c00f82550096335c7d2959b13a60cdc71f948125e23d3458f404b8412168c8b2876b1599007e76f8003036e0bdc09a801f04be096c02585a30dfa03e435d832d121a2b3444d836109c2268a025cfa52b360cdc71f832f282635a4084897c803f007c76f8003036e0bdc1e181350a9219c41d1855b0686199400c869f01f2168c2eb89f100aa07e4a5685fb021e0a047a78e0707ca16140fd804b012210b486a84031c36021c5f1916f1c4907ee6118b230905043e087832327d5007e76f81b7003e19c41d183430cca00642d189f107b655ac9f5810f045d007e76f81b705ee000c0fd813504be0a0400f84ed09ea15e42d182c107360fa412d8d691c7d0b0602f825a803f000c2dc956b0dbe007c8c589f084bf082c2be805913a654741a3827e83f708242a294530f4215f44d541b7836e3b7c001818f118e34ec2a2946715520b020c7c05703f63b7c12f8665031d097e76f8003036e04d469d82fb05b60bac171962f2b36274ca0941fb9dbe000c0db83c3026a038c02c83ef00ae50f4a24808103f634ec45593ed12a2551c17382090bb2498424192730326232c88585a3159907ee2bb879f0bde1994414844d2aa106de76f800316ba04d42c48b47036e2d4c2e08128836f2d741e1858907ca2d6c0f78ec50b862c9c4e891972506101c1c78aa8826b16246dc817f05f20bd409a83c71dbe019c1f98b5d07861ebc9418b17164e283c5ad84970f164abc12f94e0826b0bd42d8806705f205fc02a85df03e607ec2d68134835706dc1ed81aa875f2e745d08a6928da2e6a1d1c5f50aed0a06a209283054a0a8c1f986d5258d09f60bf83e918ba23ac63e413584fa05fc09a427d8bea177c02b83c709ca2c5a0fdc3ed03f5054e0a98de683f709f41d181fb01ae1934140920d0be20c3457a41fb8a7a415c1d1866505ea07ec1f3914f16a90e8e13e80d7074614f482b83e70a7a199413e82f50e0a17cc1d786170506054c1aa8a52874716c4140c27d0e0a37f42fc889b05422d5213ec6670cf20a043fa8327063a34dc13e428188ca391a0fdc35514a607ec2e884de83e72d740f9832506360a0428e920d07460bd406b8a5308e22d5228ec325162e2d7414080570bea0f1c272c5d71c0a41544558cd885032d744808281064a22d2140c31b064a1c1417a8dfd0502139427a853d281d08767378e9b059a39fa0e5c49f043903460f881cb019e034496243af87e2015433284fa868319c43308891078e3fbc3308efb007a19cc331866d111a035c35d866b1fbe0fc402a851d071a13fc57a86a70d3a11e41a0865f11560ebc1b8941d20210d0635d869d2d1e0d041978e5906aa0ebc0d446a78a3a19841c68af5078e3fbc77d82fd061a3f2c1e1900711663db2335c3c70cc2147430a838d13ba19cc57a83092a2519861e380b10cc619b46af465f850a3fbc7b69549260645b469d830924e919761e593948c9f143cab2464b872e12d2318ca45140e126c521460f8a3a19ac2dc460b89ce13d4277947511c1166e430925f052d160653f8a4d093e2a02298c32d0a620cda05bc023016d0aae05e81b521760aaa2bac055299114161ad85051a01159601883168a63455442441d583aa0b1a27ec92d2075132e34e86ec84530d0c11444b3a232339a257c1c9196111be31d8c04880b010c2594029805210121d3c46f074d12b66e684fe895343644024493911a56f2243d1551e3d05460a8843688a7442c88e441b86b6306a18bc28b062d105e55a8e548823079c4b043d98b6629e2191c3d7082d0ba6105899e8543082c20d421d843a485c0da848710290a7e3d7928283ff0c8c3d541d1896a00843a24191abce2cc209bc5310cf5025619780f9065901167b890291fe63bfc45184c08043012476f8137050a0114024801700260044148819100420744134826d03fe148ca6b92070dde1c2402d819317fe27844818a25027a315c6048a9105ee0ce41a89291012a1ee20ffc02103a2035c14882690322004433a829f00b641d417a81ff06aa57649418ce2853f00840e880d7008a01240d281a725e227841e482a107e60f646d481d883a3074414880132cf214f43ea829f054301241e485f3025a0f5c1f9429f8be60f94abf41d1853e0a4402481d126160f2214fc04909f90746010813700260054318829103220a140978331002e0124291935f29ae011404881d1053e1004700429f88b6427ca2182fa83a3) (q (ReplayFast.packedGroup 6 0xa4474c413f83f6015c042852124b60f0499293350c46020c27684f3131a396c106805705f2021404180f32b2e0fbc1e080f100da0cc497f95111b7600b409f810d043623944f1421b94ae21dc2fe81cf069e18ac3da87b30ea621144608c211cf22a9a106c057010a020c27980f3266a565c6d041fb80ae02141f49335010603cca6295971b42015c042852120f60fa49e694c5264a020c1cd839501e64cd4acb83c101e2544483a41e3a692558416141258b86030c09241db91063c320dbc8e51bb906ae880914902ba4b6a0d1c1eb03c2282a0ccc23d1e21063e73982cd1d5d062e07d82ee830f082429d90ef0f3e41ec6e2863715590186030864a825317d42f983f100aa1bfc15386690d79048693183f281fb03940ce400f826e321c51a8c89026e2a44007822f01fa0c7418c812102522afc5d68d0b034504a66448137001e28d4548822f01fa0c7418c81210c8e322a090cb09157a46342c88129176503f60488af105ea3224548812101fa31445fa8c2b064e05145c5912f030d03f664486f715223024091862718622a4409182af05f203f4791887316c5048637b849f242e205c4098815103e1d4c3d190f3108a0bd40c581710d061d648ae86eb03c64bb484b912312a62fb4090811b26260aec42a80c12c6d062e5fa8c2b024605144b5818785f22d0a007c325001e061a047ce2121bd003e00782f916a9003e548824900ee023c0074137925a322c09b832507ca31dc6448a91030e2e5c2c881e50de20314ae4884f0e8603b417c93ce830f0be417a8067142104de5788a910756024417c93cf0a3d04a636191bf07421f5c57e40fd80ee147a07ac2f9064a0bd4070c25f16b9035e0f68e108163072c2e3406582e207840a282af12aa0d4435f86c10f4e086a02fc1d30661000e06b800301ea0fb478b80f9016215842ef82490b120f1c1e181290d86017c12984e5075d017e032800307e20f9c02f85a91e2e02c42b0951d01c217dc07a81290636060c07c859f078e17c41f680550bbe09249af86ed19b64d1c18486950a4a0e640c3813709260e54017834124ba0f1c06b8e0501f9061e29284650ce611c44cd81a7261e475c79b8e8b0a0e1542094cf1701620be404a40d78006019478b83f10162158495b801b0bee17c4a8e8d4d1325019600185d11e2e03d41f88055016216a402f82f901ae01941198ceb012901962e8856107e20aa41ab878e80bf000c058805f12f608dc2aa85f70be208d400e889911220f1c032806101ea064c124864b0951017e05882f90162000c2b0805f04a60fc402a859f0b5216c49af85c50e0a02542f88cda81eb000c2d880f481fb02c400185610bbe09241a088ab0a9e20d43bc83f724ba3d8207ac0030b5a3684058401f8d864734196400381620be4058800301ea04a41f982532506061a001c3c7000619e400f400381620be409480f51e2e03f41f983c30316037c4e884071832000c23284711be1062e09480f5030f0f1c2c4818708ca007a0c3cfa7027a500c2e18c5d146207b40fd413d979a51545ed40fd81ea04a478b83f3027a0f2c1e183c7030e274407e818f1df63bbc731818b0f7e50320c7c18f1f96409c8038ea91fde3a4c01885110331063e0c587bf031e50347f38fbf1fca026c2b982e4831f3ab48ed8e9c83171c443e5818b274e10cc750418b9fea3a4c7e041878162096c07a812907e60f6c02a83d924cd04f6094805503562162094c0b10cc2006402c80f101e602141e183c71e2e04a40bf87a9027a083442f906513d6062c196413d849227cc04a92ff1b1a245a094c059016203e478b83c31aa204a442c80188253020c042818701e2568441789ea81eb0fbc1e380b105f20f9407a858912c503d623a801e81ab0cdc0fa804a816303d40c7812901b602c433981b68163035402a80f5031e168c2d980db016238ac09e418f831e04a42bb959d03b6035409e41db81ea035402a84751b7e36e4245418f8252160a09acf0d04a23cc2094c3ed01eb3c5c09483c7003e04d406a812907860fcc0c789d124ce10e43d791970afa01542ed860f05c60f1c07a8057120a175c0ed93ed163a228c9ef87bf0fde4ca47b38ea304a240420edc465025203541f9813507861ebc0c791970bb6037c4538d1c831f04a406a83f3026a0f0c3d783c701ea1624a338ae5031e119402b85d703b62d745ad8a0f164e275c58b41db88ca0b8c45593ed163a0dc410387bf0ce60bd445189030c0207ec2de8fa6831f04a41e3801e826b04a41e3801f01ea34ec2328d1d08ca04a407a80d51e2e34ec5ae83f325060bd409a8b2114b6597c3938b10826b2d6c50789d7164d04a62d881db0252097c2d8805701ea076c09495470006063c06a85f10bee01542c482eb05c6223437685ad0cfa04d41f389031be6359c0e7904b0a5d076e2d880f500ae076c1738667031e17c42fb867312a2097c17182f50b5a015c58e88a30dda0f1c45593ed284e1f1441b9313013e0b3c6698337012a3d540c990d701320524930425f80ce0bea0edc4650bbe16b468e81f31c8d063e1f383c70b5216c42fb85f101aa03d469d81290cce1bb458b805700aa063c12f966703b60c4c22e967c84bf015c2ef84e483b73534376418f9a76177c2729667268e101c71b8398825316b42d8800301aa17c42fb80f500aa16242cf813505f6) (ReplayFast.packedGroup 6 0x340058209134e0fc404282d880772a6c5288a870c562a5a005c00d1b0e05fc1e083ef007618ec00588e71195002e01d866d02fe002c338862307820fbc00680b300f617f443b83390dea508c31587b10f66211435486c70d9207ea059c03b0c7619b4005867107de00340e7807ba8923a0201dc00b07de00341f8801900f600ec059891b01e20034114817f251e075a078cfab121d02ce03d803b001a00641e3859302fe0fbc089907880f704b444d403b86ea0ddc1e083c707de00341f8943d00761e7c078922511a900ee00694490032002c1ba83c707de00ec2c98d3b121e10e4328841708bd00eeb32800d289200640bf8007078e0fbc1f887d50cca08a433a8629231e118401d8b991a9a261a01dd4490522372c01192990cae075a005c37502fe0f1c1f7800d07e2002c338891b003218a48c781d725b6554403f9344801700341e3859302fe082c005803b00324cd46c384e911c900ee0bf800707820fa400680e305f601ecaf282e30166047401d828d2056083c1068db71d79083e821903d245a3ae2106c56b11864eba08ecf8d1f123a147c28f771f16026c38c40b38842107c46c407b82fe0bec16b80072a8a0f041e383ef001a0fc407188df091e2d74018807b1f123e3c7a8835d0136178c10180510a564a9c530877f0e6e1c7c38e80b32be2050408e86270c8101ee1468d4112661dbc82194171f69002e003954502fe0f041f483ef001a0fc40718e691dba3c0c128803500f6002caf28ee70a56096c17d8b5d05ae4a9c3bd876f20b216445a8420b9dee3da400383c101c6249c80141fb8572086462386810d8632520f8c62b0936322c8d48a9e836f31dc913847e82bf41148278f0712263e4a005cf01207a41044898f84800f002c00381b702fe0fc45ae83e907de29840af8b471d8a17045a9415f83ce057c52f400b836e002c1e083c7001a038c7658e6b1d123aec2899149126506de1e3800d1cfa0f1c0068eab000e002c06883f122a20f1c0db8f9704963eea068c51b07e20b64314866522a20034a2494d903e205fc98b80d107d6075a0dbc12d0faa19f400383f12092199433c854902fe0fa41f78a57036e2db4571827d18aa5ac424d85fd18ae4b3c62d41b787de295c0968549078e0fc48d38c9b2b122be4b4287fb193d01fea2482911b02195c15e92988017001c338800d078e39f4338800b07de19cc0bf890f16aa107ca53400b8ce64cd41e3800d1e8a3e44782904d1d8641440cd82510015001e1e38249036e4cd400386731e0a4134005819b1e89002e33983c70ce2414478280e31f224b6c79f4007878e05fc99a83e907de00341f880071daa39ac0ae8a99151e2a5c3968a86800f4cd400683c70ce2092407180071d923a242b491491e7d001e99a800d078e397412483c1000e0f1c99a8f32800f01fc003800b0136411c0cd86ce80ff038c0ae807f0e521ccc05a80b303362d220dbc00d0031061e4f0805a827f3dbc81490250af63cca067c0cf21a22daa089c00d05cd0446343966481e715ac294835b0a062084029835b0f961c3c1fc89412be103c68aa962f0a36061a077c1cf24a2126454a84671eb9029602d8336810b19c400c4083818645a2014c5872311003600680590051012e0018fcc8053020c232800d0096015c1a182f9244a000c17b8fcd07de0fa45cc8c01172e2434014914f1c7d020e02b800d0096020c042824901e203cc1a183f101c6000c3b082f705223f3415183e9122e2df4a2e86771c5e08ac3d2887f2436227202cc0030521003609f83e907de012c02b808501e203cc0bf8113001a11940db805920f6139c68780ef022208ac9874059827e03cc0788057010a0fa400681b7004a044c1a1804b00b236c40bf83c107de082c041824901c60dd47d695a1051e02944a3885f0b7e13a4182862108d1029637487470f5a25c2006c13f0782015c042820b0106044c02583e907de016412480f101e61e540fd843104e60034052962505ee221a0fdd07b216e4b42089c057009604fc1e083ef0416020c04280f101e60d0c0899065114a07ec106907b09ce489420a420d80ae016409f804b01e6082c078811320ca00343b0817f010602141a18375084256842438b6b08a507ee20c8450827f012c02b8083010a03c40798343027d06de4e489ee827f0fa402c820b079204fc05393f70d26122434b8d9d0a46339209fc3e90792029c9fb802d022625a2025c67300ae0834025882b041e021407880f301de07ec09f80031c1a09241f7820b036e3664225420f83f63482025c20d0416000c02b8083010a0d0c3b0848d0096083c18f937923da5682107c1fb027e015c10687610686123402580850106000c10582f901e203cc4548b6b005a044c217404b81e6015c17c800303f6563c8f6804b08a50836001820d29da083a106c057010a03c4079820d01de0be40fd83ef163e4694ae7836c841b015c106814f20ca086c1dd94930a4a024c00181fb027e09241a180e31f9a08bc4ae925d097508be7f88f6106163bba10dc00303f604fc1e4420d87de015c17c800303f604fc1f891411f9a2f8a0fdc6bb01e2015c042863b0c7218cc90581fb07d2015c042863b241605fc07c83c902ae0254106820b2b1e161c2f6420d93e6356c1df92fe83f7235c6ff413f827e015c04283c70a4241ec99a817f0542))))) (q (q (q (ReplayFast.packedGroup 6 0x38c1f9819d153106ce64d9455036606dc64f83b1276a1004a3541b7836606a464d81ed0df60d443dc881b242e036457c41b38352038c1f941a9800e28f20cecb9f19362be40ee8d6d0352072c0d08c9f0e7a43cc6088123033a05c4a6541a9817a06d40dc80c317ba176c0ee81cb193e35646088123225e06745ae875b05e61e742d58c3682b32be40ee849d02e61bd4a1180070f7228f43a180c51212437c0ac8888830f079c37a83510f722be440d921707ca326a0b2c6f5000e28f48f38165018a31fa0b2c1e70dea1a7c1a483510f721d7c57c86d707ca326c24f924b237e31220a6c1450c8a086430482de8287180c303821882831b0c5198df724f504b62218372823b07b492490de82270fc402a853d20ad044616b84f881e311944ce8c7d01a6111a073c1e903da27ea069c1850ade49fc0e091fa81a314a42958fb2819f00740a7839c81674f0c0b240a9858e3d5c9954085ab0e226a03fc00305c2016a03dc61d0d79017e289864e80b325cc148826f1b4900660a081430e39005e339866d2309004e0b881bc801b1654003c0070cc6001c0bf800d0ca6075a003c003000e0f2403d80030026003400b942f13c206a200bc01900b2003400b801302fe000c003829100b6033c2919679025a1f5202cc01900f6005c009817f000600341f885190522016c06783312cf2179402c825b0cda021486b40598026000c148817f002e13a400680cf00b659e41f882fb15ea2b741eb943e803301ec0598059014e179400c805f09de17940538003002653b4006817f0cda0bec03f853f0476435c141405f89de01ec006801319ca19c4141869b04b614fc57a4019801a006402c85e5014e02cc03d80030026003400b828502fe001c1f783f103ae034429d823b0a8a0a0c34d80a900be19541d2804520f2073c3528e7c81a3000c006817f0166075c277807b002653b403f405980b2004a059c07b0006004ca76800d287a005c0bf84ff0166184c48885e51e3102ce03d8003002653b427f800d287a005c0bf80070166438c2f28331197652ac0e884348167005c009828502fe000c003809109d22562054c67708b202161eb8de080f7000c0098007241e0a4200bc017002605fc31c863300f6000c00383c900260c8400b866303a61ac407c863b0dfa055c0bf83ef07e215fc1eb8de118ae2bc46048a911be231042418065036630c203dc7690966060408882fa80bf11840069448802f0fa400b402fa1862fea00bc0130656005c009832b005e05fc62b80910006001ca2a835308ca31dc3dc83c92a3e039a017c3ef01f2321c00bc00308de1bf400383e915263644011964113f1004e00980f9002e00bca2a8465002605fc001805f22aa363c33a903a80bf004c33181d3005e005c009863b172e188c1a987b121f21ed43cd83e907e216ec6048af1036e32245488bb70512478200bc01707de321a017c01301f2004c37e817f000640ec0bf863b18ad005e009863b0dfa05fc00182168027004c0bf83368027000c003800d285e034c1b28d8716d22e5a005c8cf0151001e005800700920d34006944907de002c1e383c1000e3eb423b93ad1a12138c1f489851ae60e6ca1790a08023004473a80311da5004601980391ccd001e00882850016119400383c707de05fc33980131692417c4c386a51a9a51cc8b54013801619cc33b801102fe0f1c00680d3050a50bc2da40118026002c339800d02fe0044005846507de19e417d88691a39004600b8011001611941f7800d02fe19cc00c9344802f005c00540119586002c00880178cf2002c00383c1001a038c17386731146089c43582391de5004600694d904ba0f041f78011002e004c96b86c31669005e006943d078246a4606401180220c9c009800b08ca0fbc9d8401187820f1c07180110dd1004e005800d0ce60062008c479001a536400583ef1766109400c84792b1a112424d8aba801700341f8800b002e0044096851b0ce200648c786750026512429b401382fe0fbc0088671001a00640688a57001615241f8847f1912170c04585fd1e7231a2008c00b002e05fc00383c1078e0fa4006807b0022004c0178049010a02cc17d81130cda198c0bf80e300be3a6434f86b10c36074c32d94e51dd603c202fc66307e2017a089c0b302fe0bec042866300f601241e383e9001a0fc4089805fa9b2096c148943f15ea0c3402f411387de002c03d808502fe19b4331804900220f041f48e990d62007c32d8543090502ce042807b06f2002c0bf83c707d200341f880b3022619b40c3854c82270a14042807b005e002c00383c107d20fbc00680e30d3e055c6f98cb7090603c6aa280f12126210442187370ef24ebc7348edd09ba3c0a059c00b01662e5a078c20f1f1102ce03d8049001605fc1e083c707de003474c80f9287a2d240d58a87152e07c4528408580f601240bf83c7244a51cc74c817f001a075c03d8049078e4894a3980190026002c1e083e907de0a14a1e94d900b604bc85e8495010a19241e28bb31ed502161e083c707de0034071943d092a2ecc374407b801641ec27384e3001a482c00c817f07820fa41f7847f052601ecaf2824113d24a3c9128d8f292a2c7a03dc00d0016482c00c817f07820f1c1f7922528e601ec8e68b1e80f705fc00583ef001a05341b68e86802f005c275907a8017) (ReplayFast.packedGroup 6 0xef2160c00707990af600382da854f001c9e741f9800e07e2151c055148d0a3e0038a00850f01545a7428380aa35da075c00701d50a0602a93da84fb0154910427380aa25e2137c05517fd091602a8e5a8483001c6b4423d80aa535a11dc055205d08e60039278846f01544b24235800e2602117c05509f508a602a8894844f001c1b1421b80aa52c210bc0072cbd083e02a9492841b01549c8420b80aa48e2104c0551c8907f60038a1283f7015483741f180aa41c20f4c00707e5077600381fc83b7001c4fe41d7800e28aa0e5c007144d00b602a802c836f001c50641b3800e28720d4c05509fd06760038a34832b001c5184187800e28fa0bfc007141d05ae00389fa82cf001c50d4165800e28e20a5c007144504f60038a368277001c520412d800e281a094c007145903d60038a2e80ab001c02a40138676004a078d32303b503be003921c8087010c352812c81c700ec06c40d781ae19c41f88055000619cc7e740d7800604ec1f8805500064e3486040bb838e3f1c16990f681630fb405840b3800e283c5588b5b03962c5a058c0b3017600ec00382f5168e28c462e80cd150e01dc07c8c610de6249462c83e718aa38b486f84650e82427c6f98c57103242cc05884c681670bd400380bb095628c401d8b47150e01dc06b90df0165035e05d8a8715c631740038a3100762d1c39f873d0e821d4c8798819242e31843298bfb02ce27b423285fd18b652dc62b40bb8076001c1a480bb01c607e41f68b5b14762a5c03b80d70e821edc1a540e3817600ec00383ed16b628ec54b807707ce31f4062895701f2327206bd0df07ce31f205dd45508ca02ec00381288177001c37d80ef0076494424c80bb152a2d6451c807707ce275463d40bba8aa119400386fb01de494424c813d097a00ec2ef83e701ea02ec07880e3121d02ee003805528aa119432986fb01de494424c8705027a12f401d80030bbe0f9c07a82ed01e203144ea80e325de4f3ca5d90570cf6035ca498a730b9a08ec05d90d726f6222a078c0f118ed04f600386fb01de18ac01d8a05197a27541c340ef81de28fa071c0e300aa2754928862b029232f406993ce8253000c02a81291f9d03be01d8b5f07ce320406292ef153503360f28a8681670f9c62a40b182d63e7a01dc3ed027a0be400188d107ce059405880b305ee00ec1f88903067e177c4da800324a228ec0668c7d193a30d454b89570b921bd41a7814500e6479c3da87b90f621ecc816879d0fd606f487c88450446053491591eb02da025c14b83a10ae60df41e485dd06ea07ec47986c7192a425c0bb84f081670fb417c91a5007702c40b285610e0a177c4da82f900060fc417b890301de0db41a587b50ea60cdc01d92fd0b4237f42e594b12926052c33d846528aa02ca077c17f07e20be448182f7016205941f3813d06961ee40c380ef27a5061e3f58c7d192a30d454b922b028a0912077c0b10bbe26d40b2817f0ac21c141f3800328aa1194077960d229e15020bfc2ed016205942b083e7027a000c0bf8c8706a651543dc846509061facb06840b10a251dc63b93e1079105fe23c819307e2177c17c890305ee02c40b2856107ce04f400188d10492035c64e8a3b17c231f461a8a9709461bd44ab91e7069e0514407880700621ee43d893690e721c5487c809701721344913828b2049035e1a994550f72119407887eb24560e848e683c926e2107c91240b182ca158438283e70bbe26d417c800318aa31740588ae301ae3e7c62b82ed297637f4a0794931ee9035e1f882f9146207b41f38c5518c2485409e88130fc648ac1d090f9244e030c3d186f301ae02c45718bfb02fe2e3414592d523a2316c33e91cc82ff0be42b080032b32473417b831f18b630b494a8c3c81630fc42ef82f9146207b409e85c9018631844c7898b11a6485c95881cb093e02c404d8813102a206405690f921e61d0491390df0ae6166c41c8bfa82cb0be407c8165000618eca5f95cb0a61059617c80f902ca03e42ef89b505f215840018fcf08ca277a0b2c00311a21c143fc86330c720e3428095cb0dca0cb209ec5df0006234409e8bdf07da2f6c0b2815997b211bc5ea413d8bbe036400188d1136a0be45e686f507e2288c0f583510f72206c53983ed17b604f490b816508ca119c0ac8aca82cb036400188d102fe2b2c24d816482ff036400188d101f22f7c24c816585f249445e6415997ae2f540698bd881eb119406c83f1136a28d42f480d31471036606c8c8881c30bd417c80e081b305fc51e80d901ea0564ac481651ada3be20b2c0f515f205940ac8c9b064e0c6464f8c490eb230420bfc17f02c903d607a816582ca03e40ac8c9b18be0364ac4925082cb056464d8c5f01b2325c64f849924a1056623a906d01b2325c6dc8a9918be059464f8159030e31fa0b2c4751b7226d431d83e501b63d3400184d50b26352c346868b0b7e37cca5682fa81b3036464f81478d1e000c26a40d9835206740d98c5f0dea568c3dc874306722be40ef80d907ca31fc06283a7192226cc4db89b51532051c0b2942d037a4bbc86f80ab015a06fc0b8816f032a2d74037870f21c631243df882d0d8647bc26883c1076e52b481a41b3ab8603620ced06d01b306a407183f3033a327c0d48c9b136626dc06c91bf15f202c4624419d8366317c19383290352)) (q (ReplayFast.packedGroup 6 0x404c81085ff1dfa0f042f39009109e026c23d804103d20f2c1d4804d0fba32540b287f303da03941fd83ff087e04040de404d848a0624248818d046e03740e4954e8083146c0049615202640848c1901b0782402423d83e503764b947ff8463037e10ec2488c8c807f3864081847d0edd002600490251ede000433890291fe200fc7558f3325b23bf402086790355010685287c90e9e4b641698079015e580a004c0011b9e00fc7f88f331d5659a43e48779001240a4b048f6e801300fc2a48e7d1ede00046e7803f1fe23cccb3487c90ef23aac0199303103a0d7c30a8001007e3aac77e822d007635147d740019e6600fc75580331ede00148128a031cfa02cc00082d306be039c814861502ae406c4c19013171244fc07d8fff00121b3c02680511f5e0b8c207916706262bd2004cf3300824082000c0b3007e3dbc0028e7d204a3ccc7558033103a1ddc3a6872b0012406c000923e8013035c01f8f6f000a39f47998eab0066409440e8775106e02cc1358fff007e3aac7998005204a0024089901a816700fc7998eab02ba406c07380b28227001450190251e6600fc75580330c5a404c482955d1f5d039e7b78f3305a6035a059cf33007e3aac0ae901b20423bf40cd8f6f000a39f45018e3b2026106405940d78ce640a2059c03f1cfa3dbc5018eab1e663d0c1538fe1116e096a002cf33007e3aac002815d0cf2406a002d021004e3ccc338902905a6146c01f8eab0f3e3ebc12589450eee1d34002804183363bf201fc03f0ec23ebc02b80412036096412480b301de3ffc09f824124b6542480982d70aad00fe7998f6f007e015c12c9025016603bc7ff824906be5242059c05704b2092406b813e80830d0c02b82491e6640947b7803f00821f243bc80e7103a25141af80b3205101067998f6f007e409402b8249008203bc9928fff20520b4ca4840d79ede3fc46b2930306be02ce30a8241045a0b22020cff11e66010485290290cde40946e78370816316747d7403b8a5600c492e8ff08037006c45c8280804f009c05882f501ae00ec1f685df04be07cc05940278162044c38282f501ae00ec1f68325004e0d341a48b550b96086c4dc4113816207e418c870507ce00ec2ae85590cf20f7c1aa866505ea000c2f98291022614f430b815283f302c433282f501ae00ec2ef825f03e60cd42f9822e83c3004447a40b1807602c417d40c1818203b20ebc62f213d02de54081d700ee2cea051c0b70271018e051806283b71a94688416d80ae3a9a0a1c03100de3cf200cc2bb04ae4e7c00c877e8277030c0b8816f0b3501f62b68099006201f43898725210e208415b8266825b0a1479e4129802240ea08fc0111809022607c800300221bf40e58ad3181e022435e868f181903d60f482eb20d248ca044c0af065d007e039886280231ac457a863b028618ec1b180f9003e07e431c863304121bf40ab8181071a32245ea86e306ca1be41a887b121f20044096813b03b64654913822304ba19cc26781bf0382575417880f500ca04a2008c63b06c603e400f81f9012218e43198003071a06041b38bd519121be41a887b121f216ec4308223222a030c3dc87430d3e036c8898b730f7a56bc281806d049e42fc1e483e10021007e31c863304121ac4044863b06c606041c68c8917aa16ec1b280f90c461a7c52b8c870dee05b400f835122262dcc09687b90f62140c06193050e8643e40768565052d007e37b849b237a46b48f287b90f62140c3f590f903c20b8409d922b244e0e8408f8285003d07868de87b121f21ee43a187b50f3646b406193052b5e1ef4430819b0ae20b520b6c63b02870d8c62b40898c760d8c62b83670c7618cc31c8181071a32245ea820901f207848de87b90f621d7c87c80890276489c12e8235033e457c0ab816d2baa03d2044c3670c7618cc31c838d19120d8c0c091bd0f721d7c5ea8bcf041216ec1b28623011243ac0578ba3064231348638a9c811346f43d890f9222a081443080c303c21ee43af88390fd61d0c3dd86f91382594c86f91af1b8646b41c2856d015a02ac1ae80890836166c32186850562050c30643678c7603e457843658c7630221b1c0d7001d0d8629084250c7d0d6eb4b81e8857b015c15e435788e201520ddcb29037503360f580cc816f005405b434f838212ba1a6c0030bf10d260018dfc8113080c04443478cc614d2093c039024d0a261448d2484d7094413540d1a0da18d431e80f926e249dc57a838d01a10d0677684091df10cee0f483c10f1e0f8a0d0c3d303410cbe0b9849b19b907c60e483b503e109161d8824486532714ae043239dae3db47b093331ec502ce0598b5e8273008409c43138bb653720a0d58f0281034610481e88023210441d87c70e2a154c29480d100220dc2112cd3b044a0c4c80c8d3f1f510c4e69d831119da14ac746815d1e35098613085168617184434c81a8858b0b0c162801d2765009e0018dfd004e16ba177c2412a11087e19f80c3043d06b654d8b5f00ee061a0ccc367080a0662073ca030359034e2068ff080ab01540694007800e039a03fc05500fd0bae0038b0c8347001c0d142e580aa33c2031c00700c506460038190826f001c09b4121800e0482007c007001d0176003805c816f015405b42e1800e18c216fc0070ae90b6e02a84ac85b301542e742c780aa) (q (ReplayFast.packedGroup 6 0x19c42158029003608e42eb804300d734ec98184bb16323e8a021c5d71a7612ec7a594451ec100ae00d82390ce2000c21580290bae002483583730f7e1f24388877900563bc47b18e9f05a23ff2015c67308562894338842300d600ac25d901100863db2035c6730856289421186711cfe3a8c214804390ca34eca108b1c805758acaaa8f66803700a4021842b0ce6000c03f801b144a009c2118b9903d2300422d83d523d9006e03f8043026604c4001831f064a0a4494381a5034e198c01582fb003601ac137402b804e37440218663084610ac339800305ee00ac6f3835b08b500ae106802a80ff41b4021d3350ce64bc40018029144a009c24181e9172e5a5c0514029804e19cc00182851f9a00a40d380432672174c9528af525ca09fc2ed81e88087000c0148fcd0ce64b6c338942b016210ac211804300d7029c8f64043a20e257413d87c10e2a1efc3f781311692069c0d28fcd045209bc8a480c900d60c02014c003005208e48a440298cc600a4142804306aa442c048402980063f3433992db0ce250ac0588285020a2dbcb208091220e2d24211940d0d2e1efc3e087ef0e2a01ac7b38f5f06021e240148f6480d70a1434b80090a060a341288eed1dea337c3c48ef100523bca021c003050a3f3445290af03a6137c19b402580861f6c0128efa808719cc07d806b0ce2010c77d402581f619cc035804301de0092035c521000600241bd8ed70f0e14042878eed059a19c44a8874a8087000c2a4806b009a0ddc1e0841f0086198c17c82f50f5e34ec3ca890f08be37d415081f080870134001866d0cc60b64021845300fe1bb4148967900222daa021c027009a000c20f83c1266a0b6433183770a421e3c98c80bb012a060c1a3833b15ea42341da885706160c2402182e481770a4418f80d080d70ddc20f93350a4236e406d83e501aa4bc4013829109d20cc45b5812f014a252c18682a325ca07040e184cd022e0b6c437806b005902a6169800480c73ab43528ea6809717fc2b593bf19f9011607c80450e0224b4001903a808b011400180f908a61bf417a807b04550116022842708420ddc00191551b2203e4054831d0e06376c35e868d0f06012cb20823b17323dfa022c00301f2018c21a842d08a603e4b2080030cf208e48aa8d91063a1c0c26f8009006a376c76b8e1b11c601143518f54815303e4001845280c7018c0a380a927a208aa054c471086d018e20e8003079236440a380f900c6114c17a82f900ce2a2c4714063821603e49e890b3118a22dc30f812b063a0a941ea81dd00c60752034c3b10099001603480050152307c45140a9800600247b880a91fe501a60028ff31ee201a41248003001202a62608efe80d319e40018f71045600140548ead20be01a2054cff309723ec496e87bf0e2202ec0138629105602a205dd01d200258cc21b8413202901a6002901d1ee208ac86c8ff31e6a01b40ae956326061f1405d87ff00d222dc800912b202900160698f7100060014020c0271ee21f6c48d83c1038e010477f40d3800600247b88f351dfe408c0cd80d71146034a06bceff2046066c00180091ee2307c069c30f0782402a046d0a7011902ce0e38e0b06e221e43e284db23e5023617182c48087010c2a3404d804e07a2021c027072607a201dc4d7217100de02e8003006b002401a803b0c4600dc0268e63010e242c7778ef900864c0c774824b0b3a3b92026c03b006a00dc16780090a1e19e4026890b163a2cf40c9853300f30f047eb404d8cf200ec01a8037059e01341248d3b163a0b8c2ce82fb0522019a026c035007619e40048d410ee21c543b9883d0a1e13047f78315137a219a01dc009007619cc0268679008901368c188a307820106805803f9226408a01dc035094a00242878e631dfe19bc4a890590eee1f1ca04836f1ddd00d601a867320bd00d60048035158a4524146803b1dda38643ba8837068100ee0048987050a242c116859d1dde33540888ee4806b0024146866f2306417c01a8079010d00de00484a5006a460c08c83c1006e1a949ae8cf71de500de28584a504421dbc3e582011d4e0b9c80f90051df20c3c499891d0ad632849d4809b03be470c0b9819f0eae1f8c40080f31b8500d600480371fda1a9474e80351dde441c22a91c2806f169c004850b06e236541e487c5050a0a344c3883722660c141a04009806e3aac02e8008806f3bf401b8f6f006a01b473e9025007600fc26e962b163202343b78fff1f5e135c3e583c120121974af2403f806e40940209029001200ec0248efd1ede01b473e8fcd0fa6404c1e09009204211ec01f8fe10b3a493c130825b16b10106020803b806e01b473e8ff101a63f34026902900763ebc05980d701ba408206bc30d01ad037600480b11fc23f341428f6f0282487c9889009042a404a06bc29d15e902ce01b806d1cfa034c7e6828528f900ee77e803700da39f401d9024816308b4a0f404d9ede3fc496e87c10e2a00dc0368e7d01a63f348fa90250012115c45680b080834cd4004403780823fc401b86711ede40a496e87c90ef2013403c8fe108ae4dac124819080f33f34142822d012a0bd466a404d804e01047f88f6f25ba1f243bc86710a2a40a44e793930362092422b8faf11921e7a020c0270012460c80d851b009215240368ddf01b24cd496496152052) (ReplayFast.packedGroup 6 0x38417c83250632303c06c91871026200440c81ed01d62b440788ad5053e0e841d891d515b103c63a0828f21bd03ae17c80e10632303c06c918710321d044098801052603ac59680f117e603144ba8a7681e30a7c1d083b123922fda075d187102a211487988130f4607b437b868324961aac37592ed212e448ca0082b51c461e1201cc58b0b1e461c40a884521e6204c40087e319f6360c3409521239200e408d80ab224618b42ff88550f961fbc410870f274a0ff41c18dc281cb0fd421840c186562b4a038c071018103860138b7c81b700443fc40af89221f4c1e44099a70a472204bc5c30f7a24c41278860812310042b781c909210226ae181048103020415e8249004e03dc040809101b603c2040c01101b6020423a8f4c8103036c0408003011102061f280db0e0203dc04085b72c822a4a040c00301ee0202044c70113fe364421a861702a101f62e1849f27c5019e1eb9236804b009477a40278006002401380650b220362013c00301f20a140448465012e026400180270d221352013c02701f20a14196402780060c74044846500fa0a140089473257e038417a82f900ce15240c881b7004e2cdc0928b248133000c07c82850dfa0044007903a812f1c046dc81288113000c04480f9050a0044040408980fa0222040c70109f901f607c828500220114991828500da000c880406d81f2006c022809080cb2a6c00fc01f1742025c630800b193a061c06c808115f602bcb2983e51901007e036818701b2025c63091750f6e212c3dc87430df20bdc61c814501322f7c95a806501ca32043de942526120f3c00f406580da0bdc61c809718c2304c0058c9d0e0e01f42328065230a2bea072c00b07ca327204cc06d05ee30e40a28c13012e31840058c9d030e036409b8afb079e01946409263189501b65af809718c2002c64e818701b2304c0368410812f01f4232800b1b723272040c00b026e3272036c12300d901f604b8c4b00fa020404c800b193a061c09b8afb0632129c5d040999826000c0058c9d026e2bec11c8319024644045d04097810224ac040807d030e079417a8c390eaa304c17e807d0016327461c82af29c6324c23981e31d61020603e818701b2318437c813e80fb051c63081ad1826036437c800b193a0bdc61c8145296601b609b8afa8017002c0a38a9b01b21bdc0c3806d08ca01f2036ca9b01b21bdc0c3806d00fb0ca40dc91fc80db2a6c0d7865100161c2425e818701b20be45af82f5187224845ef806d009a019c14f811107ae037c8f183b10c1649dc376406d95362d7c06c818700160bd461c892117be12f4009d1970099002e0098c6115365154232800b1915004e0098ba118c20ce454d818701b207b425e81ad25ce49441a994550f721ec423281af1916056c3a1807d17be020405780e515f6095c1ab8c9902fa120462591cb19020444118919700da09d41374081802603640c381ed153631845d083530f721d0c03e8bdf097a04440c381ed00262a6c06c8c6128aa0d4c3dc8743248232040d68c1317420bdc61c807d17be1ed43ce815b1916088c11982dd232e0ab4150808680fb486495a828b2269004e6308a9b28aa1194645800b1826061c63094551536056c0ae806f00e60d4c3dc87430f62013c03e8c4b067207b425e89bf1376004c04080eb036a0bdc3918c38810307b40728257012e05d409640138ebe05c407e801280fb0a1463083391536036437b818703da12f44df89bb06a651543dc87b10f6e1d0c87c884b02022f7c2e180c30f7a24c495a88e9261200c40ad85030ada026412b813b062d013ea2a8c8b08ca2a6c0d6800a805b1bdcb31881910961d0440987a321f2207c0b9849b03da0cfc2e180c3043e0a6488a88e90106484498493e3009e14ac04c80ad0a06006403e400b82a6053c06c86f7097a061c0f2800324a20d4c07492d3023a1ed40dc80c319021d4c5ef81610232066c57d931901021964a5e8391001610dc1e483b3041d002e1ba83770352082c01683b304f2002a023c0030222465c3b088b705424524023406d993a001c0c389bb009a0f2c0018009035a01dc039806f05f20bdc6308c39067a49441a99455028a1ed43d88c8b02ba1e74036910507823b4479480e5049a4ea412b87dd02de05dc3c8406d828a01b41b484370ce208941888223089e4d920a9c0d90dee06bc6499455124a31840a3c2f9035905062818073062d04fe0f383510f6a1d4c0b492d2826f03e48368c8a825f00dc7b6412b80063f3400d8091066e01145be41219cde3a9c73f81db1cc503d67b5804d0796000c0048ef9169235043b787cb275240141e08314804f009c07a4117804e0cea089c02706b5036601380d881c3009c070400b804e002a042c0270109044601382ea8217009c0d14105804e04da007c027001d040e0138c888203009c09040fb804e2d72079c02705bd039e0138b9e81bb009c16040d7804e09c2069c02720910346013891a8193009c3cf40bb804e18a2058c027119d028e013916280ff009cac34043804e2baa015c027151900a60138c748037006c048842b008637ec2eb802b284219c40018f81084600a4339800900fe0924831407f862a12ec79d80a31ece3d847af827b02061efc23e87ef1eca01fc99440a3a60641643b787ef1fd23f5448993291fce01fe21c88be8087)))) (q (q (ReplayFast.packedGroup 6 0x57947a5403b9cfe00248be8db11ec20dac03287bf01021c44089804d23723d8a01ac12f0057000c8c18009008619bc013804d07960d0c023802b006a175c7b18e7f1ec23dc402993df0076515a023c0090cde00dc8be4043801219bc040803722fa019201cc06f27d100be28586a52101008e06c8023005e04f4233816a805f008c0ce8465005207bc0b580f921fe013c3dc881b00aa4ba40b24023805200bc0118465097a1bec01c80e925a602f417d8155251e427c02b839700860c7c77181d72bca151461980468087006402b8003004e087458b8113116e034c8a540398052494425e805501f20522011c465005e009c25e8b99005203e40e782fb121e45d49288499013a000c0118119026204cc0d381a5082203cc0ec81fb152a0ee40574023863e0bec329802924a203e402b84bd0326009c3c78023029201dca5d82ed016e29cc1ba818103520aa42a28116804712f400186fb01d24b4c08e80bf009a00e421b83c90c6a19b41d980b7088a008c03384ca80730f0472e80b90e5e1f2c1d48ea0805f00a423284bd0df6009c2418057172e0a9c96980bd05f60cac84f928f02aa006418f8397216600ac4c18e708057000c089402998ae00a40ca802b00962d1c02b8cb51f3e3a9a014c02908ca00bc93482fa805f00a402585fc805700ac07c8029015a009c5c684650642315c06c80110dee2b8c61e86270d12046407284848053012c01480f914ae02b401c8ae30936130c0b9881521e600bc0cf4039805200ae001811f18b500a60568b47011e01c40ca802915ce31bc544807702c60062014c039005202b4051804b00e2295c0478aed098a010c40a90f30056098c00c4039832a02b4051804b00e2295c0478aed098a20643a0881310022d1c908807500720df40488ae3179a026462a4091818a25d4543403980e202b40478aed032a00e45a38a8700ae01dc75b4039968e02b4025807114ae0654051808f15da131440987e31b86484401c8091139a31549418bcc81232d1c056804b00e2295c0ca80a3011e2bb426288130fc6370c03a9211100231545718bcd2a420fd4831928280eb002c056403998d6023c62d807115c602b4051804b00e2295c0478aed098a204c40091c906ba065440a90f302062a444ca826300722ee2038c04b0326023c05680a3168e009c0ca80d91316263c0668b8d00163e7c62d95c10d02204c40c92110f461d045e68071009a176c06f809100ea004c8f1825d060630f2048c19501b232d46704075836a05ec0bb832900ea3cf2047cb47011e0244571804b01820614088804d01ba474c482839e818302b40ca81ed0146132440c874101da030c5e64091832a01940258227015a028c26488190e8203b40618069009a028c11384c910261e8c5e685db01ba315c8df8091187a499c34182aa816f000c07b40ad98ba012e0258b47011f32d40ca404b80962b8c8368c568097036404080650de20654066898b00960d64047850d0b1605b424e8c5b18ae0dac1f283a70f7e315462c85c121be466c1bf873b10421f8c32191af05720e843618c3c811f020403286f1032a033404783e518a9012e02b804b016e07d40178e6e809702b402b80c125920f041e39335084200247538e631d5a3a840318ea30a16012a056c0ad01824cd424540c180ae3a7205bd2e5015b11d462b40ab836a05d40bc81a102860ca2041c15f20a501f631293bc80b7009c12f8b16805b1d6400cc019005a02245fd402d80b600b4603405b81b21be40e585c127ce29ec4a4894d00b600640408c1301b21be40e595a300df03142e086f903d60ce43dc87b10f6e1d0c3f5884b21be0f44ae4806f0a52163c2c588230aa619fc41682190e22190c1c5405b805a03640e582490df2301c0c889d4805b0f9400c401f8c0a21ea00cc1cb1812006400f80e101b2009c6078003065603ac5698bbb129a25240164019981e00645fd80f1003e01f402d8ac680fb036400c8bfb22ea1edc42587b90e86303c37b92b5013a23a43de930912620504540405b803e00645fd8c0f24a251546048bc514de12642338bc106ae2efa00cc05b0032019202dc32701c1006617c8c0f03da036437b8027000600242c580b7067e170c06180c100b6127c90b807d1c2a020c409881f242202b405590f911e223b409d88610032297202dc0d9016e170c17c8c0f0dee2abc02d8793109e218408785ea81830c9407040b7803e038405b8325158d02de17c8c0f093e007c5928a6f00ee05b202dcc0f1036485c569401f81c202dc02d8325003e303c24f8ad2803f016c0708327016e0c9400f858080b7303c02d80c101f2424405b40c180b6000c08f405b8006038402d80c1016e53fc60494bb01c2000c16388d706ea03de03483c881e357b400540c197f602dc607800318120304af6849b001603ae2378c0c8183038406080eb29fe02da075cad317f630241ab8c0f032229ec95c8c0a816f303c07882f501c202dc0758bef064e303c078d1b117f503ae60780d9230e02dc075881f0f760be44ec8bfa81d7207c3dd88190e82303c0f680e101b22cac53a807712ea43fc86f80bd17f62fac18c83250bb62f9c84696ab159d02de607876301c20be40758327181e03648c388190e8207b40788c17016e437a078c0d901c20c645fc8c0f230e204c400829f074247541d88c2481d7) (q (ReplayFast.packedGroup 6 0x8f421888731876175402e89cb24a1017600e800304923cb416983c10105011e013801d002a00ec00182491cba00d43b790870032096c17180470097025401c82fd001202a478e93a31da1011e171840f00060164148829d08b1010e008836080730c1466a40378186031c05a401d840200740158027006e1e0494890d5060a010c8cb804701f20c6c18f805b085a039c1248a6b123e06cc5d18b8f175a00e487f4043803a00dc94890d50f02009c015800b008e03e418d831f085a2e3c0738bad03664f74021809d190d011e01b804b008e016a02ad06709de4a4412382bf00c1012e00e8047006e4a4418282f90255011e0e8801c806f0074001801b0a2a0b8c01b80270076002400b8e651f56071c35280b2806f00ec00e80471cca03e40c98249004e0064001801b05e6145482c8775106e00dc00493f1062a4c0c878807d1f7e0a247774037803600ac0848037283204e2023c01d0032000c17981d100da13a200ec04b004e011c338803b033219b402795090c3a007467a806a809f0b8c00f404b808e19c402586150076096c2078d45060a19c401d825b0702007417188b7004e18543368af517123b645b08caf1afe4c8c9788012809719cc023c027003200ec86d8fc701524c0c09a8249003200ec0548fc721ee2324064404587ba409a01dc05d0075010600889828077010401d80450006307c00480471da23cbc4898b92808f496c0138019059a00947ec8fdd031601e2022c82b05dd00ee02080030032307c00480a91da20f0401d89131e5d0106020805d004e006460f930321f901061208c1f002e341402e8c1f004e071400c403b9e5240140ed900a805f000c046402386964f7408540078046002c06c801702d6030c003884721f2439417a8a82800f03640b5801700161bdc8738549000e12f401182f5005e1e4c3a180c301da00ec1e084b1009900ee06c816b0016005c00386f72422461c25e80032b8211940f083c900d20522017c0d902d6005c00586f721ce15242e1819710c1008e06c800b000e005c01491bb0f721ec43db874321f2212c011809702d500b62c590c88047002c00b80d90052001c8dd87b710961bdc0118223068a439a011c00b0052001c06c91bb0f6243e42e18861002e51544ed846508ce0d14a33834f13d2118409e401f9a76005e00f8089004e2c5c011801f002e2d6c0328ab1005a0c645a04023804e2c5c192801f94c2005c014801f02fe2d7c07d81e723761edc42583e511ee23ec0178b52803f005c83c8d1d00462d6a00bca610032005c07c802901f602040fe801f23761ee43af8ab10dfa000c06d89ed16b1007e0408b5a802f009c1938b168017005c59382f9179a007c001814b00762b2caf6800b2362126c0ac403b804e2ddc00f832b063e011200fc047007601040138bdb16ee0c7c00f4047959600ec0a58bdb03d646ec0208017127224f41f28a732b662f4c03791ac808301940408bda8063149c10c402f80de00ba00fc14b17961a0c37a802703d627643dc87b10f6e1d0c3f587a3109601042e089c12ca646bc01790df1b860ae449c893d0b16026c01880530a52007c1328f3d05fe03fc181401f8b1e1a0c27b801f257501160328045008e2f2c0a5804b005a2b22025d5ed159501160a5803b17aa011400c80471796438449b89352b82204c3d18193002e2c9c17b8bc714e202ac0fb4045802e2c9c02581ed008e0d5c00c82f7008a46c424c8bd880972f5c2338a72808f005c17c8b26808b2f1c5e48bd103fe4a5201dc01701c62c9a00bc249002e29cc59380770295005e01d80170e12015c00c8325164e0d5417a80451a7619c47e381d1013d011602b8019047e0b2c25a821c8077009c5bb401782962c9c00b807714e5005e01d8bdb01022f7c01481eb002e2b2ca1187b90e86437c020c3e517a5005e01d8bdb01022f7c02b80030012005c031403b81b22f54014814b007643840118aca807700a4315800324a2126c5ef846f17b100be2e087de802b000c00a802f000200ec04080270fb619c433c804100022e843528daf14d1010e6dc80030e0e4bc42da403b8006005401387db0ce200bc01d80010082085c090403b802a009c00186710a3609242ad800904e600ec07a40158ce2011c02286650cea000c00a82f7214e010c33c80d1066201649788110802b19e4017851b010a073400a8115020d011e00c802f0455011633a80450cf200bc19080190456020400190b300f6427c2188482808b00bc33c8f691e5a02a400c4043805e19c417c82f501760c1c00c402f8a3603240218027005e146cb0a92c923061f6c55b804500062e64aa883c10f2901169649183010236e4836833680874b248c180030522010c0408db920da0f945b58331014a59e406b87d48087000c28d802f05224cd4b0a804d2506010c05380b101425444143807f05ee4a42021c003052214f485e967904fa1f5201bc003214e44c2017c0430a364cd400180192c2a06ec941803704fa009c1e580d30faa0a44141937911c600240208087005e4a82021c037004e4b2499a80190006011400488e30077522402040378a724b24067851b2c2a06ec069867507b60cca01ac05f20b100ae015805d0036000c004803722fa3dc46d88035004e00ec48583c11dae3d7c7b282070c020d742b59081216a14141e5852b1ec6) (ReplayFast.packedGroup 5 0x136429487bf006a00bc3f79267120a10e42208016804314b4045400b8042096c023800a800f0a4c003400d801a45f2009c0130015019e006832280c700348d540618526510a02fcb6100150176203800a80b7478c0054059801a3db202ac00d1ac1013e0068f60809700347b44049801a3c32022c00d1ed5010e0068e7e807f00347b8403b801a3d5201bc00d1dad00d60068f4a805f00347b1402984d2002a011c00d1ec9007606f800a802f3d9c006c003001a005c013802f0036007401d8019042e027a00bc02f0032006c00b801d0076027c12880350052165c29d82910a7a008c1928355063235bc14d87a5019500a600e803b0941008e148825d005e006c00e8019010e005c108803b013e094401a80151c36084c1b887c3107a1f2439c824b0042009c0068029007e0c7c134802300161ec401b8294807f0034014801b003a00640438035002a386c0048027007e064c0d281a71d2a0bec1e480930cca07ec17893790536279201fc3310d3e0204269859914ae159c045402f802e00640218671003a00ec01f8b1d04a2157a00bc017001b00341248019005e006c013801d2606386a006c00d003200fe00e822b0ce245b2017c00d00320054017801b006b0074022402f802a003400c801d22d9003617c803b004e0064124801d001a00bc00d82b30036009c00c801d09ba1ddc3e3940d1c3500be00680270032092401a8027007606641fb87770f8e0074a0690fc801b006401782cf001a006c0018249003a002404383c1007e4a82017c019001a006c017801d0076027a023c00305220a6c21e882f0f4a029404081dc805f000c006801b0fa6009c26e8775106e00747f180090b4a4ef47ee400d8096092400c8047008600ec0138e5d07ee1dbc3bb87730f9620f402482cd0006009c28480091da20f04017800d1e51012600e803b00923a6a025c019008600ec2a4825b00060a440258233053a0ba2025c019008e012c166803b0032011c02180410a92096c2a480270076215c6bf404b8076007474d8027049200ec72e83f70eee012600e80271fb63bb47918fdd02ba049a01ad3030069011e01580190ce6010e00e822a806b007401d818e805f4cd402c401d803a0be401a801d803a0054017804f00b500be00e8015003f00bc00f4035803a005401d825b008e00d420782e3002a1854290804302ae0e0425b863e808f007400a803b04b60b8c02481090056167492794a300a900d600e80150076006412d82e3000609240138e5d006a1dbc84380470095016604080d4808f011c00e80150076006412d88b705c6000c02c8291214e09b46a282c309ce1864086845f119a))) (q (ReplayFast.packedGroup 4 0x2c02783c100460784022856b00ca1a840188822801705140058073007a03a2005d445089e4972003c001000600ac00c800905ee19cc115809500720bf401d80370ac6018c4314005a852002c01687be8003001400d80010ce20012000c001001a012c0248005050a015c021803302ba001c02780410782011400b80250316008a003c0050022000415e846d08d618d425e80070872013402f8013003a016c02e8af51a7a49da006c673000b00040018009050a001400a804f007e015c0144005800a00ac001800903c2003403240058032000c0048005050a012400f80150cf20d0c02791d719d23f1c005815d0d4a11b421b800f24a2315a00fc0190002007c1154001805e19c4000402f800600240008015050a013c01f82590053169c006800b90f2136c8b740018002092402c804b008e000c004850300320bdc005802f19be20b441987110e5600a40218053048648fc00b87d3009100a612980352c66005c86a87d324b608aa005c2f905ee0064023800101de096c030945324ce15143d0802905d2078c005822a808f09240338059000600240278249006e257488f94450f7e00d43e595e529a20f2c9d48022800300ac02480470006000417b80190ce619dc4a3800d00f60192023c05900560124124804f1156475c92e9669288a) (q (ReplayFast.packedGroup 2 0x15c0218001042d000e00080190492009c0018009000e0054338825504b2013c01f90d9006a010c2d38051270609dc000820306b21524073800500422e32003c001000e000c004802701ce2e340b380cd14d246ec3da87b10f3a0004013800301ce016448c8167122a140c2f085e300aa092417b8b85029a) (ReplayFast.packedGroup 0 0x20be40018001804e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35563 : (runProg 6 (evenMask 217) (s35563,get4 s35563 0) p35563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h42 h70 h76 h82 h88 h90 h92 h94 h100 h102 h104 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R (R Z7538 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4754 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2110,(R Z5538 u90 90),Z2110,Z2110⟩,⟨(R u49 Z2921 49),Z6534,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3927,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1074,(R (R Z4978 u76 76) u90 90),Z1074,Z1074⟩,⟨Z2304,(R (R Z5767 u36 36) u100 100),Z2304,Z2304⟩,⟨(R u63 Z3127 63),(R Z6751 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4242,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1470 u30 30),(R Z5172 u42 42),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2541,Z6028,Z2541,Z2541⟩,⟨(R u127 Z3293 127),(R Z7004 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4494,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1783,(R Z5336 u90 90),Z1783,Z1783⟩,⟨(R u113 Z2739 113),(R Z6232 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3506,(R Z7255 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3765,(R (R (R Z7562 u24 24) u88 88) u110 110),(R u65 Z27 65)⟩,⟨Z889,Z4795,Z889,Z889⟩,⟨Z2171,(R Z5577 u90 90),Z2171,Z2171⟩,⟨Z2961,Z6564,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z232 65),Z4026,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1174,(R (R Z5038 u42 42) u76 76),Z1174,Z1174⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5818 u42 42),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3185,(R (R Z6798 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨Z470,(R Z4288 u42 42),Z470,Z470⟩,⟨(R u94 Z1535 94),Z5204,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2575 113),(R Z6068 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3327,Z7081,Z3327,Z3327⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z4561 u36 36) u42 42) u100 100),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1871,(R (R Z5381 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2783,(R (R Z6296 u24 24) u88 88),Z2783,Z2783⟩,⟨Z3579,(R (R Z7307 u24 24) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R Z7787 u110 110),(R u1 Z44 1)⟩,⟨Z965,(R Z4876 u42 42),Z965,Z965⟩,⟨Z2197,(R (R (R Z5665 u36 36) u42 42) u100 100),Z2197,Z2197⟩,⟨Z3018,Z6619,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4096 u42 42) u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1280,Z5083,Z1280,Z1280⟩,⟨Z2467,Z5853,Z2467,Z2467⟩,⟨(R u63 Z3233 63),Z6875,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4348,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5248 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),Z6130,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,Z7136,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4588 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5426 u90 90),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2814 63),(R (R Z6363 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3633,(R (R Z7402 u24 24) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3856,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1037,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1037,Z1037⟩,⟨Z2240,(R (R Z5716 u36 36) u100 100),Z2240,Z2240⟩,⟨(R u124 Z3100 124),(R Z6716 u70 70),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z349,Z4170,Z349,Z349⟩,⟨(R Z1366 u28 28),(R Z5131 u42 42),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2524 49),Z5972,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3256 127),(R (R Z6915 u70 70) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4410 u90 90),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5292 u42 42),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2691 124),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3458,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z761 15),Z4680,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2015,Z5484,Z2015,Z2015⟩,⟨Z2860,(R (R Z6394 u24 24) u88 88),Z2860,Z2860⟩,⟨Z3670,(R (R Z7499 u24 24) u88 88),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3745,(R (R Z7544 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4764,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2116,(R (R (R (R Z5544 u36 36) u42 42) u90 90) u100 100),Z2116,Z2116⟩,⟨(R u49 Z2930 49),Z6539,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z3974 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1083,(R Z5007 u76 76),Z1083,Z1083⟩,⟨Z2338,(R (R (R Z5771 u36 36) u42 42) u100 100),Z2338,Z2338⟩,⟨(R u63 Z3140 63),(R Z6762 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4260 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1480 94),(R Z5177 u42 42),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2545 49),(R (R Z6036 u70 70) u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7034 u70 70),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4510,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1788 u36 36),Z5346,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,Z6244,Z2753,Z2753⟩,⟨Z3525,(R Z7267 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,(R (R Z7566 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z926,(R (R Z4819 u42 42) u90 90),Z926,Z926⟩,⟨Z2178,(R (R Z5588 u36 36) u100 100),Z2178,Z2178⟩,⟨(R (R Z2986 u42 42) u60 60),Z6572,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4054 u76 76),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1180 u88 88),(R Z5050 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2374 u38 38) u42 42),Z5824,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R Z3200 u30 30),(R (R Z6803 u24 24) u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z482 u42 42),Z4296,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u94 Z1542 94),Z5218,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2597 49),(R Z6080 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3353,(R (R Z7087 u24 24) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z4568 u36 36) u100 100),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R Z1893 u38 38),(R Z5398 u42 42),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2791 102),Z6312,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3594,(R (R Z7315 u24 24) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,Z7834,(R u65 Z70 65)⟩,⟨Z970,Z4890,Z970,Z970⟩,⟨Z2209,(R (R Z5669 u36 36) u100 100),Z2209,Z2209⟩,⟨(R u63 Z3037 63),(R Z6659 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4120 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1286 u90 90),Z5091,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2479 u40 40),Z5865,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3238 63),Z6881,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4381 u36 36) u90 90) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1606,Z5260,Z1606,Z1606⟩,⟨Z2647,Z6139,Z2647,Z2647⟩,⟨Z3413,Z7171,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z747 79),Z4634,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),Z5443,(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u63 Z2826 63),(R (R Z6371 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3641,(R (R (R Z7407 u24 24) u88 88) u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1051,(R (R (R Z4942 u36 36) u76 76) u100 100),Z1051,Z1051⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),(R Z5734 u42 42),(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,⟨(R u124 Z3108 124),(R Z6726 u70 70),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4190,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u92 Z1375 92),Z5144,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2528 113),(R (R Z5976 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z590 u28 28),(R (R Z4430 u36 36) u100 100),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1712,Z5299,Z1712,Z1712⟩,⟨(R u49 Z2705 49),(R Z6194 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3464,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z765 15),Z4706,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6399 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3684,(R (R Z7525 u24 24) u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R (R Z7554 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z878,(R Z4777 u42 42),Z878,Z878⟩,⟨Z2131,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2131,Z2131⟩,⟨(R u113 Z2943 113),Z6548,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z3994 u90 90),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R (R Z5014 u36 36) u42 42) u76 76) u100 100),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R Z2343 u110 110),(R (R Z5776 u36 36) u100 100),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3154 127),Z6774,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4268,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,Z5195,Z1490,Z1490⟩,⟨(R u49 Z2549 49),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3318,(R Z7043 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z669,(R (R Z4516 u36 36) u100 100),Z669,Z669⟩,⟨Z1809,Z5369,Z1809,Z1809⟩,⟨Z2768,Z6272,Z2768,Z2768⟩,⟨Z3540,(R Z7285 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3797,Z7631,(R u1 Z36 1)⟩,⟨Z949,(R (R Z4849 u36 36) u100 100),Z949,Z949⟩,⟨(R Z2185 u110 110),(R (R (R Z5610 u36 36) u42 42) u100 100),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z2991 u42 42) u60 60),Z6598,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨Z268,(R (R Z4066 u76 76) u90 90),Z268,Z268⟩,⟨Z1242,(R (R Z5063 u36 36) u100 100),Z1242,Z1242⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5839 u42 42),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3210 94),Z6813,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z492,Z4312,Z492,Z492⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2609 49),(R Z6091 u70 70),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3373,(R (R Z7092 u24 24) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4576 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1899 102),Z5408,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2795 102),Z6332,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3614,(R (R Z7319 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3832,Z7846,(R u1 Z91 1)⟩,⟨Z986,(R (R (R Z4911 u36 36) u76 76) u100 100),Z986,Z986⟩,⟨Z2219,(R Z5692 u42 42),Z2219,Z2219⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6676 u110 110),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4134 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1298,(R Z5103 u90 90),Z1298,Z1298⟩,⟨(R u49 Z2509 49),Z5922,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4390 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5267,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2670 u36 36),Z6152,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3432,(R Z7183 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z751 79),(R Z4652 u42 42),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2002 u40 40),Z5459,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2841 127),(R (R Z6382 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3647,Z7422,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z147,Z3879,Z147,Z147⟩,⟨Z1058,(R Z4955 u76 76),Z1058,Z1058⟩,⟨(R u124 Z2271 124),Z5747,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 (R u92 Z3112 92) 124),Z6735,(R u124 (R u92 Z3112 92) 124),(R u124 (R u92 Z3112 92) 124)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4199 u90 90),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1393,(R (R (R Z5150 u36 36) u42 42) u100 100),Z1393,Z1393⟩,⟨(R u113 Z2532 113),Z5992,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z6950 u24 24) u70 70) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4444 u42 42),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5307,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2717 49),(R Z6203 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3489,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z786 79),Z4719,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u104 Z2888 104),Z6416,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3701,(R (R Z7529 u24 24) u88 88),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R (R Z7558 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z885,Z4788,Z885,Z885⟩,⟨Z2164,(R (R Z5567 u42 42) u90 90),Z2164,Z2164⟩,⟨(R u113 Z2953 113),(R Z6556 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4010 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2351,(R (R Z5782 u36 36) u100 100),Z2351,Z2351⟩,⟨(R u127 Z3165 127),Z6791,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z459,(R (R Z4275 u36 36) u100 100),Z459,Z459⟩,⟨(R u94 Z1528 94),Z5200,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2569 113),(R Z6062 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3323,(R Z7051 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z686,Z4538,Z686,Z686⟩,⟨(R Z1813 u100 100),(R (R Z5376 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2778 u38 38),Z6288,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3561,(R Z7290 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,Z7767,(R u1 Z40 1)⟩,⟨Z960,(R (R Z4863 u36 36) u100 100),Z960,Z960⟩,⟨Z2189,(R (R Z5616 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u124 Z3002 124),Z6611,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R Z272 u38 38),(R (R (R Z4081 u36 36) u76 76) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1259,Z5069,Z1259,Z1259⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5846 u42 42),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3218 94),Z6858,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4329 u36 36) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5232 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z6112,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3380,Z7098,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4580 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1906 102),(R Z5420 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2801,Z6348,Z2801,Z2801⟩,⟨Z3618,(R Z7392 u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 Z1016 92),(R Z4920 u76 76),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2235,(R (R Z5711 u36 36) u100 100),Z2235,Z2235⟩,⟨(R u127 Z3061 127),Z6706,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4150 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1356,(R Z5110 u90 90),Z1356,Z1356⟩,⟨(R u49 Z2515 49),(R Z5956 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R (R Z6904 u70 70) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z567,(R Z4402 u90 90),Z567,Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5272 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2678 124),Z6164,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3452,(R Z7194 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z757 79),(R Z4658 u42 42),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2007 104),(R (R Z5468 u36 36) u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2850 127),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3663,(R (R Z7495 u24 24) u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3885,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1065,(R (R Z4968 u76 76) u90 90),Z1065,Z1065⟩,⟨Z2295,(R (R Z5762 u36 36) u100 100),Z2295,Z2295⟩,⟨(R u124 (R u92 Z3117 92) 124),Z6747,(R u124 (R u92 Z3117 92) 124),(R u124 (R u92 Z3117 92) 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4214 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u124 (R u92 Z1438 92) 124),(R (R Z5154 u36 36) u100 100),(R u124 (R u92 Z1438 92) 124),(R u124 (R u92 Z1438 92) 124)⟩,⟨(R u113 Z2536 113),Z6012,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3273 63),(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4474 u36 36) u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u102 Z1757 102),(R Z5320 u42 42),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2731 113),(R (R Z6219 u82 82) u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,(R Z7224 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z793 79),(R Z4740 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2099,(R Z5531 u90 90),Z2099,Z2099⟩,⟨(R Z2907 u88 88),(R Z6435 u110 110),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3716,(R (R Z7534 u24 24) u88 88),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R (R Z7541 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4757,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2112,(R Z5539 u90 90),Z2112,Z2112⟩,⟨(R u49 Z2926 49),Z6535,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z173,Z3931,Z173,Z173⟩,⟨Z1075,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1075,Z1075⟩,⟨Z2317,(R (R (R Z5768 u36 36) u42 42) u100 100),Z2317,Z2317⟩,⟨(R u63 Z3128 63),(R Z6754 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4250,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1471 u30 30),(R Z5173 u42 42),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2542 49),(R Z6031 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3294 127),(R Z7028 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4498,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1785,(R Z5337 u90 90),Z1785,Z1785⟩,⟨(R u113 Z2743 113),Z6236,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3517,(R Z7256 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3767,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u65 Z28 65)⟩,⟨Z917,(R (R Z4803 u36 36) u100 100),Z917,Z917⟩,⟨Z2172,(R Z5578 u90 90),Z2172,Z2172⟩,⟨Z2965,Z6566,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z233 65),Z4030,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),(R (R Z5041 u42 42) u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5819 u42 42),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3189,(R (R Z6800 u24 24) u88 88),Z3189,Z3189⟩⟩,⟨⟨Z471,Z4290,Z471,Z471⟩,⟨(R u94 Z1536 94),Z5205,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2593 u82 82),(R Z6071 u70 70),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3328,(R (R Z7082 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z697 u30 30),(R (R (R Z4562 u36 36) u42 42) u100 100),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1885,(R Z5390 u42 42),Z1885,Z1885⟩,⟨(R u102 Z2787 102),Z6300,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3589,(R (R Z7310 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,Z7809,(R u1 Z45 1)⟩,⟨Z966,(R Z4884 u42 42),Z966,Z966⟩,⟨Z2198,(R (R Z5666 u36 36) u100 100),Z2198,Z2198⟩,⟨(R u63 Z3030 63),Z6624,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4108 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1282 u90 90),Z5084,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2476 u40 40),Z5857,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3234 63),Z6876,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4356,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5251 u42 42),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6131,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,Z7144,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z744 79),Z4626,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5427 u90 90),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2815 63),(R (R Z6364 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3635,(R (R Z7403 u24 24) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1038,(R (R Z4930 u42 42) u76 76),Z1038,Z1038⟩,⟨Z2241,Z5727,Z2241,Z2241⟩,⟨(R u124 (R u92 Z3101 92) 124),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u124 (R u92 Z3101 92) 124),(R u124 (R u92 Z3101 92) 124)⟩⟩,⟨⟨Z353,Z4172,Z353,Z353⟩,⟨(R u92 Z1369 92),(R (R Z5138 u36 36) u100 100),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2525 113),(R (R Z5973 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R (R Z6916 u70 70) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z587,(R Z4412 u90 90),Z587,Z587⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5293 u42 42),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2696 u100 100),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3460,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z762 15),Z4691,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2029,(R Z5489 u42 42),Z2029,Z2029⟩,⟨Z2870,(R (R Z6395 u24 24) u88 88),Z2870,Z2870⟩,⟨Z3680,(R (R Z7500 u24 24) u88 88),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3746,(R (R Z7545 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4765,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2121,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2121,Z2121⟩,⟨(R u49 Z2932 49),Z6540,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3978,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1086,(R Z5008 u76 76),Z1086,Z1086⟩,⟨Z2339,(R (R (R Z5773 u36 36) u42 42) u100 100),Z2339,Z2339⟩,⟨(R u127 Z3151 127),(R Z6763 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4262,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1481 94),Z5187,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2546 49),(R Z6040 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3299 127),(R Z7038 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4513 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1789 u36 36),(R Z5356 u42 42),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2755,Z6255,Z2755,Z2755⟩,⟨Z3536,(R Z7278 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,Z7596,(R u65 Z32 65)⟩,⟨Z941,(R Z4825 u90 90),Z941,Z941⟩,⟨Z2182,(R Z5591 u42 42),Z2182,Z2182⟩,⟨(R (R Z2988 u42 42) u60 60),Z6580,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨Z249,(R Z4056 u76 76),Z249,Z249⟩,⟨Z1181,(R Z5053 u76 76),Z1181,Z1181⟩,⟨Z2401,Z5827,Z2401,Z2401⟩,⟨(R Z3201 u30 30),(R (R Z6804 u24 24) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z483 u42 42),Z4298,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u94 Z1546 94),(R Z5222 u90 90),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2598 49),(R Z6083 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,(R (R Z7089 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4570 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1894 u38 38),(R Z5399 u42 42),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2792,Z6316,Z2792,Z2792⟩,⟨Z3595,(R (R (R Z7316 u24 24) u88 88) u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3829,(R Z7843 u110 110),(R (R Z87 u70 70) u82 82)⟩,⟨Z973,Z4894,Z973,Z973⟩,⟨Z2211,(R (R Z5671 u36 36) u100 100),Z2211,Z2211⟩,⟨(R Z3042 u60 60),(R Z6660 u110 110),(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R u15 Z318 15),Z4124,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1287,(R (R Z5092 u36 36) u100 100),Z1287,Z1287⟩,⟨(R u104 Z2498 104),Z5870,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3239 63),Z6883,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4382 u36 36) u90 90) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z5261 u42 42),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨Z2654,Z6140,Z2654,Z2654⟩,⟨Z3417,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z748 79),Z4636,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,(R (R Z5444 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u127 Z2834 127),(R (R Z6372 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3642,(R (R Z7408 u24 24) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,⟨Z1052,(R (R Z4945 u42 42) u76 76),Z1052,Z1052⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),(R Z5737 u42 42),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,⟨(R u124 Z3109 124),(R Z6729 u70 70),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4192,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u92 Z1376 92),Z5145,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2529 113),Z5980,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),(R Z6941 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z591 u28 28),(R (R Z4432 u36 36) u100 100),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5302,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2706 49),(R Z6195 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z766 15),Z4708,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2066 104),(R Z5513 u90 90),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6400 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3686,(R (R Z7526 u24 24) u88 88),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R (R Z7555 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z879,Z4780,Z879,Z879⟩,⟨Z2133,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2133,Z2133⟩,⟨(R u113 Z2946 113),Z6552,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z194,Z3998,Z194,Z194⟩,⟨Z1129,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1129,Z1129⟩,⟨(R Z2344 u110 110),(R (R Z5778 u36 36) u100 100),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3162 127),(R Z6775 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4270,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1491,Z5196,Z1491,Z1491⟩,⟨(R u49 Z2550 49),(R (R (R Z6047 u24 24) u70 70) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3319,(R Z7044 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z671,Z4522,Z671,Z671⟩,⟨Z1810,Z5370,Z1810,Z1810⟩,⟨Z2771,Z6276,Z2771,Z2771⟩,⟨Z3542,(R Z7286 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,Z7733,(R u1 Z37 1)⟩,⟨Z950,Z4855,Z950,Z950⟩,⟨Z2186,(R (R Z5611 u36 36) u100 100),Z2186,Z2186⟩,⟨(R u124 Z2992 124),Z6600,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4068 u76 76) u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1247,(R Z5066 u42 42),Z1247,Z1247⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5842 u42 42),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3212 94),Z6817,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z503,Z4320,Z503,Z503⟩,⟨(R u94 Z1550 94),(R (R Z5228 u42 42) u90 90),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u49 Z2610 49),(R Z6096 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,(R (R Z7093 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4577 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1900 102),Z5411,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2796 102),(R Z6335 u110 110),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3615,Z7353,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3841,Z7848,(R u1 Z92 1)⟩,⟨(R u92 Z1004 92),(R (R Z4914 u42 42) u76 76),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2224,Z5694,Z2224,Z2224⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6684,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4136 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1308,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1308,Z1308⟩,⟨(R u49 Z2510 49),Z5930,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),(R Z6892 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4395 u42 42) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z5269 u36 36) u100 100),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R (R Z2671 u36 36) u60 60),(R Z6155 u110 110),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3434,(R (R Z7184 u82 82) u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z752 79),(R Z4653 u42 42),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2003,(R (R Z5465 u36 36) u100 100),Z2003,Z2003⟩,⟨(R u127 Z2846 127),(R (R Z6384 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3649,Z7481,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z152,Z3880,Z152,Z152⟩,⟨Z1059,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1059,Z1059⟩,⟨(R u124 Z2274 124),Z5749,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R u92 Z3113 92) 124),Z6738,(R u124 (R u92 Z3113 92) 124),(R u124 (R u92 Z3113 92) 124)⟩⟩,⟨⟨(R u104 Z397 104),Z4202,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u92 Z1425 92),(R (R Z5151 u36 36) u100 100),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u113 Z2533 113),Z5999,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4454,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5309,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2719 49),(R Z6204 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3491,(R Z7217 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z787 79),Z4720,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5524 u90 90),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u104 Z2891 104),Z6420,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3703,(R (R Z7530 u24 24) u88 88),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R (R Z7559 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z886,(R (R Z4789 u36 36) u100 100),Z886,Z886⟩,⟨Z2165,(R (R Z5568 u42 42) u90 90),Z2165,Z2165⟩,⟨(R u113 Z2955 113),Z6558,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4012 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1167,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1167,Z1167⟩,⟨Z2352,(R (R Z5783 u36 36) u100 100),Z2352,Z2352⟩,⟨(R u127 Z3166 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z460,(R (R Z4276 u36 36) u100 100),Z460,Z460⟩,⟨(R u94 Z1529 94),(R Z5201 u42 42),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2570 113),(R Z6063 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3324,(R (R Z7054 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z689,Z4550,Z689,Z689⟩,⟨(R Z1814 u100 100),(R (R Z5377 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2779 u38 38),Z6292,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3566,(R Z7291 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,Z7768,(R u1 Z41 1)⟩,⟨Z961,(R (R Z4864 u36 36) u100 100),Z961,Z961⟩,⟨Z2191,(R Z5634 u42 42),Z2191,Z2191⟩,⟨(R u124 Z3003 124),Z6612,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R Z273 u38 38),(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1260,Z5072,Z1260,Z1260⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5847 u42 42),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3221 94),Z6861,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4330 u36 36) u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5234 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3392,Z7102,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4585 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1907 102),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2806,(R (R Z6350 u24 24) u88 88),Z2806,Z2806⟩,⟨Z3619,(R Z7393 u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4921 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2236,(R (R Z5712 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u127 Z3062 127),Z6712,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4152 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1361,(R (R Z5117 u36 36) u100 100),Z1361,Z1361⟩,⟨(R u49 Z2518 49),(R Z5964 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R (R Z6907 u70 70) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z574,(R Z4404 u90 90),Z574,Z574⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5273 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2682 124),Z6168,(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3454,(R Z7197 u82 82),Z3454,Z3454⟩⟩,⟨⟨Z758,(R Z4660 u42 42),Z758,Z758⟩,⟨(R u104 Z2009 104),(R (R Z5469 u36 36) u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2852 127),(R (R Z6390 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3665,(R (R Z7496 u24 24) u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3886,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1070,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z1070,Z1070⟩,⟨Z2300,(R (R Z5763 u36 36) u100 100),Z2300,Z2300⟩,⟨(R u124 Z3118 124),(R Z6748 u82 82),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4215 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 (R (R Z1441 u76 76) u90 90) 92),(R (R Z5156 u36 36) u100 100),(R u92 (R (R Z1441 u76 76) u90 90) 92),(R u92 (R (R Z1441 u76 76) u90 90) 92)⟩,⟨(R u113 Z2537 113),(R Z6016 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4476 u36 36) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1762 u100 100),(R Z5327 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2732 113),(R (R Z6220 u82 82) u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,(R Z7225 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2104 u42 42),(R (R (R Z5532 u36 36) u90 90) u100 100),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2912,(R Z6436 u110 110),Z2912,Z2912⟩,⟨Z3719,(R (R (R Z7535 u24 24) u88 88) u110 110),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4758 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2113,(R Z5541 u90 90),Z2113,Z2113⟩,⟨(R u49 Z2927 49),Z6536,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z179,(R (R Z3935 u36 36) u100 100),Z179,Z179⟩,⟨Z1076,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1076,Z1076⟩,⟨Z2318,(R (R (R Z5769 u36 36) u42 42) u100 100),Z2318,Z2318⟩,⟨(R u63 Z3137 63),(R Z6759 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4252,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1478 94),(R Z5174 u42 42),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2543 49),(R (R Z6034 u70 70) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7029 u70 70),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4500,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1786 u36 36),(R (R Z5342 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2744 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3522,(R Z7260 u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3769,(R (R Z7564 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z922,(R Z4815 u90 90),Z922,Z922⟩,⟨Z2176,(R Z5580 u90 90),Z2176,Z2176⟩,⟨Z2972,Z6568,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z237 65),Z4034,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),(R Z5046 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2372 u38 38),(R Z5822 u42 42),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3194,(R (R Z6801 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z476,Z4292,Z476,Z476⟩,⟨(R u94 Z1540 94),(R Z5208 u90 90),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2594,(R Z6072 u70 70),Z2594,Z2594⟩,⟨Z3351,(R (R Z7085 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u94 Z703 94),(R (R (R Z4563 u36 36) u42 42) u100 100),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1886,Z5393,Z1886,Z1886⟩,⟨(R u102 Z2789 102),Z6310,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3591,(R (R Z7311 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,Z7811,(R u65 Z63 65)⟩,⟨Z967,(R Z4885 u42 42),Z967,Z967⟩,⟨Z2204,(R (R Z5667 u36 36) u100 100),Z2204,Z2204⟩,⟨(R u63 Z3031 63),Z6628,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4110 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1283 u90 90),Z5087,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2477,Z5859,Z2477,Z2477⟩,⟨(R u63 Z3235 63),(R Z6878 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4374 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5254,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z6132,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,Z7165,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z745 79),Z4628,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1956 102),(R Z5430 u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2820 63),(R (R Z6368 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3637,(R (R Z7405 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1046,(R Z4933 u76 76),Z1046,Z1046⟩,⟨Z2242,(R Z5732 u42 42),Z2242,Z2242⟩,⟨(R u124 (R u92 Z3106 92) 124),(R Z6721 u70 70),(R u124 (R u92 Z3106 92) 124),(R u124 (R u92 Z3106 92) 124)⟩⟩,⟨⟨Z354,Z4174,Z354,Z354⟩,⟨(R u92 Z1370 92),(R Z5141 u42 42),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u113 Z2526 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z588 u28 28),(R Z4418 u90 90),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5294 u42 42),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2700,Z2700⟩,⟨Z3462,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z763 15),Z4692,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5495,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z2881 u24 24),(R (R Z6396 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3682,(R (R Z7522 u24 24) u88 88),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3747,(R (R Z7552 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4770 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2125,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2125,Z2125⟩,⟨Z2935,Z6546,Z2935,Z2935⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3982,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1095,(R Z5009 u76 76),Z1095,Z1095⟩,⟨Z2340,(R (R Z5774 u36 36) u100 100),Z2340,Z2340⟩,⟨(R u127 Z3152 127),(R (R Z6765 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4264,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1482 94),Z5193,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2547 49),(R Z6043 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3300 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4514 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1791,(R (R Z5363 u36 36) u100 100),Z1791,Z1791⟩,⟨Z2762,Z6256,Z2762,Z2762⟩,⟨Z3538,(R (R Z7283 u82 82) u110 110),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,Z7604,(R u65 Z34 65)⟩,⟨Z943,(R Z4831 u42 42),Z943,Z943⟩,⟨(R Z2183 u110 110),(R (R Z5598 u36 36) u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z2989 u42 42) u60 60),(R Z6588 u110 110),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨Z258,(R Z4058 u76 76),Z258,Z258⟩,⟨Z1235,Z5057,Z1235,Z1235⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5829,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3203 u30 30),(R (R Z6805 u24 24) u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z484 u42 42),Z4300,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u94 (R Z1547 u90 90) 94),(R Z5223 u90 90),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u49 Z2607 49),(R Z6084 u70 70),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3359,(R (R Z7090 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4572 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1896 u38 38),(R Z5402 u42 42),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2793 102),Z6320,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3596,(R (R Z7317 u24 24) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R Z7844 u110 110),Z88⟩,⟨Z974,(R (R Z4907 u76 76) u90 90),Z974,Z974⟩,⟨Z2217,(R Z5680 u42 42),Z2217,Z2217⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6668,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4126,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1296,(R Z5095 u42 42),Z1296,Z1296⟩,⟨(R u104 Z2500 104),(R Z5886 u82 82),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u63 Z3244 63),(R (R Z6884 u70 70) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4383 u36 36) u90 90) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),Z5264,(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R (R Z2668 u36 36) u60 60),Z6148,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3418,(R Z7175 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z749 79),Z4646,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1999 u40 40),(R (R Z5454 u36 36) u100 100),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2837 127),(R (R Z6378 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3644,(R (R Z7409 u24 24) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,⟨Z1053,(R Z4948 u76 76),Z1053,Z1053⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),Z5743,(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,⟨(R u124 (R u92 Z3110 92) 124),(R Z6731 u82 82),(R u124 (R u92 Z3110 92) 124),(R u124 (R u92 Z3110 92) 124)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4197 u90 90),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1381,Z5147,Z1381,Z1381⟩,⟨(R u113 Z2530 113),Z5990,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),(R (R (R Z6946 u24 24) u70 70) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z618,Z4438,Z618,Z618⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5303,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2707 49),(R Z6196 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z767 15),Z4712,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5514 u42 42) u90 90),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6410,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3688,(R (R (R Z7527 u24 24) u88 88) u110 110),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R (R Z7556 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z881,(R Z4785 u90 90),Z881,Z881⟩,⟨Z2134,(R (R Z5559 u42 42) u90 90),Z2134,Z2134⟩,⟨(R u113 Z2947 113),(R Z6554 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4002,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1150 u24 24),(R (R (R Z5016 u36 36) u76 76) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2345 u110 110),(R (R Z5779 u36 36) u100 100),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3163 127),Z6778,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4273 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1492,Z5197,Z1492,Z1492⟩,⟨(R u49 Z2551 49),(R (R (R Z6048 u24 24) u70 70) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3320,(R Z7048 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z680,(R Z4525 u42 42),Z680,Z680⟩,⟨Z1811,(R (R Z5374 u36 36) u100 100),Z1811,Z1811⟩,⟨(R Z2776 u38 38),(R Z6280 u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3543,(R (R Z7287 u82 82) u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R Z7763 u110 110),(R u1 Z38 1)⟩,⟨Z951,(R (R (R Z4861 u36 36) u42 42) u100 100),Z951,Z951⟩,⟨(R Z2187 u110 110),(R (R Z5613 u36 36) u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u124 Z2994 124),Z6607,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4070 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1248,Z5067,Z1248,Z1248⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5843 u42 42),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3214,Z6847,Z3214,Z3214⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4325,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5230 u90 90),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u113 Z2621 113),(R Z6104 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3376,(R (R Z7094 u24 24) u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4578 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1901 102),Z5412,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2798 102),(R Z6336 u110 110),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3616,Z7372,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3842,Z7852,(R u1 Z102 1)⟩,⟨(R u92 Z1005 92),(R Z4916 u76 76),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2229,(R (R Z5709 u36 36) u100 100),Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z6688,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4142,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5107 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u49 Z2511 49),Z5934,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),(R Z6899 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4396 u42 42) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u92 Z1644 92) 94),(R (R (R Z5270 u36 36) u42 42) u100 100),(R u94 (R u92 Z1644 92) 94),(R u94 (R u92 Z1644 92) 94)⟩,⟨(R (R Z2672 u36 36) u60 60),(R Z6156 u110 110),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3437,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z754 79),(R Z4654 u42 42),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2004 104),(R (R (R Z5466 u36 36) u42 42) u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2847 127),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3651,(R (R Z7491 u24 24) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z153,Z3881,Z153,Z153⟩,⟨Z1063,(R (R Z4966 u76 76) u90 90),Z1063,Z1063⟩,⟨(R u124 Z2280 124),Z5751,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 (R u92 Z3115 92) 124),Z6739,(R u124 (R u92 Z3115 92) 124),(R u124 (R u92 Z3115 92) 124)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4206,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u124 (R u92 Z1427 92) 124),(R (R Z5152 u36 36) u100 100),(R u124 (R u92 Z1427 92) 124),(R u124 (R u92 Z1427 92) 124)⟩,⟨(R u113 Z2534 113),Z6000,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z6953 u24 24) u70 70) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4456,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u102 Z1755 102),(R Z5313 u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2724,(R Z6212 u82 82),Z2724,Z2724⟩,⟨Z3493,(R Z7218 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z788 79),Z4728,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2083,(R (R Z5525 u42 42) u90 90),Z2083,Z2083⟩,⟨(R u104 Z2897 104),Z6428,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3704,(R (R Z7531 u24 24) u88 88),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R (R Z7560 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z887,(R Z4792 u42 42),Z887,Z887⟩,⟨Z2166,(R (R Z5569 u42 42) u90 90),Z2166,Z2166⟩,⟨(R u113 Z2956 113),Z6559,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4018,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1168,(R (R Z5029 u42 42) u76 76),Z1168,Z1168⟩,⟨Z2358,(R (R Z5785 u36 36) u100 100),Z2358,Z2358⟩,⟨Z3175,(R (R Z6796 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z462,Z4282,Z462,Z462⟩,⟨(R u94 Z1530 94),Z5202,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2572 113),(R Z6064 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3325,(R (R Z7068 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4558 u36 36) u100 100),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1815 u100 100),(R (R Z5378 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2781,(R (R Z6294 u24 24) u88 88),Z2781,Z2781⟩,⟨Z3575,(R Z7292 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,Z7771,(R u1 Z42 1)⟩,⟨Z962,(R (R Z4865 u36 36) u100 100),Z962,Z962⟩,⟨Z2192,(R (R Z5653 u36 36) u100 100),Z2192,Z2192⟩,⟨(R u124 Z3005 124),(R Z6615 u110 110),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨Z300,(R (R (R Z4084 u36 36) u76 76) u100 100),Z300,Z300⟩,⟨Z1273,(R (R Z5078 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2454,(R Z5849 u42 42),Z2454,Z2454⟩,⟨(R Z3224 u110 110),Z6869,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4331 u36 36) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5237 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3393,Z7104,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4586 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1911,(R (R Z5424 u42 42) u90 90),Z1911,Z1911⟩,⟨(R u63 Z2808 63),(R (R Z6352 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3620,(R (R Z7398 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3849,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,(R (R Z4923 u76 76) u90 90),Z1023,Z1023⟩,⟨Z2237,(R (R Z5713 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u127 Z3063 127),(R Z6713 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4162 u42 42),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1362 u28 28),(R Z5120 u42 42),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u49 Z2520 49),Z5968,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3254 127),(R (R Z6912 u70 70) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z580,(R Z4406 u90 90),Z580,Z580⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5274 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2684 124),(R Z6172 u82 82),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3455,(R Z7201 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z759 15),(R Z4669 u42 42),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2010 104),(R (R Z5470 u36 36) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2855,(R (R Z6392 u24 24) u88 88),Z2855,Z2855⟩,⟨Z3666,(R (R (R Z7497 u24 24) u88 88) u110 110),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3895,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1071,(R (R Z4974 u76 76) u90 90),Z1071,Z1071⟩,⟨Z2302,(R (R Z5764 u36 36) u100 100),Z2302,Z2302⟩,⟨Z3124,(R Z6749 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4216 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1447,(R Z5165 u42 42),Z1447,Z1447⟩,⟨(R u113 Z2538 113),Z6022,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R (R Z6957 u24 24) u70 70) u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4482,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,(R (R (R Z5330 u36 36) u90 90) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2733 113),(R Z6222 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,(R Z7252 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4744 u42 42) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z2107 u42 42),(R (R Z5535 u42 42) u90 90),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2914 49),Z6444,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3726,(R (R Z7536 u24 24) u88 88),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3743,(R (R Z7543 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4761 u42 42),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2115,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2115,Z2115⟩,⟨(R u49 Z2929 49),Z6538,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3943,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1082,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1082,Z1082⟩,⟨Z2319,(R (R (R Z5770 u36 36) u42 42) u100 100),Z2319,Z2319⟩,⟨(R u63 Z3138 63),(R (R Z6760 u82 82) u110 110),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4258 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1479 94),(R Z5175 u42 42),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2544 49),(R (R Z6035 u70 70) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7030 u70 70),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4504,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1787 u36 36),(R Z5345 u42 42),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2745 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3524,(R Z7264 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3771,(R (R Z7565 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z925,(R (R (R Z4816 u36 36) u90 90) u100 100),Z925,Z925⟩,⟨Z2177,(R Z5581 u90 90),Z2177,Z2177⟩,⟨Z2983,Z6571,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z239 65),Z4046,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),(R Z5047 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2373 u38 38) u42 42),Z5823,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R Z3199 u30 30),(R (R (R Z6802 u24 24) u88 88) u110 110),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z481 u42 42),Z4294,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u94 Z1541 94),(R (R Z5212 u36 36) u100 100),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u49 Z2596 49),(R Z6079 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3352,(R (R Z7086 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u94 Z709 94),(R (R (R Z4564 u36 36) u42 42) u100 100),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1892 u38 38),(R Z5397 u42 42),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2790,Z6311,Z2790,Z2790⟩,⟨Z3593,(R (R Z7312 u24 24) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R Z7813 u110 110),(R u65 Z65 65)⟩,⟨Z969,(R Z4888 u42 42),Z969,Z969⟩,⟨Z2205,(R (R Z5668 u36 36) u100 100),Z2205,Z2205⟩,⟨(R u63 Z3036 63),Z6656,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4118 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1285 u90 90),(R Z5088 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2478 u40 40),Z5863,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3237 63),(R Z6879 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4378 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5258 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2645,Z6136,Z2645,Z2645⟩,⟨Z3412,Z7166,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z746 79),Z4632,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5432,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u63 Z2824 63),(R (R Z6370 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3639,(R (R Z7406 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1048,(R Z4941 u76 76),Z1048,Z1048⟩,⟨Z2249,(R Z5733 u42 42),Z2249,Z2249⟩,⟨(R u124 (R u92 Z3107 92) 124),(R Z6722 u70 70),(R u124 (R u92 Z3107 92) 124),(R u124 (R u92 Z3107 92) 124)⟩⟩,⟨⟨Z364,Z4186,Z364,Z364⟩,⟨(R u92 Z1371 92),Z5143,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u113 Z2527 113),(R (R Z5975 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R Z6927 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4420 u90 90),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5297 u42 42),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2701 49),(R Z6184 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3463,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z764 15),Z4694,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5509 u90 90),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6398 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3683,(R (R Z7523 u24 24) u88 88),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3749,(R (R (R Z7553 u24 24) u88 88) u110 110),(R u1 Z18 1)⟩,⟨Z875,(R (R Z4774 u36 36) u100 100),Z875,Z875⟩,⟨Z2130,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2130,Z2130⟩,⟨(R u113 Z2940 113),Z6547,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3986,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u94 Z1111 94),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R Z2342 u110 110),(R (R Z5775 u36 36) u100 100),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3153 127),Z6766,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4266,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1483 94),(R Z5194 u90 90),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2548 49),(R Z6044 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3317,(R Z7040 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4515 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,(R Z5366 u42 42),Z1808,Z1808⟩,⟨Z2764,Z6264,Z2764,Z2764⟩,⟨Z3539,(R Z7284 u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z35,Z3794,Z7626,Z35⟩,⟨Z948,(R Z4842 u42 42),Z948,Z948⟩,⟨(R Z2184 u110 110),(R Z5601 u42 42),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z2990 u42 42),Z6596,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z261,(R Z4060 u76 76),Z261,Z261⟩,⟨Z1236,(R Z5059 u90 90),Z1236,Z1236⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5838 u42 42),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,Z6808,Z3208,Z3208⟩⟩,⟨⟨(R Z485 u42 42),Z4310,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u94 (R Z1548 u90 90) 94),(R Z5224 u90 90),(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,⟨(R u49 Z2608 49),(R (R Z6087 u70 70) u110 110),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3372,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4574 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1897,Z5404,Z1897,Z1897⟩,⟨Z2794,Z6328,Z2794,Z2794⟩,⟨Z3613,(R (R Z7318 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3831,(R Z7845 u110 110),(R u1 Z90 1)⟩,⟨Z980,(R Z4910 u76 76),Z980,Z980⟩,⟨Z2218,(R Z5689 u42 42),Z2218,Z2218⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6672,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4128,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1297,(R Z5102 u90 90),Z1297,Z1297⟩,⟨(R Z2503 u110 110),Z5902,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u63 Z3247 63),(R Z6886 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1629 u28 28) u30 30),Z5265,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R Z2669 u60 60),Z6151,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3420,(R Z7179 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z750 79),Z4648,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2001 u40 40),(R Z5457 u42 42),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2840 127),(R (R Z6380 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3645,(R (R Z7410 u24 24) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z146,Z3878,Z146,Z146⟩,⟨Z1057,(R (R Z4952 u76 76) u90 90),Z1057,Z1057⟩,⟨Z2269,Z5746,Z2269,Z2269⟩,⟨(R u124 Z3111 124),(R (R Z6734 u24 24) u88 88),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4198 u90 90),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1382,(R (R Z5149 u36 36) u100 100),Z1382,Z1382⟩,⟨(R u113 Z2531 113),Z5991,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R (R (R Z6949 u24 24) u70 70) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z619 15),Z4440,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5306,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2712 49),(R Z6200 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3488,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z768 15),Z4718,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5520 u90 90),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2886,Z6412,Z2886,Z2886⟩,⟨Z3697,(R (R Z7528 u24 24) u88 88),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R (R (R Z7557 u24 24) u88 88) u110 110),(R u65 Z22 65)⟩,⟨Z882,Z4787,Z882,Z882⟩,⟨Z2135,(R Z5565 u90 90),Z2135,Z2135⟩,⟨(R u113 Z2952 113),(R Z6555 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z199 1),Z4006,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5017 u36 36) u76 76) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2347,(R (R Z5780 u36 36) u100 100),Z2347,Z2347⟩,⟨(R u127 Z3164 127),(R (R Z6779 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z455,(R (R Z4274 u36 36) u100 100),Z455,Z455⟩,⟨Z1499,(R (R Z5198 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2568 113),(R Z6051 u70 70),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3321,(R Z7050 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z684,Z4534,Z684,Z684⟩,⟨(R Z1812 u100 100),(R (R (R Z5375 u36 36) u42 42) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2777 u38 38),Z6284,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3553,(R (R Z7288 u82 82) u110 110),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3808,Z7766,(R u1 Z39 1)⟩,⟨Z953,(R (R Z4862 u36 36) u100 100),Z953,Z953⟩,⟨(R Z2188 u110 110),(R (R Z5614 u36 36) u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2997,Z6608,Z2997,Z2997⟩⟩,⟨⟨(R Z271 u38 38),(R Z4078 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1254,Z5068,Z1254,Z1254⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5844 u42 42),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3216 94),(R Z6852 u110 110),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4327,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u94 (R Z1552 u90 90) 94),(R Z5231 u90 90),(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨(R u113 Z2622 113),Z6108,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3378,Z7097,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4579 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1905 102),Z5414,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2799 102),Z6344,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3617,Z7389,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3845,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1006,(R Z4917 u76 76),Z1006,Z1006⟩,⟨Z2230,(R (R (R Z5710 u36 36) u42 42) u100 100),Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R Z6695 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4146,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,(R (R Z5108 u42 42) u90 90),Z1341,Z1341⟩,⟨(R u49 Z2514 49),(R Z5954 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4400 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u94 (R u92 Z1645 92) 94),(R (R Z5271 u36 36) u100 100),(R u94 (R u92 Z1645 92) 94),(R u94 (R u92 Z1645 92) 94)⟩,⟨(R (R Z2673 u36 36) u60 60),Z6163,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3451,(R Z7189 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z755 79),(R Z4656 u42 42),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2006 104),(R (R Z5467 u36 36) u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2849 127),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3661,(R (R Z7493 u24 24) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z158,Z3884,Z158,Z158⟩,⟨Z1064,(R (R Z4967 u76 76) u90 90),Z1064,Z1064⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R (R Z5761 u36 36) u42 42) u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u124 (R u92 Z3116 92) 124),Z6746,(R u124 (R u92 Z3116 92) 124),(R u124 (R u92 Z3116 92) 124)⟩⟩,⟨⟨Z406,(R (R Z4213 u36 36) u100 100),Z406,Z406⟩,⟨(R u124 (R u92 Z1429 92) 124),(R (R Z5153 u36 36) u100 100),(R u124 (R u92 Z1429 92) 124),(R u124 (R u92 Z1429 92) 124)⟩,⟨(R u113 Z2535 113),Z6008,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z6954 u24 24) u70 70) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4470,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u102 Z1756 102),(R (R Z5317 u36 36) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2727 113),(R Z6216 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,(R Z7222 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z792 79),(R Z4733 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2096,(R Z5527 u90 90),Z2096,Z2096⟩,⟨(R u104 Z2899 104),Z6432,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3706,(R (R Z7533 u24 24) u88 88),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u65 Z26 65)⟩,⟨Z888,Z4794,Z888,Z888⟩,⟨Z2170,(R (R Z5571 u42 42) u90 90),Z2170,Z2170⟩,⟨(R u113 Z2958 113),Z6563,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4022 u42 42),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1171,(R (R Z5037 u42 42) u76 76),Z1171,Z1171⟩,⟨Z2364,(R (R Z5787 u36 36) u100 100),Z2364,Z2364⟩,⟨Z3177,(R (R Z6797 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z465,(R Z4287 u42 42),Z465,Z465⟩,⟨(R u94 Z1534 94),Z5203,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2573 113),(R Z6067 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3326,Z7069,Z3326,Z3326⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4560 u36 36) u100 100),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1817,(R (R Z5379 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u102 Z2782 102),(R (R Z6295 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3578,(R (R Z7293 u24 24) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3814,Z7782,(R u1 Z43 1)⟩,⟨Z964,(R (R Z4867 u36 36) u100 100),Z964,Z964⟩,⟨Z2193,(R Z5656 u42 42),Z2193,Z2193⟩,⟨(R Z3016 u90 90),(R Z6616 u110 110),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4090 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1274,(R Z5081 u42 42),Z1274,Z1274⟩,⟨Z2466,(R Z5851 u42 42),Z2466,Z2466⟩,⟨(R u63 Z3232 63),(R Z6874 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z512,(R (R Z4332 u36 36) u100 100),Z512,Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5243,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6120,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3394,Z7105,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4587 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,(R Z5425 u90 90),Z1923,Z1923⟩,⟨(R u63 Z2811 63),(R (R Z6362 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3632,(R (R Z7401 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,(R Z4926 u76 76),Z1025,Z1025⟩,⟨Z2238,(R (R Z5714 u36 36) u100 100),Z2238,Z2238⟩,⟨(R u124 Z3099 124),(R (R Z6714 u70 70) u82 82),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4164 u42 42),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1364 u28 28),(R (R Z5128 u36 36) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2522 49),Z5970,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3255 127),(R (R Z6914 u70 70) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z583,(R Z4408 u90 90),Z583,Z583⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5276 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2688 124),(R Z6176 u82 82),(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3456,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z760 15),(R Z4672 u42 42),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2013 104),(R (R Z5472 u36 36) u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2859,(R (R Z6393 u24 24) u88 88),Z2859,Z2859⟩,⟨Z3668,(R (R Z7498 u24 24) u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3911,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1072,(R (R Z4975 u76 76) u90 90),Z1072,Z1072⟩,⟨Z2303,(R (R Z5765 u36 36) u100 100),Z2303,Z2303⟩,⟨(R u63 Z3125 63),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4238,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1469 u30 30),Z5168,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2540 113),Z6024,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4486 u42 42),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1782,(R (R Z5333 u42 42) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2738 113),(R Z6228 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3505,(R Z7254 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z811,(R Z4747 u76 76),Z811,Z811⟩,⟨(R Z2108 u42 42),(R Z5537 u90 90),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2920 49),Z6448,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3729,(R (R Z7537 u24 24) u88 88),Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35563 ok35563)
