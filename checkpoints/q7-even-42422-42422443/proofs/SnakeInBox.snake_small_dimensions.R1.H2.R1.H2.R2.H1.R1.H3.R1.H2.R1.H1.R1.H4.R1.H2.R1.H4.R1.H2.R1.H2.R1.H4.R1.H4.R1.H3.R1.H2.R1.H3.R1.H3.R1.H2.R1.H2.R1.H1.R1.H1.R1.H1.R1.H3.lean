import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s14125 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 134149813927944) (lf 57349) (lf 57349)) (lf 68723839311925) (lf 138555110105316) (lf 85765396987932)) (node (node (lf 13892722831) (lf 909808493555810324) (lf 13892722831) (lf 13892722831)) (lf 1053962173398212802) (lf 1007727) (lf 136352864600108)) (node (node (lf 85837127663781805736280076) (lf 120953259130936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 138003542139091) (lf 3359035) (lf 1116992771199762486)) (node (lf 128654538793098) (lf 16577781959) (lf 9297861653864642740240) (lf 131955220676686))) (node (node (node (lf 1155205) (lf 6979780616) (lf 1155205) (lf 1155205)) (lf 532543) (lf 136905775554777) (lf 8855274910680699322396)) (node (node (lf 10403094675) (lf 118753161838630) (lf 10403094675) (lf 10403094675)) (lf 6510206993) (lf 1958079) (lf 1117015860944044076)) (node (node (lf 6936696433977169445004) (lf 8707854102468317904964) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68725987057749) (lf 3391829) (lf 9298239979323086733370)) (node (lf 1581231) (lf 15772246187) (lf 8264961079325340647440) (lf 9298167932724164952142))) (node (node (node (lf 145136608681988) (lf 666609714423037964) (lf 145136608681988) (lf 145136608681988)) (lf 581699) (lf 16846315707) (lf 131951865233436)) (node (node (lf 5838659603) (lf 1062942977796014122) (lf 5838659603) (lf 5838659603)) (lf 46734814781461) (lf 17249018097) (lf 109964048203828)) (node (lf 1826971) (lf 1843423) (lf 3252619) (lf 1116998268757901376)) (node (lf 33538930286613) (lf 16175194319) (lf 963880281084444688) (lf 16376389640))) (node (node (node (lf 24740957888517) (lf 846753702739410956) (lf 24740957888517) (lf 24740957888517)) (lf 113812943986823) (lf 139105067049149) (lf 5637570604)) (node (node (lf 14496825492) (lf 990895278289027128) (lf 14496825492) (lf 14496825492)) (lf 1777753) (lf 3375389) (lf 16643981364)) (node (lf 15100813469) (lf 1925351) (lf 1638595) (lf 117661166649428)) (node (lf 9224227824150620029082) (lf 16577896691) (lf 9150512881256066826256) (lf 16376389688)))) (node (node (node (node (lf 1138821) (lf 3758407688) (lf 1138821) (lf 1138821)) (lf 33538661785629) (lf 16712130803) (lf 10469343260)) (node (node (lf 13892706439) (lf 134150351159316) (lf 13892706439) (lf 13892706439)) (lf 8634058124478159274122) (lf 2105591) (lf 16643981356)) (node (node (lf 103914386186389) (lf 134156257165368) (lf 103914386186389) (lf 103914386186389)) (lf 9224371956933029675210) (lf 3440961) (lf 900825491073138746)) (node (lf 59926403964941) (lf 1621361844068098150) (lf 927820693310373904) (lf 15033172052))) (node (node (node (lf 1613957) (lf 891816085010481160) (lf 1613957) (lf 1613957)) (lf 1581247) (lf 136905708437720) (lf 8265006121918684200988)) (node (node (lf 14161207443) (lf 882808885621522470) (lf 14161207443) (lf 14161207443)) (lf 50033618231379) (lf 8658067553) (lf 13423198254)) (node (node (lf 270363) (lf 1098997070427783250) (lf 270363) (lf 270363)) (lf 139103322218715) (lf 3391835) (lf 1008916280579457088)) (node (lf 1974465) (lf 13429788193594314408036) (lf 9297996761853464100880) (lf 1008926169741606996))) (node (node (node (lf 9597722763) (lf 891789696731234316) (lf 9597722763) (lf 9597722763)) (lf 1630403) (lf 9298289549712696230074) (lf 8855364982673246896156)) (node (node (lf 1499287) (lf 1098981674580410410) (lf 1499287) (lf 1499287)) (lf 12544200349672429731860) (lf 17248952513) (lf 1135012667535654964)) (node (lf 1564815) (lf 1843297) (lf 3539321) (lf 9150666030031676768320)) (node (lf 104465887019158) (lf 16040911055) (lf 1135017066924834832) (lf 122604942196748))) (node (node (node (lf 702640716170477700) (lf 1098986070613721100) (lf 702640716170477700) (lf 702640716170477700)) (lf 8486466154191170060422) (lf 139104664527069) (lf 109963645501484)) (node (node (lf 10537361555) (lf 945863679390810168) (lf 10537361555) (lf 10537361555)) (lf 66526963769429) (lf 3522845) (lf 1080987063388209204)) (node (lf 15100813457) (lf 1876069) (lf 1080987063388209219) (lf 138551887888468)) (node (lf 35738222026805) (lf 16577880275) (lf 1116971880478834704) (lf 134155385471044)))) (node (node (node (node (lf 1204363) (lf 846774590507466760) (lf 1204363) (lf 1204363)) (lf 106115557187741) (lf 16577880247) (lf 864776894657495068)) (node (node (lf 1140957193) (lf 1098986071150592020) (lf 1140957193) (lf 1140957193)) (lf 113813078204559) (lf 2056439) (lf 117653516222508)) (node (node (lf 88521223348365) (lf 945859282820808764) (lf 88521223348365) (lf 88521223348365)) (lf 9224371956382669815962) (lf 3547567) (lf 109963645714490)) (node (lf 11068532865973856059404) (lf 16040960235) (lf 864770297587728400) (lf 123159932829786))) (node (node (node (lf 4765048839) (lf 103361072824328) (lf 4765048839) (lf 4765048839)) (lf 1581121) (lf 8389615707) (lf 1008916278163537948)) (node (node (lf 1220629) (lf 1062952873400696870) (lf 1220629) (lf 1220629)) (lf 981902380672499858) (lf 8658034753) (lf 9150666020136072118318)) (node (node (lf 1319067) (lf 1098999269853724760) (lf 1319067) (lf 1319067)) (lf 138553499295962) (lf 3514795) (lf 12885590080)) (node (lf 92487031301390908245950482) (lf 1135039063399416036) (lf 7896071233846752313360) (lf 9298276025712291807322))) (node (node (node (lf 11476787339) (lf 1098971776962347020) (lf 11476787339) (lf 11476787339)) (lf 1459212463387459588) (lf 14020102025499227422780) (lf 8855446047466539712540)) (node (node (lf 14429905047) (lf 846774593460338738) (lf 14429905047) (lf 14429905047)) (lf 119311441748167) (lf 3219847) (lf 123158724870196)) (node (lf 4362346525) (lf 1153045214564941984) (lf 3391869) (lf 14362935382)) (node (lf 66524816023607) (lf 1974385) (lf 119856431841296) (lf 134155385012236))) (node (node (node (lf 85771370446980) (lf 1098999264753451020) (lf 85771370446980) (lf 85771370446980)) (lf 118760746303684) (lf 9445872513900345131228) (lf 12885426220)) (node (node (lf 12550627475) (lf 134153572483128) (lf 12550627475) (lf 12550627475)) (lf 16711885015) (lf 3391789) (lf 8265006136212335362102)) (node (lf 1867908) (lf 16443613413) (lf 85771570872336) (lf 1135024767264325718)) (node (lf 33539064504365) (lf 16309182643) (lf 8265123208911926280208) (lf 134155385585746)))) (node (node (node (node (lf 4630585349) (lf 111055640920072) (lf 4630585349) (lf 4630585349)) (lf 105565801365660) (lf 2039929) (lf 100066027552796)) (node (node (lf 3422724115) (lf 93462246801446) (lf 3422724115) (lf 3422724115)) (lf 1071978770998050958) (lf 2023663) (lf 1008923970718318636)) (node (node (lf 103914386137229) (lf 134153035907132) (lf 103914386137229) (lf 103914386137229)) (lf 53332555816989) (lf 3293509) (lf 131953878499386)) (node (lf 11745452175) (lf 16040943819) (lf 1008885487811067920) (lf 138553498501216))) (node (node (node (lf 1188959098322862084) (lf 134154512121864) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11806492703664705568800) (lf 16980599019) (lf 10469670940)) (node (node (lf 10182981059645083369476) (lf 1062970465587003430) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 51133264076883) (lf 17249050873) (lf 981884780365135924)) (node (lf 1826977) (lf 138553499295900) (lf 3309929) (lf 136352327729216)) (node (lf 133053390676114) (lf 138554573168868) (lf 9298023783451228373008) (lf 9298276037806919712880))) (node (node (node (lf 13624500363) (lf 76972793724940) (lf 13624500363) (lf 13624500363)) (lf 109964384813188) (lf 139105067245805) (lf 9298239962830412316700)) (node (node (lf 118757994446996) (lf 134152364818482) (lf 118757994446996) (lf 118757994446996)) (lf 135804116066455) (lf 3326217) (lf 688180)) (node (lf 6510092321) (lf 942187) (lf 3359103) (lf 16644636792)) (node (lf 103916399583387) (lf 16175194349) (lf 927820693713305616) (lf 1062972117538930708))) (node (node (node (lf 5301985295) (lf 134150351011860) (lf 5301985295) (lf 5301985295)) (lf 12175328519691862294538) (lf 9335178535360133824700) (lf 113263120072748)) (node (node (lf 51129237020685) (lf 134154512121912) (lf 51129237020685) (lf 51129237020685)) (lf 1117015867454570696) (lf 3162419) (lf 113261912113206)) (node (lf 32438747504683) (lf 1876165) (lf 8043483056850111528976) (lf 1135030264822464608)) (node (lf 68723570860077) (lf 1135043461982863588) (lf 9298167898639304491024) (lf 134156258107500))))) (node (node (node (node (node (lf 155655) (lf 81367618715656) (lf 155655) (lf 155655)) (lf 35738221912093) (lf 8121147479) (lf 837755296490553372)) (node (node (lf 11745222795) (lf 990873288056438804) (lf 11745222795) (lf 11745222795)) (lf 981897982089117834) (lf 974959) (lf 688172)) (node (node (lf 85837127663780156267462668) (lf 134155183292472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 138003542139083) (lf 3350935) (lf 9298140897932261146678)) (node (lf 128655344099466) (lf 135255904018630) (lf 79168327221264) (lf 136353267253326))) (node (node (node (lf 13221601413) (lf 129749620293640) (lf 13221601413) (lf 13221601413)) (lf 516155) (lf 141303956283609) (lf 9297996768450533867548)) (node (node (lf 12013707411) (lf 120952453529638) (lf 12013707411) (lf 12013707411)) (lf 7583948817) (lf 9445859000902036996286) (lf 1135039055815114796)) (node (node (lf 8117288054694580748428) (lf 1098999268511547460) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 53332555767837) (lf 3424597) (lf 13423345728)) (node (lf 1433745) (lf 1941613) (lf 9150404794865009737744) (lf 9150666037728258162766))) (node (node (node (lf 2885787659) (lf 1098959682334261260) (lf 2885787659) (lf 2885787659)) (lf 614467) (lf 16846250203) (lf 136349911810076)) (node (node (lf 5838921751) (lf 134151827554346) (lf 5838921751) (lf 5838921751)) (lf 51133264076869) (lf 17249018081) (lf 12885426228)) (node (lf 1237135) (lf 1827035) (lf 3375481) (lf 9298140903429819285568)) (node (lf 1387141674337476658) (lf 16175194287) (lf 1008916277358231568) (lf 1004384090159480844))) (node (node (node (lf 9887652997285959254020) (lf 8707709956493916209164) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 8486466157489772093634) (lf 141304224719085) (lf 123151745187884)) (node (node (lf 1946378251) (lf 103361072824376) (lf 1946378251) (lf 1946378251)) (lf 53332287348821) (lf 3391773) (lf 16912449588)) (node (lf 1319057) (lf 1990887) (lf 1008919572671741987) (lf 119860189937748)) (node (lf 9224227824150619963546) (lf 16846332147) (lf 9298086833846011674640) (lf 1004413780195098684)))) (node (node (node (node (lf 1204357) (lf 103358119854088) (lf 1204357) (lf 1204357)) (lf 68723570810925) (lf 16712130791) (lf 981870486713892892)) (node (node (lf 13892968591) (lf 7231970434992514236436) (lf 13892968591) (lf 13892968591)) (lf 1695823) (lf 2105583) (lf 16912449580)) (node (node (lf 121506572230805) (lf 882808888037507132) (lf 121506572230805) (lf 121506572230805)) (lf 8191345281055680184474) (lf 3473729) (lf 105565599039546)) (node (lf 59927477723149) (lf 1621361844068098148) (lf 1008885487811002384) (lf 16107044948))) (node (node (node (lf 1543577607) (lf 945859281344233480) (lf 1543577607) (lf 1543577607)) (lf 1564859) (lf 140754200477912) (lf 8855301932278463594524)) (node (node (lf 12013756563) (lf 945859281344233510) (lf 12013756563) (lf 12013756563)) (lf 47834460741651) (lf 8658067521) (lf 123156980039726)) (node (node (lf 221207) (lf 1098999269451071570) (lf 221207) (lf 221207)) (lf 123709890977949) (lf 3318163) (lf 1117002671636545600)) (node (lf 1974417) (lf 13429734148749317144620) (lf 900825488254566416) (lf 1117012562409111636))) (node (node (node (lf 10403029131) (lf 990868890009780236) (lf 10403029131) (lf 10403029131)) (lf 1663171) (lf 2072701) (lf 1008892084881096732)) (node (node (lf 1761431) (lf 1098999266766716970) (lf 1761431) (lf 1761431)) (lf 12544200349672429617172) (lf 17248821441) (lf 1638452)) (node (lf 1826959) (lf 106390194929471084095537184) (lf 3187075) (lf 9298239982621621616704)) (node (lf 135252682399894) (lf 16040911023) (lf 113259361976336) (lf 1004406080392364044))) (node (node (node (lf 702640716170477700) (lf 1098993767195230220) (lf 702640716170477700) (lf 702640716170477700)) (lf 8486466157489704943750) (lf 139104664527037) (lf 12482723884)) (node (node (lf 10537361547) (lf 972885277557686328) (lf 10537361547) (lf 10537361547)) (lf 123709622509769) (lf 3162407) (lf 900825490804703286)) (node (lf 15101075617) (lf 7315726437) (lf 6862891436130552741904) (lf 981902379933450326)) (node (lf 35738222026797) (lf 16577880243) (lf 1134986279256752144) (lf 1004418178912763974)))) (node (node (node (node (lf 873778601320824964) (lf 134152364376072) (lf 873778601320824964) (lf 873778601320824964)) (lf 139101174472891) (lf 16577781943) (lf 109961632186396)) (node (node (lf 10035172900632860393480) (lf 1098993767732101140) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 131405532684431) (lf 2056431) (lf 119852807913516)) (node (node (lf 103914654638229) (lf 1098997068951388220) (lf 103914654638229) (lf 103914654638229)) (lf 1810525) (lf 3178821) (lf 1008916280176803898)) (node (lf 1351139265865949196) (lf 16846266603) (lf 109960826880016) (lf 138553095848026))) (node (node (node (lf 13355835527) (lf 1062952873400696840) (lf 13355835527) (lf 13355835527)) (lf 11806492703664705601592) (lf 8389615675) (lf 1080973872201596956)) (node (node (lf 46731190509573) (lf 134153035546662) (lf 46731190509573) (lf 46731190509573)) (lf 1089988771729391762) (lf 8657969249) (lf 109963377033268)) (node (node (lf 1319063) (lf 1062970465587101788) (lf 1319063) (lf 1319063)) (lf 123160135155868) (lf 3539297) (lf 117660629778496)) (node (lf 102266796662930) (lf 131957302051044) (lf 8265006115321614434320) (lf 9150666047623862812768))) (node (node (node (lf 13624270987) (lf 846753699786588172) (lf 13624270987) (lf 13624270987)) (lf 1459221259480481796) (lf 114852675792889672121417788) (lf 9150593952646429409308)) (node (node (lf 14563860629) (lf 1098981675117281330) (lf 14563860629) (lf 14563860629)) (lf 119311441748119) (lf 3178761) (lf 131954818023476)) (node (lf 6509830173) (lf 1153045214564909216) (lf 3416479) (lf 14631370842)) (node (lf 66524816023605) (lf 7584211049) (lf 123154966773776) (lf 1004413777510744084))) (node (node (node (lf 85771571798148) (lf 1099008060846604300) (lf 85771571798148) (lf 85771571798148)) (lf 14497161414) (lf 9445872513900345131196) (lf 105558753935404)) (node (node (lf 12550627467) (lf 134153706717240) (lf 12550627467) (lf 12550627467)) (lf 15101272265) (lf 3457325) (lf 109963377279030)) (node (lf 10847144907794593103878) (lf 15906676933) (lf 7600761199080276983824) (lf 1117012567778066522)) (node (lf 33539064504349) (lf 139104933028083) (lf 8855419019271705673744) (lf 134155385634904)))) (node (node (node (node (lf 4630618117) (lf 115454224302088) (lf 4630618117) (lf 4630618117)) (lf 138551351550138) (lf 13872528070710259417176) (lf 7084387479601361141788)) (node (node (lf 5570207763) (lf 846770192460890150) (lf 5570207763) (lf 5570207763)) (lf 1071978770998018190) (lf 2023647) (lf 1117010363385823276)) (node (node (lf 121506572181645) (lf 1099008064067829820) (lf 121506572181645) (lf 121506572181645)) (lf 68725718605909) (lf 3342661) (lf 138550948364346)) (node (lf 16040452267) (lf 16040943787) (lf 1080943082922737680) (lf 8265105228598277226574))) (node (node (node (lf 1188959098322862084) (lf 1062970465587003400) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 17248559293) (lf 16980599003) (lf 117658213859356)) (node (node (lf 10537312403) (lf 846770192461004842) (lf 10537312403) (lf 10537312403)) (lf 48933972369477) (lf 17249050865) (lf 1008906378532012084)) (node (lf 1269911) (lf 794719) (lf 3244397) (lf 138551351017536)) (node (lf 33538930286643) (lf 7449731119) (lf 13422952464) (lf 122604941836296))) (node (node (node (lf 1155085) (lf 1062926485121597452) (lf 1155085) (lf 1155085)) (lf 125357547602052) (lf 139105067245757) (lf 9298275991627431346204)) (node (node (lf 118757994446996) (lf 882808885621522488) (lf 118757994446996) (lf 118757994446996)) (lf 8191327264458147414166) (lf 3326221) (lf 14362001460)) (node (lf 1319069) (lf 1892581) (lf 3383707) (lf 16913072252)) (node (lf 138001394393259) (lf 17248952557) (lf 7896134284241535614992) (lf 134155385077780))) (node (node (node (lf 9731956875) (lf 765693304271880212) (lf 9731956875) (lf 9731956875)) (lf 129207314800843) (lf 9445872510601273245884) (lf 13422460972)) (node (node (lf 51131384569869) (lf 118754235842616) (lf 51131384569869) (lf 51131384569869)) (lf 51133398278219) (lf 3375413) (lf 12214501430)) (node (lf 102816082649227) (lf 7047274535) (lf 8264843985735028801552) (lf 1135039060915486832)) (node (lf 68723570860061) (lf 138555110105330) (lf 9150666003643397701648) (lf 76969572139016))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 846758097832804360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 68723839311917) (lf 8121147447) (lf 864776894657429532)) (node (node (lf 13892706443) (lf 81370840236052) (lf 13892706443) (lf 13892706443)) (lf 1053955576127045770) (lf 115457138689183988937637950) (lf 15033172012)) (node (node (lf 85837127663781805736230924) (lf 129749620686904) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 121510733373595) (lf 3375425) (lf 8855446061760190873654)) (node (lf 33538124898317) (lf 1621357445551800420) (lf 109960826814480) (lf 14362001492))) (node (node (node (lf 1220741) (lf 16375021576) (lf 1220741) (lf 1220741)) (lf 516151) (lf 1153058410315284696) (lf 900825489059872796)) (node (node (lf 14161191059) (lf 129749620293670) (lf 14161191059) (lf 14161191059)) (lf 7584096273) (lf 8658067577) (lf 1135043453861691436)) (node (node (lf 8117414157133615939732) (lf 134153572778052) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68725987057693) (lf 3408215) (lf 109964048367680)) (node (lf 1974447) (lf 68727060930605) (lf 102264245534736) (lf 9298239990318203011150))) (node (node (node (lf 5033271307) (lf 76969572352012) (lf 5033271307) (lf 5033271307)) (lf 680003) (lf 16846250171) (lf 138548935098396)) (node (node (lf 1237139) (lf 7231970447087142141994) (lf 1237139) (lf 1237139)) (lf 48933972254741) (lf 17249018049) (lf 105558753935412)) (node (lf 1564823) (lf 1827031) (lf 3424633) (lf 8855446067257749012544)) (node (lf 31339772796967) (lf 16040943823) (lf 1080973871396290576) (lf 122604942049292))) (node (node (node (lf 86321394720907) (lf 1098981672567144460) (lf 86321394720907) (lf 86321394720907)) (lf 7896134315035445444742) (lf 141304224719069) (lf 131948911951916)) (node (node (lf 3959660571) (lf 1062952873400696888) (lf 3959660571) (lf 3959660571)) (lf 66526426882133) (lf 3440925) (lf 1008919572671742004)) (node (lf 1581217) (lf 1990891) (lf 1008919572671742019) (lf 123158724870228)) (node (lf 9224227823600260169882) (lf 16443662547) (lf 1008885487811330064) (lf 134153237921852)))) (node (node (node (node (lf 1138823) (lf 93462246801416) (lf 1138823) (lf 1138823)) (lf 68723570810909) (lf 16712130743) (lf 1134992876326191132)) (node (node (lf 7600842263877932630150) (lf 846758100785922068) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 5302214727) (lf 2105567) (lf 1008919572671741996)) (node (node (lf 103914386186381) (lf 8707746011679214305340) (lf 103914386186381) (lf 103914386186381)) (lf 9224371956933029675162) (lf 3506497) (lf 864793388674187322)) (node (lf 1351112876580225036) (lf 7315742763) (lf 1080943082922672144) (lf 16643981396))) (node (node (node (lf 2617319431) (lf 972880879511109640) (lf 2617319431) (lf 2617319431)) (lf 1564855) (lf 140754200461528) (lf 9298023790048298139676)) (node (node (lf 14161240211) (lf 990895278289027110) (lf 14161240211) (lf 14161240211)) (lf 102158438020455122562727954) (lf 8658034801) (lf 8855446057362144362542)) (node (node (lf 221199) (lf 134154512302162) (lf 221199) (lf 221199)) (lf 139103053766813) (lf 3408225) (lf 1135017070146060352)) (node (lf 131954281660560) (lf 139104396091627) (lf 105562780467216) (lf 8855446079352376918102))) (node (node (node (lf 11476770955) (lf 134149814140940) (lf 11476770955) (lf 11476770955)) (lf 1728707) (lf 68726792364093) (lf 1080949679992766492)) (node (node (lf 12282159251) (lf 1099008062859870250) (lf 12282159251) (lf 12282159251)) (lf 103367511432038939215151126) (lf 9482761497348356702400) (lf 13422460980)) (node (lf 8191210140627507527822) (lf 141302345474265) (lf 3219847) (lf 13826064462)) (node (lf 35737953558581) (lf 16040714415) (lf 9664364560) (lf 1004410478438940684))) (node (node (node (lf 79174300680324) (lf 8707836057283482812428) (lf 79174300680324) (lf 79174300680324)) (lf 119310502125765) (lf 139104664395965) (lf 102260219002924)) (node (node (lf 12550643867) (lf 990899676335603768) (lf 12550643867) (lf 12550643867)) (lf 15101272279) (lf 3309863) (lf 105565330604086)) (node (lf 319523) (lf 7047258181) (lf 7084252365015470014480) (lf 1008923977697722454)) (node (lf 35738222026781) (lf 16846315731) (lf 8265105194513416765456) (lf 134155385487430)))) (node (node (node (node (lf 872488965) (lf 103358120001544) (lf 872488965) (lf 872488965)) (lf 139100906021021) (lf 16577650871) (lf 10469408796)) (node (node (lf 9731956877) (lf 1098999265290321940) (lf 9731956877) (lf 9731956877)) (lf 1071978770998051014) (lf 2056415) (lf 123151745450028)) (node (node (lf 121506840682645) (lf 990895279094595644) (lf 121506840682645) (lf 121506840682645)) (lf 53332555817045) (lf 3195205) (lf 12482936890)) (node (lf 1433647) (lf 15906726091) (lf 9664102416) (lf 131956428636256))) (node (node (node (lf 13355901063) (lf 134153035546632) (lf 13355901063) (lf 13355901063)) (lf 96718788228421268288241696) (lf 8255135803) (lf 1135017067730141212)) (node (node (lf 46732801187861) (lf 134153572483110) (lf 46732801187861) (lf 46732801187861)) (lf 1089990970752647314) (lf 8657969217) (lf 100061195714612)) (node (node (lf 1319055) (lf 1099008066215313500) (lf 1319055) (lf 1319055)) (lf 1135030266232520860) (lf 3178857) (lf 123158187999296)) (node (lf 133053390700723) (lf 138554573168874) (lf 8855301925681393827856) (lf 9298240000213807661152))) (node (node (node (lf 11476885643) (lf 882782497342423052) (lf 11476885643) (lf 11476885643)) (lf 11953940565910645915652) (lf 14020088513050138345532) (lf 9298167905236374257692)) (node (node (lf 14563942549) (lf 1098986073163857970) (lf 14563942549) (lf 14563942549)) (lf 135804250415303) (lf 3211529) (lf 138551887888436)) (node (lf 4362346513) (lf 843877) (lf 3441021) (lf 15034024032)) (node (lf 94905178124558541550665754) (lf 7584194665) (lf 131951059927056) (lf 1004418175557320724))) (node (node (node (lf 3154255887) (lf 81367618863124) (lf 3154255887) (lf 3154255887)) (lf 14497161412) (lf 9445872513900345000124) (lf 1135012667535654956)) (node (node (lf 14698373275) (lf 972888576092618808) (lf 14698373275) (lf 14698373275)) (lf 16711950553) (lf 3359023) (lf 1008916279908368438)) (node (lf 10847144912192639614982) (lf 1941733) (lf 702640712344371216) (lf 1080987069293920352)) (node (lf 68723570860085) (lf 139104933028069) (lf 8855446040869469945872) (lf 134155385667676)))) (node (node (node (node (lf 4630683653) (lf 118753161838600) (lf 4630683653) (lf 4630683653)) (lf 138551150198940) (lf 13872528070710259286072) (lf 900822190524940316)) (node (node (lf 5570453523) (lf 134152364376102) (lf 5570453523) (lf 5570453523)) (lf 8781650092016033906830) (lf 2023615) (lf 1008926169741606956)) (node (node (lf 121508719730837) (lf 1098993770953326660) (lf 121508719730837) (lf 121508719730837)) (lf 51133398294557) (lf 3162443) (lf 8855446063959214129210)) (node (lf 131403384971407) (lf 16846250187) (lf 7084369458605781860368) (lf 8855446074954330406990))) (node (node (node (lf 145136138895364) (lf 134155183292424) (lf 145136138895364) (lf 145136138895364)) (lf 1153027620231151776) (lf 16980598971) (lf 119857237147676)) (node (node (lf 10537312389) (lf 882798990016839722) (lf 10537312389) (lf 10537312389)) (lf 51132995625029) (lf 17249050849) (lf 12482723892)) (node (lf 1269903) (lf 778331) (lf 3482023) (lf 8265069192104676802624)) (node (lf 31339638579221) (lf 16175194347) (lf 927851484065415184) (lf 122605478772744))) (node (node (node (lf 24740957888523) (lf 134149814288396) (lf 24740957888523) (lf 24740957888523)) (lf 1630279) (lf 139105067180253) (lf 102258474123308)) (node (node (lf 14496743572) (lf 909830483788398648) (lf 14496743572) (lf 14496743572)) (lf 9076798002144061571222) (lf 3490065) (lf 15033172020)) (node (lf 10805813393) (lf 1925349) (lf 1008885487810928656) (lf 1008919579651211342)) (node (lf 7010609527555859234970) (lf 140753663541484) (lf 8043708236831480463376) (lf 134155385258026))) (node (node (node (lf 9731956871) (lf 1098976175545794580) (lf 9731956871) (lf 9731956871)) (lf 120410416439435) (lf 1056891) (lf 123158724870188)) (node (node (lf 85835946946058649289785356) (lf 1062968266563715128) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 104576584825608357357961242) (lf 3359031) (lf 123157516910646)) (node (lf 102266259726474) (lf 6912794663) (lf 8855139796094808195088) (lf 1135043458961997944)) (node (lf 35738221977645) (lf 136355885498596) (lf 9298239956233342550032) (lf 846753699786227720))))) (node (node (node (node (node (lf 1106053) (lf 134150350864392) (lf 1106053) (lf 1106053)) (lf 68723839311901) (lf 7986667575) (lf 109961632120860)) (node (node (lf 11745222791) (lf 1062930883168108564) (lf 11745222791) (lf 11745222791)) (lf 1053962173196812426) (lf 2105595) (lf 16107044908)) (node (node (lf 86322065875085) (lf 16375414840) (lf 86322065875085) (lf 86322065875085)) (lf 138003407790235) (lf 3408193) (lf 9150593966940080570422)) (node (lf 59927477723179) (lf 1621361843598311524) (lf 9664036880) (lf 14630469716))) (node (node (node (lf 13221666949) (lf 882808885621522440) (lf 13221666949) (lf 13221666949)) (lf 516143) (lf 140754200477940) (lf 105563585773596)) (node (node (lf 12013723795) (lf 16375021606) (lf 12013723795) (lf 12013723795)) (lf 1728595) (lf 8658067569) (lf 8855274920576303972398)) (node (node (lf 8117414157133615939724) (lf 1099008064604700740) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68725718556701) (lf 3424599) (lf 963880284305670208)) (node (lf 1581201) (lf 68726792429613) (lf 8855274904083629555728) (lf 981902372551442516))) (node (node (node (lf 5033517067) (lf 846753699786440716) (lf 5033517067) (lf 5033517067)) (lf 1614019) (lf 16846119099) (lf 8265069172313467502620)) (node (node (lf 1237127) (lf 846770195413827626) (lf 1237127) (lf 1237127)) (lf 51132995510293) (lf 17248952545) (lf 1008911876090232884)) (node (lf 1826967) (lf 1827023) (lf 3449251) (lf 9150593972437638709312)) (node (lf 93696104730989123407855638) (lf 16040943791) (lf 1117002668415320080) (lf 1004400582834143244))) (node (node (node (lf 86321394720901) (lf 8117450174931155845132) (lf 86321394720901) (lf 86321394720901)) (lf 8486430125394151096454) (lf 141304224719037) (lf 12214255660)) (node (node (lf 6107389979) (lf 134153035546680) (lf 6107389979) (lf 6107389979)) (lf 66526963769431) (lf 3490077) (lf 1080977167783411764)) (node (lf 1843361) (lf 1089999768121016514) (lf 1080987063388209187) (lf 136352864600148)) (node (lf 1548349) (lf 16443662515) (lf 1080943082922999824) (lf 134155385405500)))) (node (node (node (node (lf 1204359) (lf 846770192460890120) (lf 1204359) (lf 1204359)) (lf 68723570745373) (lf 16577880279) (lf 837755296490618908)) (node (node (lf 1187857) (lf 1098981673104015380) (lf 1187857) (lf 1187857)) (lf 131405532717255) (lf 2105535) (lf 1080977167783411756)) (node (node (lf 121506572230797) (lf 1098986073834946620) (lf 121506572230797) (lf 121506572230797)) (lf 9224371956933029609626) (lf 3522881) (lf 9298023806540972556346)) (node (lf 1351139265865949226) (lf 7181262891) (lf 819734300642934800) (lf 16912449620))) (node (node (node (lf 4764803079) (lf 990895278289027080) (lf 4764803079) (lf 4764803079)) (lf 1564847) (lf 2056315) (lf 13423050780)) (node (node (lf 14161436819) (lf 103361072824358) (lf 14161436819) (lf 14161436819)) (lf 1089990970954113218) (lf 8658034785) (lf 9298167915131978907694)) (node (node (lf 188431) (lf 1099008065544224850) (lf 188431) (lf 188431)) (lf 139103322218653) (lf 3490145) (lf 113262583201856)) (node (lf 32439284441139) (lf 139104396091621) (lf 7600923328666862616592) (lf 9298167937122211463254))) (node (node (node (lf 13624254603) (lf 765688906225369100) (lf 13624254603) (lf 13624254603)) (lf 1613893) (lf 14020102025499227553852) (lf 1116978477548601372)) (node (node (lf 12282159239) (lf 134152364425266) (lf 12282159239) (lf 12282159239)) (lf 103367511432038939215052822) (lf 3195139) (lf 117661166649396)) (node (lf 2214830097) (lf 1013431976714764448) (lf 3375485) (lf 1638484)) (node (lf 66524279136309) (lf 8855513644349823500462) (lf 117657408552976) (lf 1004418175020449804))) (node (node (node (lf 85771571798154) (lf 990868890815528972) (lf 85771571798154) (lf 85771571798154)) (lf 13490503876) (lf 139104127525053) (lf 109964048203820)) (node (node (lf 14698127515) (lf 1062957271447273528) (lf 14698127515) (lf 14698127515)) (lf 14564384969) (lf 3375405) (lf 864791189650931766)) (node (lf 417827) (lf 7315693637) (lf 900805697044971536) (lf 1117010368754810966)) (node (lf 68723839311931) (lf 16846315699) (lf 8855401004873196158992) (lf 134155385520202)))) (node (node (node (node (lf 1409359877) (lf 107756703383560) (lf 1409359877) (lf 1409359877)) (lf 139101174472861) (lf 9150697582724241866934) (lf 1134992876326256668)) (node (node (lf 87970662170764) (lf 134150351552532) (lf 87970662170764) (lf 87970662170764)) (lf 999912930287337614) (lf 2056383) (lf 136347495596076)) (node (node (lf 103914654638221) (lf 1062952873401057340) (lf 103914654638221) (lf 103914654638221)) (lf 68725987057755) (lf 3227973) (lf 123157785346106)) (node (lf 11142328850567594852366) (lf 15906726059) (lf 927820693310439440) (lf 136354475212896))) (node (node (node (lf 108861718642823) (lf 134153572483080) (lf 108861718642823) (lf 108861718642823)) (lf 11806492703664705601568) (lf 16980599027) (lf 113260167282716)) (node (node (lf 10182981046450943836164) (lf 134154512121894) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8929206034056095482002) (lf 8657838145) (lf 963870381587218484)) (node (node (lf 1564833) (lf 134156257165416) (lf 1564833) (lf 1564833)) (lf 138553297944732) (lf 3211625) (lf 131954281152576)) (node (lf 133053122240658) (lf 138554371817700) (lf 9150449830861283524624) (lf 9298276029010826690656))) (node (node (node (lf 13624369291) (lf 972854491232010252) (lf 13624369291) (lf 13624369291)) (lf 125357748953282) (lf 14020102025498287898684) (lf 9150666010240467468316)) (node (node (lf 10738647188) (lf 1098993769745367090) (lf 10738647188) (lf 10738647188)) (lf 119311441649815) (lf 3293449) (lf 13825065012)) (node (lf 6509830161) (lf 876647) (lf 3473789) (lf 16107765872)) (node (lf 94905178124558541550600218) (lf 13577380161132323242088) (lf 136349106503696) (lf 1004423673115541524))) (node (node (node (lf 5301739535) (lf 846758097832951828) (lf 5301739535) (lf 5301739535)) (lf 12175328513094792527882) (lf 9445872513899808129212) (lf 1638444)) (node (node (lf 1286173) (lf 990907372917112888) (lf 1286173) (lf 1286173)) (lf 16711885001) (lf 3408175) (lf 1117002670965456950)) (node (lf 1400875) (lf 2007269) (lf 7895909104260166680592) (lf 1117015866312949856)) (node (lf 33539064438813) (lf 1135043461982863588) (lf 9150593946049359642640) (lf 16376389736)))) (node (node (node (node (lf 10000375941) (lf 120952453529608) (lf 10000375941) (lf 10000375941)) (lf 138551351550108) (lf 113643749955258445145505848) (lf 102265050841116)) (node (node (lf 10134659219) (lf 103358120001574) (lf 10134659219) (lf 10134659219)) (lf 7584096335) (lf 1958111) (lf 1080987063388209196)) (node (node (lf 121508719730829) (lf 1098997069488259140) (lf 121508719730829) (lf 121508719730829)) (lf 68725718605853) (lf 3162451) (lf 9150666026733141884986)) (node (lf 1071961176664260750) (lf 16846250155) (lf 100065222246416) (lf 9150593980134220103758))) (node (node (node (lf 145136608681990) (lf 134156257165320) (lf 145136608681990) (lf 145136608681990)) (lf 565315) (lf 16846315739) (lf 123155772080156)) (node (node (lf 85771907383428) (lf 972870983906426922) (lf 85771907383428) (lf 85771907383428)) (lf 51132995624981) (lf 17249050817) (lf 102260219002932)) (node (lf 1564827) (lf 778327) (lf 3539313) (lf 8855365002464456196160)) (node (lf 33538661834773) (lf 16175194343) (lf 109960827142160) (lf 122609640030216))) (node (node (node (lf 24740957921293) (lf 7231970430594467725324) (lf 24740957921293) (lf 24740957921293)) (lf 118211393167559) (lf 139105067180221) (lf 13422198828)) (node (node (lf 14496825494) (lf 945859281344233528) (lf 14496825494) (lf 14496825494)) (lf 9076798002144061472918) (lf 3326229) (lf 16107044916)) (node (lf 12953329821) (lf 1990885) (lf 1008885487811190800) (lf 1080977173689270350)) (node (lf 9224227824150620029098) (lf 7718199347) (lf 8265069165716397735952) (lf 105015977410616))) (node (node (node (lf 11745239183) (lf 882786895388934164) (lf 11745239183) (lf 11745239183)) (lf 129206509461643) (lf 1007735) (lf 131954818023468)) (node (node (lf 85837127663781805736280084) (lf 134154914824248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 121510733439179) (lf 3424567) (lf 8265069186607118663734)) (node (lf 128655344124075) (lf 16040911047) (lf 9150287701274697891856) (lf 123159127523406)) (node (lf 35738221977629) (lf 138554908754148) (lf 9298275985030361579536) (lf 990868890009567240))))))
set_option maxRecDepth 524288 in
private def p14125 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15462a8834a844b08943ca40ad88061072054c0ad015205324f7c22b01da05324f6c32b06a11e8e07681e28bc317843d985fb05421e8a2f0c5e1054a0a8c3cf45e18bee0a7c2f049eb879a022c14d49e9835a279e0af821712d5279602689e2870f0e1c12949e3872e06024dfc215137d278607682b48b4707342d149df87ce0ff21fcc37107f12776016816c93b70e7c0c140cd819a0722298c0a3036514561a5853108a10cf6065833c870f0e1c268c4d10a2926d60b089b493b3008c12d4441845611024ebc531069527561c08268898f131c4d649d3898e151a4e8c2f301c1273e25e8546939b0d741b283fc939706ac1da49c986ea05c24e3c477138b124c1ee4101846e0404273850c93870ddc1fe49c181d203ac00949bf81da262a4dec489092211da220c44103c226ee1f584a287770eec0ba49b9804a05c24dbc44503c525a61038968936b131c1a84537868a14da4d9c453136314842834971817a25c20ebc17903ad26be1768436927312f449c49ad82ce0d424d5c02304b126a60a180d6819f033c0e54997888e0c424c7c40701860ab24c6c35f036d25ce00f806a92e302ec009496d8192072a26ec4dd046d25a625582369273058419783508ab703bc1874559827a025a2a9c4b5046d137626e850c8aa325a4080454b81ca040229fc5030a7d151e0b382f3129d14f60a180de8a631484296452980a201644aa451187820f7219ec25f05bd09de2548325069508fe003800f017d00e611f803881cf0cf40734239868225ca110c22112e1089e11f896c832f088411c4175844e065a0b6c16d02e905ce0b681728487090c13b450f844224e211ac221046908ce110823284a708fc12945038a22143a273c53109cd137629884dc89b7140c26d44d98a061362279c53d09e5148e2a385228a4f151c29345218aa6154228fc5530a5114062a9852089e3154c278433f8ab60cfa27ec55b0a01133e2ad84fc890b152c28f433f8ab21212002c4cf00090b3e013895083ab088c0ea41d78446075a166c33f05990ab619f82ce84f3090c13c4245848a0ab21a5c33b0695096e123825a89d30564274435386820d4a4b5c2291319258e1238996856b08ac4c7424d849a0ad2125c24b12d522961258962833f08bc0cf429d868e0a72184c3430611095e12382568513092c144428384960a0a140c24b05010a5e1a38296852b0d1c14a429b868e0a6a0e5c22d03950abe12682ae83cb08ac0f241dd8456077215bc24d056d0ac612682b084d3092413442df868a0b7a16ec34505b9072611681c884d7092413542678492099a131c24904c509961248264850b092c142428784960a1a16dc34505b508f6114823c86230d0c188430d86860c32185c34306150c3e1a1830e869f0d041a7435186820d420d8c24d0361226642288a5031222624d3c109029913fe2a384fe934b06644cfc0510301096e1b9825a8a670eb41d783668107021c041801284ab08fc12a44e9867612dc1a540af849a02ba21ac20306460bf207fc4af05d20c8c45b81530a6603fc28884e885fb05644cf40e781ce10d415482fc9347058c06b49a1868a0d0417c4977845a03240e445458a8e151245bc33b02a60c8c1a548b5912a248c160892a87e312242488470817308fc00e80b912ee0952057c3f1015d0ace43c88b7058222d2057c0af0565267e19d84b7069614bc11b41e1845607824cec131133704ec06b49998272051c06b49978052096a4cac99302b604ec09242b5814a0ad20d8c343068a0aba0b7c16f0361264e0ad80d69323093405282b2931f10f40f0498d897e08f2295c24d0565135e29c852b09ad078e11581e2931708ac21e81e2931303b40934987874201640c14985894a11424c1c37702e10f1e1e583c706cd094611f825086a7131c1a949818b7618bc02f86768ca717dc02f865292ff129c228497d84560f8c1f381e483bf08ac1f183e703bd1466295851892f700840b8497988da0fea4bbc51b09bf140c26f497586c20d8c22444cb8452132c0b5823c92e7132c1a84971895608d2039c0730972128a070c4cb01c113e62a584f8844b1a141d2879881c30d040b583528103020404b40dd81ba04cc07041c7844a071a01cc01904a600e44b7c4d50a2925b600c825292d7013c14145cb854a0a7c2e544f58ab613d24b4c52d09c7154c271496782ca10de06580de80e710e421b836680df01bc004807292cb10ec196847685330d1c045829892c7013c143452f8a1a14c429749618192059406f495f845611141de84a292bb0fc405781b68a9b0f841b3840b07f913562a684d4885b10f42514429885a1224214495b897611c22a0c37711fd14ee2a0853a92b30f541c2451d8a3a152c28943ab87aa0eaa4abc04d00d1253e1a083528143092c1d080590509027e050809f029913ae16c841688f7253c2754299879a0a6212cc24704b111e623c848708f525561a3829892a7152c28e4951848e096a4a7c54b0a6914de065814c89a3134429b494d814602fa1dcc54b09d50ed61dc835d0769033e06780cd00251c3606380c5002508de11082368803028c0db43fb88020d7c1fd41f183e21c324a5c0a312930f9c0db4947826604ec093494582b6250e06480de9283123c246810b022a053249fc48f090e03b40f0493d8eaa0a942dd493b803e02fa49cc1590469) (ReplayFast.packedGroup 6 0x182e196855a8b13275c51340c381860b322a5c2a5053e162226ac03b000b1354002444d83ee152a094c44d1205034606881ca820b03ec0b94103820604a4082459d81ca03fe05a80fe8b371b9c2cd82a10dd116462ce81cf0b2117ce3c583a50f1d17c61d2873a8bdf0e943ad447b81ea07921c2c37b02e611ec1c2452f8e7e0a843a242d7806a0b5c13444e9894a107224fc4e90a5e127a2f4c2a10d1d179e28c84948bbf074c47345dd809a01b22edc68b0cd607bc33845d9814e06da2acc1e30f4603cc03841b189a2094a031c1b10ab1010e0218062885b08ac216453b8036095228ec16113d9145e0a889688a1f059c4d7449f896e143a24dc21b043e03b40f2449586da089a246c09f017d121620281c6877703bc18643ab82c20d3a1d4c03504c90e3e09d813302450e36019814c86f3057403e814c868b0e8402c832d050d0d0e1e283668683124c4aa430580ae0c14143424b8916124c238414b82be08f20a3c37912c504e628b853b0751000e4cc80b1000503ee1dc84d2814b01340c0400381f6000c08d8a32800703ec00187c3028e126c3e481cb0f8a1f4405287cf068a0d0c1a0894b0f961f1c0dd81c50d721adc15486b481f7125424680fb02960eec0a580fb000604e412589f70fa1092e0a3849b039600944c189b906be0e34012824a871b1fe43fa844d0fcd04e60a5802501f6000c4c181390fe90da60518347931a26e209cc49b004a051c09c89b906d20d7c1bc81cb04961f343e287bb05f700b4144c38f044d092e24a81410232087c10e81a712e6255c0088245836e079209cc48d093600944c184270fa204e405287f106860d1c17d824504961f8a122c7f7093e12343fc87ef05121f741ee818707aa1a8a09cc139091a08f4012898306861ec43a187e1028e126c1a181d103961c0a0a5c7db000628c43e140fb800628ac4fc87c280b706ac0374003800628a402d4063830a03ec031405b871a1f6c3fb8485071a016c24f814b091a04e40d887d507ba1ef404b83d5012209121c6c485000625443fb89f70fd20a243ee838d0312006c1b582530756145a242c0030fb20d0c1a38281084b0d744dc43ab8a760eaa122c34506860912146c36b12b109162f385f3055217ba001c24500060a3401289830ff10d0608e8341068628d21acc02d071d0a9e327805f0bd10a36122805b0fee127c0a5848d068204e41a383d507ba1e043ca82a1012e1752122ca2b000501160ac84b7032e14bc2744003800604e40a0805b146604841a08343066211b43ed4003854e1f6c153805b02960d0409c8343068e17c400180a50fde0114122848504da025c1ac87eb0f7e0a3404885d90bbe0c542ee4359854e17c400187ef008a0914242842506b11216246849b084e2682212c05b029604e413687ed012e1f0414680910bb50d6615385f10fde0bec0228692848b0294246849b068610943f987f105f60ae43d540458be20a9c00187ef014a01141a0834506861fcc3f882b90c15011620c80a500b6052c1a0834502720d0c1a382f904da025c3f887c10fda0bec51d40038be20a9c3f480030fde1fdc1b680a50fe2006c15e80450a3a0952001c2a7014a1fc415387ef0be20a9c3f4801b0fee0db415e82550a2612141ac82fb048a000c3e0851b09b2006c01e4693891a126c21383430f55182e17d87a905ce1e9a2f8c7f5054f27dc153425d84ba09ca2bcc2f707f50a9e0d8805b029604e40a083430fae1f4c09187d505f6182c15387bd012e02442bc42a78fa61f5c0d887d505f6016c24a805f054e052c1a0813906860c8c04b85f08c170bec1a083430d26182c191869c947f028c0dc45db868a0d0c1a385db055217723fbc7f713ee2662502c35b140928f617d82bd0f0d28ee048828d0bb90dce1b982ce94730d8c0db428986860d1c02c83a1051128de05183e7037128d6236833494670d041a1833292a30d0c1a38283050200241ae895094630ddc4bd43bb93ee11c203cc079077528be0168038945b12d411940a5868a0d0c05241b187ca06c2052c0a5056128ae1ba89b894530d0c1a383950501289e2548456944b111c07a81e2885b12ec21644d189a20e122acc0a90a5509e60988558808b011413c430989320f72153c2a706260c2417d878694470e5c1db4a21872e0eca50fc3a1050d2876077831082e70dec0168172943710f423949dd86f6277250cc0cb05b5283e00f8a0f017d285e258823509be1072080c151020115261b883fe8a070e541db44df8a06152205bc51b09be02da50ac1b3036a002c1af81709427002c008806c94230034036406b801600440354a0f802201c2501c35f14052836016803c84f30bec13c4a0b8076282626b83848ebb1284247875c940f0f94295438f80320e3a502c361076d280e1b283b6940300640178253071f146c26c803c84870e3c12149ff872a22924fec3e507ed1d7e115822f0ebd27ee0a2813701ad27e61ba897a93ef00944c149f58a32094a3bac11b1275183e308860f03de185a3afc04d02f91d761ee85c5845e08a40d6422183de030c20381af039a071c11084cf0a0916f62e285bd0eba0a8c2e145bd854a0a7c2de45c58b8a1d7c150877493770fbc4dd44538866114a4b7c02d003200f44b7825093e703d4223830c8a2b12a428a49f180f601f4009423982d608e20b4c169129d)) (q (ReplayFast.packedGroup 6 0x15542a78545067e0f4c20d41d787b61f8a07ac0f5088e28940f0805912ba1fa20bac1750902075a4a7c4f70359252e0d4821e871b00d41c648f781ea111c4f980af03c11f6e3d881228fa7121c4e247c993fe0a1c1ce84768cdb056c4ce812081130224009451582ae1452032c06500ce11f2205c43b08e501c60258070871712642458426871302ec205437f87160d541c440e786fe19b2061c0e70185091e123894a887f091c21f4589848e16223d8c247138114ce12385328813091c20440eb848e03aa067c247019d1c3612387d28e13091c384454d848e1f221a1c247068514fe12389f08a3f091c4b843c7848e0f1a039c24700e5129e123854c88fb091c3864013848e004a1b3c24706cd114e4d8838284a3006c1284141827e0502043c15308a500de043803688af0bcc3ed427f878a09fa041c2470105114e254845280c70f94031435381121ec20b3c16705da0d4a22ac16512d5113e35f821887af0f5c29f8a2c81cf147c0734423894e0e94227440b848e058c05e897113e2019404b438388ae11f422a4357879a1cfa161c4210846128a09cc35702710ae616382c111ed09561528586816f102c1c1409b803a026c05b825482a30b0c15c891c829f054c0a8814f0b651a7e13c81208187101c06145618982109a280c49308e9131626284c1035913de108814a815b074c05642c98592140427b44d582ca12fc109823c848f091c2b0441d8916151a202c40503a21072242c48511a9092601784d4800b001401e40c38552030a123c247049209ba228c15b024204ec06d437d886212ac228410180be04020a0c14109450d661ac849480630df401843ed884e0b3624884728557085c31140c181820aac16642af87da0aba0eac9ab03aa048a349c15b13dd17a60ad86928aa30c8c2a8439187220e4c251442b897210aa2c6c58d0bd21a7a0b0c4c302c109fe042827e92970fcc1fa8366928712fc50d49378036094a496c9f7085123e600e825291af006c464c36d06f606c213fc27f12a91ea61e087a88d6f05940f8444592121adc42e43a1888a079202cc05907420602461c2f701b921f615f82cc8fb7059c4a1440d881a25b2311c4c50fed186e1ae836507fd183e1ca87db076507ce307862303e6186a3e3c09f017e034c4d3471b826e051406c46b78312230a0fac91b031223220e1c1f503851a260be80510d6d19ae206842a82df1f1c444409d813a05ba0f7c6890d1607bc3354689840a07ac38d466786de0db449b458993820482292c6670ce2074434444fb8c721e3c192878884b300a412c44cf89521622242c87d0582235a0e1c1cf035e10cc24284fb0385121626784fd0909147e28f85248aa3054c2a848cf819621260ad80d88f5711444d887aa9073130c25e83fa906f10641fd47f981ea1fa4057844703c11fde0b2823c8feb0dc41db43418276050c1a083108fe704f414883108fe3059c1a947ef936608d23f6c13d06211fae2488487084d1fa607a8996887f10fc22183668fcf0f044aa47e387b2128a3edc04f0fb505a625e81688fc313041ee47dd809e01b23edc1ab00d90f7e024804f12a905be1ef816e8fb3005401d4529878214a44f146e5854a0a8c37247d78b761d54150874c8fab0ca411c47d387e60fd41a147d180b2287a1a7c167069d1f3e0ed89da8f9b26ec0da43e987da0fa425147cb87c60f8425140ad82aa12c405681968f7b0ddc1ff46bf887a0792330c8a5088a0e840f14409881610241b34533898214cc20483f3084d0bae175825f04e5010604583cd0cc100fe237812280030104000803e8ce7098c3a1866d8702128a075c0bd017608bc041814d01d625c2330c299130e067a282c03304c913760aa823683e3032406b409382aa137404941e983e2141433081e90cd914160fe81eb0d7d07c633981f10d8913fe3de892483ab009c12c41c78a12141427f84fd03aa071a3d3c16705ea130c4a7460b895a1e9a20ac43b0c15034620a80d08edf08544f0476d8f961db43bb82e30edd0d2e257834a8edb1f2c174876c8f971d943b382e70ec1180630086708f7b24b4160889684871ef43ab4047808e090a3e4c70d13451f1e47882c111f11f164038837058220e23b6c2e50ed91c2638680de8cd300bc016884883db07b4312866f03ee1c2230ec2ef086d181e18c878683db181c10181ed0cd1181e30381eb0c391f0e06b80dd01960be23e0c1f70e151efe05482b08f7b0a7c3a643d7896a0f5a301c1330286025a2d1ca1d0661121624281d58256075228ac2e906421452018c03102d907ce0f981f50c591646195855a89bf180c1e783fc815b137c056433d85de0cf22c7c58f0b2216da2c7c5a303a607442c745a38b461b822efc5930bbe17223ddc2a50e6d05860b0894e8f63098401b4453864a114a3d5c4b104691ea61bf826a8f4f12bc25887448e870dfc13143cf86b60f3a0dfc1bf119d188e0f481ff0402188a37bc1d30ded1c9e393872b05ca1c921e7c35d079d177e10085de8e7f0e641424703809601240a646e9800e002404646e78736060235cc26f04ea0bbc13546b780aa0532038c10700e11a8e1cd817e8cbb00844ab460386c60d941e746018c0618040f6865c8c0707fc0f486028d3b0e441d9434387920d0a302c20d0c091a4e07781228d1f054c2b6464f8a560c42229c9d708a5) (q (ReplayFast.packedGroup 6 0x344b8436786ce06c4048881711ae2022294c3ad07b205fc2948381085906c63fd8855003206c442243679042024442c41b186f621640d8885481cf225422c80e706cd1cbe4768901103e1cbc451477f92b610f410c477790be23140c4890c8ecb27dc23c864593ee19120f7c1ef0bb51d5648b890d10660d64458474791c6205446d889f0e5f0064464472d87ba09bc00187a88273094c09c81b08e1f236c4b7889e8def18e402f85cc814f029c0db417b82f60862376c74709451b9e0b284c90479076e11d81db0945179e0b985e709d9022e1e6808b033d1b9625180e7082d1b761b6836f12091b5600c801d10051b26387880f10b517c62f887368d7b066c37340ab8156078a305c0a70371083630587b283ff07fc396820d0c4918d635e8764808b1d54022872283ff08040ff86348d371a6c13446bd808a1c922f1c5ad05461cba079c0f30bc617e415187a08bc70a7c15285e28d4302bc163420b84161b0c30a82070dc51a6e4ba80e68a931f4414c4117887e0c32086c117021a0532079c5fd0f6a0a843d240a7814e03ca163c8b5058e152234cc49d091e109a140c39905011a1e4a483e70c1b02ac05388bd036917561cc82868b9712e4213439d897e18321ccc3990739166e34385cb0baa0a843c045978b361b942cb829f0b311a5e105820f04061b2234ac6df0b2a0a9436e40a180b227ac05046878ba61dfc151879484ab1a1c12a86848487090c3aa4651857a24a2324c7890b9a0a943c5453d8c9215f4150865089d70dc42318391076502b617280ac81370b0404d42e9826a14f2075c15b01d5082e10582e888f70e042754405828a11ea1e2c4b108090e7e256839e84ef054c13b427b878a09ea01bc0c7006d0d9e1d783ad06cd040610181008d2316b43bb8734810f1b8c35e86dd010e1852163c2bf058e2472252c4a50f551a064c8831085b30b640e686f6848b074c0e786ec81e702ac0a64011802203cc122466f89561fba322c40b0665070e0e1877889f70d2427d461f8c261b0410386d489f713ec19083230c891816337868103a6197a174c2e90c0a19d2221c21f0886086a180c3010661183621d84a288ef124c23b42e9840207fc30642e7896208ca171c2e705c61a84172869885c70ba4171869a85cf1a5c1738694889f113c10f406581ae019430142e985d20b9e17386908c2f039c435461184161844102861683d707ac101861e92e30f7c13548c1918225624b5c3af075a0f6c204895f08b2075a4b4c1b709351e461e987910f120c7431f48ef84de039c35c45298a52278c006826a87ef1e1c1fb48c180e209e2267c325099d0c0e18181d6917b08ac0a646f586d60dec37a48bb803e1232427c48f09420f72184c4890611203e427818710a512be25787088f07203c0c487fc8e7723bc42a818911791c3e387818b030a2302387c8e5031222ea385c0cb082d07ce38781f283df07bc38581f90e751c3e101820f03ee1c3a389c4bb08e5082e0fe8209041618b222fc45f07260eda37aca09000112be00f80dc883f12b420f439f895e12943da4071803e01c20edc39f03b511ee053878287d3111c23d41db83b605fa148c3e90a55070e38986f503861b420bec17d02fe00241ae8170806b00d4148814c90d7000c134408d802202323a3c78707fa0d6c20b42c7858e1522378c6f10e8d16862d081d10b651dde150872e81f703ec01e472b804217720e1c1c30eed091e123838a8dd70594246441386c21baa117c2c110d502a6054852a83b3104c208836682f708bc0bd81d908fa05321cec39d09451bae1b2841685b31bac0e7872a806b00d416c496382b604824afc409084d256606980d50299012e02580689187230c17b892c92af12e423947ed92ae1fb43124957840a080c31a495185ee105a44ac4630f0d17262b7820f0b91224e3c383668fdb083c39641b186da06c2268c36d09a224da3f1c02d06f6282a3e6c70300d91f2e260843d075e102425183bf0a651ec63d8814c8f8f028c00946f1839e1bc233cc5850cf20a8433e47838f0606da335c0f3002503c607980f100250b6616c89d48a7f14fc04b464d826a26a230dc22d01920532261c2f5098619aa221c15d0c990a76048883484f709ec22187ed053917be193898487070c9c1c14107891a041c0a64549912a224c15e889080ab01540a643e38cee0ec62f7875685070a14141839d06190e361b885490c360f841f181d70761000e001838c81cf000c07341d78006075a161c00305851efe00187cc8723000c1c8469380061a4a3c9c0030f8d1a2600186888f1f000c3df40eb800603aa381c0030e050fa600183e88f0f000c3e54673800619ca246c00309190de60018378885b000c2164783800626ea326c00313dd02a600180a88883000c2204073800601ca31ec00312bd027e001809e8947000c251414d8006053206dc15b071e036a303c003071a099a2ebc7830bae0a843cb4039812200e2052c0a506ba25ea12dc02904b515d61b183fc880f192c32682a50ae9071e20381cd035e071c11a454f8352086a240c2c712dd0c7e0d587d686370c543c8879906361e2218ac48106420c543c94319862e1e643c8831f0c7d0c5e18c8645062e18f2240c78f062e1e1a18cc319064a1e4a1e9c3d30646181a1e9c63d062a18e219fc00714210cee254833b12fe) (ReplayFast.packedGroup 6 0x6a402d89930bba043c4c1811f084e0e2c3f583f1080a126a087c02100b6264c23e804f018a00fc06e82f505e226540b88a3106be1fac389852b0b4500fe0e38a2b038e043c0ec815b133a086c01f866c843727e40e3c1d9021e071c25d821b023a27dc12583dc8437043c25d81c713ee09120e3c10f03b212ec0ad80dd133a19344fd8537038e048c197872d05f1071e0ec8993018a27ec0ad899d0c9a14dc0f8810f13ce071c010897b146211f41af804f082a0adc135811f043509ae0878a31097609163e98472838f06ac0ec8993018a27ec0ad899d0c9a14dc0f8810f13ce25ec518872b06be26fc3a3824503ce047c4ad842f0e621c5437d87850f1a173436c81550962071a122c1d9021e279c0f4861e84370b1c0e6c2830c0e074c0e68700821f043c515821a821f091408781a9062d043e122821b021e09aa0c4c9350312232a135c1d902b602ec05e861d13a60fec0d587d30612213c13a896d01a61f3413586b50b1e05c41af852b07760c5441e809110e109ae427815b0c3a1b9c26481090e5909161fd822f921223c448388a7104a0dac17d421b821e07640ad81f1043608bc0d482d8845f07644c9815b133a048c06389fb0c9a14dc0d5826f0f5200840b8835b0f01086e08783fb11e2222445388250902240a087c10f1456043c0d481d902b607c410d82d903b2264c06389fb02b619340f889d304de280c502833108f61ae418187e6843707644c980c513f6056c4ce864d0a6e043c10d8a0307f61d1c3a7421b83b2056c0f8899313f6043c0d489d304de27e4336821b14060cc423d844703ad081e1178842821f09ac0d481d902b60c24427896d021e042c4dc820705b1043e184896d04d606a418781d9021e19b40f380dd05c20c244b6826b03520c4c35a82fd04890a0e30386ef039e1d02117c22f10d109ae08781a9062607640d583d1109e0d9c13581e7023a037417085db0b5a274c24f85d284d7056c336810b137227dc2d5820786b618741378275000609ac3d58958821f06a40ec811b021e00844c9847d009e081c4c980c7018a27ec0ad864d0a6e07c40d587d30fce0a0c187c9d305b10a0e3eb86b906620d8c327420783b2046c4c9802108fa013408f81a90c3e1f4c3d181ee83b30a0c0d481b1040e0764188830e862f1c8c3ac81d30d950c3e14181a905b206c20ecc3af075a076416c42e38e4619dc3d082030c5d0a0e1038283075e0b8c22f83ad03b206a425d83d904de09d41778219034a08ac2168a2b0a521b941f5899d0d7d0b8e187820705060ebc0d484bb05c60694515817107b203744ce89fb0012002c13782ef01ce278c148898b058e07a2171c20705060ebc1d681d9035206c402d89d304ea0b840d583d10a4a1e8419e82e30d8a1bdc04883230ae10c3e1038283075e0eb40ec89d3035206c425d805b062611bc22e8a2b07b203744ce89fb04de0b8417786e508820b8c29281eb83d61f0431342e383560f4429287a1067a1b1404882fd0b590a0e0d4820709760a0c18782e3133a27ec10c843d12b6260c1bb83fd00121e1c35e897c861f0c3c188c30912d90c3e13a82e106260a0c0f38207097614444e981a9036206ac35a82fd0d210a0e10384bb138e081c25d851113a60c3c4e984bb0eca0ccc4ce89fb08160ddc0b883fd0012002c3c3873f05050c3e10384bb0c8a03720d8c05b03560f440d8898113a60c3a0d8c1b110b10c3e02d81a904ea0b840d583d106ce16b42e985870ae210d42e642e393ee0c42103c1a905c60f6c02d81ab040e274c4d68981066e0dd41db8397043e28940f685d6840f131c0d482e300b606ac1ba83b707260e5c1ca821f064a0b844dc899d0c9a26dc19c87e7040e07bc3d0830f0d221b1418b82fc864b06ac13a82e906490cf6418880b11ae209a192c7e70fad0b8e26382e313a60c940d48604864b016c17189d3035626040d4861085c7131c0d4833d040f1a2c30486850a4a19c4192820701a20b8c17e433d8352016c0d5833d130218463f685d7843e1e8227dc6970c210cf60d4805b0bae0c2419e821f067206ac1e886f10d8a13ec3638755105e22b448a80910de91bc619c87a103de23dc3c8886f1096219c1ac87fe8baf131c0d485d68d8f062c490883b11720d6449946c58ba6017c31f45d783560c244b686910bae074437e86f90542167a35dc7ed0f421d543c18189118e23141ac889a898f1aec263805b0d7606ac1e883670e5e13ec2e946bb80b60ce44e985da86231dfc23c428393a60bbc19c83330976102c21d8a070621014e0a6829100a60a0a35ac6f10dc21b1c0e886ba8b3316642d981d30bed181e37086c503a21ad22efc88f037a234a00ec01d003220122d5c5ab0bbe171a009c003029a181c04280128de31bc40e681d30e0d07660ec896c8fdf1c8c3a785bb0eb21d4405686ca8d6711f44c942d985b21aca122c739048a1b0a02ac05100a91ace37086b303a21b02035c06b12751eae042851e8e07034c38189728f4b0fa402c87e88f0300843c047a190be211c43083590ff9176e0d583d106ce16ea0f9c1f30bb51e5612383dc8c7b18f43c4c309084d18f610f821b01da13041bb8421130618f4004818112fa0ffa3a3c52b02dd0efe22d82c2877b1e1c3de4247877a0efc12347138fd61c4a094c1291211187e1e8874683ff07fc30f478180da)))) (q (q (ReplayFast.packedGroup 6 0x86624d83a10926229414a41e5845621ac1ad897a814303b411580af0ede07940ae82b10a56111c1f4855b06c621ac05041e5815e08ac180833105fe079414c819d10d6000c1b0899f04d1067614a819d052d07fe17a800105ee1f5a0f7c2f505ee090a0f6c0d500021c0a0e8c00100dd00e60168038834f204c0a381a711a903ee01680fb02e5072601f8001035901c600a836b012201c201ec37b005a00f426b828c837f051c01f41a7913a0d6446c41a389460b0c4e684a6830306fc444416f88f204544a0828e82c71224166415d8016003c50987da828307641bb8892827f1264250821b09d6027a087c7cf033a128a086c2ab0359041e295810e814f237446f88e1147a236a04fc48b08ed025e23e8096801b034c05e80bb02b6025c006805101d6027a04bc1830302020c34940958eae16ec151874c810f19fc2c282a50cf901f645885e7121901ee0ae869e80e30f543f1406785a602a2032c2410491000603289f700ca000403d806700e2125c24780bb0eea11d4115822903de1f92033c00100f6019c4c18071028a0524114800113f2043203dc00102c6025c301807b00fa021a047c48b092611ca038c00102c6019405e80bb071214fc063807106f10196000816300c90006047814902c6025c0008a0f0e35023e000816301be180c17488bb01b901e6214842b07fd015e02b83070281000603c809500021d7c460807900020134010854c8023116423186e48003004400040818e4a1bcc0e887668023283c03c400182c607c40d3801105ea0bcc1768079012a023c4ce89fb135628c44bd835f02de031405481ed00020b640ff401180f227e40d3807900220bbc17b8a0f004202540b1808f0a9a013c0a380d7018e27ec4ce81f1146225ec1ad835f0d7202a40b780c500020d041cd81cd03d21e4419988e080ff289418a83348023020403c809502c600441168106802301e404a81a7034600441708163004228c44bd87eb0d320d741af8957014e123410582b700fd00460b1821f043208ac21e8011020f032408381f0802308ac0b18021091a0042040c1a700f202540b187c3003e27dc1ca848d129a04fc2478497089e11cc10582d90fbd01fe309865f0d821b4421a86cc80f30b840b18603012e09e404089a300fe02c419e850f05e607240bb899f00b20d841ae8365058a18bc3a886a90e9a1d3c3a98079063a0aa416441c9873a0cf417982f502c6180c04b807d00f6268c13c81a7004a1f1c22781c905b21b2433b439d8c0628ac4d1433d867a058c04b807d0c06268c040814713720d6c35c433d82c60cf21cdc44f03b90e5e47682b91105027e069809f12b219ac3444307860e0a1a1cac0d1081a0be2159c365050907661ad857482df07c44ce80c5089d0006159816f0f8a000426983b903b20714242410d823e0434221848f092e11c21c9c667124a0dac49341ff8e1e20520f6c1ed056a07fa1c5c1fd04121892008c02102e215341af8010867b06ac19e4367833e022c3a1433d8102090a082c105000100460268010851f125c23940a7814e267c0554283851e14bc1528282866f0814337405b80de007c02d432f80be196a15fc2bf11d102261a48088864b08a41ce43158426250a0cec39b03390b1621f8680820f007c08340b9858a02e2188c04f0f910a4611486ea806b127401a4261881e09320dac261052105362c6854b0b160a8c34640e78a7a039c152853d029a039a055c1b7015606d20d9c6650b060a9433141a5814610040d281b2861f07ac30043038a92022a171c7bb0b590aee51580dd05e619341ba83b30d3a0e5415d419d833a267a15dc9550b35055e0ab868e856f177c47342af804a123214fc48307ad0a762f1873685370a74432426992aa0a5c1e482688523021414d428f8b6a0a3c2d9408d847e123404680be851f0a7c15285ae85070a8c39e426b851e09ba044c39f095212cc3dc4085810a0222122c93d0ead086e2458500829b0a7c2b940d981b2045608a810b029907663e284ff13ba0aca061c59f0b4a174406185ce834b0fbc3d1415188760aba087c10f02a2194448f410f9262248c15d892a81eb03bc18540e78a7a15ec1518646818b18340db40878a3e264a02dc1110f9900fe01f84c100b6091c0438533075e0eb405b895f01ea039a043c03f00b6091c3f0405b83b20f64062854f03b2016c4fc8a2b0cd9016e01f86230982103402d80c5021e07640d286990f7e0e8c17a82e1145607bc2ef808683b300fc062821b03b20e2c2a7821d93ee28c4336421b807e043c17a82f7018a06ac10e862303b20f041e1838b0d4628c435d867883b31f8401f41a5877a03d64fb89fa818b08ac01f84c1081a03d40d2821b129613dc5158375071a264c4af87eb018a0d941cb8968834b00fc2608795007e130407a810f0352069431e40f5845600fc0ec80f504370eb43e541d9807e043c07a82470e26108421640f5807e043c17a840d0356069407a833103b2056c4c48a3100421cac3f5855883b300fc087862305ee06ac037898105c506c6325805f0bc9016e02d803f098206a40ec810f05c20bc417b82f506ea0f640d8815b1372035c4fd80c5071e25ac14883130c6a0e340b741d993f2016a0e3c11d07e1016e02d803f1186176a087c92d01b9016e02d803f098227dc3c4405b804200fc260840d0356) (q (ReplayFast.packedGroup 6 0xbbc4a8411181ca05e40ba40ad82fe18fc08881290c4e0584091863b035615c430a80ad0c7105fe094862702c2048c31d862f08ae18640bf82e50c7105fe091863b02fe058425880010ae205540cb85090c5e0bcc293825d131d05fe0bf81290c4d05fe0b081d30c29058632188c30c5d04a60b081290c7d05860d4811182221902094c9d10c5d048e31782ef04e600042b881230c7e097c150863682470bb43f8812305d618ba091c0010251044600082a50ae1043605780d112b903be243823b03c103a637986cd0e2206bc0d340db82b61f0a050c0db081a028206dc3e7138502861f3819d036d01e62cb85e103a60a0a005c079042a0f9c0dc8a1300f2085451b83e708da06e4005800f014101e61f38079037203a451b8a1312c501e607689bf00f20d740ad89a50c361a1a03cc07913bd025e22c8463012e060c0eb83710d39036600089e8812f0f841b883fd00f30fd403c8459012e0eb420481d6812f12e403c8459012e11ac1fa846913f2251c06c409787e60fd41e380da80f30fd41f98097093203bc03c40db8002043204bc939043a03bc04b80db07ea0c2408881138002166a088c113017a1c2413f840881b7087451880ef08da036a077c21d08b60774210824700e503660ad81a301bd025e233845b030501560ad8055012d03260ad899d0245029e0e3816281030004006401382fe04440e6836106ca03243854003814e000c040801305da000406c832b01de14742f48239090e1644186804f142606b429589eb0565036600982ed02b6029c040816101b219340e4416192720ed206cc0d91272004c1798081014e096407b83e3072601ac497809b124d036600982f512720fea053c0130352029a054c0010fdd000e00982f302b60bb40b081ef06b6095c054834d12720cac001824101b20c0c000803f129d05860ad80811335036606c8263034a03b44ba410b80020cfa054c15b06a2121c040801305e60bb406b864d133a031c16b838f07520d841b1826900ce0c3445240818026020408484cb014f000417982ed05ea1fba040c0130102000417982f505da047426587ee8103000400980bb017a07b40418239136a06b2009c013006b051c13a4033810606b2009c3ab065600d40658013006500d63d38035014e042c1958313127200044a2823105b2020417287710b821b3c3b58155040202a2040c6e10ee6171c3be820102aa12ac11a89b106f900d6085823106560c4c49c8761006a25140408160806b042c00085bf02aa24e43b4803509861c4437982210d99058600087690b7e1d8c33d815508621fc41d883368217042c053c0a7127225140b083fb05b223fa085c0a704f103660018264814f037408e84ca80670b7c50c8261119d004e065815b1092036405d80bd021600cc0428013014e0d8c126427984ce1e9c393426782b610da08cc3d50231067e1e5819e825315c431b82a30c810496092812880ab049402a4141824a05020d1c1250345092609286ec80cf04940334243824a0aba008c1250021036609280d8822b049408a408d824a0232029c12500a5004e09280128483049434d422d824a182a115c1250ba908a60928398843704941404219824a0fda0ffc12511dd07be092886a83db04944ac41e9824a22520f2c1250719000e092800283af04940eb41dd824a0b0a0edc125072107560928792839b049434441c9824a1e3a0dac1250f0d0696092867280c704940314183824a128a05bc1bd034d01ce2e5812507ea12e4000842b05ee0bc40d284a300e60efc21e8439016e188c0d6805b030600240b841a588561c340f7419d8016260a0c5c31f0485061e00085ac830b04940ad87b082bb056c2c440238002008c3ee4145900a22340a3888b06b221da09cc2a3008d04de09c88cd030a21ca092c15d024a051409b837301ad0576000875c82b30db41c34125807e04920abc36d126d05261688a068273061c0c5885082231a8c088405182920142090c12103d904c600085dc82370564000815682330dac09c41118452076a003c007036902a621884a4814f0b7416d838104cd02860ad87da80db00b41b7828880d7051c4488807112e0d6443c405b811614141b3401f86b222aa006c05b0cba26e41ae8111009a048400f800d0e11016e090806b01a6016a035c01f00da013c090805b0286284c4fb806b0236046408889b906be051c2148945086e02a4050810701ea029c0d484cb0c91029e0f481cd014d04a624484910932068a090c121024b00042e24121909e276401f410f8252239a062c22b026204f407682ae806b00d406280dc80a3014408740c5806a24b2050c0ed034a077201ac2f500020bdc01a80bb01da08ac4ac80bd010a1f5a01ac2f105ea0bdc076822b02b600040ff80a1024a03143b78331088e1fa43d2827d06ae27ac16180350ac20912062c00103fe03144f584c505ea04940ad81ff018a0484198800105ee0bc4050827b033a07c40ae419d86be0f9c4af415d8bb2264a090c0ed042a0cb44df81210cc20672062c12505e20bd417b80ed0456056c0628331097210f430b40c583fe0bc4076815b04560bdc4358363081a000417a80a1088e1fcc06241258002056c17b82f505e207fc05080ed0456048c09281d502ba084410a81e5039221ac2068a38839327ac0e441e593e6079410c87d10339) (ReplayFast.packedGroup 6 0x16e1b883f9068604a2018c02500b500761d280268023051c41380390022202c41a88c913ee0072013c1bf0ead00460a38027102200e41ea8833102a202c0e2837b017e05140de837501320f44413836d003a02e40ac883504a620b420c8513077213e4018809d105220ac4fe814905a211a409f80cd002102fe4fb8834804f02fc012802700720f544e48832804f02fc01c880b06f6009c41384d101021ff2013c027017f00e405f8833028e209c00e810d101502fe0a38827003a00e40878147104e02fc405410f86ea10644ef883480171dbc10a800b08f104361ea88c8821315bc1528632812300042c04039828e042448b8831037e242c000803910c201bc48c4039915e00b4471809100721f641aa84d309b224641dc851b13ee05b41288145038a0b04468810d12210426485883106de0bec45741078dba23e2009c1650025032e06580a2803300640b940eb939a0502074c1bf0769038621985ee81b7000c00680da81bf267422740d7818a0782013c02700b5034623581e4819705d409c402f805e0012063c23f018d03260068992812f00340ae406f876a025c03740bf86f6056205ec2f302c102ee187843d041502c6006866c814f12e41f640a38db2028c0df878a814700042e686830e9e0f4432480a3015a01bc10480a70a8e12f441c821f0535029e4e8874e814700041e880030c91021e043813710c9021e09b81f4810b03942a84079829a2722036c2ef015d016e051800d017d00ee01d82b680a717cc341403389960004001806f04720384179825905ea06a44bc80330faa0ed41c9898100a500ce019864d0002000c03780e105e60964176816b03922604103874e80670384179825905da000c0b589f7137228ac012812105220e4c1ad813d03de00ca029c86910020bec426403385e6000c0008981100219a4019403d801a032201bc0010d21008e0018734801b008c0d0800d0046279c01b83fb0176056c4dc814706be00f408e8211147e251421b810704ea03a201ec023028e09d4043400d8046279c01b83fb035202f4058800302b60004029823d00b627241b48147127e00340cb822f007a06ec0d9403d9166246c487806d1069003601180d302b6014c11e805b06d224fc0e681470002003405e89c913ce00dc1fd8137121e00f448c405b82b6008c11e848912d9014e06980230422014c02ac17f0395014e0118211000202ec05e815b03aa02140698109023a279c01b81a9000616f430e89b906b60d741af83cf0a56105c11d81830892014c1854037804606a405d80bd0006056c0008623125a0bdc0ea80850b79008e011803f006e24b201fc001037e06b201bc0bb017a034c17b82f1006e016c212805480670a2443440238066029c05e815b139200fc01181bf017602f400081ad028e020c01b8271027607b201fc3fb0c3a034412c82d911e60e4c4788a01104900ce05383fb017a056c01980cb0c3a10dc16a81cb13920b6412c822e806700fc01180a707f602f44e481bf0066034c01a4033817602f4001815b0002037c06b803303aa045408780f2807f000c000802301d609b406980d7007e01e2075c14704ea008e00182f90eda251401140a781d602f400089c912ee25b400580a681d702ec05e815b000204cc06980ea826704cc001815b086e1db4011c2d9004504ce01a80d302b602ec05e800101d706fc4e481ad13ee020c0ea816e81af02ec05e808506a6061201bc03701d5031e06380d6807700ec0c040578452015a033c4b502d1003e0a18066800f003c003401183d20042033c13300cd065e0d3853100d505fe4bb8411147d055e11b855304190236374808c822313d427e8110803300641b789f509d9021e0b2823d010e05fc24586e7099600040ab870882ff0024257414d804a0372043c087029a11420abc3df0b79021e0ab808701ba27dc489415782ca10dc26586230ed9021e37384cb08aa00040ab86e709960004043415782ae17241528631041e1de20abc77b041e18ca0a6c165047a2584311845507f602ec37384cb0002259c3b6802312260d1c49f81a7038606ec2c982a50da504a622c812880f7039c0a68203050501162348045034a00040ab404588d20114214802302fe11bc0cb82bb04ea27641b9807a832f24e4133876c808b0c4c17081971272279c02281a5800205fc15d419788d2065c0e8885c83470004122419782fe065c0cec001127205fc15d8244832f000415d898082ff096c01f415780de260442e40718236053c314403d91660d6441a403b838201aa011c81d11f62284011803d11fa01c40ab803b13b223ac46484950546144c1dc895302e6011c0ca89e5117d055e00c8156807700b401d8071007a23f426c851b092a055e4ec88ea80e300b40ab402391ea00b42a0802300e2055e42b8015012200ec26c851b02ae051c47540718042183a011c8f506f623f414680710a72215c28c8023092a23aa01ec37b051a14e428c849511d6150401e8017059e04e20bac39705720afa0b4c4b109561ee20b0c7f1057605a44e541398272051c43f4139900622141b68139108202440cb4139910a0db40ba88871006089c289895307720dd40b0802102fe183c0cb887b027222020cbca2f10e905fe40189e5032a05cc43a417582c20f5444241619006221400c88c910e904a623181828247))) (q (ReplayFast.packedGroup 6 0x11402f80dc808b06540248044804f00e4010801d032a074c013404f813a074c461806e808b218c42383a70709009e1bf8535077205cc42388c3000d007e00e841d004e0ce400f402780120f34089401f828e066c0108049003e092c10f8049010d007e0cd8021009227dc1bb83c707ce007c06f809e803f0f944fb821f03be07cc0248777007200440a2835906da007c456884701f2026a010c027053200840a3801d030604c40858083033e1ae2013c021008900760d0801d01ee0814013401d81ee0074013c0730eb500760138053003a106418b804f0132059c0aa401d803a01ce0048154809f014c20c831705c201cc02780a50e45013e01383d500a6106418b82e1009e1c8c004875b00a6009c10282e70a12141c2a28521017a13a2052c02700a6062c004801d0eb608140554073811602941a48154809f013c0298419062e05dc03981e7031e13cc28582e70e4502f623f8422815712b411985090a8a0a7c20f40a580a610640d0831700e6079c0bb80a5001204ca052c053004e12b420c87290466141c278818d01b602f2039c053083201cc0d0831680e706840ca80490036034405280b107162394039800900390296010813080e700e444f885300e6017c082403b80760342029c1550f4e1d62027c08b031501360bc8191022213ba024c1a3001203a2019c2c70145003e04081470092047c518802102e20d7c4fc89e7029e00cc064804f001e03d4163831b00a624d2024c15f01a20204025814b0912121c0108171146206841af803b014a08b40558049019d012e025821103a1012e02580ed09ee121c0f1804d0042053a025c1850042012c0f184870fed042632a82a502490346068814903561b2c08489d10d8504263d386e1000612d411882a300121b8c36586d7015a082c17585170db6142428385450a42028c201838305ca03ce1ea841a812f0284350408f92ee25b405083f080af09240d081e8808f11c40a882c6801312f42a380a8800f043402f8128800306740008217097e05ac0238163011e086c11580070012013c04b40478002011c0ce8217137a027c0b584bf02be0c4402b8126800300040798939022500061a28001130d03ce045803e808b013c022401d803a1d6a073c0e7064e03ca039c1090c61011e0de8073139a119423681bf03de0a140a3804704d605520f7c27d022506f603989cd08da0c1445281bf037a0cca0dfc073065227341438009130501c60df8070821306fc0844053837e014a0abc1bf02ad019e0df806680f706fc03d40d9837e03620f4c1bf09bd06ce0df81b2835706fc0d54089837e02220f2c1bf0be103ce0df80f2832f06fc0cb4113837e044a073c1bf01cd07860df822483bb06fc2664175837e05d20edc1bf0c41075e0df871e839b06fc3ce41cb837e1eb20e4c1bf0e0905760df815c82b306fc0ac413f837e04fa0e3c1bf0e9107160df8744838706fc3584129837e04a2090c1bf024107060df86a6836b06fc38e41af837e1ab20d6c1bf0ad106960df8566830f06fc3d94125837e1962086c1bf0cad03460df86de814f06fc38c409d837e1d2a04ac1bf0f6901e60df872080df06fc3dc40698d4a0cbc0a1405b813a19d402f862c808f06d407580a70f7901160a780688087087c10580108037006c0a388168037209400d810d10460dc40d18079107204940ed87f5008a01cc40f805b057a0f9440d401b90420db400d881f021a208c1b880450a06206402187fb0a76144c4a98a23101a011c14580948037006c021c10d00de208a00dc10d10460dc40d2810d104620841b687fb0a76146c26d801b101a010c0688010821b093c4048821102e061c04086d50219061e40488210ff6205c00d810c81531e9c28780330151059e189834e81ef050407b89cf0e4503de39180f713a6050207bc141069203dc01180ac81ef1c8c0e0873902ce1ccc05182e501d203dc0a0818705e619c40e885f100be21b20b3c1ad0e6e059c0a041ad82820f440d781ac83831e9c0a041af85d61c8a0a0c735026b06fc0d7411b828218a415280dd837e18aa053c0730236029a039c3f502e20094039842101b901ce0df8072811b04d4046405b80b60252070c1fb01c106f60068962834b06fc5104001833a00020b5c19d042e12fc4b2411183ee04420a7c00d0d65046e3d381a2817b18c402f816a8017053c0054071896212dc3d9400b8236002c0384095837e068c05e8094834706940aac1bf034501be0df806e8267000c10f400b82aa04ca000c00100150426000810880df000403741bb800216620dcc0010b410236000808c80e30004038407b800201ea0dbc001054d06c600081b0812b000404a41b3800209520d7c00105c506b6000829c8357000434a40c38002030a0d4c0010d89069e000865281e7000407941978002101a073c00101cd0616000865c80970004025414f8002053a0c1c001142501a60008068830300042af417f800215720bac0010b4d05be00085a882db00042fb416b8002170a0b4c0010bd9058600085ea82bb00042fa4159800216d20a6c0010bc905260008594828700042ff4141800215b209fc0010af904ee000856a826f00042bf4133800215ea094c0010bf5048600085fc822b00042d8410f800216ca066c0010b6d02fe0008576817300042fc409d800216e204cc4531459) (q (ReplayFast.packedGroup 6 0x14018802501aa001c0058009002a075409e844e8017001401880010006079c00581ea800f0014018800105e6000c00381e7001e002e05d80d6800b000c01f8001003e0bcc17b800506ee002c006400f801e00fa006c1dd0431002e00182f7000200140058377133a00344ef82b4801b000c00082f7000a002c006803f05e6003e020807a801b001c004400b807e007c10f846701d5002601f80210022214a002c003007e0004179802105de03440a380050012001c051885d040e02bc00e400981a207f408d4001800600fc0108000800b08240054003800a00640068213003615e40018147027223c400b8049020e146c26c8a0d114d000e018800d042615e411d82f700060d24177800912ee03140f6801307d20cd4007401980060d24004800d09aa0ce400c401d8056034200cc00d09aa15e406882ef003200ac0a3809701450066018800d09aa00142bc823b05ee000c1a482ef001225dc06281ed001e004e02884131349003e025804907d20c640c48870800b00340b28003069208f400780050026034c00c80ef004a03c41a981128033004c0b2823d091225b41b44013807601b40a38032800b003c00684d500060d2417780090009003e00682f709aa0fea002c1a10009003600782f7002607640b28003001a0bbc004804905c21154236808f13ee0ddc4ce864d00c6045c1e980230145004e177800f001a0bdc00c804108aa004c0b2800300120b840a3801d01a6090c4dc805506b60d7c09180a304de0a4c19283d300470a94061401d8092051c1c980d10d6e285400e401982ca002400c81a10045006600c86b7142a01240a3839301a2002400ec1d1005600a2006c00f097e0bbc0048049001a059417b80a3003a11540d080c7028e008c023846103fd008e0468242803b115425f804908da116c0478056801b0034020800f00060b8417b8455014603440f38323016a008c00e81c30b3a0702011c1290b3a05d200ec15300be01d408184e109c60444296834b03ad003e00182ef00120b8417b8089003a003c0928121014601e402f81f70109003e177800305ee007400782a5028605bc0b081f701ca03fc068400f86920024007401d86920024170801d0046065c1528321027604dc05f8223086607e4201833a80470e941078153099d00760518321003a09dc2968521004604a40708174804709dc29684e302a6017c22680a6803b076c086813f086607e428a400f82120242001c2f31186003400181a105de0b8400e81f7001e1abc3d780b9012a1edc201805f00ea12b4088804d0a8603ca007c2ef0342059422a8023001e004c00e800903a206a4355817910a1008e06880a108da27dc4bb864d028e018c0658797039e1bf200ec717001f13540018798800b012419a800500fd000e001800d801202b2001c2f30005001602c87f8800700141d3800302ba017c068820f08960b842bc80a3064e02d403581030102139442688010a4600b414482ca800b000c0ae81a1035e01d402f820f0896012402681b5009615e4439400380060bbc0068169080605fc0c083a51186083c225800900920b84007805d00c206c41c185550a4e030400283fb107d003e00683a5041e064c279855707060532006c3a500be083c0c983a5041e13cc2ab83830145000e4618796800300f4004803f003a230c0018009007e0004045811280030c4c0008177001a003a000c00900020b840f281e105fa079c058400f80020024189800f02b602c401181f103ce019c0c784f30a1608cc26e81b902d9003e00482e10162079c17e81348013002400780b0801308440048019834205f2004c009009203440078019023a009c222802b816e01aa014c0491132006c17d873a804f006408e82110d6e285200cc00f007900260008579000220dc029400181b2007400082990012044a005c00b000e00fc00e82e1004e006408782f705de05b40b484030376285a00cc1410056001c0058027014600fc00e82e1054612d411b85090a1a141c29384e709e2006417b82ef0f3e1e6c2018029025a04bc080887d01f900a620185630aca002c11b850d09ce14242a285270092024c014831301ce0f1404786fe8057001c0058027014600fc00e82e1009206b40ae81c5034a0bdc177815700e2061c0e585090a1a141c20185270a8a139c2788019039a01dc04980290626039c1e2808f039100a60608101020604ac07180b3005e0ab2013c0a3007e00741708435064600a417b81c7004e0d2a014c2e1086a12cc45b80278a5a13c401b8019807e022c0bb818c800f028c01f801d015a017c179800b05ee001c177806100ba0b840138019086a03da013c115086a05a200cc40302ba043c0c0817f0aa6142429380c1000a06ec00d4005800a019401582ac800f0b8400381a7036e00641528435026d006615280cc802b066401280d502f500460108195009200e40088027002a006407d88b0803300440108039004e00540ca80fb0052008401c8011004e005400c844b023222a2014c039004200440138015032a03ec01489831165009e0ca804910c6211c1b583d50709006601081950092051c021821f09f600e40138863108e006442f4027804e087c27d80390086051c068801d032a01141d2805b03a6230c0344045809201f2013c21f09f600e402180d100420074027802702b2) (ReplayFast.packedGroup 0 0x3006a0004001c0a902a9000600082f303650006001803f0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14125 : (runProg 6 (evenMask 217) (s14125,get4 s14125 0) p14125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h58 h68 h76 h82 h84 h86 h88 h90 h102 h104 h106 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s14125 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6730 u58 58) u68 68),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1513,(R (R Z3017 u90 90) u106 106),(R (R Z5074 u86 86) u90 90)⟩,⟨⟨(R u79 Z335 79),(R Z7110 u92 92),(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1918 u102 102),(R u63 Z3238 63),(R (R Z5380 u36 36) u86 86)⟩,⟨⟨Z695,(R (R Z7682 u92 92) u116 116),Z695,Z695⟩,Z2327,Z3589,(R Z5636 u106 106)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u113 Z2634 113),Z4767,(R (R Z5793 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R u63 (R u15 Z1563 15) 63),Z3100,Z5135⟩,⟨⟨(R u65 Z437 65),(R (R Z7338 u83 83) u92 92),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u40 Z2039 40),(R u127 Z3261 127),(R Z5413 u86 86)⟩,⟨⟨Z718,Z7764,Z718,Z718⟩,Z2360,Z3708,Z5706⟩,⟨(R u88 (R u84 Z1213 84) 88),(R u113 Z2745 113),Z4834,Z5834⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),(R Z6889 u92 92),(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,(R u49 (R u1 Z1675 1) 49),(R u127 Z3163 127),(R (R Z5162 u38 38) u102 102)⟩,⟨⟨(R u15 Z525 15),(R Z7432 u92 92),(R u15 Z525 15),(R u15 Z525 15)⟩,Z2145,(R u127 Z3295 127),(R (R Z5532 u36 36) u90 90)⟩,⟨(R u79 Z750 79),(R u127 (R u79 Z2437 79) 127),Z3854,(R Z5736 u106 106)⟩,⟨Z1300,(R u127 Z2840 127),(R Z4862 u36 36),(R (R Z6028 u58 58) u68 68)⟩⟩,⟨⟨⟨Z264,(R Z6989 u116 116),Z264,Z264⟩,Z1798,Z3213,(R (R (R Z5333 u86 86) u90 90) u106 106)⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R Z7639 u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,Z2242,Z3451,(R (R (R Z5557 u38 38) u90 90) u102 102)⟩,⟨(R u79 Z788 79),(R u113 Z2530 113),(R (R (R Z4556 u36 36) u38 38) u102 102),(R (R Z5768 u36 36) u106 106)⟩,⟨Z1496,(R u113 Z2940 113),Z4881,(R (R Z6492 u58 58) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1517,(R u127 Z3045 127),(R (R (R Z5079 u38 38) u86 86) u102 102)⟩,⟨⟨(R u79 Z344 79),(R (R Z7117 u58 58) u92 92),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1923,(R u127 Z3249 127),(R (R (R Z5388 u38 38) u86 86) u102 102)⟩,⟨⟨Z703,(R (R Z7687 u58 58) u92 92),Z703,Z703⟩,Z2342,Z3616,(R Z5653 u36 36)⟩,⟨Z1086,(R (R Z2672 u20 20) u36 36),(R Z4791 u86 86),(R (R (R Z5798 u38 38) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z6830 u68 68),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R u127 (R u79 Z1589 79) 127),(R (R Z3121 u92 92) u116 116),Z5144⟩,⟨⟨(R u65 Z447 65),(R Z7343 u83 83),(R u65 Z447 65),(R u65 Z447 65)⟩,Z2084,(R u63 Z3267 63),(R (R (R Z5464 u36 36) u38 38) u102 102)⟩,⟨⟨(R u15 Z726 15),(R Z7836 u58 58),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2377,Z3735,(R Z5713 u36 36)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z2774 u38 38),Z4848,(R Z5843 u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6923 u83 83),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u113 (R u65 Z1701 65) 113),Z3175,Z5169⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z7443 u58 58),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R Z2159 u58 58),(R u127 Z3299 127),(R Z5541 u90 90)⟩,⟨(R u79 Z754 79),Z2454,Z3864,Z5750⟩,⟨(R (R Z1388 u83 83) u92 92),(R u127 Z2849 127),(R Z4867 u36 36),(R Z6056 u92 92)⟩⟩,⟨⟨⟨(R Z294 u86 86),(R Z7000 u58 58),(R Z294 u86 86),(R Z294 u86 86)⟩,Z1815,Z3220,(R (R Z5353 u36 36) u86 86)⟩,⟨⟨(R u79 Z645 79),(R Z7646 u92 92),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2254,Z3458,(R Z5581 u90 90)⟩,⟨(R u79 Z793 79),Z2541,Z4711,(R (R Z5773 u36 36) u106 106)⟩,⟨Z1501,(R u113 Z2952 113),(R Z4887 u106 106),(R Z6568 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6807 u68 68),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1529,(R u127 Z3057 127),(R Z5104 u90 90)⟩,⟨⟨(R u40 Z366 40),(R Z7136 u58 58),(R u40 Z366 40),(R u40 Z366 40)⟩,Z2016,(R u127 Z3253 127),(R (R Z5397 u86 86) u106 106)⟩,⟨⟨Z708,(R Z7720 u116 116),Z708,Z708⟩,Z2347,Z3620,(R (R Z5665 u36 36) u106 106)⟩,⟨(R Z1100 u24 24),(R u113 Z2727 113),(R Z4815 u90 90),(R (R Z5807 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6836 u68 68) u116 116),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1606,(R u63 Z3127 63),(R Z5153 u36 36)⟩,⟨⟨Z459,(R Z7351 u83 83),Z459,Z459⟩,(R Z2131 u106 106),(R u63 Z3271 63),Z5506⟩,⟨⟨(R u79 Z742 79),(R Z7845 u58 58),(R u79 Z742 79),(R u79 Z742 79)⟩,(R (R Z2395 u102 102) u106 106),Z3763,(R (R (R Z5718 u38 38) u102 102) u106 106)⟩,⟨Z1259,(R Z2801 u86 86),Z4853,Z5868⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6945 u58 58),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1734 u36 36) u38 38),(R Z3200 u58 58),Z5187⟩,⟨⟨(R u79 Z557 79),(R Z7585 u116 116),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2217,Z3320,(R (R Z5547 u36 36) u90 90)⟩,⟨(R u15 Z761 15),(R Z2504 u104 104),Z3874,(R (R (R Z5755 u36 36) u38 38) u102 102)⟩,⟨Z1401,Z2859,(R (R Z4871 u38 38) u102 102),(R Z6100 u58 58)⟩⟩,⟨⟨⟨(R (R Z298 u86 86) u102 102),(R Z7033 u58 58),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,(R (R Z1868 u68 68) u116 116),Z3224,(R (R (R Z5364 u38 38) u86 86) u102 102)⟩,⟨⟨(R u79 Z656 79),(R (R Z7651 u58 58) u92 92),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u76 Z2278 76),Z3528,Z5604⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R u113 Z2572 113),(R (R Z4759 u38 38) u102 102),(R Z5778 u36 36)⟩,⟨Z1505,(R u113 Z2958 113),Z4894,(R Z6672 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6821 u68 68) u92 92),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1547 u86 86) u90 90),Z3071,(R (R Z5118 u38 38) u102 102)⟩,⟨⟨(R u1 Z414 1),(R (R Z7295 u83 83) u92 92),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z2027 u104 104),(R u127 Z3257 127),(R Z5404 u86 86)⟩,⟨⟨Z714,(R (R Z7731 u58 58) u116 116),Z714,Z714⟩,Z2352,Z3639,(R (R Z5677 u38 38) u102 102)⟩,⟨(R u88 Z1158 88),(R u113 Z2738 113),(R Z4822 u90 90),(R (R Z5813 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z6873 u58 58) u68 68),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R Z1631 u24 24),(R u127 Z3152 127),(R (R (R Z5158 u38 38) u102 102) u106 106)⟩,⟨⟨(R Z483 u12 12),(R Z7393 u83 83),(R Z483 u12 12),(R Z483 u12 12)⟩,Z2137,(R u127 Z3291 127),(R Z5516 u90 90)⟩,⟨(R u79 Z746 79),(R (R Z2400 u102 102) u106 106),Z3799,(R (R Z5723 u38 38) u102 102)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z2805 u86 86) u102 102),Z4858,Z5872⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6979 u92 92) u116 116),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1760 u102 102) u106 106),Z3208,Z5191⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R (R Z7631 u58 58) u116 116),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,Z2235,Z3359,(R (R (R (R Z5552 u38 38) u90 90) u102 102) u106 106)⟩,⟨(R u15 Z768 15),(R u49 Z2518 49),Z3880,(R (R (R Z5759 u36 36) u38 38) u102 102)⟩,⟨Z1481,(R u88 Z2889 88),(R Z4876 u106 106),Z6164⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z7067 u58 58) u83 83),(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1896 u38 38),Z3228,(R (R Z5374 u36 36) u86 86)⟩,⟨⟨Z689,(R (R Z7677 u58 58) u92 92),Z689,Z689⟩,(R Z2289 u106 106),Z3553,(R (R Z5617 u38 38) u102 102)⟩,⟨Z1025,(R u113 (R u82 Z2577 82) 113),Z4763,(R Z5785 u36 36)⟩,⟨Z1509,(R Z3013 u90 90),Z4900,(R Z6712 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6736 u68 68) u92 92),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1514,(R u63 Z3024 63),(R Z5076 u86 86)⟩,⟨⟨(R u79 Z340 79),(R Z7114 u92 92),(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1919 u102 102),(R u63 Z3241 63),(R (R (R (R Z5383 u38 38) u86 86) u102 102) u106 106)⟩,⟨⟨Z696,(R (R Z7684 u58 58) u92 92),Z696,Z696⟩,Z2329,Z3613,Z5646⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2645 u83 83) u116 116),(R (R Z4785 u86 86) u90 90),(R (R Z5794 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6827 u68 68) u92 92),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u63 (R u15 Z1569 15) 63),Z3109,Z5137⟩,⟨⟨(R u65 Z440 65),(R (R Z7339 u83 83) u92 92),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u40 Z2040 40),(R u127 Z3263 127),(R Z5416 u86 86)⟩,⟨⟨Z719,(R Z7765 u58 58),Z719,Z719⟩,Z2361,Z3710,(R (R (R Z5708 u36 36) u38 38) u102 102)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z2753,Z4836,Z5835⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6900 u58 58),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u49 (R u1 Z1678 1) 49),(R u127 Z3164 127),(R (R Z5163 u38 38) u102 102)⟩,⟨⟨(R u15 Z531 15),(R (R Z7433 u58 58) u92 92),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2147,(R u127 Z3296 127),(R (R (R Z5533 u38 38) u90 90) u102 102)⟩,⟨(R u79 Z751 79),(R u127 (R u79 Z2443 79) 127),Z3858,Z5746⟩,⟨(R (R Z1310 u18 18) u58 58),(R u127 Z2841 127),(R Z4864 u36 36),Z6032⟩⟩,⟨⟨⟨(R Z272 u38 38),Z6990,(R Z272 u38 38),(R Z272 u38 38)⟩,Z1812,Z3214,(R (R Z5336 u86 86) u90 90)⟩,⟨⟨(R u15 Z620 15),(R (R Z7640 u92 92) u116 116),(R u15 Z620 15),(R u15 Z620 15)⟩,Z2243,Z3452,(R (R (R Z5558 u38 38) u90 90) u102 102)⟩,⟨(R u79 (R u76 Z789 76) 79),(R u113 Z2531 113),Z4633,(R (R Z5769 u36 36) u106 106)⟩,⟨Z1497,(R u113 Z2943 113),Z4882,Z6504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6768 u68 68) u83 83),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1518,(R u127 Z3049 127),(R Z5083 u86 86)⟩,⟨⟨(R u79 Z346 79),Z7118,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1977,(R u127 Z3250 127),(R (R (R Z5389 u38 38) u86 86) u102 102)⟩,⟨⟨Z704,(R Z7694 u116 116),Z704,Z704⟩,Z2343,Z3617,(R (R Z5654 u38 38) u102 102)⟩,⟨Z1096,(R (R Z2673 u20 20) u36 36),(R Z4795 u86 86),(R (R (R Z5799 u38 38) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6833 u68 68),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u127 (R u79 Z1595 79) 127),(R (R Z3122 u92 92) u116 116),Z5145⟩,⟨⟨(R u65 Z449 65),(R Z7347 u83 83),(R u65 Z449 65),(R u65 Z449 65)⟩,Z2087,(R u63 Z3268 63),(R (R Z5477 u38 38) u102 102)⟩,⟨⟨(R u15 Z731 15),(R Z7839 u58 58),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2378,Z3756,(R Z5715 u36 36)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z2776 u38 38),(R Z4849 u36 36),(R Z5845 u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6928 u83 83),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u113 (R u65 Z1704 65) 113),Z3177,(R Z5174 u106 106)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z7485 u58 58),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R Z2162 u58 58),(R u127 Z3300 127),(R (R (R (R Z5542 u36 36) u38 38) u90 90) u102 102)⟩,⟨(R u79 Z755 79),Z2477,Z3866,Z5751⟩,⟨(R (R Z1392 u83 83) u92 92),(R u127 Z2850 127),(R (R Z4868 u38 38) u102 102),Z6060⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z7026 u58 58),(R Z295 u102 102),(R Z295 u102 102)⟩,Z1817,Z3221,(R (R (R Z5354 u38 38) u86 86) u102 102)⟩,⟨⟨(R u79 Z646 79),(R Z7647 u92 92),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2273,Z3498,(R Z5598 u36 36)⟩,⟨(R u79 Z794 79),(R u49 Z2542 49),Z4756,(R Z5774 u36 36)⟩,⟨Z1502,(R u113 Z2953 113),(R Z4888 u106 106),Z6580⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z6817 u58 58) u68 68),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,Z1530,(R u127 Z3062 127),(R (R Z5105 u36 36) u90 90)⟩,⟨⟨(R Z374 u24 24),(R Z7162 u58 58),(R Z374 u24 24),(R Z374 u24 24)⟩,Z2022,(R u127 Z3254 127),(R (R Z5398 u86 86) u106 106)⟩,⟨⟨Z709,(R Z7726 u58 58),Z709,Z709⟩,Z2348,Z3632,(R Z5668 u36 36)⟩,⟨(R (R Z1102 u18 18) u24 24),(R u113 Z2731 113),(R (R Z4816 u36 36) u90 90),(R (R Z5810 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6837 u68 68),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1628 u24 24),(R u63 Z3128 63),(R Z5154 u36 36)⟩,⟨⟨Z477,(R (R Z7352 u58 58) u83 83),Z477,Z477⟩,(R Z2133 u106 106),(R u63 Z3272 63),(R (R Z5511 u36 36) u90 90)⟩,⟨⟨(R u79 Z743 79),(R Z7849 u116 116),(R u79 Z743 79),(R u79 Z743 79)⟩,(R (R Z2396 u102 102) u106 106),Z3764,(R (R Z5719 u38 38) u102 102)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z2802 u86 86) u102 102),Z4855,Z5869⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6971 u92 92),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1735 u36 36) u38 38),Z3201,Z5188⟩,⟨⟨(R u76 Z595 76),(R Z7587 u58 58),(R u76 Z595 76),(R u76 Z595 76)⟩,Z2219,Z3351,(R (R Z5548 u36 36) u90 90)⟩,⟨(R u15 Z762 15),(R Z2505 u104 104),Z3875,(R (R (R Z5756 u36 36) u38 38) u102 102)⟩,⟨Z1407,(R u40 Z2865 40),(R (R Z4872 u38 38) u102 102),Z6140⟩⟩,⟨⟨⟨(R (R Z299 u86 86) u102 102),(R Z7036 u58 58),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,(R (R (R Z1869 u68 68) u104 104) u116 116),Z3225,(R (R Z5366 u86 86) u106 106)⟩,⟨⟨(R u79 Z658 79),(R (R Z7659 u58 58) u92 92),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u76 Z2286 76),Z3531,(R (R Z5610 u36 36) u106 106)⟩,⟨(R Z940 u20 20),(R u113 Z2573 113),Z4760,(R Z5781 u36 36)⟩,⟨Z1506,Z2992,Z4895,(R Z6688 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6823 u68 68) u92 92),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1548 u86 86) u90 90),(R Z3092 u58 58),Z5127⟩,⟨⟨(R u1 Z415 1),(R Z7296 u83 83),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z2028 u104 104),(R u127 Z3258 127),(R Z5406 u86 86)⟩,⟨⟨Z715,(R Z7732 u58 58),Z715,Z715⟩,Z2354,Z3641,(R (R Z5679 u38 38) u102 102)⟩,⟨(R u88 Z1159 88),(R u113 Z2739 113),(R Z4823 u90 90),Z5824⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z6879 u68 68),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u88 Z1647 88),(R u127 Z3153 127),(R (R Z5159 u38 38) u102 102)⟩,⟨⟨(R u76 Z486 76),(R Z7423 u92 92),(R u76 Z486 76),(R u76 Z486 76)⟩,Z2138,(R u127 Z3292 127),(R Z5517 u90 90)⟩,⟨(R u79 Z747 79),(R u63 (R u15 Z2411 15) 63),Z3813,(R (R Z5724 u38 38) u102 102)⟩,⟨Z1289,(R u63 Z2826 63),(R (R (R Z4859 u36 36) u38 38) u102 102),(R Z5956 u68 68)⟩⟩,⟨⟨⟨Z247,(R Z6980 u92 92),Z247,Z247⟩,(R (R Z1763 u102 102) u106 106),Z3210,Z5192⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z7633 u92 92),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,Z2237,Z3380,(R (R (R Z5553 u38 38) u90 90) u102 102)⟩,⟨(R u79 (R u76 Z785 76) 79),(R u113 Z2525 113),Z3881,(R (R (R Z5760 u36 36) u38 38) u102 102)⟩,⟨Z1482,(R u88 Z2900 88),Z4877,(R Z6168 u58 58)⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z7070 u92 92),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1911,Z3229,(R (R (R Z5375 u36 36) u86 86) u106 106)⟩,⟨⟨Z691,(R (R Z7679 u92 92) u116 116),Z691,Z691⟩,Z2300,Z3563,(R (R (R Z5618 u38 38) u102 102) u106 106)⟩,⟨Z1063,(R u49 Z2598 49),Z4764,(R Z5787 u36 36)⟩,⟨Z1510,(R (R Z3014 u90 90) u106 106),Z4901,(R (R Z6719 u68 68) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6737 u68 68),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1515,(R u63 Z3025 63),(R Z5077 u86 86)⟩,⟨⟨(R u79 Z341 79),(R (R Z7115 u92 92) u116 116),(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1920 u102 102),(R u63 Z3247 63),(R (R (R Z5386 u38 38) u86 86) u102 102)⟩,⟨⟨Z697,(R (R Z7685 u92 92) u116 116),Z697,Z697⟩,Z2330,Z3614,Z5647⟩,⟨Z1084,(R (R Z2670 u20 20) u36 36),(R (R Z4789 u36 36) u86 86),(R (R (R Z5796 u38 38) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z6828 u58 58) u68 68) u92 92),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,(R u63 (R u15 Z1572 15) 63),(R Z3118 u116 116),(R Z5138 u36 36)⟩,⟨⟨(R u65 Z441 65),(R (R Z7341 u83 83) u92 92),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u40 Z2050 40),(R u63 Z3265 63),(R Z5417 u86 86)⟩,⟨⟨Z720,(R (R Z7767 u58 58) u116 116),Z720,Z720⟩,Z2364,Z3718,(R (R Z5710 u36 36) u106 106)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z2768,(R (R Z4840 u38 38) u102 102),Z5836⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6920 u83 83) u92 92),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u49 (R u1 Z1679 1) 49),(R u127 Z3165 127),(R (R Z5164 u38 38) u102 102)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z7434,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z2151,(R u127 Z3297 127),(R (R Z5535 u90 90) u106 106)⟩,⟨(R u79 Z752 79),(R u127 (R u79 Z2446 79) 127),Z3860,Z5747⟩,⟨Z1343,(R u127 Z2846 127),(R Z4865 u36 36),(R Z6040 u83 83)⟩⟩,⟨⟨⟨Z275,(R Z6991 u58 58),Z275,Z275⟩,Z1813,Z3215,(R (R Z5337 u86 86) u90 90)⟩,⟨⟨(R u15 Z621 15),(R Z7641 u92 92),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2245,Z3454,(R Z5562 u90 90)⟩,⟨(R u79 (R u76 Z790 76) 79),(R u113 Z2534 113),Z4635,(R (R Z5770 u36 36) u106 106)⟩,⟨Z1499,(R u113 Z2946 113),(R Z4885 u106 106),(R Z6530 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6781 u68 68) u92 92),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1519,(R u127 Z3051 127),(R Z5087 u86 86)⟩,⟨⟨Z349,(R Z7125 u116 116),Z349,Z349⟩,(R u40 Z1978 40),(R u127 Z3251 127),(R Z5393 u86 86)⟩,⟨⟨Z705,Z7695,Z705,Z705⟩,Z2344,Z3618,(R Z5656 u106 106)⟩,⟨(R (R Z1097 u18 18) u24 24),(R u49 Z2707 49),(R Z4796 u86 86),(R (R (R Z5800 u38 38) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6834 u68 68),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u127 (R u79 Z1598 79) 127),(R (R Z3123 u92 92) u116 116),Z5147⟩,⟨⟨(R u65 Z450 65),(R Z7349 u83 83),(R u65 Z450 65),(R u65 Z450 65)⟩,Z2108,(R u63 Z3269 63),Z5503⟩,⟨⟨(R u15 Z732 15),(R (R Z7841 u58 58) u116 116),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2384,Z3759,(R Z5716 u36 36)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z2781,(R (R Z4850 u38 38) u102 102),Z5857⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6931 u58 58) u83 83),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u113 (R u65 Z1705 65) 113),Z3197,(R Z5175 u106 106)⟩,⟨⟨(R u79 Z550 79),(R Z7488 u58 58),(R u79 Z550 79),(R u79 Z550 79)⟩,Z2212,Z3316,(R (R (R Z5544 u36 36) u90 90) u106 106)⟩,⟨(R u79 Z757 79),Z2492,Z3868,(R (R (R Z5753 u36 36) u38 38) u102 102)⟩,⟨Z1395,(R u127 Z2852 127),(R (R (R Z4869 u38 38) u102 102) u106 106),Z6064⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),Z7029,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,Z1846,Z3222,(R (R Z5356 u86 86) u106 106)⟩,⟨⟨(R u79 Z647 79),(R Z7648 u92 92),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u76 Z2275 76),Z3505,(R (R Z5599 u38 38) u102 102)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u49 Z2544 49),Z4757,(R Z5775 u36 36)⟩,⟨Z1503,(R u113 Z2955 113),Z4890,(R Z6600 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6818 u68 68) u92 92),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1536,(R u127 Z3063 127),(R (R (R Z5106 u38 38) u90 90) u102 102)⟩,⟨⟨(R u88 Z382 88),(R Z7169 u58 58),(R u88 Z382 88),(R u88 Z382 88)⟩,(R Z2024 u104 104),(R u127 Z3255 127),(R (R Z5399 u86 86) u106 106)⟩,⟨⟨Z710,(R Z7727 u116 116),Z710,Z710⟩,Z2349,Z3633,(R (R (R Z5673 u38 38) u102 102) u106 106)⟩,⟨Z1129,(R u113 Z2732 113),(R (R (R Z4817 u38 38) u90 90) u102 102),(R (R Z5811 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6838 u58 58) u68 68),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1629,(R u63 Z3140 63),(R Z5156 u36 36)⟩,⟨⟨Z478,(R (R Z7361 u58 58) u83 83),Z478,Z478⟩,(R Z2134 u106 106),(R u63 Z3273 63),(R (R Z5514 u90 90) u106 106)⟩,⟨⟨(R u79 Z744 79),(R Z7851 u58 58),(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z2397 u106 106),Z3793,(R (R Z5721 u38 38) u102 102)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z2803 u86 86) u102 102),Z4856,Z5870⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6972 u92 92),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1736 u36 36),(R Z3202 u58 58),Z5189⟩,⟨⟨(R u76 Z604 76),(R Z7596 u58 58),(R u76 Z604 76),(R u76 Z604 76)⟩,Z2223,Z3352,(R (R Z5550 u36 36) u90 90)⟩,⟨(R u15 Z766 15),(R u49 Z2509 49),Z3876,(R (R (R Z5757 u36 36) u38 38) u102 102)⟩,⟨Z1470,(R u40 Z2871 40),(R (R Z4873 u38 38) u102 102),Z6148⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z7056 u83 83) u92 92),(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R (R Z1870 u68 68) u104 104) u116 116),Z3226,(R Z5372 u86 86)⟩,⟨⟨(R u79 Z660 79),(R Z7662 u92 92),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u76 Z2287 76),Z3536,(R Z5613 u36 36)⟩,⟨(R Z941 u20 20),(R u113 (R u82 Z2574 82) 113),(R Z4761 u106 106),(R Z5783 u36 36)⟩,⟨Z1507,Z3002,Z4898,(R Z6700 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z6824 u68 68) u92 92),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1551 u86 86) u90 90),(R Z3094 u58 58),(R Z5128 u36 36)⟩,⟨⟨(R u1 Z426 1),(R (R Z7331 u58 58) u83 83),(R u1 Z426 1),(R u1 Z426 1)⟩,Z2029,(R u127 Z3259 127),(R Z5408 u86 86)⟩,⟨⟨Z716,(R Z7758 u58 58),Z716,Z716⟩,Z2355,Z3661,Z5702⟩,⟨Z1171,(R u113 Z2743 113),Z4827,Z5832⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z6880 u58 58) u68 68),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,(R Z1655 u92 92),(R u127 Z3154 127),(R (R Z5160 u38 38) u102 102)⟩,⟨⟨(R u76 Z496 76),(R Z7424 u92 92),(R u76 Z496 76),(R u76 Z496 76)⟩,Z2141,(R u127 Z3293 127),(R (R (R Z5523 u38 38) u90 90) u102 102)⟩,⟨(R u79 Z748 79),(R u63 (R u15 Z2417 15) 63),Z3830,Z5728⟩,⟨Z1291,(R u127 Z2834 127),(R Z4860 u36 36),(R Z5960 u68 68)⟩⟩,⟨⟨⟨Z255,(R (R Z6981 u58 58) u92 92),Z255,Z255⟩,Z1765,Z3211,(R (R Z5328 u86 86) u90 90)⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R Z7635 u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,Z2238,Z3397,(R (R (R Z5555 u38 38) u90 90) u102 102)⟩,⟨(R u79 Z786 79),(R u113 Z2526 113),Z4033,(R Z5764 u36 36)⟩,⟨Z1494,(R (R Z2906 u104 104) u116 116),Z4878,(R Z6348 u58 58)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z7106 u58 58),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1912,(R u63 Z3232 63),(R (R Z5378 u36 36) u86 86)⟩,⟨⟨Z692,(R Z7680 u92 92),Z692,Z692⟩,Z2318,Z3572,(R (R Z5621 u38 38) u102 102)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u49 Z2610 49),Z4765,(R Z5788 u36 36)⟩,⟨Z1511,(R (R Z3015 u90 90) u106 106),Z4902,(R Z6720 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6747 u58 58) u68 68),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1516,(R u63 Z3037 63),(R (R Z5078 u36 36) u86 86)⟩,⟨⟨(R u79 Z343 79),(R Z7116 u92 92),(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1922 u102 102),(R u127 Z3248 127),(R (R (R Z5387 u38 38) u86 86) u102 102)⟩,⟨⟨Z702,(R (R (R Z7686 u58 58) u92 92) u116 116),Z702,Z702⟩,Z2341,Z3615,Z5648⟩,⟨Z1085,(R (R Z2671 u20 20) u36 36),(R (R (R Z4790 u38 38) u86 86) u102 102),(R (R (R Z5797 u38 38) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6829 u68 68),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u63 (R u15 Z1573 15) 63),(R (R Z3119 u92 92) u116 116),(R (R Z5139 u38 38) u102 102)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z7342 u58 58) u83 83) u92 92),(R u65 Z446 65),(R u65 Z446 65)⟩,Z2083,(R u63 Z3266 63),Z5451⟩,⟨⟨Z721,(R Z7768 u58 58),Z721,Z721⟩,Z2367,Z3719,(R Z5711 u36 36)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z2771,Z4846,(R Z5838 u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6921 u83 83),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u113 (R u65 Z1695 65) 113),(R u127 Z3166 127),Z5168⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z7441 u116 116),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z2154,(R u127 Z3298 127),(R Z5538 u90 90)⟩,⟨(R u79 Z753 79),(R u127 (R u79 Z2447 79) 127),Z3861,Z5748⟩,⟨Z1364,(R u127 Z2847 127),(R Z4866 u36 36),Z6052⟩⟩,⟨⟨⟨Z284,Z6997,Z284,Z284⟩,Z1814,Z3216,(R (R (R Z5343 u38 38) u86 86) u102 102)⟩,⟨⟨(R u15 Z634 15),(R (R Z7642 u58 58) u92 92),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2248,Z3456,(R Z5563 u90 90)⟩,⟨(R u79 (R u76 Z791 76) 79),(R u113 (R Z2540 u81 81) 113),Z4709,(R (R Z5772 u36 36) u106 106)⟩,⟨Z1500,(R u113 Z2947 113),(R Z4886 u106 106),(R Z6532 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6782 u68 68),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1520,(R u127 Z3056 127),(R Z5103 u90 90)⟩,⟨⟨Z353,(R Z7127 u58 58),Z353,Z353⟩,Z2015,(R u127 Z3252 127),(R Z5394 u86 86)⟩,⟨⟨Z706,(R Z7696 u58 58),Z706,Z706⟩,Z2345,Z3619,Z5662⟩,⟨(R (R Z1098 u18 18) u24 24),(R u49 Z2719 49),(R Z4813 u90 90),(R (R (R Z5801 u38 38) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6835 u68 68),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u127 (R u79 Z1599 79) 127),Z3124,(R (R (R Z5148 u36 36) u38 38) u102 102)⟩,⟨⟨(R u65 Z452 65),(R (R Z7350 u83 83) u116 116),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z2130 u106 106),(R u63 Z3270 63),Z5505⟩,⟨⟨(R u15 Z735 15),(R Z7842 u58 58),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2390,Z3762,(R (R Z5717 u38 38) u102 102)⟩,⟨Z1236,Z2790,Z4851,Z5859⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6934 u92 92),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1712,(R Z3199 u58 58),(R Z5176 u106 106)⟩,⟨⟨(R u79 Z555 79),(R (R Z7577 u58 58) u92 92),(R u79 Z555 79),(R u79 Z555 79)⟩,Z2214,Z3319,(R (R Z5545 u36 36) u90 90)⟩,⟨(R u15 Z760 15),(R Z2502 u104 104),Z3873,(R (R (R (R Z5754 u36 36) u38 38) u102 102) u106 106)⟩,⟨Z1398,Z2855,(R (R Z4870 u38 38) u102 102),Z6080⟩⟩,⟨⟨⟨(R (R Z297 u86 86) u102 102),(R Z7031 u116 116),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,(R (R (R Z1867 u68 68) u104 104) u116 116),Z3223,(R (R Z5363 u36 36) u86 86)⟩,⟨⟨(R u79 Z648 79),(R Z7650 u92 92),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u76 Z2277 76),Z3527,(R Z5601 u106 106)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u49 Z2547 49),(R Z4758 u36 36),(R Z5777 u36 36)⟩,⟨Z1504,(R u113 Z2956 113),Z4891,(R Z6628 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6819 u68 68) u92 92),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1542,Z3068,(R Z5114 u90 90)⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z7171 u58 58) u116 116),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,(R Z2025 u104 104),(R u127 Z3256 127),(R (R Z5401 u86 86) u106 106)⟩,⟨⟨Z711,(R Z7730 u116 116),Z711,Z711⟩,Z2351,Z3635,(R (R Z5676 u38 38) u102 102)⟩,⟨(R Z1153 u24 24),(R u113 Z2733 113),(R Z4818 u90 90),(R (R Z5812 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R Z6847 u58 58) u68 68),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,(R Z1630 u24 24),(R u127 Z3151 127),(R (R Z5157 u38 38) u102 102)⟩,⟨⟨(R Z481 u12 12),(R (R Z7387 u58 58) u83 83),(R Z481 u12 12),(R Z481 u12 12)⟩,Z2135,(R u63 Z3274 63),(R Z5515 u90 90)⟩,⟨⟨(R u79 Z745 79),(R (R Z7852 u58 58) u116 116),(R u79 Z745 79),(R u79 Z745 79)⟩,(R (R Z2399 u102 102) u106 106),Z3794,(R (R Z5722 u38 38) u102 102)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2804 u86 86) u102 102),Z4857,Z5871⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6977 u92 92),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1759 u102 102) u106 106),(R Z3203 u58 58),Z5190⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),(R Z7622 u58 58),(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,Z2224,Z3357,(R (R (R Z5551 u38 38) u90 90) u102 102)⟩,⟨(R u15 Z767 15),(R u49 Z2514 49),Z3877,(R (R (R Z5758 u36 36) u38 38) u102 102)⟩,⟨Z1471,(R Z2881 u24 24),(R (R Z4874 u38 38) u102 102),Z6156⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z7057 u83 83),(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1894 u38 38),Z3227,(R (R (R (R Z5373 u36 36) u38 38) u86 86) u102 102)⟩,⟨⟨Z671,(R Z7674 u92 92),Z671,Z671⟩,(R u76 Z2288 76),Z3538,(R Z5615 u36 36)⟩,⟨Z1023,(R u113 (R u82 Z2576 82) 113),Z4762,(R Z5784 u36 36)⟩,⟨Z1508,(R Z3012 u106 106),Z4899,(R (R Z6708 u58 58) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z6825 u68 68) u92 92),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1552 u86 86) u90 90),Z3096,(R (R Z5129 u38 38) u102 102)⟩,⟨⟨(R u65 Z434 65),(R (R Z7332 u83 83) u92 92),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u40 Z2038 40),(R u127 Z3260 127),(R Z5412 u86 86)⟩,⟨⟨Z717,(R Z7762 u58 58),Z717,Z717⟩,Z2358,Z3697,Z5705⟩,⟨(R Z1181 u83 83),(R u113 Z2744 113),(R (R Z4829 u38 38) u102 102),Z5833⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R Z6883 u58 58) u68 68),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,(R u49 (R u1 Z1669 1) 49),(R u127 Z3162 127),(R (R Z5161 u38 38) u102 102)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z7429 u92 92),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,Z2143,(R u127 Z3294 127),(R (R Z5525 u90 90) u106 106)⟩,⟨(R u79 Z749 79),(R u63 (R u15 Z2420 15) 63),Z3832,Z5729⟩,⟨Z1294,(R u127 Z2837 127),(R (R Z4861 u36 36) u106 106),(R Z6008 u68 68)⟩⟩,⟨⟨⟨Z261,Z6982,Z261,Z261⟩,Z1796,Z3212,(R (R (R Z5330 u36 36) u86 86) u90 90)⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R Z7637 u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,Z2240,Z3420,(R (R (R Z5556 u38 38) u90 90) u102 102)⟩,⟨(R u79 Z787 79),(R u113 Z2527 113),Z4035,(R Z5765 u36 36)⟩,⟨Z1495,(R u49 Z2932 49),Z4879,(R Z6450 u92 92)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z7108 u92 92),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1913,(R u63 Z3237 63),(R (R Z5379 u36 36) u86 86)⟩,⟨⟨Z694,(R (R Z7681 u58 58) u92 92),Z694,Z694⟩,Z2326,Z3575,Z5628⟩,⟨(R (R Z1071 u81 81) u86 86),(R u113 Z2632 113),Z4766,(R (R Z5792 u38 38) u102 102)⟩,⟨Z1512,(R (R Z3016 u90 90) u106 106),Z4903,(R Z6727 u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14125 ok14125)
