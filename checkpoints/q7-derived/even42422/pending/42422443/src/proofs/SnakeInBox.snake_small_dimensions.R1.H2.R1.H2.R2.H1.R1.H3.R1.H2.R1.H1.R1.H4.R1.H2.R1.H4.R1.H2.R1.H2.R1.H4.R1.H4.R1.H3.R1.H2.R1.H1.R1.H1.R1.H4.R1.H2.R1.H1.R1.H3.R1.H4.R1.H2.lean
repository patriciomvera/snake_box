import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s26035 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117660831105088) (lf 57349) (lf 57349)) (node (lf 8633859947400709554314) (lf 7822239238048180518958) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405666967695) (lf 6125057699778824273932) (lf 131405666967695) (lf 131405666967695)) (node (lf 13872528070710259417144) (lf 891806191956049962) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10403029131) (lf 1080959575597105168) (lf 10403029131) (lf 10403029131)) (node (lf 133602945163411) (lf 8855392020763685584954) (lf 133602945163411) (lf 133602945163411)) (node (lf 990909030104334484) (lf 936825695286984716) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3162371) (lf 8117504242315940200504) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 6420241642551826022428) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 945832893937762316) (lf 102816351084699) (lf 102816351084699)) (node (lf 2097360) (lf 7453376399873705295892) (lf 2097360) (lf 2097360)) (node (lf 3342661) (lf 936857581392625734) (lf 3342661) (lf 3342661))) (node (node (lf 104463940632718) (lf 9150404808059149271080) (lf 104463940632718) (lf 104463940632718)) (node (lf 118211393167559) (lf 882806688410271800) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 882795693897973796) (lf 1957999) (lf 1957999)) (lf 3506553))) (node (node (node (lf 1597575) (lf 1117010368419266646) (lf 1597575) (lf 1597575)) (node (lf 7315234829) (lf 1080959575597252654) (lf 7315234829) (lf 7315234829)) (node (lf 5436416017) (lf 747674510937079820) (lf 5436416017) (lf 5436416017)) (node (lf 16980598971) (lf 828760195219259442) (lf 16980598971) (lf 16980598971))) (node (node (lf 94567463469188) (lf 963872580610506768) (lf 94567463469188) (lf 94567463469188)) (node (lf 4093943829) (lf 1117005965339246656) (lf 4093943829) (lf 4093943829)) (node (lf 66526426882133) (lf 738671708655091732) (lf 66526426882133) (lf 66526426882133)) (node (lf 3440925) (lf 8117450201319434911804) (lf 3440925) (lf 3440925))) (node (node (lf 10537361555) (lf 7896026204447548293148) (lf 10537361555) (lf 10537361555)) (node (lf 4362575901) (lf 891794096455729172) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 990873288862040084) (lf 1990891) (lf 1990891)) (node (lf 3457359) (lf 114356457898064) (lf 3457359) (lf 3457359))) (node (node (lf 774711505958748292) (lf 9150485872852442087464) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57730333810761) (lf 107764958167108) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584194665) (lf 90167201955876) (lf 7584194665) (lf 7584194665)) (lf 107212852920336))) (node (node (node (lf 1351813) (lf 774711497837576208) (lf 1351813) (lf 1351813)) (node (lf 131403384971407) (lf 9298122879135705120814) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211795902611) (lf 8117396131735627300876) (lf 118211795902611) (lf 118211795902611)) (node (lf 17249050813) (lf 8117504239017405317170) (lf 17249050813) (lf 17249050813))) (node (node (lf 5436088337) (lf 1080973869248479248) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 7822347338732888768584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990912328639266970) (lf 7453286327881157722132) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309863) (lf 990895279094595644) (lf 3309863) (lf 3309863))) (node (node (lf 85837127663781805736280076) (lf 1134992876326354972) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 860290893927120932) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 7231889378995314442276) (lf 7449944167) (lf 7449944167)) (lf 3178841)) (node (node (lf 8486285992611741450374) (lf 783720897457799212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478159274122) (lf 945870277333106768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 846767996390572070) (lf 16846315731) (lf 16846315731)) (lf 981891931620196380))) (node (node (node (lf 13355835527) (lf 900814488306286608) (lf 13355835527) (lf 13355835527)) (node (lf 7583686673) (lf 1116992771199598646) (lf 7583686673) (lf 7583686673)) (node (lf 51133264076869) (lf 8117450174931155845132) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023615) (lf 882806687940509752) (lf 2023615) (lf 2023615))) (node (node (lf 1946329093) (lf 1135024762163740688) (lf 1946329093) (lf 1946329093)) (node (lf 12416639145) (lf 8855401042256591503444) (lf 12416639145) (lf 12416639145)) (node (lf 139103053766869) (lf 7305757411287486660628) (lf 139103053766869) (lf 139103053766869)) (node (lf 3359035) (lf 936856481612562500) (lf 3359035) (lf 3359035))) (node (node (lf 990895282651824268) (lf 6862963506918730334248) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 5704851525) (lf 860285396771553322) (lf 5704851525) (lf 5704851525)) (node (lf 108807456308923179341512744) (lf 7674674287159932289060) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309929)) (node (node (lf 12416524455) (lf 927836086473326636) (lf 12416524455) (lf 12416524455)) (node (lf 7315628101) (lf 12818677864) (lf 7315628101) (lf 7315628101)) (node (lf 2023543) (lf 936839989206581286) (lf 2023543) (lf 2023543)) (lf 95668450885678)))) (node (node (node (node (lf 548869) (lf 131954482479168) (lf 548869) (lf 548869)) (node (lf 3020251173) (lf 9297978763947629002798) (lf 3020251173) (lf 3020251173)) (node (lf 1071971074416656582) (lf 7231862344203410636812) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16712130745) (lf 8117504234619358806058) (lf 16712130745) (lf 16712130745))) (node (node (lf 13624270987) (lf 100059853537296) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177395601554) (lf 9298239979323086733370) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103367511432038939215151174) (lf 76972793987084) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 8117513249515194957880) (lf 3318163) (lf 3318163))) (node (node (lf 14429905047) (lf 9297933718055750565916) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 105012756545548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 891794097328144404) (lf 876647) (lf 876647)) (node (lf 3260743) (lf 936859780147445834) (lf 3260743) (lf 3260743))) (node (node (lf 303139) (lf 8855274917277769089064) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 105015709368376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194343) (lf 891802893152731172) (lf 16175194343) (lf 16175194343)) (lf 3375485))) (node (node (node (lf 1335443) (lf 756690501989793808) (lf 1335443) (lf 1335443)) (node (lf 103915460059277) (lf 7822320302841473335342) (lf 103915460059277) (lf 103915460059277)) (node (lf 132505178595529) (lf 765688909715030028) (lf 132505178595529) (lf 132505178595529)) (node (lf 16846119099) (lf 846774592386596914) (lf 16846119099) (lf 16846119099))) (node (node (lf 1171471) (lf 109955995140112) (lf 1171471) (lf 1171471)) (node (lf 1387139474911428628) (lf 1080980466318344256) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1549287205854937160) (lf 6936723450620822208532) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3359007) (lf 891816086218522684) (lf 3359007) (lf 3359007))) (node (node (lf 12550627475) (lf 7822257242551085383708) (lf 12550627475) (lf 12550627475)) (node (lf 8389107757) (lf 105013293285396) (lf 8389107757) (lf 8389107757)) (node (lf 8929278100447367282850) (lf 6936723459416915230756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195219) (lf 7248609368) (lf 3195219) (lf 3195219))) (node (node (lf 1368103) (lf 8855392010868080934952) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 945864779774967878) (lf 13490512069) (lf 13490512069)) (node (lf 17181843694) (lf 765703203366191142) (lf 17181843694) (lf 17181843694)) (lf 10939269136))) (node (node (node (lf 13221601413) (lf 92363272028176) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260750) (lf 9298239972726016966702) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056162730178) (lf 7305757406889440149516) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1056887) (lf 990889781536456754) (lf 1056887) (lf 1056887))) (node (node (lf 5570453523) (lf 981897974504865808) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 8043735289215570313288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 801722104512135188) (lf 1810525) (lf 1810525)) (node (lf 3211569) (lf 891820484265033796) (lf 3211569) (lf 3211569))) (node (node (lf 121506572230805) (lf 8855337961075482624028) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 909832139095752740) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 765702103854563364) (lf 16040911047) (lf 16040911047)) (lf 3359067)) (node (node (lf 2751782949) (lf 7895990184446622285868) (lf 2751782949) (lf 2751782949)) (node (lf 6241738821) (lf 114362027933776) (lf 6241738821) (lf 6241738821)) (node (lf 16712098005) (lf 7748515307749944885286) (lf 16712098005) (lf 16712098005)) (lf 1080956280485314600))) (node (node (node (lf 1384583) (lf 981879282806915088) (lf 1384583) (lf 1384583)) (node (lf 4362444817) (lf 8043735279319965663286) (lf 4362444817) (lf 4362444817)) (node (lf 12544200349672429731908) (lf 891789697939456012) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8658067577) (lf 7453376419664914595896) (lf 8658067577) (lf 8658067577))) (node (node (lf 14295408787) (lf 1117024657037197328) (lf 14295408787) (lf 14295408787)) (node (lf 136351858475176) (lf 8855419057754612645974) (lf 136351858475176) (lf 136351858475176)) (node (lf 14832803997) (lf 846758099712180244) (lf 14832803997) (lf 14832803997)) (node (lf 3522875) (lf 945863681135755332) (lf 3522875) (lf 3522875))) (node (node (lf 221207) (lf 9150359772062875484200) (lf 221207) (lf 221207)) (node (lf 1026930679425286276) (lf 105014769811498) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742795) (lf 7231970443788607258660) (lf 7315742795) (lf 7315742795)) (lf 3408241)) (node (node (lf 90068884478223274941366282) (lf 1080958476085624876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249052440094292082700) (lf 6567707499954620760076) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16712130803) (lf 990883184466690086) (lf 16712130803) (lf 16712130803)) (lf 1080959579020197934)))) (node (node (node (node (lf 1106053) (lf 1135017070347386952) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 8855274920576303972398) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 7748371178268217606156) (lf 1712209) (lf 1712209)) (node (lf 8389615731) (lf 990885383758381098) (lf 8389615731) (lf 8389615731))) (node (node (lf 7453250302387237781643) (lf 963870381587218448) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825623077) (lf 981894675969933376) (lf 3825623077) (lf 3825623077)) (node (lf 118211661586583) (lf 76973062553612) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490065) (lf 101162318233656) (lf 3490065) (lf 3490065))) (node (node (lf 1515669) (lf 7895990175650529263644) (lf 1515669) (lf 1515669)) (node (lf 4362575931) (lf 738671709124853780) (lf 4362575931) (lf 4362575931)) (node (lf 1925349) (lf 909808495837659156) (lf 1925349) (lf 1925349)) (node (lf 3457353) (lf 990902975675990090) (lf 3457353) (lf 3457353))) (node (node (lf 1351843) (lf 927833887450071080) (lf 1351843) (lf 1351843)) (node (lf 48933166964805) (lf 891820484734795844) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943791) (lf 909817291930681380) (lf 16040943791) (lf 16040943791)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 837755296490422288) (lf 1409392645) (lf 1409392645)) (node (lf 95119165653132) (lf 7896134300734210031662) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728595) (lf 801717706734059532) (lf 1728595) (lf 1728595)) (node (lf 14020102025499227553852) (lf 7453367409167124955186) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 11745222795) (lf 119852807749648) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 1117010363385823296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 747678908983590932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178789) (lf 8117477222917199183932) (lf 3178789) (lf 3178789))) (node (node (lf 14698373275) (lf 9297996768450533867548) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 105013293416468) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258149) (lf 7674593222366639472676) (lf 7047258149) (lf 7047258149)) (lf 3342675)) (node (node (lf 88859811120682653817520134) (lf 8855419032465845207080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 108858631249990) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 7305739406784581795878) (lf 7718199347) (lf 7718199347)) (lf 117660831105040))) (node (node (node (lf 1105927) (lf 963862685005709328) (lf 1105927) (lf 1105927)) (node (lf 4362461229) (lf 8043618185729653817398) (lf 4362461229) (lf 4362461229)) (node (lf 8929206034056095482002) (lf 8117414146134136815628) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 115457138689183988937637950) (lf 7453331383668640809016) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161191059) (lf 963886874261880848) (lf 14161191059) (lf 14161191059)) (node (lf 8120639543) (lf 8855401035659521736776) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605853) (lf 7453313349478921994260) (lf 68725718605853) (lf 68725718605853)) (node (lf 3506485) (lf 7748542345840383574084) (lf 3506485) (lf 3506485))) (node (node (lf 103914386137229) (lf 8043708243428550230044) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 105014367158308) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 7305712384087305895972) (lf 15503777959) (lf 15503777959)) (lf 3539291)) (node (node (lf 7046766631) (lf 819749694476828716) (lf 7046766631) (lf 7046766631)) (node (lf 6241738765) (lf 115455701016658) (lf 6241738765) (lf 6241738765)) (node (lf 16711983317) (lf 891803992664358950) (lf 16711983317) (lf 16711983317)) (lf 94568939257900))) (node (node (node (lf 1646725) (lf 819750793317302288) (lf 1646725) (lf 1646725)) (node (lf 7583834153) (lf 900822184887844922) (lf 7583834153) (lf 7583834153)) (node (lf 14832804051) (lf 7748542315054057996300) (lf 14832804051) (lf 14832804051)) (node (lf 8658034753) (lf 891813888537444408) (lf 8658034753) (lf 8658034753))) (node (node (lf 954848892909928580) (lf 6715371533333206204444) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550665770) (lf 860277698176778252) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778331) (lf 7305793440084505690132) (lf 778331) (lf 778331)) (node (lf 3440961) (lf 990899677141106756) (lf 3440961) (lf 3440961))) (node (node (lf 778263) (lf 7822203205952626606120) (lf 778263) (lf 778263)) (node (lf 47834058006599) (lf 882803389875388466) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943787) (lf 846766896878944292) (lf 16040943787) (lf 16040943787)) (lf 3506545)) (node (node (lf 129204361732267) (lf 8855337969871575646252) (lf 129204361732267) (lf 129204361732267)) (node (lf 100948774286038799349235726) (lf 7305577262904345001996) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880279) (lf 7674674290458467172394) (lf 16577880279) (lf 16577880279)) (lf 981891933365026870)))) (node (node (node (node (lf 1597573) (lf 963886881576763476) (lf 1597573) (lf 1597573)) (node (lf 3020201997) (lf 927837185984954414) (lf 3020201997) (lf 3020201997)) (node (lf 62127843434569) (lf 738667311950757900) (lf 62127843434569) (lf 62127843434569)) (node (lf 8255135803) (lf 7305739413381651562546) (lf 8255135803) (lf 8255135803))) (node (node (lf 95118293049483) (lf 1135007169977434128) (lf 95118293049483) (lf 95118293049483)) (node (lf 3422855189) (lf 954876376337989696) (lf 3422855189) (lf 3422855189)) (node (lf 135254360342678) (lf 7231862348601457147924) (lf 135254360342678) (lf 135254360342678)) (node (lf 3277077) (lf 7453367414664683094076) (lf 3277077) (lf 3277077))) (node (node (lf 6107144219) (lf 6863008536317934354460) (lf 6107144219) (lf 6107144219)) (node (lf 4094124061) (lf 828743701672427540) (lf 4094124061) (lf 4094124061)) (node (lf 1925351) (lf 945837292588253204) (lf 1925351) (lf 1925351)) (node (lf 3490125) (lf 114356189331536) (lf 3490125) (lf 3490125))) (node (node (lf 1351717) (lf 1080956277062369320) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 945863680263340100) (lf 57730333745223) (lf 57730333745223)) (node (lf 8855513644349823500462) (lf 945846087607533604) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408255))) (node (node (node (lf 4630683653) (lf 963856087935844368) (lf 4630683653) (lf 4630683653)) (node (lf 3154468903) (lf 8855392014166615818286) (lf 3154468903) (lf 3154468903)) (node (lf 102158438020455122562727954) (lf 7453313345080875483148) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 14020102025498287898684) (lf 8117450195821876772914) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 13892968591) (lf 927851479636181008) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669491) (lf 1135026961187029056) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439131) (lf 765693306419363860) (lf 121510733439131) (lf 121510733439131)) (node (lf 3309861) (lf 936852083834486844) (lf 3309861) (lf 3309861))) (node (node (lf 51129237020685) (lf 963856087936139292) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551150198940) (lf 860278799299035172) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876165) (lf 747687705076613156) (lf 1876165) (lf 1876165)) (lf 3408215)) (node (node (lf 100616656707719) (lf 9298239969427482083368) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053962173398212802) (lf 111057050468426) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990867) (lf 828753597881057318) (lf 1990867) (lf 1990867)) (lf 107212853215260))) (node (node (node (lf 1237127) (lf 1134999473395925008) (lf 1237127) (lf 1237127)) (node (lf 3154452497) (lf 954863182198341686) (lf 3154452497) (lf 3154452497)) (node (lf 48933972369429) (lf 7453367388276404027404) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105535) (lf 7305793459875714990136) (lf 2105535) (lf 2105535))) (node (node (lf 14161240211) (lf 1135023662652096528) (lf 14161240211) (lf 14161240211)) (node (lf 4362543145) (lf 8043744299713359953998) (lf 4362543145) (lf 4362543145)) (node (lf 8389369885) (lf 8117396136133673811988) (lf 8389369885) (lf 8389369885)) (node (lf 3424567) (lf 909834884116725828) (lf 3424567) (lf 3424567))) (node (node (lf 846763051944411276) (lf 8043744272225569259548) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630403) (lf 882810541465698342) (lf 1630403) (lf 1630403)) (node (lf 62129453998121) (lf 6936804524210208047140) (lf 62129453998121) (lf 62129453998121)) (lf 3195235)) (node (node (lf 57728185999397) (lf 8855274919476792344620) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436383245) (lf 12818677848) (lf 5436383245) (lf 5436383245)) (node (lf 138555110080724) (lf 7748569350945473429542) (lf 138555110080724) (lf 138555110080724)) (lf 1080958479508570156))) (node (node (node (lf 1138699) (lf 927837185984806928) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 1080966172667019322) (lf 1466419) (lf 1466419)) (node (lf 14832804037) (lf 909804097791148044) (lf 14832804037) (lf 14832804037)) (node (lf 2105597) (lf 8117477220718175928376) (lf 2105597) (lf 2105597))) (node (node (lf 1237139) (lf 8043537106642709839900) (lf 1237139) (lf 1237139)) (node (lf 103916399648923) (lf 882782499154460684) (lf 103916399648923) (lf 103916399648923)) (node (lf 17181671632) (lf 882786896731209748) (lf 17181671632) (lf 17181671632)) (node (lf 3178821) (lf 909835982286176326) (lf 3178821) (lf 3178821))) (node (node (lf 1564827) (lf 9297942731852075089960) (lf 1564827) (lf 1564827)) (node (lf 98530627489893313900199942) (lf 105015306682418) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1126030764498567338) (lf 7674728330355460833316) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3408249)) (node (node (lf 102816082649227) (lf 8855419034664868462636) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405666967755) (lf 666609716570521612) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577650871) (lf 7453367404769078444074) (lf 16577650871) (lf 16577650871)) (lf 109955995164736))))) (node (node (node (node (node (lf 90117) (lf 119859854393408) (lf 90117) (lf 90117)) (node (lf 8633913990596238000266) (lf 7896026214343152943150) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532717255) (lf 6272631652368769122316) (lf 131405532717255) (lf 131405532717255)) (node (lf 13872528070710259286072) (lf 7674755355251759988778) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 11476770955) (lf 1116988373152940048) (lf 11476770955) (lf 11476770955)) (node (lf 133603213598867) (lf 8043744288718243676218) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761367) (lf 936825695555420172) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 936849884542795832) (lf 3187075) (lf 3187075))) (node (node (lf 14429642899) (lf 6862963500321660567580) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 105012756414476) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 7674737328758622568468) (lf 843877) (lf 843877)) (node (lf 3162439) (lf 108858631192646) (lf 3162439) (lf 3162439))) (node (node (lf 2214830097) (lf 9297978760649094119464) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489772093634) (lf 936849883938816056) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211023) (lf 882795694166409252) (lf 7584211023) (lf 7584211023)) (lf 3539321))) (node (node (node (lf 1204363) (lf 1135024766928781398) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 1116988373153087534) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965201) (lf 747674511205515276) (lf 7583965201) (lf 7583965201)) (node (lf 16846315739) (lf 7231970451485188653106) (lf 16846315739) (lf 16846315739))) (node (node (lf 94568470126730) (lf 1080966172666970128) (lf 94568470126730) (lf 94568470126730)) (node (lf 11363464596172407341076) (lf 1135020364117164096) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 66526426882121) (lf 738671709728833556) (lf 66526426882121) (lf 66526426882121)) (node (lf 3473693) (lf 882808888037507132) (lf 3473693) (lf 3473693))) (node (node (lf 10537361547) (lf 9150404801462079504412) (lf 10537361547) (lf 10537361547)) (node (lf 8389140541) (lf 909808494965243924) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 990873289130475540) (lf 1925283) (lf 1925283)) (node (lf 3490127) (lf 115455969394770) (lf 3490127) (lf 3490127))) (node (node (lf 8412490009117514285188) (lf 8043708250025619996712) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877828) (lf 107759119622212) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7584194641) (lf 990882084955062308) (lf 7584194641) (lf 7584194641)) (lf 94568939094032))) (node (node (node (lf 1613957) (lf 783718697226534928) (lf 1613957) (lf 1613957)) (node (lf 131403384938639) (lf 8855419035764380090414) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361361107) (lf 828739304229896204) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980353213) (lf 936846586007912498) (lf 16980353213) (lf 16980353213))) (node (node (lf 10035389081661512728588) (lf 1117002666804314128) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651925158) (lf 7896134315027861192776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820241050) (lf 7748434233061047418900) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3162411) (lf 103361341620284) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663780156267462668) (lf 7600959364060951412764) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516143) (lf 882810541331480612) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 7674611236765148987428) (lf 7047274567) (lf 7047274567)) (lf 3211609)) (node (node (lf 8486322021408760414342) (lf 7379481350381815316524) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436432453) (lf 114362027802704) (lf 5436432453) (lf 5436432453)) (node (lf 16846315699) (lf 7305793449980110340134) (lf 16846315699) (lf 16846315699)) (lf 1080971123422527516))) (node (node (node (lf 11208417415) (lf 927836086473162768) (lf 11208417415) (lf 11208417415)) (node (lf 4362444841) (lf 1135007169977516086) (lf 4362444841) (lf 4362444841)) (node (lf 51133264076821) (lf 882782499758440460) (lf 51133264076821) (lf 51133264076821)) (node (lf 1958079) (lf 8117450199120411656248) (lf 1958079) (lf 1958079))) (node (node (lf 5704491029) (lf 1080983764853276688) (lf 5704491029) (lf 5704491029)) (node (lf 136901614297257) (lf 8855419056655101018196) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733455517) (lf 7453331363877431509012) (lf 121510733455517) (lf 121510733455517)) (node (lf 3391803) (lf 936856481880997956) (lf 3391803) (lf 3391803))) (node (node (lf 270363) (lf 774711499179786280) (lf 270363) (lf 270363)) (node (lf 97926681115941660810297348) (lf 882810541734133802) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751456828358694338600) (lf 828752497295687716) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342697)) (node (node (lf 12416524453) (lf 954857684640202796) (lf 12416524453) (lf 12416524453)) (node (lf 6241689613) (lf 7248609375) (lf 6241689613) (lf 6241689613)) (node (lf 8121147479) (lf 945847188461338662) (lf 8121147479) (lf 8121147479)) (lf 107214061174830)))) (node (node (node (node (lf 90119) (lf 138551552344128) (lf 90119) (lf 90119)) (node (lf 4094009387) (lf 837765192497971246) (lf 4094009387) (lf 4094009387)) (node (lf 1071971074416656526) (lf 7305649320498383061004) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17249018041) (lf 936842187961401386) (lf 17249018041) (lf 17249018041))) (node (node (lf 11476885643) (lf 900819985864507408) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 927851479636181056) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038939215151126) (lf 76973062422540) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3457287) (lf 945857084065988664) (lf 3457287) (lf 3457287))) (node (node (lf 1237141) (lf 6715398554930970476572) (lf 1237141) (lf 1237141)) (node (lf 9224227824150619963546) (lf 76972794044428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 7748542319452104507412) (lf 942183) (lf 942183)) (node (lf 3293511) (lf 936859780415881290) (lf 3293511) (lf 3293511))) (node (node (lf 319523) (lf 9150422822457658785832) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 882808887433527356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 891802893421166628) (lf 16175194319) (lf 16175194319)) (lf 3391869))) (node (node (node (lf 1597587) (lf 774704900767711248) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 8855337970971087274030) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948559) (lf 7231925394598193938444) (lf 16174948559) (lf 16174948559)) (node (lf 9298289549712696230074) (lf 846774593460338738) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3154255887) (lf 113254932676624) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 1117009263874179136) (lf 1499191) (lf 1499191)) (node (lf 1549304248486510664) (lf 7231871355800711905300) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3440927) (lf 891816087292264508) (lf 3440927) (lf 3440927))) (node (node (lf 14698111123) (lf 7896044218846057807900) (lf 14698111123) (lf 14698111123)) (node (lf 8389107741) (lf 81370236518420) (lf 8389107741) (lf 8389107741)) (node (lf 1876069) (lf 7231871364596804927524) (lf 1876069) (lf 1876069)) (node (lf 3227987) (lf 120953527664732) (lf 3227987) (lf 3227987))) (node (node (lf 30239724216359) (lf 9150539916047970631720) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399367) (lf 108864469663814) (lf 14027399367) (lf 14027399367)) (node (lf 16175186128) (lf 7231925408891845099558) (lf 16175186128) (lf 16175186128)) (lf 13086752784))) (node (node (node (lf 11074183301) (lf 900812289282998288) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664227982) (lf 9298276001523035996206) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 7453331359479384997900) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007735) (lf 990889781804892210) (lf 1007735) (lf 1007735))) (node (node (lf 10134659219) (lf 1080977167783411728) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 8855392028460266979400) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 801722104780570644) (lf 51133398294557) (lf 51133398294557)) (node (lf 3244337) (lf 891820485338775620) (lf 3244337) (lf 3244337))) (node (node (lf 103914386186381) (lf 9150485866255372320796) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362575929) (lf 945860936114782244) (lf 4362575929) (lf 4362575929)) (node (lf 16040911015) (lf 6789203550022498926628) (lf 16040911015) (lf 16040911015)) (lf 3391835)) (node (node (lf 31338833174565) (lf 8855220876281263800364) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315480645) (lf 114356189388880) (lf 7315480645) (lf 7315480645)) (node (lf 16980533461) (lf 8117450189224807006246) (lf 16980533461) (lf 16980533461)) (lf 1116985077504344104))) (node (node (node (lf 1646727) (lf 1080958476085461008) (lf 1646727) (lf 1646727)) (node (lf 7583834157) (lf 8855392018564662329398) (lf 7583834157) (lf 7583834157)) (node (lf 12544200348022960848916) (lf 891789699013197836) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8658067569) (lf 7674737348549831868472) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537312389) (lf 1135039055815114768) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 9298239996915272777818) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 8117414150532183326740) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 990899676335767620) (lf 3350935) (lf 3350935))) (node (node (lf 221199) (lf 783718698434543656) (lf 221199) (lf 221199)) (node (lf 8412670170696942895236) (lf 860290894866645042) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742763) (lf 7453331372673524531236) (lf 7315742763) (lf 7315742763)) (lf 3441009)) (node (node (lf 90068884532266470469812234) (lf 1116987273641459756) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12249124504285802479628) (lf 6789068428839538032652) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16712130791) (lf 990883184735125542) (lf 16712130791) (lf 16712130791)) (lf 1080971124630487086)))) (node (node (node (node (lf 1138821) (lf 963883583041880142) (lf 1138821) (lf 1138821)) (node (lf 59926403964965) (lf 9150422825756193669166) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465225) (lf 738667310608580620) (lf 5436465225) (lf 5436465225)) (node (lf 8389615723) (lf 93465736970282) (lf 8389615723) (lf 8389615723))) (node (node (lf 1155085) (lf 981884780365135888) (lf 1155085) (lf 1155085)) (node (lf 3825623061) (lf 1080973869248479296) (lf 3825623061) (lf 3825623061)) (node (lf 135804116066455) (lf 6125057704176870785044) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522833) (lf 990893080339775544) (lf 3522833) (lf 3522833))) (node (node (lf 12349259924) (lf 8855220867485170778140) (lf 12349259924) (lf 12349259924)) (node (lf 35738222026781) (lf 860278798225293332) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 936830093333495828) (lf 1990885) (lf 1990885)) (node (lf 3244363) (lf 990902975944425546) (lf 3244363) (lf 3244363))) (node (node (lf 1368227) (lf 954855485616947240) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 909834889686761540) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911055) (lf 936838888352776228) (lf 16040911055) (lf 16040911055)) (lf 3539325))) (node (node (node (lf 2483134469) (lf 85766202163216) (lf 2483134469) (lf 2483134469)) (node (lf 103365704237196) (lf 9150512897748741242926) (lf 103365704237196) (lf 103365704237196)) (node (lf 50033618231379) (lf 6936804511016068513804) (lf 50033618231379) (lf 50033618231379)) (node (lf 14020102025499227422780) (lf 7674728338052042227762) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 13892706443) (lf 131948912050192) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 1135024762163740736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 6936741465019331723284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195173) (lf 909830485801779260) (lf 3195173) (lf 3195173))) (node (node (lf 8043618171440365453450) (lf 900805692213428252) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905906333) (lf 81370840555540) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693637) (lf 7748380198661611896868) (lf 7315693637) (lf 7315693637)) (lf 3424597)) (node (node (lf 100617059377319) (lf 9150566937645734903848) (lf 100617059377319) (lf 100617059377319)) (node (lf 6107553867) (lf 108858899685446) (lf 6107553867) (lf 6107553867)) (node (lf 13651140118578511626290) (lf 7453313359374526644262) (lf 13651140118578511626290) (lf 13651140118578511626290)) (lf 131952334995472))) (node (node (node (lf 4765048839) (lf 981877083783626768) (lf 4765048839) (lf 4765048839)) (node (lf 3154485265) (lf 9150422830154240180278) (lf 3154485265) (lf 3154485265)) (node (lf 1744981) (lf 846753702739410956) (lf 1744981) (lf 1744981)) (node (lf 2105595) (lf 846777890921480248) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 981901273039798288) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 8855419050058031251528) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369941) (lf 7674674278363839266836) (lf 8389369941) (lf 8389369941)) (node (lf 3522869) (lf 909834882774548548) (lf 3522869) (lf 3522869))) (node (node (lf 121506572181645) (lf 8855364982673246896156) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 105014367191076) (lf 614467) (lf 614467)) (node (lf 1108016365720617126) (lf 7748434241857140441124) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3318163)) (node (node (lf 57728185999399) (lf 8855256905078282829868) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315480589) (lf 115455969452114) (lf 7315480589) (lf 7315480589)) (node (lf 16980418773) (lf 7674755353052736733222) (lf 16980418773) (lf 16980418773)) (lf 107213926957100))) (node (node (node (lf 13490266245) (lf 837765192095219728) (lf 13490266245) (lf 13490266245)) (node (lf 7583637521) (lf 927843783054721082) (lf 7583637521) (lf 7583637521)) (node (lf 121510330785941) (lf 909804096448970764) (lf 121510330785941) (lf 121510330785941)) (node (lf 8657969217) (lf 7674755362948341383224) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237015) (lf 6862945485923151052828) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 860278797688422412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 7453367392674450538516) (lf 778327) (lf 778327)) (node (lf 3506497) (lf 990899677409542212) (lf 3506497) (lf 3506497))) (node (node (lf 86441664369572614215221262) (lf 7895990182247599030312) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630151028807) (lf 891817741525762098) (lf 56630151028807) (lf 56630151028807)) (node (lf 16846250187) (lf 846766897147379748) (lf 16846250187) (lf 16846250187)) (lf 3539315)) (node (node (lf 102815948431499) (lf 8855364991469339918380) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465358) (lf 7453151215494289850380) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880247) (lf 7231970447087142141994) (lf 16577880247) (lf 16577880247)) (lf 1135014320695902262)))) (node (node (node (node (lf 1138823) (lf 1135023667417153620) (lf 1138823) (lf 1138823)) (node (lf 7315234853) (lf 954858784151830574) (lf 7315234853) (lf 7315234853)) (node (lf 44535523123217) (lf 6789149493632830849036) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980599027) (lf 7748461271151486107698) (lf 16980599027) (lf 16980599027))) (node (node (lf 95118293049477) (lf 102258876825616) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094107685) (lf 963883575726948416) (lf 4094107685) (lf 4094107685)) (node (lf 135254360244374) (lf 7305649324896429572116) (lf 135254360244374) (lf 135254360244374)) (node (lf 3293461) (lf 7674728343549600366652) (lf 3293461) (lf 3293461))) (node (node (lf 3959644179) (lf 819740898383806492) (lf 3959644179) (lf 3959644179)) (node (lf 8389107771) (lf 860290892853379092) (lf 8389107771) (lf 8389107771)) (node (lf 1990887) (lf 945837292856688660) (lf 1990887) (lf 1990887)) (node (lf 3359055) (lf 114356457766992) (lf 3359055) (lf 3359055))) (node (node (lf 88255274378863047984037892) (lf 1116985074618204200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852101) (lf 107758515585092) (lf 48933703852101) (lf 48933703852101)) (node (lf 1974385) (lf 945846088681275428) (lf 1974385) (lf 1974385)) (lf 3473791))) (node (node (node (lf 4630814725) (lf 1080949679992307728) (lf 4630814725) (lf 4630814725)) (node (lf 7449468967) (lf 9150539919346505515054) (lf 7449468967) (lf 7449468967)) (node (lf 102158438020456222074355730) (lf 7674674273965792755724) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599005) (lf 882803390479368242) (lf 16980599005) (lf 16980599005))) (node (node (lf 927837190347636870) (lf 954873077803057168) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 101717107859607) (lf 1117024657037197376) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 765693307761541140) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326245) (lf 945859282820808764) (lf 3326245) (lf 3326245))) (node (node (lf 85835946946058649289785356) (lf 981870486714056732) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138551150084252) (lf 860280998322323492) (lf 138551150084252) (lf 138551150084252)) (node (lf 1876133) (lf 747687705345048612) (lf 1876133) (lf 1876133)) (lf 3424599)) (node (node (lf 127005875314855) (lf 9298275998224501112872) (lf 127005875314855) (lf 127005875314855)) (node (lf 981897982089117834) (lf 111063493050442) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990835) (lf 828753598149492774) (lf 1990835) (lf 1990835)) (lf 900827138327379996))) (node (node (node (lf 1368199) (lf 783720896249823248) (lf 1368199) (lf 1368199)) (node (lf 7583686697) (lf 963870381587300406) (lf 7583686697) (lf 7583686697)) (node (lf 51132995625029) (lf 7674728317161321299980) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056439) (lf 7453367412465659838520) (lf 2056439) (lf 2056439))) (node (node (lf 14161436819) (lf 981902372551442448) (lf 14161436819) (lf 14161436819)) (node (lf 8120705081) (lf 8855419053356566134862) (lf 8120705081) (lf 8120705081)) (node (lf 14832853205) (lf 828743702276407316) (lf 14832853205) (lf 14832853205)) (node (lf 3473719) (lf 7748569367438147846212) (lf 3473719) (lf 3473719))) (node (node (lf 990878240020267148) (lf 9298239962830412316700) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663171) (lf 909832139229970470) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 7231952429390097743908) (lf 66527500509225) (lf 66527500509225)) (lf 3178857)) (node (node (lf 7046897705) (lf 9150422824656682041388) (lf 7046897705) (lf 7046897705)) (node (lf 7315628113) (lf 7248535640) (lf 7315628113) (lf 7315628113)) (node (lf 136355684057300) (lf 936839987864404006) (lf 136355684057300) (lf 136355684057300)) (lf 1116987276527599660))) (node (node (node (lf 2885787659) (lf 954858784151683088) (lf 2885787659) (lf 2885787659)) (node (lf 3959873587) (lf 1116994970222854202) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 7748569336651822268428) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018097) (lf 909828286778523704) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237127) (lf 8855193845887406506012) (lf 1237127) (lf 1237127)) (node (lf 138001394393267) (lf 891789698409218060) (lf 138001394393267) (lf 138001394393267)) (node (lf 1802448) (lf 8117450179329202356244) (lf 1802448) (lf 1802448)) (node (lf 3195205) (lf 909835983628353606) (lf 3195205) (lf 3195205))) (node (node (lf 1237135) (lf 819747495453573160) (lf 1237135) (lf 1237135)) (node (lf 98531217785703672605851654) (lf 105015306715186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389533805) (lf 7748515306650433257508) (lf 8389533805) (lf 8389533805)) (lf 3424633)) (node (node (lf 129205167055019) (lf 9150666019036560490540) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912858300559) (lf 8117234002149041668108) (lf 114912858300559) (lf 114912858300559)) (node (lf 9150697582724241866934) (lf 7674728333653995716650) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 109964249595968))))) (node (node (node (node (node (lf 155653) (lf 131952334995520) (lf 155653) (lf 155653)) (node (lf 8633913991695749628042) (lf 8855256906177794457646) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 6789140486433576091660) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643749955258445145505848) (lf 909820590465564714) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13624254603) (lf 1135002771930857488) (lf 13624254603) (lf 13624254603)) (node (lf 837769598262853778) (lf 8855419042361449857082) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106587207) (lf 945832894810177548) (lf 48934106587207) (lf 48934106587207)) (node (lf 3219847) (lf 936849884811231288) (lf 3219847) (lf 3219847))) (node (node (lf 12282159239) (lf 774704902110019612) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 76972190007308) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876645) (lf 891794095985967124) (lf 876645) (lf 876645)) (node (lf 3211591) (lf 108858899759174) (lf 3211591) (lf 3211591))) (node (node (lf 4362346525) (lf 837761893963087912) (lf 4362346525) (lf 4362346525)) (node (lf 7896134315035445444742) (lf 105015709204536) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 7453376408669798318116) (lf 7449731119) (lf 7449731119)) (lf 3187075))) (node (node (node (lf 1335435) (lf 1135026965952036954) (lf 1335435) (lf 1335435)) (node (lf 103915460059301) (lf 1135002771931004974) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843385361) (lf 7231889365801174908940) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846315707) (lf 7305757427780161077298) (lf 16846315707) (lf 16846315707))) (node (node (lf 774704907278172292) (lf 1116994970222805008) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1387141674337452068) (lf 963886874261880896) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 66526426865737) (lf 738671709997269012) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490077) (lf 882808888305942588) (lf 3490077) (lf 3490077))) (node (node (lf 12550643867) (lf 837755296893321244) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 936830092729516052) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 81371109064724) (lf 1990851) (lf 1990851)) (node (lf 3539279) (lf 115455969525842) (lf 3539279) (lf 3539279))) (node (node (lf 1026913085091496068) (lf 8855364989270316662824) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12101532535098593321030) (lf 107764958199876) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7584161873) (lf 990882085223497764) (lf 7584161873) (lf 7584161873)) (lf 95668450738192))) (node (node (node (lf 10000375941) (lf 819747494782369808) (lf 10000375941) (lf 10000375941)) (node (lf 855780147877691534) (lf 9298140893534214635566) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410819158163) (lf 828739304498331660) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153060609606779068) (lf 936846586276347954) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1204243) (lf 1135017065582231568) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 8043708267617806041160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020867820175514) (lf 801722103438393364) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3195179) (lf 7453376426261984362564) (lf 3195179) (lf 3195179))) (node (node (lf 85837127663781805736230924) (lf 7822320292945868685340) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 882795693293994020) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 765702102512386084) (lf 7047274535) (lf 7047274535)) (lf 3277145)) (node (node (lf 8486322024707295297670) (lf 7600842279266732589100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315529803) (lf 114355585351760) (lf 7315529803) (lf 7315529803)) (node (lf 16309182643) (lf 7453367402570055188518) (lf 16309182643) (lf 16309182643)) (lf 1135014318951071772))) (node (node (node (lf 13355901063) (lf 954857684640038928) (lf 13355901063) (lf 13355901063)) (node (lf 3020234769) (lf 8855337975369133785142) (lf 3020234769) (lf 3020234769)) (node (lf 48933972254741) (lf 882782500026875916) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058960071049406) (lf 882806689014251576) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 10182981046450943836164) (lf 1117012562409111568) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 9150666041026793046100) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766813) (lf 7674692292762348781588) (lf 139103053766813) (lf 139103053766813)) (node (lf 3440955) (lf 8117513256112264724548) (lf 3440955) (lf 3440955))) (node (node (lf 270359) (lf 7379472340983537303592) (lf 270359) (lf 270359)) (node (lf 1026937276696404162) (lf 882798991828877354) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108807751488355205487591464) (lf 828752498369429540) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3244397)) (node (node (lf 101166412513444) (lf 963864884029161516) (lf 101166412513444) (lf 101166412513444)) (node (lf 7315431437) (lf 6051198665889813790732) (lf 7315431437) (lf 7315431437)) (node (lf 8121147447) (lf 91266445148198) (lf 8121147447) (lf 8121147447)) (lf 900815587817930787)))) (node (node (node (node (lf 155655) (lf 927851485340483656) (lf 155655) (lf 155655)) (node (lf 3020251149) (lf 7379535394676855488558) (lf 3020251149) (lf 3020251149)) (node (lf 1071971074416623758) (lf 7453223273088327909388) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140754200477880) (lf 936842188229836842) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 13624369291) (lf 927841584031383568) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 954873077803057216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215052822) (lf 990868890815528972) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3375377) (lf 990893079266000952) (lf 3375377) (lf 3375377))) (node (node (lf 12416376981) (lf 6862972507520915324956) (lf 12416376981) (lf 12416376981)) (node (lf 9224227823600260169882) (lf 76973062479884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 8117477200926966628372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342663) (lf 945866979670638666) (lf 3342663) (lf 3342663))) (node (node (lf 352291) (lf 9297996775047603634216) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 105015977639996) (lf 1646665) (lf 1646665)) (node (lf 16175194287) (lf 8117477209723059650596) (lf 16175194287) (lf 16175194287)) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 783712100156669968) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846771849111306380) (lf 9150485876150976970798) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16174948553) (lf 8117369110137863028748) (lf 16174948553) (lf 16174948553)) (node (lf 2072701) (lf 846774593728774194) (lf 2072701) (lf 2072701))) (node (node (lf 5301739535) (lf 116553870213136) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 981902372551442496) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 7674593213570546450452) (lf 1794139) (lf 1794139)) (node (lf 3490079) (lf 7674755365147364638780) (lf 3490079) (lf 3490079))) (node (node (lf 12550627467) (lf 8855274910680699322396) (lf 12550627467) (lf 12550627467)) (node (lf 103916399599773) (lf 990896931314827284) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315726437) (lf 7305658340891777351716) (lf 7315726437) (lf 7315726437)) (lf 3277139)) (node (node (lf 88859811120685952419553314) (lf 9298113868637915480104) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14027399365) (lf 108858027212870) (lf 14027399365) (lf 14027399365)) (node (lf 140753663541456) (lf 7305712385186817523750) (lf 140753663541456) (lf 140753663541456)) (lf 109962102112272))) (node (node (node (lf 13221666949) (lf 927833887449874448) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 837769590544482358) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 7674692288364302270476) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1007727) (lf 97863783481394) (lf 1007727) (lf 1007727))) (node (node (lf 10403094675) (lf 1117005965339246608) (lf 10403094675) (lf 10403094675)) (node (lf 4362543159) (lf 9298113886230101524552) (lf 4362543159) (lf 4362543159)) (node (lf 8389369947) (lf 6936804515414115024916) (lf 8389369947) (lf 8389369947)) (node (lf 3375413) (lf 891820485607211076) (lf 3375413) (lf 3375413))) (node (node (lf 121506572230797) (lf 9298059818845317169180) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788228421268288241696) (lf 105014367027236) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 6936777502612443775012) (lf 16577781959) (lf 16577781959)) (lf 3473755)) (node (node (lf 57727112241189) (lf 9150368781461153497132) (lf 57727112241189) (lf 57727112241189)) (node (lf 5033730061) (lf 114356457824336) (lf 5033730061) (lf 5033730061)) (node (lf 16980582629) (lf 882796793409601574) (lf 16980582629) (lf 16980582629)) (lf 1135014319756378152))) (node (node (node (lf 13490266247) (lf 1116987273641295888) (lf 13490266247) (lf 13490266247)) (node (lf 7583670289) (lf 9150666024534118629430) (lf 7583670289) (lf 7583670289)) (node (lf 12544200349672429617172) (lf 891789699281633292) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8658067521) (lf 891813887195267128) (lf 8658067521) (lf 8658067521))) (node (node (lf 14295474325) (lf 1135043453861691408) (lf 14295474325) (lf 14295474325)) (node (lf 33539064487979) (lf 860268902083624972) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053717661) (lf 846758100785922068) (lf 139103053717661) (lf 139103053717661)) (node (lf 3375425) (lf 107759119564868) (lf 3375425) (lf 3375425))) (node (node (lf 778267) (lf 7379481348182792060968) (lf 778267) (lf 778267)) (node (lf 1026937276495052932) (lf 846774592856358962) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181262891) (lf 7674692301558441803812) (lf 7181262891) (lf 7181262891)) (lf 3457393)) (node (node (lf 102816082665643) (lf 1135001672419377196) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 6936642381429482881036) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 91266713714726) (lf 16712130775) (lf 16712130775)) (lf 1135002774548742190)))) (node (node (node (node (lf 1204357) (lf 1080977171206242382) (lf 1204357) (lf 1204357)) (node (lf 59926403964941) (lf 9297996778346138517550) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965263) (lf 8117306059743079727116) (lf 7583965263) (lf 7583965263)) (node (lf 8389615707) (lf 6936804531906789441586) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946296333) (lf 1080963973643681808) (lf 1946296333) (lf 1946296333)) (node (lf 4094058533) (lf 1117002666804314176) (lf 4094058533) (lf 4094058533)) (node (lf 135254360342726) (lf 6567779561946705330196) (lf 135254360342726) (lf 135254360342726)) (node (lf 3178773) (lf 101162318364728) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 9150368772665060474908) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 747678908379611156) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 936830093601931284) (lf 1876163) (lf 1876163)) (node (lf 3342667) (lf 111057923014730) (lf 3342667) (lf 3342667))) (node (node (lf 1400995) (lf 963862685005905960) (lf 1400995) (lf 1400995)) (node (lf 48933703852103) (lf 909834883244310596) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911023) (lf 936838889426518052) (lf 16040911023) (lf 16040911023)) (lf 3359103))) (node (node (node (lf 4630618117) (lf 900805692213133328) (lf 4630618117) (lf 4630618117)) (node (lf 103365704188044) (lf 9298086850338686091310) (lf 103365704188044) (lf 103365704188044)) (node (lf 102158438020456222141603906) (lf 7231952416195958210572) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 114852675792889672121417788) (lf 7748515314347014651954) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11745222791) (lf 136347495432208) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730988573316399126) (lf 1080983764853276736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733439179) (lf 7231889370199221420052) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227941) (lf 909830486070214716) (lf 3227941) (lf 3227941))) (node (node (lf 1286173) (lf 927827290380304412) (lf 1286173) (lf 1286173)) (node (lf 103916332482716) (lf 105013293449236) (lf 103916332482716) (lf 103916332482716)) (node (lf 7315693605) (lf 747687704002871332) (lf 7315693605) (lf 7315693605)) (lf 3490133)) (node (node (lf 96218610196615) (lf 9298140890235679752232) (lf 96218610196615) (lf 96218610196615)) (node (lf 99740291233317385788735498) (lf 936859779543466058) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023667) (lf 7674674288259443916838) (lf 2023667) (lf 2023667)) (lf 131954482479120))) (node (node (node (lf 9666409167489918418951) (lf 1080956277062172688) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 7583686701) (lf 900819985864589366) (lf 7583686701) (lf 7583686701)) (node (lf 51133264076883) (lf 846753703007846412) (lf 51133264076883) (lf 51133264076883)) (node (lf 2105591) (lf 846777891995222072) (lf 2105591) (lf 2105591))) (node (node (lf 14161207443) (lf 1080980466318344208) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 9150666034429723279432) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241820701) (lf 7748461254658811691028) (lf 6241820701) (lf 6241820701)) (node (lf 3359031) (lf 8117477227315245695044) (lf 3359031) (lf 3359031))) (node (node (lf 121508719730837) (lf 9298086840443081441308) (lf 121508719730837) (lf 121508719730837)) (node (lf 680003) (lf 860285396503117862) (lf 680003) (lf 680003)) (node (lf 66528037642313) (lf 801730899531415588) (lf 66528037642313) (lf 66528037642313)) (lf 3514795)) (node (node (lf 3825541157) (lf 9150404810258172526636) (lf 3825541157) (lf 3825541157)) (node (lf 6241787973) (lf 120952655151192) (lf 6241787973) (lf 6241787973)) (node (lf 1135043461781422292) (lf 909818391173873702) (lf 1135043461781422292) (lf 1135043461781422292)) (lf 900814494413422636))) (node (node (node (lf 1646761) (lf 95661806960656) (lf 1646761) (lf 1646761)) (node (lf 7583834129) (lf 963872580610555962) (lf 7583834129) (lf 7583834129)) (node (lf 14295916741) (lf 8117477196528920117260) (lf 14295916741) (lf 14295916741)) (node (lf 17249050873) (lf 7748542339243313807416) (lf 17249050873) (lf 17249050873))) (node (node (lf 3691175943) (lf 756690503600504860) (lf 3691175943) (lf 3691175943)) (node (lf 94905178124558541550600218) (lf 860285394758287372) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 7674728321559367811092) (lf 778319) (lf 778319)) (node (lf 3522881) (lf 107759388131396) (lf 3522881) (lf 3522881))) (node (node (lf 1269911) (lf 8855220874082240544808) (lf 1269911) (lf 1269911)) (node (lf 43435608825863) (lf 105015306551346) (lf 43435608825863) (lf 43435608825863)) (node (lf 16846250155) (lf 7305793448880598712356) (lf 16846250155) (lf 16846250155)) (lf 3252619)) (node (node (lf 129205167038635) (lf 8855392013067104190508) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929432590) (lf 7674512144379207122956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577781975) (lf 7674692304856976687146) (lf 16577781975) (lf 16577781975)) (lf 107214866481210)))) (node (node (node (node (lf 1204359) (lf 981902379597906006) (lf 1204359) (lf 1204359)) (node (lf 4094009357) (lf 963865983540789294) (lf 4094009357) (lf 4094009357)) (node (lf 62127843434513) (lf 7231871351402665394188) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980599019) (lf 828760193877082162) (lf 16980599019) (lf 16980599019))) (node (node (lf 774704907278172292) (lf 900822184887795728) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4094107669) (lf 981897974504865856) (lf 4094107669) (lf 4094107669)) (node (lf 1108003719927611542) (lf 7674584206371291693076) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3375389) (lf 7748515319844572790844) (lf 3375389) (lf 3375389))) (node (node (lf 3959644171) (lf 7379517370382741323804) (lf 3959644171) (lf 3959644171)) (node (lf 68723570860061) (lf 882810540257738772) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 81370840498196) (lf 1892547) (lf 1892547)) (node (lf 3408207) (lf 990906274210873424) (lf 3408207) (lf 3408207))) (node (node (lf 95119098552453) (lf 1134999473396121640) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874309) (lf 990899682979577924) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856946281) (lf 945846088949710884) (lf 62129856946281) (lf 62129856946281)) (lf 3506559))) (node (node (node (lf 1155205) (lf 1116978477548142608) (lf 1155205) (lf 1155205)) (node (lf 96218744414351) (lf 8855401021365870575662) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 7748461250260765179916) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980598973) (lf 882803390747803698) (lf 16980598973) (lf 16980598973))) (node (node (lf 1140973581) (lf 963880277192015888) (lf 1140973581) (lf 1140973581)) (node (lf 135802102669479) (lf 1135039055815114816) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 7231925398996240449556) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162407) (lf 103361073053756) (lf 3162407) (lf 3162407))) (node (node (lf 85837127537679366701088780) (lf 1080949679992602652) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 532543) (lf 860285396368900132) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 6789167521225479897124) (lf 15369543845) (lf 15369543845)) (lf 3490135)) (node (node (lf 6715398561535624495238) (lf 6715398563727063498796) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053955576127045770) (lf 111057654505546) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880275) (lf 7231970444888118886438) (lf 16577880275) (lf 16577880275)) (lf 954870333855924252))) (node (node (node (lf 1630343) (lf 819749693805658128) (lf 1630343) (lf 1630343)) (node (lf 4362461201) (lf 981884780365217846) (lf 4362461201) (lf 4362461201)) (node (lf 51132995624981) (lf 7748515293456293724172) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056431) (lf 7674728341350577111096) (lf 2056431) (lf 2056431))) (node (node (lf 7748434236364146507923) (lf 1080981565829988368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639529) (lf 9298140911126400680014) (lf 8120639529) (lf 8120639529)) (node (lf 16980353243) (lf 828743702544842772) (lf 16980353243) (lf 16980353243)) (node (lf 3506487) (lf 936856480538820676) (lf 3506487) (lf 3506487))) (node (node (lf 990895282651873428) (lf 6420241649148895789096) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1728707) (lf 990896932522786854) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820872) (lf 7305739405685070168100) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211625)) (node (node (lf 101716168335525) (lf 9297996777246626889772) (lf 101716168335525) (lf 101716168335525)) (node (lf 6241787917) (lf 120959097700444) (lf 6241787917) (lf 6241787917)) (node (lf 138554707312852) (lf 8117504232420335550502) (lf 138554707312852) (lf 138554707312852)) (lf 819750800632234030))) (node (node (node (lf 5033517067) (lf 963865983540641808) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 1135009369000771642) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832803989) (lf 936825694213242892) (lf 14832803989) (lf 14832803989)) (node (lf 2105593) (lf 909828287046959160) (lf 2105593) (lf 2105593))) (node (node (lf 1499287) (lf 9150341751067296202780) (lf 1499287) (lf 1499287)) (node (lf 103916399583387) (lf 909804096918732812) (lf 103916399583387) (lf 103916399583387)) (node (lf 2097372) (lf 882786897804951572) (lf 2097372) (lf 2097372)) (node (lf 3260741) (lf 936857580050448454) (lf 3260741) (lf 3260741))) (node (node (lf 1564823) (lf 7822239234749645635624) (lf 1564823) (lf 1564823)) (node (lf 98531217821732469624815622) (lf 97863783407666) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389500973) (lf 882795692824231972) (lf 8389500973) (lf 8389500973)) (lf 3449251)) (node (node (lf 6862972516324592599178) (lf 9298239971626505338924) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131405666967751) (lf 666609717644263436) (lf 131405666967751) (lf 131405666967751)) (node (lf 2039929) (lf 882798992432857130) (lf 2039929) (lf 2039929)) (lf 113262784528448))))) (node (node (node (node (node (lf 286725) (lf 131948912074816) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 9150404811357684154414) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 6936714439023520940044) (lf 131405532684431) (lf 131405532684431)) (node (lf 13872528070709319761976) (lf 936842186887659562) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 11476787339) (lf 837769590141796368) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322978) (lf 9150566947541339553850) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48934106587159) (lf 990868890010189836) (lf 48934106587159) (lf 48934106587159)) (node (lf 3285391) (lf 945857082723811384) (lf 3285391) (lf 3285391))) (node (node (lf 14429642887) (lf 8855211860285916020764) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 990868890211549196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942181) (lf 891794097059708948) (lf 942181) (lf 942181)) (node (lf 3227975) (lf 7748569370736682729546) (lf 3227975) (lf 3227975))) (node (node (lf 4362346513) (lf 8043618178033072422952) (lf 4362346513) (lf 4362346513)) (node (lf 8486430125394151096454) (lf 105015709335608) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194347) (lf 891802892078989348) (lf 16175194347) (lf 16175194347)) (lf 3219847))) (node (node (node (lf 1597579) (lf 1135043458626453624) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 7600959373956556062766) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448521) (lf 7674611223571009454092) (lf 14027448521) (lf 14027448521)) (node (lf 16846250171) (lf 7453331380370105925682) (lf 16846250171) (lf 16846250171))) (node (node (lf 94568470126724) (lf 1135009369000722448) (lf 94568470126724) (lf 94568470126724)) (node (lf 1387141674337452052) (lf 981901273039798336) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 12691900403601495457864) (lf 6789149498030877360148) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3522845) (lf 7453376421863937851452) (lf 3522845) (lf 3522845))) (node (node (lf 14698127515) (lf 7379535384781250838556) (lf 14698127515) (lf 14698127515)) (node (lf 4094009373) (lf 945837291984273428) (lf 4094009373) (lf 4094009373)) (node (lf 1990819) (lf 6789149506826970382372) (lf 1990819) (lf 1990819)) (node (lf 3162451) (lf 120953527566424) (lf 3162451) (lf 3162451))) (node (node (lf 1026915284114751620) (lf 9150512894450206359592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 107759388057668) (lf 114912455614661) (lf 114912455614661)) (node (lf 111225898279995991999184976) (lf 90167202086948) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 107214061027344))) (node (node (node (lf 11074117765) (lf 837761893560287248) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664260774) (lf 9150666020136072118318) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410953375891) (lf 7231970430594467725324) (lf 120410953375891) (lf 120410953375891)) (node (lf 1056891) (lf 97863783350322) (lf 1056891) (lf 1056891))) (node (node (lf 5570207763) (lf 963883575726948368) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 8855365006862502707272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 8117369114535909539860) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309867) (lf 7674737355146901635140) (lf 3309867) (lf 3309867))) (node (node (lf 86322065875085) (lf 8043681221830785957916) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 891817740586237988) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 765702103586127908) (lf 6912794663) (lf 6912794663)) (lf 3293529)) (node (node (lf 1384489) (lf 7822203208151649861676) (lf 1384489) (lf 1384489)) (node (lf 5436432397) (lf 990906273606893648) (lf 5436432397) (lf 5436432397)) (node (lf 16980582643) (lf 7674728331454972461094) (lf 16980582643) (lf 16980582643)) (lf 107213658521640))) (node (node (node (lf 13356032135) (lf 963864884028997648) (lf 13356032135) (lf 13356032135)) (node (lf 7583670313) (lf 9150485880549023481910) (lf 7583670313) (lf 7583670313)) (node (lf 51132995510293) (lf 7453376395475658784780) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105473) (lf 882806689282687032) (lf 2105473) (lf 2105473))) (node (node (lf 10537312403) (lf 1135026961187029008) (lf 10537312403) (lf 10537312403)) (node (lf 16711622825) (lf 9298239993616737894484) (lf 16711622825) (lf 16711622825)) (node (lf 16980353237) (lf 7748479269057321205780) (lf 16980353237) (lf 16980353237)) (node (lf 3506491) (lf 945863680867319876) (lf 3506491) (lf 3506491))) (node (node (lf 270351) (lf 8855211866882985787432) (lf 270351) (lf 270351)) (node (lf 954873085387358340) (lf 105014769680426) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108807751488355205353373736) (lf 828752498637864996) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3285391)) (node (node (lf 1400875) (lf 981879282807078956) (lf 1400875) (lf 1400875)) (node (lf 7315628045) (lf 6124985642184786214924) (lf 7315628045) (lf 7315628045)) (node (lf 7986667575) (lf 91266713583654) (lf 7986667575) (lf 7986667575)) (lf 963877534318641198)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963880284506996808) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315234859) (lf 7896044228741662457902) (lf 7315234859) (lf 7315234859)) (node (lf 1071970524325265550) (lf 7674584201973245181964) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056315) (lf 93465736839210) (lf 2056315) (lf 2056315))) (node (node (lf 13624500363) (lf 954863182198259728) (lf 13624500363) (lf 13624500363)) (node (lf 4094107699) (lf 963880277192015936) (lf 4094107699) (lf 4094107699)) (node (lf 135804116164807) (lf 990868891083964428) (lf 135804116164807) (lf 135804116164807)) (node (lf 3457297) (lf 101162049798200) (lf 3457297) (lf 3457297))) (node (node (lf 1515671) (lf 783712101364776988) (lf 1515671) (lf 1515671)) (node (lf 1548349) (lf 860277698713649172) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 909808495569223700) (lf 1892581) (lf 1892581)) (node (lf 3375433) (lf 111057922883658) (lf 3375433) (lf 3375433))) (node (node (lf 417827) (lf 900812289283194920) (lf 417827) (lf 417827)) (node (lf 44535120453701) (lf 105015977771068) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943823) (lf 909817291662245924) (lf 16040943823) (lf 16040943823)) (lf 3441021))) (node (node (node (lf 1089541) (lf 819740897712504848) (lf 1089541) (lf 1089541)) (node (lf 103365704237220) (lf 9298059828740921819182) (lf 103365704237220) (lf 103365704237220)) (node (lf 131955422773448) (lf 801717706465624076) (lf 131955422773448) (lf 131955422773448)) (node (lf 14020102025499227553884) (lf 7305793456577180106802) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5301985295) (lf 117653516058640) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855654) (lf 1080981565829988416) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 747678907909849108) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522847) (lf 7748542341442337062972) (lf 3522847) (lf 3522847))) (node (node (lf 14698111115) (lf 9150422815860589019164) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021037) (lf 990873288258060308) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047258181) (lf 7453232293481722200100) (lf 7047258181) (lf 7047258181)) (lf 3293523)) (node (node (lf 88859811084653856798556166) (lf 8855401018067335692328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114362699792580) (lf 990900776048754758) (lf 114362699792580) (lf 114362699792580)) (node (lf 17181843664) (lf 7231952430489609371686) (lf 17181843664) (lf 17181843664)) (lf 113260637044752))) (node (node (node (lf 13221798021) (lf 954855485616750608) (lf 13221798021) (lf 13221798021)) (node (lf 3154485289) (lf 7822257256844736544822) (lf 3154485289) (lf 3154485289)) (node (lf 8929206032956583854226) (lf 7748479264659274694668) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 974959) (lf 7231970454783723536440) (lf 974959) (lf 974959))) (node (node (lf 12013707411) (lf 1135020364117164048) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 8043744296414825070664) (lf 3825655849) (lf 3825655849)) (node (lf 6241869853) (lf 7231952420594004721684) (lf 6241869853) (lf 6241869853)) (node (lf 3424565) (lf 7674755369545411149892) (lf 3424565) (lf 3424565))) (node (node (lf 121508719730843) (lf 7896134290838605381660) (lf 121508719730843) (lf 121508719730843)) (node (lf 565315) (lf 990896932388569124) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 7231925407792333471780) (lf 16577781927) (lf 16577781927)) (lf 3490139)) (node (node (lf 3825541159) (lf 9297942734051098345516) (lf 3825541159) (lf 3825541159)) (node (lf 7315628107) (lf 115455096979538) (lf 7315628107) (lf 7315628107)) (node (lf 16980582613) (lf 882796793678037030) (lf 16980582613) (lf 16980582613)) (lf 783720904101576748))) (node (node (node (lf 1384581) (lf 1135001672419213328) (lf 1384581) (lf 1384581)) (node (lf 4362412049) (lf 9298239977124063477814) (lf 4362412049) (lf 4362412049)) (node (lf 121510330785989) (lf 7674755338759085572108) (lf 121510330785989) (lf 121510330785989)) (node (lf 8658034801) (lf 891813888269008952) (lf 8658034801) (lf 8658034801))) (node (node (lf 14295408773) (lf 6420223628153316507676) (lf 14295408773) (lf 14295408773)) (node (lf 94902964506261946789871642) (lf 666609717040283660) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1135028616763703452) (lf 846758101054357524) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3408193) (lf 107759388000324) (lf 3408193) (lf 3408193))) (node (node (lf 188431) (lf 7600842277067709333544) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 882810542271004722) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 846766895805202468) (lf 16040943819) (lf 16040943819)) (lf 3482023)) (node (node (lf 96218878664843) (lf 7600959372857044434988) (lf 96218878664843) (lf 96218878664843)) (node (lf 44535523139655) (lf 7231790286609372577804) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130743) (lf 7231925411090868355114) (lf 16712130743) (lf 16712130743)) (lf 963877534855512118)))) (node (node (node (node (lf 1335429) (lf 1135020368882270286) (lf 1335429) (lf 1335429)) (node (lf 4094009381) (lf 900815587818078254) (lf 4094009381) (lf 4094009381)) (node (lf 5436465169) (lf 738667311682322444) (lf 5436465169) (lf 5436465169)) (node (lf 8389615675) (lf 7231952437086679138354) (lf 8389615675) (lf 8389615675))) (node (node (lf 3020038157) (lf 1116992771199516688) (lf 3020038157) (lf 3020038157)) (node (lf 4094058517) (lf 1135017065582231616) (lf 4094058517) (lf 4094058517)) (node (lf 118211594469526) (lf 6936714443421567451156) (lf 118211594469526) (lf 118211594469526)) (node (lf 3195157) (lf 7305793462074738245692) (lf 3195157) (lf 3195157))) (node (node (lf 3959660571) (lf 9297942725255005323292) (lf 3959660571) (lf 3959660571)) (node (lf 4094124077) (lf 860285395295158292) (lf 4094124077) (lf 4094124077)) (node (lf 1876131) (lf 8117513229723985657876) (lf 1876131) (lf 1876131)) (node (lf 3375437) (lf 945870278205522000) (lf 3375437) (lf 3375437))) (node (node (lf 1466531) (lf 981877083783823400) (lf 1466531) (lf 1466531)) (node (lf 57729796874311) (lf 936856481008582724) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040714415) (lf 936838889694953508) (lf 16040714415) (lf 16040714415)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 927827290380009488) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 7896161322331974303790) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 7305739392490930634764) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 14020088513050138345532) (lf 882803389405626418) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 13892706439) (lf 138546787123216) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 1117012562409111616) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 7674611227969055965204) (lf 138003542139091) (lf 138003542139091)) (node (lf 3260709) (lf 936852083566051388) (lf 3260709) (lf 3260709))) (node (node (lf 33537050976269) (lf 954848888547180572) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551150198956) (lf 81371108990996) (lf 138551150198956) (lf 138551150198956)) (node (lf 6778560549) (lf 8117315080136474017828) (lf 6778560549) (lf 6778560549)) (lf 3359063)) (node (node (lf 127005338443943) (lf 9150666016837537234984) (lf 127005338443943) (lf 127005338443943)) (node (lf 129206509461643) (lf 111063492919370) (lf 129206509461643) (lf 129206509461643)) (node (lf 2056435) (lf 828753596807315494) (lf 2056435) (lf 2056435)) (lf 878301993364799516))) (node (node (node (lf 1171591) (lf 1116985074618007568) (lf 1171591) (lf 1171591)) (node (lf 4362461225) (lf 927841584031465526) (lf 4362461225) (lf 4362461225)) (node (lf 48933972369477) (lf 7305793435686459179020) (lf 48933972369477) (lf 48933972369477)) (node (lf 2105583) (lf 846777892263657528) (lf 2105583) (lf 2105583))) (node (node (lf 12013756563) (lf 1117009263874179088) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 9298239987019668127816) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556701) (lf 828743701202665492) (lf 68725718556701) (lf 68725718556701)) (node (lf 3408183) (lf 909834883848290372) (lf 3408183) (lf 3408183))) (node (node (lf 121508719730829) (lf 8855392004271011168284) (lf 121508719730829) (lf 121508719730829)) (node (lf 1614019) (lf 860288695038050342) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 801730900873592868) (lf 66528037642281) (lf 66528037642281)) (lf 3162467)) (node (node (lf 7046766629) (lf 837764092986343468) (lf 7046766629) (lf 7046766629)) (node (lf 7315529797) (lf 6980100184) (lf 7315529797) (lf 7315529797)) (node (lf 138555110080740) (lf 909818391442309158) (lf 138555110080740) (lf 138555110080740)) (lf 954857689941966892))) (node (node (node (lf 109962438164612) (lf 900815587817930768) (lf 109962438164612) (lf 109962438164612)) (node (lf 11216124835161132335144) (lf 981886979388473402) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 14295916693) (lf 909804097522712588) (lf 14295916693) (lf 14295916693)) (node (lf 17249050865) (lf 909828285704781880) (lf 17249050865) (lf 17249050865))) (node (node (lf 5838921751) (lf 7822176177757792567324) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 882810539720867852) (lf 103916399648939) (lf 103916399648939)) (node (lf 17248788689) (lf 7748515297854340235284) (lf 17248788689) (lf 17248788689)) (node (lf 3547567) (lf 7674755370644922777670) (lf 3547567) (lf 3547567))) (node (node (lf 1269903) (lf 9150368779262130241576) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768226848834) (lf 990896933328093234) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15772246187) (lf 7453367401470543560740) (lf 15772246187) (lf 15772246187)) (lf 3375481)) (node (node (lf 129204227498123) (lf 8855401020266358947884) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912858300615) (lf 7748299120674179547148) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577781943) (lf 846770195682263082) (lf 16577781943) (lf 16577781943)) (lf 963877535123947578)))) (node (node (node (node (lf 1335431) (lf 1080981571400237142) (lf 1335431) (lf 1335431)) (node (lf 7315365933) (lf 981880382318706734) (lf 7315365933) (lf 7315365933)) (node (lf 7583965257) (lf 7674593209172499939340) (lf 7583965257) (lf 7583965257)) (node (lf 16980599003) (lf 828760194950823986) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771370446980) (lf 927843783054671888) (lf 85771370446980) (lf 85771370446980)) (node (lf 3825508373) (lf 1080977167783411776) (lf 3825508373) (lf 3825508373)) (node (lf 48934106603593) (lf 7748371182666264117268) (lf 48934106603593) (lf 48934106603593)) (node (lf 3391773) (lf 882808886963765308) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 7822239228152575868956) (lf 6107389979) (lf 6107389979)) (node (lf 4362575917) (lf 882786897200971796) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 81371108933652) (lf 1892515) (lf 1892515)) (node (lf 3440975) (lf 990906274479308880) (lf 3440975) (lf 3440975))) (node (node (lf 125905692598437) (lf 8855337967672552390696) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745221) (lf 990899676537126980) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722695761) (lf 90166933520420) (lf 62129722695761) (lf 62129722695761)) (lf 3539327))) (node (node (node (lf 1220741) (lf 1134992876326060048) (lf 1220741) (lf 1220741)) (node (lf 131403384971431) (lf 9150548926545760272430) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092925651) (lf 828739303156154380) (lf 133605092925651) (lf 133605092925651)) (node (lf 17249050845) (lf 891810590002561074) (lf 17249050845) (lf 17249050845))) (node (node (lf 5435957261) (lf 981894675969933328) (lf 5435957261) (lf 5435957261)) (node (lf 135801968418983) (lf 1135043453861691456) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 7305712375291212873748) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 103361341489212) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663781805736280084) (lf 1116978477548437532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 860288694903832612) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 6936741473815424745508) (lf 1892455) (lf 1892455)) (lf 3539287)) (node (node (lf 8486322024707362447522) (lf 6862972516317008347180) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053962173196812426) (lf 111057922941002) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880243) (lf 846767995316830246) (lf 16577880243) (lf 16577880243)) (lf 963877533110681628))) (node (node (node (lf 11208351879) (lf 94562295316496) (lf 11208351879) (lf 11208351879)) (node (lf 7583834159) (lf 1080963973643763766) (lf 7583834159) (lf 7583834159)) (node (lf 46734814781461) (lf 882782498684698636) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023663) (lf 7748515317645549535288) (lf 2023663) (lf 2023663))) (node (node (lf 1220629) (lf 1117010363385823248) (lf 1220629) (lf 1220629)) (node (lf 66524816023593) (lf 9298239990318203011150) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832853149) (lf 7231970434992514236436) (lf 14832853149) (lf 14832853149)) (node (lf 3522871) (lf 8117504248913009967172) (lf 3522871) (lf 3522871))) (node (node (lf 990895282651873420) (lf 6715389554328785485864) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 105014501408806) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820840) (lf 7453313358275015016484) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3260777)) (node (node (lf 11342766245) (lf 900814488306450476) (lf 11342766245) (lf 11342766245)) (node (lf 7315529741) (lf 120953527591004) (lf 7315529741) (lf 7315529741)) (node (lf 138555109966036) (lf 936839988938145830) (lf 138555109966036) (lf 138555109966036)) (lf 837765199141748782))) (node (node (node (lf 9597722763) (lf 981880382318559248) (lf 9597722763) (lf 9597722763)) (node (lf 133603213631667) (lf 8855337977568157040698) (lf 133603213631667) (lf 133603213631667)) (node (lf 14295802005) (lf 8117504218126684389388) (lf 14295802005) (lf 14295802005)) (node (lf 2105585) (lf 936849883469054008) (lf 2105585) (lf 2105585))) (node (node (lf 1761431) (lf 9297915703657241051164) (lf 1761431) (lf 1761431)) (node (lf 138001394393259) (lf 936825694683004940) (lf 138001394393259) (lf 138001394393259)) (node (lf 17181671632) (lf 882786898073387028) (lf 17181671632) (lf 17181671632)) (node (lf 3293509) (lf 936857581124190278) (lf 3293509) (lf 3293509))) (node (node (lf 1564815) (lf 8855256902879259574312) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 882810542673657912) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110016824881924623630630956) (lf 8117450188125295378468) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3473785)) (node (node (lf 8633913991695816810658) (lf 819750793988456494) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 114912858267791) (lf 666609717912698892) (lf 114912858267791) (lf 114912858267791)) (node (lf 66527500640313) (lf 882798992701292586) (lf 66527500640313) (lf 66527500640313)) (lf 116561319460928))))))
set_option maxRecDepth 524288 in
private def p26035 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd747f74faf8aa23eba7e2c1911f8907ae2b681ea9f530d6c7d44fab86b63eaa311c35b0c451a6602e86989f3b0cfc7ce4fa786b63e9a7c9c3511f253dd61ab8f749ee70d247b942478692091a126c349049906860c881a083fb06540fe4201832a08020ffc19503fd0dae1ab836a86d30d5c1b4436786ae0d9a80cc35706d90d961ab836487830d6c1e043bb86b60eea1dcc35b077126060cb898085870d1c16142c7868e0b1a164c347059111261ae8448861b0d141864307868a0c1a182c3450609070e0c981c2837f064c0df41c583260712101c19504050a160cb82848513065c144445186ba1142225c35d089506f60c981bc87130d641c442c1868e0b02162c3470589177e05885de851b065c1464287832e0a1a145c197051508160ca820487170d641c5438786b20e1a1c1c35907050e161ac8384877b0d6c1de43bf86b60efa227c35d089d3d1e1ad8f46a0170d64805500785ca401a7edc1951fb5405e29d8fb2834b06440d24f97832e3e5a7c0c3471f013d6e0268f5a849306f40e1854b0491405601c8362a0271b7439ec7550e791b663be86d8a02316342d4500f83da0c12806c12502b1402e03385510715402605a80b100590d8e1a78362a00f0d1c2f780fd0589401627384fc9e7b04b479e500384ca099c459444d86ba1132353c6f70d4d400631083069fff16242c385289ffb0d1c07e82c09ff70484016477b8efa1dea226c5c508993fe6091809902b13fde2fa849a889b036c2264ff586b615dc2944ff38cf213f2184c34506113fc60ba815c9fdf03442274fed80b6070a7f5c54f0a9619927f4c1ed060d3f9e1308a229fcb0d74068844c9fc718841844f9b8cee3e6a7f0c35d08993f7e07e82c686170d141854fdd868a1884185415f824a057a7edc577011e080a7ecc6690c65092e1a4824a834f064429d81a69faf14bc2b14fd5848e3f4e2ca85910a513f4621685aa98eb31d47e88c610796323a7e8cc751fa20f246324fd1879e31d663c8c7507c231627e7c65b0ca618327e6c0ff09313f2e1a285b70b760c321e8c3d1079a3bca0f5c18d00fa07aa7e4c19104563f1237fc7530dfd069629e804f03493f1e29d85d68d371d4c34d4fc5808e069a7e1c5190a3618aa7a8c5511ea13f06071813e9f7f1e2c3c687689f7b19b41a64fbb8d861ac27dcc61b0cea19927dbc07d03d13ed60f781f1077d3ece0c8804b0349096e12d827110e90ac61a082b09f630d6403080b907153ebe15b8f50850300b4080828105893eb676e83e518f9029e02380a69f5702141dd4fa9824e048c1dd469f8f1a1a7a30dc61d0c3614a20d1c56f0b31029e0c881a28147028c00980a68383064c0e04fa7810a0ef27a8c1931ea13e867d28ee31f423b3a7d2cfa5079a0f2c6414fa59e160f946374fa3823212ca7d0c3d30796316a7b4c0b91ed1188e04283be8887188c22184c29f3f3e7c77183e319053e7e1f083e718b53c7e6f083e5183d31fe63f8f1f07ca3b7a7cec619023e0bca7cdc5870cc93e6627484fc9f2f171406d82889f2b16d429485eb0bb53e4e2a3805306f93e462c685ac8d131a247474f8f807a027a7c6c6830df13e2e0eb820903351a6628a850f07560e1a343c6fd0d0e1a6407247658eea1d927c4c3e5187d3a360a5809c9ac716842b046899d223a34344853b1ac614e4730803b0a563e1c29d8d6304363a42746c5391cc23a347484f8783ae066a746c3cb07ca39dc0428c3e8d1314e4730868919ae0f841f28e8d187e3e160a98f83808a027a344c6b90d121bfc29c8e611f060f2c73b4f838a72398428a85111f0a3e0c1df4f858a76358c29c8e6100760d3c747852b0a2a143c1b183d7071a0e4c73f8e6d07ee01741c34f8388be119c74684b51d0d3e062fc810905893dfe1ce8e8e9efb020403f8f7b821606027bcc5f9021212627bbc7670d313dd602483689ee716341254f718daa1e5c3bb4f6f8c3e130a7b6c083013916be1ad8f6c821b04340c045ab8b56195c2d74f6d8aee023c1de4f6b8a121582065c0cd01960602001c20f00053da62cb840a9ecf0d242cb824a9ecb0d241244f638b2e103a7a4c1971e911c2e7a981808e071d4c38546838d061c0a7b0c1910349001e00380010a8a06ba7adc3571eb51b0e3c286c28007001c001856b03d13d7e07f81808ad315ac2b48df88e5b1a1c3964009801200043aec54306f51a16342875c8e0b1a143824f5d8a7a3d5a395c7130eea1caa35fc7870d7d3d6e29c847f06d909161a482449eb31afc3c386c48d7b1e1435e4f578322069a347c76f0d1d3d56081810700590406082810100593d4e07d80f900593d4603381c29303033c14445df8cb2195c0f782488bb3177c28985d892f725ec16d82cd05b226024bdc97b14c20b3c4cd497b85a20b744bd4f4f843608641048c289e9b36841108c129e9716942d18e949e93033c2dd82889e8f048c09383be9e8b3d1473e83e51cb53d161e983cd1ccd3d0e1f28e989e83064c010851d03893cfe0bb815e833706240cd4f3d8cb2194c0f9830a9e6f1964329812506111ed63da88090fd71eac13087e28f6b3cdc3f5825d0f693cee12f827510e53ce62d185a51c993cde12f82750f4d3cd612f8f3384ea220a798c6530262130a797c04906d93cb602280f09a2f115c2308d16990f321c64583e31e4d321e1f283e1190d) (q (ReplayFast.packedGroup 6 0x10ac2d5511f86461d4a88ec33f0c2e1ab288dc31501ee179c13d82cd05621d4c88cc6d50dd94126824819aa22f06540c98246a22b19ec2d445bf8b8616fa889c5e504f60b4415751118c2e18d284cc02d20124262887c09503060502886c5391ee9442e2e585d31fa544267b2824b03e206dc294510781fe13f432a849aa0df02bc837510587ca33e2881c6550cbe16a2880c04100593f5e1cf8fd6a1ff04c431484c2a1fb13a487dc67d09f943e608b90f78c2e0bca87ac32f1fb943ce33e90f1885e1402877c6d90dc940ce26c9032a1db1b8c3ab50eb8a6e0d8a819c31d206543a60ed81d51b4d439e110821b182d4396110821b1809438e62282191acd43866d382191921437e23884c685eb045c18e861705e93d367a6821b0432322a86ec1090939436e2f18602a1b331d41e88ed507ca3c4a86bc0d901aa060282ec9891372417447d4eeb9e1e322c1e68eee990f321c77550d5875a423a542c6170c2a2a12869c4e909f543461a281250301433e092830aa19b165c05c840ca14703dc85150cb8dc61bba17ac6e105e940be30c902ea1930b3444b50c78b76176a862c11909963f02861c1ed06151bde2cb8fb50172092c37b81b5036e0e24207417381ee179c0b986dd056103be07480ef00593cc63298f30a18300f404e50bf887a126285ad0b502560a1285ec085210542ee0f08246a14b165c85250b982f60b2285acf97216a0a1a2bac575040542de30a8634a16b170c26150b384f63e72856c0f7215942c60678284a15f042424d50ad89e60cfc2f3827b05621b7c3ac50ab815a02ac51950a9a012092a853c35d06b61302852c0b90495428e2f382b09f3701a40378f531f3600b2828d0510e3d42863548724a13f04ac0c0509d8d4e050284dc6a50dcd40ce08b86172066050284cc1ef1ec91436342850ca0b306cc12382450cbe416284bc1b3049641660bd82c69e6304c482c8f30a12b10f47bc509383da3ed605c8fb4a0db0d148365091807e3e2c016508f80860d9a846c54d0711121e37581190c2a05cc24384b0a117144429085daa0fb07cc83e50898282421e35286f2a10b020c841c03d014140a633c9028a10319dc7c8507f8cba40ea83ec27d0059400e33c9002a0b7045c82d507b8242048c016507981fe126a82dc31d20b541de3a5871ca0eb19dc2d450738be21992838c3b320df16141f9506d8c4a0c242dfc5bf0cc941ae2b190698d0a1aca830c12520c1419e313830aa0cb187c26e8644a0c719fc808506183da40ec82fc65d0615417608b905b8c2e0bd282ccf970611415e3b386eea0ab03ac073802c9ee706cc163817b1ee5414e0378f52a0a31cec246504f80d200b2826c04906cd412e122824b0b22080a824c6bb0e01411e30c83b3096541160f88578820304041635043815e0fd2820c629098d40fe07e82c49fbf160c7ef503d8c4a04a4141830ca07707b47b250398af619ac26c81190c2a0ecc31a901f096540de3a4869ca06b04c426250338c6a1a9e3538792a063088c613502f823e12ca816c205046140ae02d81c0a05313ac27f5027824e1312812c5510711408e08c84d120431854259501f8dd61e4280ec0ed02b5406e09886290989403e34886f2a00713ac27e4fe981fa044a7efc0ad07e53f567c580769f7b046430a843309611a4e34987509f6f16347b24fb58b2e3d92351c05d00ed1a3e34786a29f471cb437e4f9f8ece1d5a7cdc0e902253e2e02b8059030131fe1c0849a8f3f185421a479d808206823cdc0b104891e662c682468f2f1b84179479581b61714145478d80823d823c5c011003a03c23c3c7670c710a061a382808493064c1244785868e3f7a3bec3491fa91dd67cf8c7e8ee70d14807476f84c6400a1e8c3d307a11d7630e8f9a86db0d6c1b6475586923fa212dc27304b51d4e19e8fbc8e9f15b47db46f786b63ed221ac4f11f450d461a8875c876b14c47c541e9831a07a21bec35307690dde1a8837685670d441be41b186820aca0c5c18b036106b60c581ac835f062c0d742b586820ad2157c341055d0bc619f82f0869b0cf41a6437986a20de21bdc35106f50dfe1a8837e86ab0d5421a443b86aa10ea21bc355086d12ce27884b287e713d41f946a98dee1aa237ac6f70de91ba637b86e88dbf1bdc36f46d38dee1b4a349c6f70d2505ce3aa81728e6b1d5439a46a58eaa1a9238cc7550e311c8e3aa87228dd71d543a746918eaa1a4235dc6eb0d751d1e3a987468e5f1d4c39740558ede01523b6c76f0ed91c863b787208e231dbc38847338efa1cca367c77d0d9d1cee3be873a8ecf1e343c5474b8f1a1d2a371c78d0dc51ab63cb86ac8d031e5c34047498f2e1d2239bc7970e6d1c6e3cb871a8dc31e5c37046d58f2e1b523a2c7670e891c4e3ba87128d971dd436547438f0e1d0a364c7870d911aae3c286aa801f1e1400747278f0a1c9a328c79b0ca11d663cf86508eaf1e6432846af8f3a1942356c7950ca116ce3b985b28a1b1d6428646ab8eae14320b9c6ad02e51aa635781728d171aac0b946818d5205ca02ac68b00a9003e340800e85df0cfc17742f3867e0bca17ac33f05e912c627884b0891313cc244448b89e6122a246c4f309190fc627a83f087eb13d41fa443986aa10e268bc4651a2d40061a290009fdb064c7f64f2f86ae3cba7fac1951fe93f8e1a28fe29fdf) (ReplayFast.packedGroup 6 0x37d675c820f1be9426688b9098a1cf3f4c884417389e605ca140c52505010ab60e882aca1c3439c87050718066455280ac52f202941860579070a08f0cb48304fbd823e411a265c4cb1f7946ee10a91d4820b04148dd515f81fa457a8b1c53922c543e618e90f88e9f19e4802418d831a1d3a89ac4772269476e70582391bbd47660c38753201e030a8ebc337067604941864fc98a7a3f228eac07b0ad607a28e9c4b5077d474602591cf82aa03c28e6c0cb01e142be2fc90aea397179415851c9865a07b48b451c7810601fc7b251c5824e130a8e1c17502b547062b783c0a37f15241c351bd80c206028ddc1b9058d46e68dc8cc5052a32828dcc2a1052e35528dbc26d04ea277a758c545035d3a8675083e107963ac2750cea1079e3a628dac27b054d13962bb808f09ca0efa2c7c58f0a5146ce04684bd077d080e0418202a02b0e4c80a44518b7211428d8c5bb0bad46be39b8776a35b14ec0ee8f60a357077c03b51a980020d8a8d3c1ed21e907ae7dd81eaa34b033c0784f2f8a723cba8d1c03d2343020c04f519f83be44b28cec5cf06753fb60f08feca337063410582390e9d46660418200a32f0adc14351258a62075c89251958eb61572156c54504720ab40d6519385120c328c8c25d142145468a8819aa31f1aec7c3c0330a6208647c3518d8a62066a8c5c6430bb9428685083f2a31316ec8c3c0cf051546160f1878ca30714ec0208f5686f7014c2a3837aa303077c8af4fc584563f128bfc3ad16ad45f62908450a2f70c3419c51798b760a2a7e2c53b1f8945de02581a6a2eb12a43a186faa2e70ccc32250ed8c3243b4859517184da09d44f2516fa0ae18ca8b6c1e3202d45ae02e8384a2d318a4098830aa2cf140c1b15165832606440f2502580ce40928b1c47506c9458633d860ca2bf0b8416351538bfe074c2b1513380a606ba86ec6e305e52e262bb83be96f714b48a98b77a0d2066a5b5c2b703852d4e15b8288967f15ec5654b3d81fe125a596c08d011e0c2a58ec5f921b92c5e00d83bc961f0114078802301492bd60e4819a95db12d47f74335866a44a45768af5052a2c3a57acb1705422daa576c33522522c7457a829915d92c7619a8b1d22522cb259dc671069a2cd65788602965b2cec59f8b3d165a0f8459a4b1d963a0cd25a7c02301412c768948b6f05322c725a1cb630472063a5a0c22903f92cfe59a829916f510e60648438967b0a641f08b7696770d140ab8b1b8c860ce221cc5b108712c3e14c8b1a95e31bd43c14335a2522cf45788335161e0a5c5a04335a2522d0c19a8111167d2bc65a18af1068a2d3c19c815716752d3e3218b3b969e0f845a94a01896a0eea19acaf1066a2cec500834517120ce40ab8b4e96772cec59e4a01967a280459dc28f168128065c48643169d0cd659e913315e22c3c0c782ad068a0d1c1a4828f1682054419c833504522cec11c89ff14020b6c2e78a06a267037c899515d8d7a06ba899c2cb2265456e11c8276a2b30054011809ea2ab088c0cd51538a86167c8a9514f8a86453a8a9c3970ac1453e1cb91258b4a15827a0c25304d228825a8c5430ac12bce2dc8fe0831f2bcc0c781df2249063e8a7818f16a214c42978b4296a32e8429b8b50831f453c0c78af297bb257412e8962971311845a64b7f84ea098450d4b73896a11225b0c5210bad2d2e2dc80d108ee3f821a7c03d010a055c04f418f831e0d3c5b99149068a0d1c1a48b4b16fe2e2459e8b7b00762f7428c805b037a071c7a0819b040e084c5b04f41838e150c8aa4bdd868e0d248a94b89868a0d1c1a48287050a146c00e81c496970d141a38b4a96ff0d141a38b7e96e70d141a38b7316ff449c5b74b73a2920d141a383931697449c5b9434f868a0d1c8938b78831f09e40c7834f17412d2607883330bb92d1e04182048c47055c117434f97c20d1c1a48f41032605f40bc805b038a14641f083e507962f745848bbb007a0214311802d013e12d40a980dc831f063c1a7912503c20a445bf434f869e44940f0829117110d3e1a781c722490d3e01d834f2292086c0cd86b30d0a16842b08393073e2eaa1a7c347069214fc8a9418fa2920d1c1a48b43168e2d4c1c9912500b6150c0e381c50b42146c2b0875b031e0f2c5a4418f869e063c8ac8b3b0ad61aac2d88b4b068e0d241f083e5169e2bc423884b5010a113c1df801d0a3207128acc3450692455e2bb808f0409455635986851ac5453e57983470692453c287915380b607128a8d0690ac1453e5ab8af3068e0d248a780750379453e02d8af29f6707747d9514d88de13f28a5c51907792d860ff8b60a2930d1c1a491478aa2019c0e251458036027a898c3f70b5d44be2a1837696bf12d43114b5d80ba0e225adc53908f23cba5abc04306d12d563b2857e967322d41298a2283fb0d141a481fc9627082c17689dc95e72bcc589912f167244c45ab8345068e0a4c8938b5496af078c5ab4b5985ce1832579cb5f225e2ce40258f5b16b20f941f083cb15e62d745ad81532287021404f51418a5a16842b3513f82a63cb20fec08303f944f609a8338a27714e489cc043203144de32c86610c1944d62dc8feea26705f40895131a25e44b459c512fa2522d54148829916ae0444589512d808244ae29d8f60a2530d141a391278b760a1a892c3470692448e02d81bca243))) (q (q (ReplayFast.packedGroup 6 0xf4087842f08023a340c0521791d209a455d52158f2a0b226c5cd8b1b05484e32b8500a423360c60c83cd1b21362e1108c0893bb302c1108d8a92c31a443b7c9610ede09ac4ee520f841e3502906c1310619301e6038d911b060f246d25207a40e369a905c06703810aee03182ba9a8b36841078d44a41335241068c18a40f083c6a352058142477605891dc980708841078c02a407365c1078d42a403480420988caa40309a420d8a9ea09705dc82582448da71b4c3ac51ff85f20a2a8fec8c104d22a4a350c6cf0d413d067a088b304a222024b0c9610ede21528fbc617215936362d08ee29627363458951ef9e32168478d4d8d8b4a168c6924b139a2a16846894691814a14ec8f791f7232e01d44f489f1061e465c58989fb0ce216040f2886b04ba061c4e58597036627cc4e9841b05aa359c1a686f30d221c8c6c64b1383ca14e42e88b1313ea0d846ad51f98cae197c30651f7a3de02948fb91f8a3f719a430151f7861e27a417389fb00ea19c416585810cbe27c4087806910d609740c389cb069a165c37989f3237e1c8c056841b093647dc1fa51f9a3de465a69acd9f03a234d28fbc37113ed27568f089d5059a27aa8facda71b160e4c6c151f38e461e027accf59035d1b0636087031f2545c68b8886685770aec0e151eda3e6168c8f651f39b4e16946cb51ef8a7647ba746c0811d1947be4ae80750eda165c8f791eb1b4e16946cb91df1b160e646d051f188e23f328f7c5a30b4210bc6ca51ed8b4236528f5d1b710c11dfe34182b283631ddc3c186d50dea06c40b2834c8e231c443bf504b85fa022c82551e98dea0d328f2ce6507ca310a8f0c2d105b627428eec083048947561b8848ca32f259c435826f13d1363605680c307a60fca146c28d0efd35b64f58d6b84ea21b23cec1e30f391db63b6826104be217a3b6c9c104ea216a176c1570145029605282ed0ed913960d9915e85db14ec6b8821f1ada27a429d8d710a72360432e8657064627f432291dd05da0c8448384e51ad535b629d85391b0235b41f28c169adb14ec2d18d950a72360428891e71ad70f2c6c74c0d8bca1812603cc071afe0f3c6bb4c0787960f846c6496184d209944cc495d92ba217c138884092bb09cc13a89628edb029429d8da68ed71dec3b5428d8eda169a052c511014a0a342d0895d043e083c29d821d1ab234fc04181db040208fc0f28960965b08fc0f2495d8b4214444f485390a762cb46ac8d5b180e07948ee82ed047e0804047808312b9301e29d89e9165a35644b381d11a4e475417691dc965b14ec0ed896703ca2c4e16689d3036621ac12e89ca851b0294288828d0a7635cc10e8d670416076c1a58d490106080411f81e5133227761368848851b195c052865f0a7635cc6b3834b0c1a36842ff89ea83ff07fc191831113b907fe4eb831b13d9029614680a503fe087c1078b13043a421469f4b1383c60a32101cc4b0796311a0ffc5a10a22078c101853903fe1e6c34c8b2d161f25746bb83d3181125761f283cb18191e6e1eb83df18111a666bc83e5181d0bb632e90cf120e0c844f442038a2214e48ee8d6907ca0f2c1eb8c071ad6479c6b640a5814a14ec4ae8d72821b0f3462a40a5851a144432e81e30a72360c08680a51b2e2cb46c882ed03ff00f48f040a58b4a0e744f883d900e6029460c410d83c614e46c18d73038e144432e865723ba16946cb810d1a761e6c6c881ff0c8a174c10182ed879a3062101d1df1b161a6458786f91b423294232901483ff35cc1e68c192106080c0118d4922f20bb46ab410d8a72360c6b985130a22143c331865d0cae07fc6a491971aae0bb432285d3052e32945878c19079a36441fc91b30b32090c0864b0f82a62c3a176c2ed16260c8c4eb51dda3ba27628f0c65d014b02948aac08301411e6e288850f07f23f6c2cc879b0779276e0698288814b0c2c867812d01490a363ce828d0b4225840e889db043e083c69491d51a7d276e288850f13b614e48aa83d7078a0f7c6958d7723ca30228aac5390a2247744ec91e122a9477618889e8a2ab34ac69883cb165a34ba4edc5110a1e34a481585970a7235a41f283cb180e3e9c6b549618a22259c10e821f041e14e46b48d3f07960f5c1018d6b165a35b2146c79d0a2235cc4b0828d0b4a477410e820b1a92020c29c82011b06165c1e185af1b2125866b981d11a7647546a4820b13b50a363ce8d73051a257610e820b210a3522146c79d1b2e35cc288865d0a72360c146915512c225745968d91079a421460c4b2d8cba0fe459683bc92bb34ec6a4830b047205dc122895ca2ab0c444b1428d9ae6144c288865d23aa35248aa828d12c20bb46ab51e787f23e9a8f2d02b0b2e3e9a8f1c05d070d47766b9896703a234ec4edd1dd0b9a276a8f0c5130a2219748ea9155a2aa0c2c15b80d705111a6628886c30d7a466c6a48083040208dc2cb8eb10d32014c6c5421da3c2087c10e8c18a3c3301c1108d72a3bf0ff434c51d58a22143c8ea41a1809606824edc5110a1e016c8158b6b047e45546ab8d4905da27642ab89daa3bb1444287805b20562dac11f91551aae35248ee82ed04e2275a8eec9fd13b20c544f451d5847e070400d8200a2ab19741838309047e022c10041ff847e07fa146c5130a1e0adc5b5801d0519442609080dc9beb37d410f820b1c19) (ReplayFast.packedGroup 6 0x15ec1468600a497045c18c8fc0a493064c0cb82c2a48f1e547bc523fa23a185c18e876d8f1218ca265c4f3099618543abc74b0ead164e2cd8e010ed9163e2c9858ea447488c3795235920e0c944fe522788363d3a086ceb5021a3a92901cd1b08ae33fa8fac32b120947c668f85a11a3944162d08eee9c03195c28085970b1a38042174f8981ee475277cce911f123982700c0751c01383e3bd90da981b15546064e0b86ba0d6424a4e018b1a257269ac65f2475303616a8c0c8c0b1cdc3bb8604967332c40e48ca293cf106c0568f4e939b34d40eb81c91bc927162dc85da887f10fc7e646938d26030a4e1cd1f220a2fe2434c6430bb1093e12782511fa248fa127cfd1142e094c45440a5849e21a412882690a7602942c6865f04c6491c4418fd1247e162c288850f23c6489c83c84a310f921a6052858d049e197c131924710da3f442d5858b0a22143c32b91e320f221a2436c86d04ba2732434c4fd0afa270c7cc84db01460ee44e2886310ce21a4251837107663be24e2c25d138a272448084a306e2025463449c38afa43544f3886310ce270c43249e784ba27144e389c9138712941b083711d9115f64e1825d10c109967079202849f02942c689e7049e197c132924716710996052858d13ce3f44288865704ca380445488b7200a15f44564e01814a16347e885110cae094c50b8a25200a286c2bec4a524690996052858d13ce3f4428886570cbe099445484fd0a76489c25284a3115a47c44574265814a16344f38fd10b1614442878253142e025c2be85390a76478c70591f523320824700424f84ca093c42449e7814a163432f885f04ca279c4f5924785ce45824f3c0a51fa2277c42f865713ce27b480289e306c2129429c900301462414922c09518bd279e2fe858b0a22195c316885f13c217647cc84fd0676028c48284db065602541dc89e70766312a921c4a31e9d2d6632b865f16b1490605d8180a47f285c1348876a47b1e3c3c8877b0e46180c3008399208548ee07f91e3093548e63258fd8a1430ecc85052379516418454852358a76489a919c3e718bd45c624d9171092948c60438200a44f35148cc8f4c9dfb3c6476e83931df941de83b90609c1f086c9134d459c1e3512917c413245b02bc7a7c0f71e9d48ae31986a7027d48a61d98eaca44f38341048d96a0a3185c1784f4f86e2179c8284e0f8412086c7074ddf9e9e36540e48dde9e9f075c0e88d3093bb3d3c4ee52258596183290cc9e104ba27124e7c9cf04ba27b25eed0c10c05216e27890ec9083008c00e80ba84c70994420824f90b6098c127887490b7217c12b885a90830994420884304a22122132cbdd04ca09bc12c89c097bb2f74134825312d5480608482c8a1db0d0487651eb82321aa23b5c1b303c9181e2d3876b0c0d1b063609132a0a341441fa476d9e821db28b8c103089d341667c8d05072634728aec89504d2297a860c7670ef13fee30c90ac9f7713742624f4582de0fd26b6cf410eda272a052c517014930e606b81808f0f1e1c3774b55a3b6168c6f682391c2510667a28c45186a0f2c61c418d84720632052c95d00ea02920d7c75b0d7a44ca052c0a512ba106421285971e82165c0d789cb90d6272c12e89e893df0424163470f87ea1c6c3874425885e484a1b9cc910b4a320a0d7c1af1e82165c03a82190436066428791fd23c631b490c90e0835f01d41b985a10a1e1db42cb91e3084a47ac4f78237038e14ac6b68b5520e21ac435e842f1bbe06bc77f4b558b421db42cb842516a935b62d0876d0b2e109411b81c7047e35b25aac42f19010dce29c837286eb457435843738a1e1db42cb91e3084a47ac2178b54835f0dd41b981ae9c03384c6ff83931c01382e6488c65072631b25aacb551e420e4c7804d6d885e320470590711f7646ea4f7c9e104ea218a212c42513de1074430441992ba01d420c4b559dc6169477a470b96aa1ad220ccd6d1e82165c2178515014a25746b684191e82086c10480691ff6165c8fe92010e1510666b68f410b2e47f405282090436257428a826b04da22ac20c80691ff610bc385c03d0cc6383404182410e1535b604985810cbe35b44f4886b13e209740c389cb0b2e27cc056841b01861a3438d83f506de0dc483c89f69adb257432f876d0b2e35b4272842f22e13fee01e80811ff64302899c547226545c632b865f1e9618344ea4d6d8eda165c21791eb0eda165c212865f05ce01a40878d6d237e126c2aa917109463c62911c72307e91096212841910c5488678a8c91079a3bd28ffc0d723fd487e0c283250ea548767948c8907ca3bb290bd0d7089d465e72682991a4942de08c909d216d050e0a18163028934f601b819a965b1044280495d8ede25748cb4961870e02d41224691a416019c2cb91be814b1a4469e80a512c214ec4ee8b2d1e81483e16888889a7b1a440528961241e34f2903c26b04da22b269ecf410cae197c0f2823f240e34f43068d450bfe485c90dc26b04da22d269ecd67041e34f2907c1df1e8200f49024d3983b6073c69c426784da099c4274f419e8209ac136825510e93d2e7a58e850b423a0a904c0630385477e166897e9807043c0c049dd98064822052c961014a1a44909807513b93a369078d8293bb477c3ce8e8d13ba43848fe921987323d328fed1fd04d609b44544e8d8cc6)) (q (ReplayFast.packedGroup 6 0x289418d8a0aa0c327fc52b906114b94a6e4f2809e999b333470a82991ab14a661e58f08a4df49bc45b529780ea3f9a94ac31b14f1483e0f2805b049d245e9078275122d497632f8105207e02ec92e802ca527079403481c4922b24fc12e8914a523292c12e8abe8d1f1a3c061528f81764972946c25f10594a2e461841311994a2606d844e93cf285c4f389fea4fb09741668a06a41f49f452f50c9a192483c45a50c985b643228f4c0fd23d14a1e49a8f4f1271279e50c89e7143949de5318a25154649dc5594a09941228d451789e714814a1649e928384c2243a940c261121a40cc505527f957a0984512490d84c2499244ac889121a225293ec26113fd48fe27a923e9f3f22f443e88c71f3e236a7b8c5e515362a8c8518f7123f548be4618883112e233491788dea4f70c8c190883ea4f30064013809ea4ef02bc91352758bca280a7a2d0ab24ea09747a28aa108362a5293ad0ab140e28b45199227147d49ce338866f116549c63d9825f0f51245e12e8a04921b097c438490b9216243448b91f7122149be442825f11d54946213850094574944515526da0f20ff4280526b84be3cec438887d1ff621fa46ec3fd20f22372934c74f067149962bd8a249fcf22a47f388c0955f2abc46ec8dd10f92abe932826104ba2aba932ca1d04ea28f246ec8af04be23727f3c25f10ed3cd69328f35157609745234f359e6a3f9a932d26511d1499e45992571075499679a88b4a4a309d41308a16858b005c012809e8503197c14082c524a23ffa8a2c011228928ae515825d1525428627a90a0a4c70e4c5a85261994200cc5fc4e6d9cda3a3c1c98e60a4bf0c64538525d8cc630e60698c389c9334846d182991c9145ce32e865709d645ca92dc1f3012147968f28e94a4b3197432b864509ce176a339c6730699495604590eea4a719c41a646078aaa19bc303525180560a2a90cc3cd19fd421e83e908721dd47be2dd8288a2bb256c8ae492d925a29e418c893ca3d3018c12751e1a3de16942d18f28a2bb2af4195893ca1df15c4102502d80260674816508780460a2a555c5490705059e2f281668503041414046198bc61862498c31106420c8c4984a87846208d41968204950706540c8823094cf0b6c533486d8ce219cc56a47a78f4e21b425184a11519294e0c286a092b3421c0a24797867a06144ac8141211205cc34e86470f2e294a4acc119022e2a1a490c671067a2a0c490892b129e2aac4ac4a83a112046408b8a82a1cb2a345528a591e9e2a62871c1850642495c843813aa1130614190908924ad40e60c2911a925f0c84188892e9c170c84188890c925b0c84188892c92b7256c12f8e0a9e8b2a545588aa11e9e2982705c3210646245a4adc3210646256a127c6630cba195c1274e018ade0ef269fc11702e534d62dd8fc69557179430c40a5887e0294555858d0edd2aae052826293cb198c4e4c08100fe0602030c061070d12362f183711e8a1232302c27b2145029603a80a5087e1814135826911d2197c7a084e5112a165c8fe85e505aa19c4465858113820c7c46e84a30826059a302c43f014a3d0432f84e5139209b490d888900ea09b416885e50cde3d042cb88ab23fa27042aa88af094618124e4c43f014a3d0432f84e51576457403a88b31e82165c54f80ad0b0247f44e0841b24862aba39fc4a302cf3d3c7c4816723d21cfa4e0c65f0e6e41e2436ca95093e2aaa3d3cab1151e129455247378a92478a127cfeb0389029621f858d10da093c17080a50b0e162432f80fd058a49242c6843f0e6e1e9c92847378cbe03f416292491391093e4f0858d049e162c4f2826904a22704338887110f221f42f284a31f121cdc3bb90da93cb1634127858b0b02279443a89ff1432287420d80ad248527962c6824f0b16160412988ab111222bc05784a308263d3a4e5c4f50bc648fa4e4c5870b1210fc052825304a21eac92847a78fc609a43d349c184d20b5443849018bca48fa437c4810b72175a436c86d110609a4511486d84a6094445a4867a1de0bba09fc61509a2046409f486389b640e445846a1822e038c8da86a10275217610d821917fd1a9e84f802c8b27083c69f457da1ca438a21fc43f16b2494a21fce0110da218c2c98e01014a195c2c090051f32140420889cb0b163f4421f857d10ce1a9c48084a30cd221bc4e0885d030a0c9416a8e0f0de21d4a437ce0110c6195c27e826301fa0b8423e81128c0b18147c4443f8b12162c32f843f01fe382c24d8fff003e0e1a433c9e510ce09744e448639c0221b470092551fa2218c43784a50af9218e70092551fa215f42c5858113c234d48f088629a6b160470092550b16494c7e8857d13c234d4052865f218e40fa69ac2cb05c2218a4f0cfd10b12162c69a486390c6278442f841b1381218e338885d0bca180c3c0873d10c6486412e8f891391218e4318f8910cd495e0c28321069927064e089e113ca48b44e8457d8afa277a92ac5931c02272a42ec9bd04ba2172929ce0104c549462dd8528a49f06141928753249b2bc48fd4f9f882641824e7cf9f0c651d5e28d85210b31186627a8fbd0c321d5a480c9011055271e26385af061921be4f189c704ba2192353c9cf10dd04fe09f86a71fb11db630b911d0ed9240e1908311120521b643689ea9203241412e8900a457135c915428d8cde) (ReplayFast.packedGroup 6 0x160493783390c2e08cc3ac80ff01fa2abc86490ad049d1da63da80a5028a2a0c431876911270cbc11a8233033a067c0f98a0d24b1218e32f82e114111da679a926f014a051454187b512421b4c44992732192093c2f2876924ce495c43185d891bb01a405d48638cae160428084fd0822218c14688ab0aaa4a9a3b4cf35049e1794864926f0da6224c93986570de21bcc377877b0e461d9c48b86010a0213f420884c90c6618e430a85a111c6220426d88dd0ed20f4c213906f119528a60cf8230938f03f44e387598cc615c41029255010e0602374c33f0bca0b4413d87590dbe1ba450ad1cb142705a41794a0d8cba16ec1848129209d248632e865f024a0cb48678159061207cc07580e720aa3d4c49090d0941303f481f8105138e281e13f8a8305ee421c0ce823493974a8c13a927e938f4604118492180be02dc8af87570511245e79a90c90c06179412746d38da620ea30cc61911450f4663a90d907a20f9c1f18ed89217137c27e43158cda0c547de901f2221239620885aa8f0f13643c348cd833e08d2417c371094620bc86d48a5876631ba44ac095082e3132449d27b065622da443c8cd14660974550487fa52223b2417d1f320851e5e029818a8ef304c44e3476d86464a5238cc25f10fd1b4e94688328c333cec44d4281a1ba1b5a127c91711290516052865f028a162c127809b0132186417080fd22ca041492e80bb0a2a43441404619849e02940a2861904561c649074619828a16ac208858b049e3f444f08aab0cba161c0528fa7148a45cc04c85810eda06640cf82271eea433c3cb86190ef220bc42d888705a21b4a443c66920c2293452e8a5b0e420cfc30b84f10bc61942369c66906821794443827b0c2e0c6c3694887924229d242dca971566128c93b482f911222dc458885b11351de648588b48c3306643bc81e30c320b6c50a84e90bb1186686486188e7f28bc50484a314811866338833d14a61cfc30c4797850a00749474619910e2234449861911211cfe1918671067a179439f827b0c2e1b4e5b686d305491cfe39f889e8ef31e5c47290c9112e23b445288df0c2a19b4856476da41e08bc920812521dd1c6604c814b2481093e12780fd0e31093e0528b7f0cae05142d5877909fa132405280810106451412791590b163f444f08aab0b0e479c20880930cba1604117830b033e0a147ba876d105e272c8028f2d0f4e279c05590e5141a038c503891a941b32bc11c8cb8940f4a1c49949cb9216281c48d8a6314ae293452d86691395281e2f28a07141a24e45598a75153619a491f4a0d924209ec7138e23079638b2490ca0b01562482503d29d015624bc4908a74925f0c6418d8940924329c49218a7292174a445308ab1152a2a8453d8af106e209ec712482f8cba195c2c0818704ba20bc8028fbb11a619c416d8e0b1242494c378877b21b6240625184a11451234e7a28a2d147e127c51d482f84ba16043cb867105b6242c8449257022e1bc45068a0f0946383a3cbc25d030e4a445038a13223628fa3b6c65709fa132432e858121921db48028fbb0f2e22a443a88ab111222bc3d3922c8f2f1e5c33890271242178c418882f09ea19c439f827b21da38a445f84a511a520c6190831110611e5e41e88cd1106225c49788a511be02bc13d87968edb43243b688b5116e22ac444889b120220ca3b6d27b1d4219c47ec90270eda20be4178ffb110d1db627a86710bca1db439fc5e50ce2228439f889ca04f20dc44f8ffb822e42227ecc6711132233c47088c50bca1cfa750c83d11da225c452903911bd2dfe115929b241d216e2f2831b0cd2216a522c4df204d28d612e867121b649d43014a1584ba28541918ea11cad285651a8a45142a0ecc1888ea11d692bc6191831b14f5294e3388899119e229c47385e509ea0c448764619899a186209fc32b027d25662e985cb1ffd051632b8b2d02891c664f28778828b051480180a50cae05148028f350cc619742c0877900de0214041808100fe279487a8fbb1ebe03f45578719122e0b44486895909424a824acc6570a0201d45158367085e0ff40878e6c921b0b4413a866f04c2287c7fd8a0a8e33279407e80a50102020c87a8657200a024c38c90c9112a20ec459892d11aa294c451477980de027a38ccf3524e60294331865d0b020214041808100fe27947dd90f51ebe03f455790c9112a49ac4588ffb1135181e334818705b6447c57890da828b051432b83eb9f3217620a2c6071e6a024c331865d028a01bc04f808100fe27947af80fd155e245c16883eb094601d451543eb9e6a4a8c8ae85d900ea19a432b865f09fa140426484db085e0ff483c8aaf21b61de43b38fd90c2a2ad412e8a42828b09d43378261121a49fc94281830656136494090b70c72287c3c886a50e3205141f580e307622dfc26d903491bb49cc937883b22ba22cc46a82db030a495c07184d712b1181e79a860700ea1da632b85010cbe3f9c21784a311b9181e79a927324de181c41d915d1166136416d92670de21bbc3bd8767247247ea303cf3524de49cc2c092970af6155430385a705b61da441987670656136431c52a982ae13f2953c4271fcd4a965bf92a1a5422aa2480c4f50cd22402951d27f04ba2922950c25d14714a7e45688d504be21ea920c58b0cc601a40879240a53700f4087929aa53b)))) (q (q (ReplayFast.packedGroup 6 0xd4c2438a5b14ea24e41548aa4890f121c52a8a5912360dc41b0809518ad121e9138a71126609ec0c18d3e86a729cc52b893515320aa60c1809506321a820d8c669036213d446e82a9094629c48fb8a548553178c27a866921b61e043bb873d223a29c47c48a4c836329cc52b91f71535059e2c5859b0cae09740c382db06a645cc8028e0b24a61bc43bd81671406283c4888a07146d059e12e8901146904562c590c9022a226c4558889115e22a413d85e501ee128c851901323a904562c580a50cae160408a9173200a20c40d882a9117a2344252841302cd0aa624488e502cd06c6338889f10f2231c44688b904f6178c25181b10c050456338858b0b02045427a82a911c2228449088908553195c59685810b1619c408a8657090e3e6415484898946128445d42a98bc613d4338833d0c061e043bb873d0e461ab424688c50c2e227208ac8cf113e231c8fb888c820b18642c58145014a198c32f811505c203f481f8105122e009c05d818106020be411941158da218647e889e10b16166c0e38581107a0aa41a9885b0a1a105c15486190b1627847e886d1107a071c2cd83530b02216c28680ad09ea19a408a82d114aa27fc52d83710686178c25183f50e3e1c8439d8651091218542188a5d21fe0fae26d85d8822b0aa432b86190b1627847e886d1107a071c2cd83530b02216c28680ad09ea19a408a87a709fa3e6426484db07d6296c50e8a8f12722ab42f2923d065611a630a863287d7128c50b8a5512662a4491b834301ee1c9208ac6570c32162c4f08fd10da220f40e3859b05520d4c2c0885b0a1a279c1f58343015a13d4334865d0b02045452d8a8f1272179491e832b0c061e043bb87230e6a1ab4837861507622ab40989035098e132426d84310c7243941e58468822b0d0c05684f50cd219742c085e3105e436c52a89330f021ddc07b81830e7a1c8c3568681091641bc30a811508620ec42638a908a1b19a432e85811432295c54d8a8b0686179416880f709e6128c7b8860304f21e043bb873d0d5a122c30a84310ef22a721a9c6570b0209740c382db0ce21cfc88f83230de21bcc377877b0e461d9c51a850109fa104426486330c72192c30886130c0214b43b480ad07e60fd41a9854307322d443f2850c8ed328c42518a26855320f43688619028a029486482a88da302940a28a83065e233411a823324b206740f9852514190aa67e889e10b160aa445b88ab111222bc45485e501ee128c8ea91af23f50aa632b8b2d1fa227842c586630cba160441b8487065a057c09284df046a1da40ac83090332060406f827901520aa436886cd0e461b541fa8f9f06e2428c44544878b02162c338865724f63f640b384fd090e20e445e9257094a1bcc468872309b63e7a243c4c909ea19c419e84a1094622ec41a887709b6061492b80af117e121c37941678ce2059c43f88911072179459a925690ff19c441790db106a256c3c141678ce221c443e816710ed20de338833d119e231c44688b909e6178c07b84a321b61e043bb87830e7a1ab437a848b0c2a495c21888c9106e137c87f483d8c323f444f0858b0cae1604443883d1e8a42ac20b84fd11ae097443f8a4b200a234a46bc4f50cae16045118a6115622a543d3834301ee0dc47cc84db07ea245455b87258e4a060c8f5487f84ba061c93e8a3f145a447c1b89222907b18647e889e10b16195c2c088c311be20f480288d7093e48ba41ec6190b16221c44180af13c2237c45a8fd11186225c864887f0cda4a2c1b886570b020fd47a78725093e1bd446b92571f3220f2503c0950d41224e4498a0683631794338877703621b543708239239605a41774a07833e273e3ac823092b71bd492b48dd94ea237452d491784fe2a0c48b48dd86362372490c32311b9245e5038a291ffd224e07e819f1125237630b86e88ed308d40ce80fd01f205d45418233061207cc369c2890a4a3d4a30cc657014a1b4c8b990050c3205143b487590462067446e86630cae14040898075239a100421748dd814a05143b486190eb2078c1184619814a1b4c3da81451506237400986190122195c28084fd121b13744314619814a1b4c48b86191e6a03f412782d1028a03fc55781750ed245cc32e858122ae3eec486892d044a078c6198e5707a6394248bc0fd1127043c90747698da602943da81451506224a369c6570c321ed405281451506272c36989210ed21d64119823109fa05540f181128ed3195c79a858101fe03f4557824f121613cc334890d0eda2a14374919114f11b4e79a86191396051405286d30ed20ce4119875901fe03f4557824f0bb20d042f184f30cd2195c2c084fd0992136c4868a85139d1da63b485d891bb1ed482947698cae1ed405281451506140427e84db0ed208c40ce88630122078c3318f9b022604b403a8f7b016610ba048c17502f602447a948638ade0fe41dc47698f6a02940a28a8303e63e6c0f186570f6a02940a28a8303e63e6c2808663046a0bf4087818108022372369c9cb12b60cac9424619828a02942c0865f0ed21864369917324de0c6c30b89c71e6a49cc864824f04f61ba40b8816d05030a048e546d38cae1da430c8145014a197c3698863200a4a7c26a89c701c63cd418c81172192093c2f291b504f61b4436686a50daa3f040b282b090c7186479a9273014a) (q (ReplayFast.packedGroup 6 0x7f45c9818987a62bda0b8cba516c62d0c1078347069226f41a289bf225209ec5b7416f8a8a15820b6c35f0eea0f641ea8c8e82d700fc8e681491ef5058e08e8d1f1dde117c791411da406119422c8ee8809f013c54d40c38a7a45fa03dc07b01861414281811b9eb207a2061c19b00aa1ac428486c303d101561ba819a801f0b4413d85e50c2e19a443f873902c61b343bb87890ea646d415291fb0c0218cc31880370312118c29680c30dca43e417982f102d605a40b6811b023a15ac10991cb0dd21b6c36f859d0a8205bc2ad81cd01ca1a5434b8743095205c4355800f0b66121402a41718ff23f44403416f806e066c35c869b01c9030e30b866904f60b4439c87890c6218cc26485e50eee180436682a510fe058c3a9868d0db20abc8e5816f02e21ba42ce84fb09fa104433f88b3018608ec13b416385a209ec0b147398daa1b8450a46498eb202e451644b1824e137c0ae44958bda1252245c6490c8e10cc24584b10e961ce259fc5d10b9214a2596c3490b2a1992097c12f0a7232e423c9138825f32bc5968b3f1f5604ba644c4dd1edd31d601f80f08e3b00f438e412f991231d45d3412b825e04aa558c03d156116d62da8fcc9c1714842ee4c8987be32226f2c12702b536de341837699130f5c57c4c4da13a18ca596ccaf16592e1633c8c88965b31342088b2d12422e1269fc63320ae494a657c411195e13ea65cc41109f532be26d8b2d0c7e322633e85d898ff19547e64c7985aa493a63ac3d9161931a628b85270ba92cfe59f8bbf07862e9a59fc3c507ae2e52490c6570caa2482566cb3f159904ae095802c989b31a427884f3189a236c2108ace98d313cc278867f15d2108c46d4c4d89e613c427a925115b12e2633c8500970b19fc2788b85083e108c45f4b8589e22b4c21088e296ff04c482044ff8cf2137427f4b6d8af62e9a1b6c46f00860db25a7c38d16ad15b6024914286fb011c7b0407d89ea13c403e856d06f92cd6341919495eb137c27d4af182a62aca576c4731fdd2ade2398aec956700f48a14ab1810a00b2555c11117012a86041802c953b13cc22c84a914a61c9c3a04a9b8a7a0da2530c07f010a102a52dc4f509e644ba529c4f109e6031c21b4a5181a200b2526c5ed1f99112e25c844f089617c483c4a4b8a6e2bd2520c04f1eb928fe3c6850f205528ee020805b2355163e2e385cd0b1d28de1a385ef0cc928d60478b88945b019c5164a33802a2d3a518c017004a0282517cc5f18d20e4c6444a2d8aa20e1a515c35d088240222bac2ff0ae928a62df8286944f40dc8874a13822e416c84d910e941f348c67f83c91a2128362d786cb0779282608c910e8b7b17042de86648d9702c47b2427784323e1c0eb86b50d9609da503d1c72105280e0ab8f8e93ff16dc2da866493df14ec2ee49e7a1960bc24f1cb85030117a62f585e90a51271e2c6911492b70b1c7fe85f3230d216e2fc885a926b0b943c24921870231fc0bd840c922f0b9c0f244e58bde139248ac0ff20f2044c01f891187561a8a480c475203123962f6849a91bf22844ba885504ba266246ecf35094a235e952929e91a70e0c55588d18a9a1992466c1e30349093e168824e919328ac7f348a1914209d412f8842914325ac1308848824703ac0738349201206040919054913f266c42b8275136d224e0e481d51b71007e00b801f00ed11462288480911b430431844498b721122135c26b111a09d413489f484d709ac4564891a3fa21848db89f090cb23a413489fa84d723541358864911b278c9038aa8910f27ac90d8aba8da7178c25191d486cf061c061900f0699018628d80608503065c07c80fd0da50136026836682cb15cc1dc416382ca058c140487f8de21bb436c86e114260ac238cc61f0e3222c243cd2471f01216e08490af1ef21d6490a47198c3e20f438c88e2907b197432985a8907303f416448378cfa1402418c04300ed1dc61d985830cd615ec26686150b4e1dc43758723096620be0b583f2847f08fc2c447e59cba0e7c74146038a6e180a3c3c58520851de629a90708ed317e44f747598aa2482a348c56f23cd152e2a5869087fb0ff48df473f9f421c7638e83d707be0f1462c47358e6a1cfc1eb83df18691cfe61d83e51cb91cd67428e6707b23112392c3c51cb518660e781db1bc9085610a8619190608446cb471f8ade0ee238ec71d078e0f6476c471d98ca0f0c63c46d18da23b1c1cc8ee08da30e7c1c88efe8d43022c18080d702651a061c8839f07363bfa2c4c05b0b1119460ba84c28c3308547064613894a128c570461183a236da10ac215042640c210acc0f042a350a301c5330a5e369a2cdc5310a6a14dc77a45898a960702201c989062623ea0d1c403034514362e292888913277421f448795aa0b54532436ba1ae112a1a9c5e5055d0c5608c811714a104ee352813a855307b4092832d061506c6266831482cf07b4197822e828b195c32f926c822b0c8c3c39256820b0f3473940ab828a029432f8105138e029430c8587028a04148168fd113c2162c32b81c70b02224c41e811502ce06c41688a55149a27fc52b8a5b08360dc425180ab0bc60fd438f871d0e761a7c8ea80f302ca1d6411982a922e6401448d8a5909aa492a154c5d91f320ce20d8c5890b160e0c32b85810362216c8b990050f4e0dac4f383430156) (ReplayFast.packedGroup 6 0x390403a88a084ab0eac76c835900ba0644020802d1c820ea412a826704da2d5403a897084db023c041873e84cf4024125824503de10fa12ac26d04aa081c020819106b2099c43d81e32012092c8fc80a48d2b1a547508c909db30d6402e8191008200b41d585ab1c820ea476c80751dfe3a8634a8ea119013bfe04191dd010a25d48ed8cd787ae335a76cc5ab1e4201d45b7cded10aa02fc648808323ba2dbc7094ea18d2a0f5c6314e5187560ea4712cd811b2a0f5c6d34d479b4e01741ac820f21c2351c01e8e249c830eac1d48caf1bbe2edc1eb8d269c4b020c0ca802c9c1f0654047802c9c17055c7b64d279a4e07440eb8d3a9a4f369c0e48dec99af0f1476b4cb987be3072657c1c722592f665ec825904ae22b25ecca1b04de21ea5e1c02301752ede5db8d2b03a236025dbc1d7039237325d5cbab03ae07246ea4bab9b1e074469746bf8a421afa5d2c1d1182d096e12d8ba504b2095c4594ba5910209bc5104ba1a38e02825cec3d71d212e4e4498d2703a23592449c1d711252e362c680aa96eb212416a884496cf3c640b78dda96c708d4041822e9653089c8cc4a4183b607546cf4a018cfa17b430647798bda12623b8c4150ee11cc61a48f5f09f612f40468b428e5f03f49044703887e16a2363c5f924011b161d680768a1b12d428646bf83e21df21bdc54522a508061bd81c704020e341f283df148238cc1d58e2f1c76150c35f87630d761de46a781df0d891afe29681c71ac50dee100838d07ca0f7c5208e3302e20f9c71c83d31c6238ec1d58e371c5e150c5008e35090a1b1c38180890d7e0acc1bb800d07da0ee4256837b0e6210dc229845902d632f21bdca4107ca38ec1bd8dab0d763e1c8cf8d4e8d7f29041f2837b0d7e36aa381ca4107ca2d8c100838d14820f941ef8e33075638bc71d85431c6e280471a848507a638c436383bd07da0ddc35fc6830eb61c3435d8a4107ca08041c683df1c6638ec29683ab1c5e16847c38b511a9e076c02086be8d8f29041f28201071a0f7c7198e371c760eac7178a011c6a12142a183d31c6214642bb8def165212b41bd8dab205608dc8dd86c70d861c0c39786b10566003421b8459197a405c7c38d4e96530f4c1f28a411c6215dc2b7851907be38cc58d8b2916c70dec6d54b299eca40aa1bdc3e514820dec71d4a0187ca29041ef8e3302e20f9c71c83d31c6212d458d86c9a1ae0922362c37b1b5508ee11d900a86f729041f28e370b4214b4100838d07be38cc1f38e3907a638c40e885450ac21d6c36186830e7237bc04791311c5e3e4c1bd848507da280471a46bfa35a385a124c471142908061e983e5148238c4100808d011205c40c08e37011e006c594852d07be38cc07e86c51b561afc12446c5965229041f283d31c620804046808902e206040878e17011e06b46f746bf838e1afc5a681e103be38bc70b8d4f073217fc8358f868d7f15142a18dab169a38ba100ca4107ca2d9c6d583d31c620f9c71c84bb16520f7c7198b631f0e353c5ba81e31c2e06b46f785770b5e46cc1fd8200835b07442d082210a8a14b439c82390d8a1afc34286c9035a157c16a915a96c72ca40e885a10a8a14b41f283df148238cc1e98e310d621acc36186850e7215846f7913116c638ba5bacb2916ce010403b8a4107ca36ac1e98e3107ce38e425d805100ae2dd46f785770b5e46cc100cf6722ae0804112830896eb074439c82390d8a1afc7584b6f847225d25b3cb290a5a0f4c1f28a411c620f7c71985a116ce28ec6a74b679f0e075c5a68e2f0a861acc342856116c70e6471b44bb8ae612ec1df4b4d87ee28b25a1ca351f6a0eea594c3e5148238ea58dc08907f60eea581c4bb02c92bde23d804c953714e41b44a51a31e1d8a520c53907be0f9c520917f1c81290623c83df07ce435402186df1c8128562dc89e3896a113a49ac5ef126926f6195863890ff045c18e8140900f134485b474b8a22382a0bec17d10b209d44ce417d84e209cc45b41798cb213f40bc8b0302fa2e340ab880682f32f640bc8b4d031e0d141a481c90ef21ac436187390e962d9a0bccbd902fa2e340bc8171031e3f2452081a5044a2c0c0e38b67047246ec36286bf22662eac1ef804f074e2f0a403c34502fa2c6c5c6477782ba2d6c0ac474ba2ae0f4c5db417d82fa2ca414b912916e905fe498892f124905f60bc8f5b02e105e65ec8345068e05e48938b7482f305f40bf81790e961ddc5a6853b008e3f145c6828f1ec2078c4f147f9896a44d23bbc74b01260d7c0cc833502fa05fc0bc82910222278a3a5c3e516051ce611c91ba8dd308e40f446e584f63852177c11705dd1b7e23c86db8a724062366c03f14a10bce32582f28d57143c28d85dc801f0c6c007469b817216f490b46978bde18321eec3dd07b6319234ac69507b20f9479046959dea0f7c7704105820a39741e38e5a820b0f64082468d87ae05b22d9c2e90225167629b85311cc9150684790190752144c8b845059cc23a1c22f8cd686eb3eb41ef83d718bd0bc6287838884773de47a84213a15e1d643b441fd9ffe16a20c4c347069209ec4de4171a2522dbc0b88b43174a0d143318659068e0d245d085a90b42284413d8a0482e32e941a2834922ae2e4c0c48171044e024c5d2833506920d148ab8b93079e2e740a991a282e32e941a281711fb6))) (q (q (ReplayFast.packedGroup 6 0x11941328545224a1d8c35d819b076a085c133885d18aa05b401f91ce84cf07a4708913f197509966eb8deb142a378a124c7010df61aec3428f87076a15842a28c2303d236a2107c20d031a0954001852f1c820eac1c6820f1b2e378401d854504ca15848a98f4b04ce1c0435d8f87033609241b942678a5e0d8c23281111a2909961d58d97007614bc1c687610ec61bfc35d82ad033609260f48264841f14bc72083ab07520e342d0820f1a6215142b0875b0d861af40058d4303d21a62107c5a10a5e086c01d819b07960f8435c86b30dfe1a141b1856108a6115c2a28dd91ba628546ee420d831a0954001852f1c820eac1c691e1041a3c6c6c98b67043600ec5bb420d875647840c68255000614bc720838d07ae36846f3803b0a8a1584110876319161aec0f48d45033506360c6800307ae09541d58249041a376c2ff826d1b6908361248255031a16841ac805d0322010401680030a5e0eac720838d0a8a15843ad820d0d861af4005820f0bfe11941338cb722da37c2133c3ab075207a4284420f87560ea4107424984aa06342d080030a5e39041d583a9071a159c3ad86c30d7a09246ed800b041f381c0f483748017083c005424984aa06342d08e41000614bc1c68567041a114c3ad86bd0d860d6402e8191008200b41d583a908ae1194230824901063f146fa8267001632dc89f8e0884cf32b489f8ddc84931cfc1f28775049231ea106c7610dfe1d6c35e818d06b201740c88041005a0954001852f1c820eac1c683e506c60f2c1068f1f18de001c0478239184d08361ac805d032201040168ab10106374c7018239000d06361ac805d032201040168255000614bc72083ab071a06346f08f1b0a8a099c25685630eb61d8436186ff041a0ab2256c5ff04da3d2a133c255075606346f085451e36000c2978e41071a15843b086ff04ce0ab62978c83006a0f341b18f0b02da114c22b8a151e2d099e12a8e41075606346f08545000614bc1c685610eb61b0c1ac805d03220104016820d9562020c7858e0d23363f1475c418d86b201740c88003031a0f646118ab10786375a0c6c2550b4a0d6402e8191008200b400183ab0b5639041d483d9041a2ac404191dd0b4a0f0c702823903190836297838d0a8a15843b086ff0eb61af4645873f02da023c0448c29048a08e44ba800703c60d8c622845308ae0ab4642850d1861000e12a83ab07520e3402e83590006373c7718545041a37fc0ca81e918ca08842568d8284432944892420d84aa0ea40018dcf0a8a0eac7718e41071a08e41068d830b364494104875b0ec61af435d8007033508361d480031b9e08e412a83ab1dc616942d58e4100ba0d640c88041005a088463280bf041a099c440422186b201740c88041005a0eac2d591dd031b01d44ba40038752000c0c68221041e087c2b48e8d184a3f146f9456987560ea402e8359032a07a460484ad8082142401641e9832a01741ac803d1541063600183ab075207a40ca818d1af212b421cc3c51aed07a672082550b42000c21c852d071a15142b0875b0d861af400583a9031a3502005c2390ad63ac400581e8895b0ea41d58d7900ba0d64558879a831b095472085a10a5a0e3400184390a8a15843ad86c307560ea402e8359032201040168079095a2ac40418569031a0f143748814831b3b3c0c68dfa895b1684296838d0a8a15843ad86c3095a316c39c85091bf512b603c838d095a1426047873e895b168429685450ac21d6c36184ad07be1ba461244ad8ad60f7c612443987560ea402e83591b8e34ac0c883c51b8a2ac465c426d83c644b2001c2550b4214b472083ab07520e3402e8359043609b4001819b0d621ad435987270eca1a142b385610bfa14242a2857f1b8e0f141ed862d1b8a372c55880850492148c0cb8c69077e37246d58453095a10e2001c35900ba0e341d483ab1c820954136803d0b4214b42d589e31b8e15143e48561005a1d6c04186c31bf608e400149e3806e0d6402e838d07520eac720825504da00f42d081710b56278c65587c91efa00b24f1c5a1075616ac1d4838d0a8a44943ad86bd000e0f1411c88150f9301d43e44815807a01741ac8ab1005a020c6fc426d843614b41368f870336307462d802f0a8a44943ad86bd000e0f1411c8c591c1e3092136c5a10a5a1acc34285610a8a32e46e3425587560ea434a83a904aa166c72083ab071a01741ac803d169200b40ca826d102a00ec1b187010d76066c104821b1c2520560ca85ab1dc23bd45aa85a31f6a1ecc3ecc417102909b60ca826d2426091a136c4530a4e145c0ca819916aa1f644f1821b07ae3c648ed84650f9e09b468949e388a63ca422b84611e4a278c7954b55832a16ac7708dcd1dea37f42d182390fd12d2604287d91dc2228666b8ef48fb31f6466b83c31e291f6694c8f2084ab39041d583a904aa22843ec8695010a02045a48b551e424a647704b558b5601d477f8b6e969347845aa85a31dea2f845a447d980ba0d643ec819122012d567708bc9169311947bd8b1291430eac1d48e2507560ea402e835903220104016807f01121cfa3ecc453075616ac1d4805d06b236046cf91ed1a8e115c2328d9b194616e401f86cd032a145c3ec826d969208ba12ac05d06b239440c88041005a09541369009049609142c8854903de2cfc052426d9db2) (ReplayFast.packedGroup 6 0x218626f886091d3202413987aa9143165c1ac835b0172103a44fc5250a2a1772449c35906ba2cf2430c127214d1e6e1ab835b07a11cc605c8f628e23149428a90fb0bb519261728fe88b83258c16d89688b672c3c908454b90c209bc4ef40038006418c3cd4133a04a42948b541098c2e279a001c0030f360d2402e8109214a1c448b58387237e05dc0bd850f0a32146c2a682471faa005401f895d03da0a2c3638133165a16cc526854b0b8242fc2ee454b8c3e173c22741338b66182c089410980ba000c03b8043007e00f400a8013204a3d4408485a50f3628b42a5864906923d7c089849905ca257481d87311ed2224c09983d109ee13a441d4893a12a12e444984fc8e630fdc39846a380821a8a388d0a5237e092a1d2c7110749224e33c85d8910f0efc1e848659ae20744694479b80061d6402e80770f3601040218bb7007a090c1f28d268b833f0c3158b5d0b82293242ec97710ae09744cd483b8b7a113a40ac98f04ba25b23cdc00311be007c1ac867f0e021cbe287851b03f91c7633f84fc8e0344848f1423b84762162353c32d201917e616385a58a9a17e45ae459b9ef6056a223c12d24b511065f083e5161110e633e826d0c19100e33e860c876b15342f68b5c870305e41cf81708577224c69c8b928487090c0e48ba4848730840eb8c00847725e412e899c81d314dc1da40c191d609bc55e40bf84e222b2014c6750c19000e38080e9055a0eac1d4838d048600a42d280c1038e01cc0f0872f00061a5401180be81830ea41d58029055a47b4121870101d20e34088872f162639047d782991e7100a60748111005102fe04f815309f500a605f81c7075616ac4ae805d017e39042a880e91fda071c15d824307020d2401482ad07560ea41ac80c11ed21cfc38e900b04760b944e4802d013e110486b823d045e0ccc2ec40c19c82071c01482ad00ba0d64060900b047616bc1188ab1088e3eaa060ce410aa203a40e382bb07020d24014805d06b202e47da81ef146a01c435340bf84861c041c080e9075616ac21c81e110aa259c06080bf082e166c4d283db0b2e02e47b48fb5133240ec51a81e7131213fc57a89b911f6100c509459b90aa105c4d2859701723da47da8999207628d44c484ff15ea26e447d866d206510e6121870107020ea415684ad07560e3400180230b360dcc21c8d830786364221cc3d70871166e01183730e7e45643cd859b07ae0f141ed8cf31daa055c1508e988b37166c1e183b51e1e1194688459b9b9e166c67f479b8f3622821b9d0a51c020dca3cdc3d7076a3ca42328d24848701d4121459b8a8a00dc8a842438e0203a415683ab07520e3408882431c821cbc2cd424381d21e6c087802304860e041a482ad075616ac4ae823103e208f411f909f21ae08ec1df840a8b37166c40a82430e020e0407482cb055a0eac2d583a906de3904852885512ce269411a80ad061e26640c392530de61c8c1f883b10e7d20561d585ab04c91e6e121879a8f9314445b0479b870200a415683ab0b5601741ac8071005a25743b2c1ef0461090e1c080e9005201741ac803d021e090c01689e5238d090e1568029070200f4074805d0222043c51987650aa23ebc7f69007057a008c1a483590486060483d809e848715441a48177048608f47d880dd045e28ac2ec863d0c8219923b2c0e90222024c380838105960ab41d585ab07520e3472090a50e5e21544d280ad0f3626243b282e513320994188867106cd1e6e0f68167133208bc4dc830f23b11d961d5883705d11cbe25691ed23c20dd4589846507691c0603a83ab0b561dba1c0c0e9070239041d585ab00ea237a248c83b04ba244a1c0c1e10eb103a603a80e882070f2c73940e987560ab40748381020608ec7a88f8101b612443ac9149005216ac02e83590f2a25740f68231007a2724016410381d20eac08186e99f9a1ad632a850082070d6402e802901d2000c081802307171b3408943738b5e091a074c3730006008c00a82ad03ca39042cd8029075616ac02e83590d6a0e2c287851b1ea6044c07485da8d6b429446f43738756402c1b98f6900ea1d621b9c59b055a0eac2d583a900ea1ad48f08373148226dc16d89988d6b402c03a87591f6a023c20286b50dd20eac15683a90e02075c7328e8307ae3a52380cd671ab60f5c6b046e98b360eac2d582dd04c91ad602e85512292166c01482ad075616ac1ac86b523da3d2c038802d053e032c58946b5936e26bc39784a1135203bc0894699853e2c4a301cd7d1b32117c650459b875620da014c1930052000a2bfc60d0cea17722b4c5b9089d142604380890af112b62cd86031b0614b46c043d98b8e173429443b580760ed21bac3750b4a36321dad04906c50dd677085a31de90dce73f8b9d1cc10ab603a912c84cb099444f42678246044a132c26504e609c445a426591d209bc55d4255910e219490d8d6a849323544d4826f1551083e1398275132508361958a7c83d30ce411941a7844a069a0c6c64313dd05b6112879c800f1a140b740038006083c1eb8255041e1694106818d000614bc720838d00ba0d640b68d3b0a8a15843ad87610d7a1bfc1ec8c1903d2352411c800707860f541b18d911b4a115c55880851b3a148c8e9416d84aa083c2d2820d000614bc72083ab071a00ec12483d906c60f0c1ea845308ae)) (q (ReplayFast.packedGroup 6 0x3fcc2ea411f88aa33da079c3911e09006600c80f30ea249e2079c2bd003100ae0ac802782ea044a010c39f07223aaa00cc0f309d2139c1ab801911261efc204882280330d5c27384e90042145400c889300563d847ab8821044a0b9c19c868f0a4a009c00c81131f8e05d41408fcf061903ce1ab8893103203cc407879b023e1efa079c89301e500861ab802086b30e84765435786ae0d641ae86a908d20d6c1e986d518b91aa61ac835d0d521f041e68c85090a31b236ac48518ad0d6e1ab835906b60d743db446987ca0f2c23446a986ae0d641ae8ee9090a3b32234c35906b60d74633848518e1008644980210f361efa010c021103203cc407811f8d521ec404a836106ae0d746238c5d0d1e11645f740f39fa2207c07987b08057208c334830f099213a426d87bf103a185408c87b103060254626402188d2008431685250a2a175a010c4e90f7e0084264811f005611a62738822805709e401590070fdd00ae336832506b60d7413d82cd0fee487c5bf86ef103a1d9c23440218a4a1454449802b00421efc80185d70daa400c411847d09c62074324811f0fde0c8c3c746d5a006227a219c5ef05ca1832010c02100561e7c21990030f7a127c3dd8fd10f421eac3e144338f3e0d5c1ad835d0daa1f1440d8861093e12844128811104e10cc33e9251102e0ecc7688c7107ca1f061ac835b06ba1f023cfc4e909ce1e7a3e0cf0d090a3bea3cfc7c50dab1b54191811e8e230a842d944098f62102440f80f384c209d407987e688130cac04a840910260d5c1ac88951892311c2168391101d00ae449802106b61e7c015881909ce136c411881d06561c4440983b3189602543d84711914210243f387b104c2207a015c1350d52114c015835700321f0438880f119bd1e7e35480210da91e3e166878e8e2300ac00c835d08a61f1a36ac6d50f3e1c423e3c7c108ae03c467347c186ae0d7422c84651d391ede76884851d891e7e1e6835706b20d7474e84851d2d1c461ac835d1892121462746d586b20d6c1ae8ea7090a3aba28ec3b30f3d008644985250a2a462c2928515004217f432185d680431f4c16585250a2a190c2eb8711200e008408f87e3103a20943f890a30daa1bb490f84e90f8100863e986430a4a14542eb8711200e0b2c18780210a3a0b9c08f81c30f6e1e3c41187c70f9a428a3c7c4c90fd61e3c3c986d90dea428c90f84e90f7d1ede26487f30fd61e4c27486f5243e1eda3e6c4c906b61b7436b86a50ece1fac27487c5023206140a083cd17561f323f5c6150cda18ca3f1c35b06ba2dfc27183388e23149428a86430bae00ac38847d38a4a00ac3e982890fc6208423e86488fc70d6434787e30fea1fac3fd83cd186e0a7c5f847fb86b20d6c680829f1cd11fae1ab83591cb20a7c67847e386ae0d7424287e30fd60d5c1ad835d053e2fdc67b83cd1a151fd61ab835906b635d46c283cd18151fae6bd8c1107ca36723f1c35706b60d7473a8c3d079a397a3e9c7e308fa1f4a3f1c4e91042401c3f787bf061e13241ab86431046136c40e86150232047c0c2866d059a313470b83e502291f4e1ac835d0fa61f8c14f8e19090a386a3f1c35906ba354c2428d508fa70d641ae8cc3090a32fa3e3c35706b20d7471a84851c5d1a3e23e868e858717bc16147b9824a0c12308c1db0c211ed675483931d790e3e77e838f073a3c0a3d5c275023d10ee27984f108751e5e3cb879ba0061d423cbc0270032027c1ab835b09ff3bac27f8ed307a6317a3a8c5250a2a175c87e85dc8e230b9414446a98642047a347c02b0032473a27fc3cb09fd01ee019807a89ff0f9463941eb83d6066a276c53703350fc67c68362867f151c3cb42bd804e0064801809e823f03cc3da82bd023e202c204833f0ff90af63cd811f1016009c00c809f057a1ffc276871c857b047c40584eb08a61c4208fc11f0f720af4274862d113d0af638e88090af6047c3dc886110061334079835b1e260ecc3fe84090f69047e09a802706ae00641ad82bd1012047c04f873e823f03cc3f184090ffa02bc26c8135004e00641ad835d08221eac04f8183012a0fc41d9880316fe047c3fa440986b20d6c2c5842b08110af607987ea845b0af40e140f381e616343e340f391421ff43d585250056145400c835b06ba1f1c20b80f30fea2dfc40183b309fe0fc404a80970f721f4c154832d024a07b4353865b060a091c1168fb31ec23dcc14444ff91421ff43e380f30fea1c741ae835b16fe200c1d987ab082e009c1ab801906b2028404f903b09d20aa40bd87ff0cb6127440084331da23c1c1b0842d0ff50fc61ab835906b631bc6338c59085a1fec1c88c7281e703cc38e87c681e71eac45087fd0f8e0d5c1ac835b06ba0cfc40580f303061ee443084e91fa2200c3ff87fb07660d847628371167a200219fc7ab082e009c1ab801906b613fc27584dd09ce10b43dc809f10061ffc3fd809507660d8462c40f3899222843fe8417015a03cc3dc8095023f1a3c43f40f389920cfc33f88a10ffa105c05684f506b20d74430880307663ef408f874d0ea21aa439080f307e23e4421687fb092e0dc4400487f812a21fa452c0e324551f1e47487c7114201d43d587fd101210741ab8359085e1fec27f880b0af63c0477183931e4113fe3d5802700320d6c81484ff0f72027c40180951149) (ReplayFast.packedGroup 6 0x360244fc39f072236223e1c6270a5117de02391548413081c8c182088be74864688457d97de2ffc1e58bf28a2b1fcc1c343658bee17cc2944217846e09a41a481f905fa085a104c23704d20d2410482070a2a15f487089dd113e07940da823d00ea22447a6839f0f86010c29c8365233a11e43f5859a913f0b9c28a457d8a2a15f4103803d23f22e822b9c5730cc915f6103803d03c2481228ac20704aa227c87085150afa17fc7a64515913e081c12a820903c2412c03a88911e9a129413581110e9e145419d489f840e029450347c38f86362a44ac2991c41224e304860b0cc921fe7cb8b3c90ef367c6be83931b0d029e5948511014d1f5652a82d11529082610391830411124e88a8d6c80cb01942494593810e02ea2a7ce4f073e394a116c6590cc616a2010c0211d460e6474b421da3f2445210dc5af0e7d058e7f081628433153c11642178f8a0602104c2170faa0822105c14d03010826104820b0b25085e10e8209842e086c1048df704321f5462a4283850614a2430c07512b9087e4ff85288417082c10f8d48905f043c4e44253810e094a050c9c90141209e3f58180904b033c0164823823218546264821904230642968c16904314c429a8c90903f1f14089481d9116230c16a88a890373cd455784a311911c7e38f8496903302340448f7a902f21dc4548257109516fe2df8288902709641378a1c90230a6414f8e1c901f04b4094802c8927124c84647db808a042c4e487db013e051c7c546d18da23bf2406c34701fa0602405c2e320b1202617386978cfa1a5a402c3491ebe01bc3f5480383f204b482f8f6490030bdc3ca47db802e272402287df013d12e624784b709721f6633287fb07f91f5e07f811280c7018c02f81808b8b036c2e28b528fab00f410391548f6714e448047afa39a1eb60a381808ea311f489f408b8116060238bc1170c2e313234dd1c30225175e12b8259115d174635985c98d0a2d422d6c51b0bb5149e23c908e8a47115c0744517a2fa0f0227fc4851f2512ce00d807687d304641d983e90e2e1c6c3a483f30c9a12ca244c59706921a6a129c08b1805045616d857b022908563ac90ae816f02cc05b80ee802f1d448908016804b40740768026803f138c1df4017804a007c00b87d9004a005c20b84211fa2203204ec18309b221fa012c7af003e1ecc00b84131fa21eb200fc5c9002f1d44129801f0322145c0128523032a005c2e8809d042a10b41de836913ba122488a87d50fb60f4427f84e7094a1f5a10ac67f0322065410a843f0b59007e29385170bae007c2168836803f145c293801f0bad1ffe1c88c6a803f06440c98917003d1ff683b851c84a7094c3a88a830cfe4aa412842538322065451889dd04a51fee03291bc8fef1fac0ad476184ba25ca3a3c0b700591a3e30b868e8abb150c1d0855d0ec21d1c25347f59f4e2dfa2b3c4db09f915962b385030ac91fce2a488d084cf0b6c926911e8033006413343d980320f62397c0190e5d1fc600c90a88d7f006435f46cd80321b323f7c019167d1fb600c8ab083fb00640fe412b803204aa3f5c01920f517a600c85e8824700640914101803204022c7c0190b1d024600c80908fd300644ac47e7803241f23f1c01922151f8600c90988fbf006482a40ef803203ba3eec0191fa51f4e00c90908fa300647cd47cf80323ffa3bec0190ef91f3600c8fb88f8f00647ca461b8032186a3e2c0191ea51c7e00c8f54805b00640164529803214a2234c325243e415c2344281899a0a02317c42712424942140c5830af619ac30a82810f2218ba158c6f10dda1b6437082b08d9716bc5a1871f0d951f0e10c821b18c91f0660d81cd188518e619286388a3b133428e46c580861b12346c4110d191efe01d8a4a89db00ec27647bd83be28fa097c12f16491eee0978b968f7304bc5e547b7825e2f1a3d8c12f17051eae0978afe8f5304bc5e647a5825e2ed23d1c12f17811e860978bc48f3f006411b8269201104563368114891b128c246479b828a27023cbc671181905ce1a0817285e70c44497425184d20944179475184d21e5c12e87508f2f49c4134478f9c7a0804615475184c22012372c4dd1fe51b5633c906484a71e8c134825d0fa1094612882530f511aa618882cd0dc90bce17986a904d209743d146a985e61f42161c2e305851a3e08b88a48d0f03fc4724647994a0a4c6ab46379b763a540e68d668b93105421187ae858b0eac24d426984d2065488b85c9058a064431b45c98cae13f40c881950b9218de4ee8a83087d17260c881950c4628c2134c5c90f9e1f8413487a48b27164c6b945c98b9217461628a828b9317242e884c90e3917462e887df05e60c3c19987ed0f4a185c3f0866d030e45bc31b463989a21faa31bc7e10646065c0c9875305960b347fe87dc8ba3065c0ca832d0f7117263f087e904ea1e92179c191032a08ba158c2f3056115062a0845708b2333a2a0ce8719aa119472f45258086150228ac4e902b511a631c86470c6d1026233845f1d110e2e01c838a818f00e4063838b8d0e0d8a124c25b11bd083e00c817b016602dc1c540bf8492083c05f884e86bb00642e485d121cd0d6e33b8357971a16a2140c7230dd610541d9882f204100663cb801921f60a0400c85250a2a43ec3a785d6857b345c67d84591dc90a0600c85250a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed60da87e08e3f034438f402180421ed474f4b6b96a6146c5b54be586ba24c220fc41f0826108446542fb8692092215cc2b905f619925f0c74708192f660f78bc887fb01741d583fc979b33f414c8e3a97970b9c5e04a2d869223224e5c061228d25864e5926e80c33ed4030477d8efa40f45e4406180c228b4287896097931e7c1224bc7812a23ba5e1c8fd012a215a2dec78b239a2f0c078448f8b7a123a5e0cbc71782230413888a88e633ed451a8730978f212c4c78275133d2f168128f79228d23ce18888f2978309cc1378a9280c33ed4516877d00c209125dac17702b124c645d8acb04ea2a32106c79f1ec905fe0bf89310419249e7a48f9709011d1e059874690730c4449344d590720ba20a4c149030112de20f842110a9123e57684b7091e13525d2c54500a91d5e1428a29050e30e42008756962f00745b544d58b7a3f92269c4d509a623fa4bbca4d1ef20ba24a5c1270981057e0b0815f230d1dd63ba88a0924700d460745f58cb6197c33085f492130f341f28f148b8324242e0491b87ae0f1474c48f1923623c248ec8f5012a212248dc91b05be0b4c4914519923a0b544a54213a0da25dc109408b810e022a109d06d04250e0e1c183850a322c5a40bce9b1d5a0f2c75c420980fe08221e4c81707920f8c1f28e92879331141f08c4082cb433c8b4816486170f245d283e106150f267338e93079239f2222c44523892e9673183cf1cb52dd64e4809e902f399c73183e71869205640b8814932b027c20c47618ec226520fbc1f7013d25de0fa8528902b2054425457984ba25da0fbc08503ee15e2392c58d0fe10d961b2898f05b62682385c70b0335040e0818e670e4a39724c9c0e91c9d25f64be82cd13250196032840e8eb32dd442b436585b20b7454a42c786ca0b1a126c59701720932109d0670a5106f629785331d29041e10981bd0eb206fc0838ff69743197c85c494d929a2a5c1958932857b0af467c4b9d8532388a15ecd7d053238da08fcd17057a118c08f4b7f8c1627fc5bf4b9787ca2fea5c9ca950aae2a4a5c1ce43053236524a6c323064225323bac39f1b291a366d08d1f0532391a1eec7750d1a0f7477983df18c12dfe315889296df28d47b4489f829e0602263c12b098d21de44f887696cf16cc14f857c964b07246e84ab195622c922f9ccdb1aca0a6470f457d8afa17cc1e983e519e52d86298906b03352d261188b490469278e05281d701d10a2e8ff828b060208ca2b9d1ef0b76035c06989e3050d0efe1df856f8ade15ca5acc0430dbd2d562988b76969307b419c4b438b9a1f3259fcaaf22f12ca67368b291cca0e447374b2987320e7c72c4aff80762bfa558c55b15622aea432c86503ae07246e04b2595622662587c3f72296478a121cd27176e0f941214a15806a285257fc033006e2fba2a9c65b0cba154a558c5590aaa266a509c365020124be49782a1052a3322497ce2b053233b2380d2610062304a347c31b0d1d031e22f80c686bb005c1ae42119fa21c0203dc21100f5240e18f89028d0324bc34048e58452382a3f8d1170fe11c0e05287028d7f144435f47e789b21f9a3bec0170ef9170e2e188e48bef089c2fb40a7844e029a401c0b110051efe01d90ea883b10747ef446f814a1efa227c4b508de14441df80230a26113a039c07300da005c01648a5865622924dec6691379112e06c844a8fcf0c74509443f832e1f9a141c0a5087d040e14183d702050a0e73e83c31d0904a6094828294833fe440f43d587aa2902550ccab053236aa4b8cbd91326213c12e8970902f205c12c826f142d12ce00984b287ab2a841ea83db1ccd2abe11882f70469299e3348d3e8203492408047d58faa0b345334aa19d0a39741f08e80950708948bd4a518a7245fa525c1f306190c2e1e58e7885070944141830a94833a4c73183d71d0128fe011812d232508862a18220923724fc16b891a9463440c3064601a37233a46b782991c510bce3348600850707d41418308841b0bcc1064a2b8902435c22849ed8bda00a23aed1650e5f19dc11691030e5e1d741ec495992b21da22fac5f50cc927ae33d872e8d031a048fa89ec8c8b19dc322490985ba0b644f548e585f60a1a368c08d07751a061918321121116fe40691ff1ff90e5e0d481bf031e3faa1cacfa911c9085610a86c6860f0c2c09485bf060d0e3e14491d686b31b441ac838f1d920e5c77643598d020e541ac4a1580722f92503c39b1efd279e6d78d5b039a39924f2c1d303b234aa3e0c7c1180916262c6858893c70d140c049df84a20f62478c8fd11e20b5447a49dd878a31da4e0c50f0a3617524dbc7c5005a032c089496d877a1cfa101c20307a63d0a4b3ce5718660f947274959945a42ba497c31f064e0ca44a048e982f6044a3e1c03d00ed123e24786648c4b0c3431287c28413021420740a5814a08241038262814b23a4052892196b24452052c8e9040e029448bc67f0b5123a61048f4091a318a490641c58bd607122fdcf812049176e4ff85db0a1e17ea3b7c5e518f1017e1a482471eca017c46841c380be070a104d06304121dba472c14f07a122566b3889519b9237e00183ae91a33fac0e143e9899e0fa22fad0730bea14a2457ce3d053233fa104d06304111ffe3ff8c570732318a450cd79074236023ffc39f0ffd227e44f8d750732) (q (ReplayFast.packedGroup 6 0x1bac37a8753030e06c446588a31f7a238a0d8c2710af6213442381b110a50c2630b8a850c2a09c44c342f785020bdc473827515d50bde17b830915be09d446743098766389c13d898304e229ba17bc98d04e22a22140c32306222a2413a88a682bb0a0417b876d0636057217bc8b714fa2af455c8aa31f7a0ecc3a6872108390a061408a7d14c62ae417b8aa285030c241408a79153e2ad417bc27b0766389a140c57b1c5a09ec0aeca73050229da090c01702ba05840408121007a264a091c075225a005c08980710f8a257412480990ec900ae09182f70226085c422802a860721f414f8291197a115c6614217802e0cb43538ff901361f12015c02b00de2572015c12305ee044c3248fcf02f60c0c842802b042e35b2181c125190d0bde18182f70246043c8688125068a1824305840102b215c4186883d0ee515c604385708ee70c0c203c2e712b91006181810f21a20d14050430385ee048c08790d105ce04941a2832d0d4e3fe43b9809b1e6e31349288fd485ef16ec17381230c920c0c19682f70506098c4ae851f14e90c0e091812502b219241448a33024a048c3bb826d05ce19241448c5d0046043c8688303045d0c2652b8a5d0502297a181c345060607b44498c4d080e10041d741238222039c0928345002e0c243e9801b1ef6048c03f8f3f065a28fc2f791611ad928fe1a2812501ce1f4c64e8fcf1f9628fa64ec345024a039c3e983090106021c2cd47d3802e1f4a184c155061203ac0738125068a005c49a880d00c61e7c3a385931f9e433a184c1551e9204947e78308991704cc8664c878ae60c324f2c9e513cd32164078fdc98f341fc3aa40a182f600f40504c71a3c60d62127c24f1e6931be1ce912496ab02945aa912498db016c3e145d18a62174469e4c69896a28d241dc32b064623d2363c2e9163a1e5436343bf877e008c41d461d8c3a4112301c87d0c0501ce5b1807298c30a6c086497d81ce4422167c2cf12f930366af83cb1acd1c2e29a870a843f16b429d821e941f283c6068cfb079e33ca5a1ccc1079632f22bac03d1fa915c62ba85710cc91b467d586d102b501960bd8064962f00fc08945a58cbe169420741238216048a50ac5130a1e2c5c5a9487d942a119443e4a159af6116464c49079f2e43fc85a490587564092249c2830925064e0d4818f03262d0a469c4fb09fa19fc217482b905624144278275120d213e33f87029097190c87d4845850644521cac5d90c7a0e523c3caff14291abe1188b6303e60ce2219c433190d046e2a3811a8c6b19b431a443398c248cc777434386862144881800320f10d0e2d5822d107a005c241843310ae19fc7e8842b0b52212c469884d06860dc425187e9109e0d848478ec888671abc33d9011108616a42c5884d015e16042d584111fa243f4425884f093e3d3c21988448d5f319c33d85a90b16213480888430b5610443c386ae98cf005c39746af90522164881867b1092489490f43438b1a210c1a186570b0221642d58c690d5e319c4144c6990ae162c426858108221cf4391848d085a212a357c8570bc619a427986af0c2a242c4294c6790ae21242c688430b16213416d85ab0822487c3c3c6f30e461e1c1b88fd1109531861f183e1191503567f08fe501aa044a62fc03303352cf659e881498bb005400e8076989b015c05d4b3d86c225c2481c341067a29522a4cf8509f904f60c1809502790da6393843685e30bc41b441a38a92068a18bd23513d1080e48183170405046e11c805302352a0e541833a831715140c545418fbe044a282c5410a091dbe252876e8897441c2258b3c87131fcc1c44839989a0c8441c42cf85b20b3c52c4c59988216847244395872a19924e8ce63081233622fac2d9059e27422d6c50f0b5912762fa849c98af16ec6184c5582661cc2627d1051dd9313692f8932973b2e746b44a6d859a0b6c5364c4b83963732624d0e91d2a075c6b349d7873238ba484c4bd0da1145e48483d31dad080e4eb831912090436101810c897f12fc6318c9107c2323225fc4bf1dea0f8c79544bf87ce0f9477840d981b2023425f8516988f1f14077811297272ac45c949399272075c0e88d36988b05d419d8339061a06540f987c4988714e45ab4c419b4a348c14c8e4a987307d41174c37821e30ce01e8b74985334941f28bfc981b0f841e58d0c90ff42bc43f4b6f83664292596c2831ada0d243324b0f808a028253acfb70386091a4f5c07f0175117622e8e5e9273368c0e48de8924b0f642f48b2c90fb115c64f448f891e35640eb8e54904b175c43e44e392720c6453a427d84fa3032005c1d1001505962d7816486530eac58741ff865207fa222c4e30889208e23e88688a3f147c4f546bf802e1afa2b8c5711851176e0cb8824872b19542ed414b82960e523d7c4d110450c9e02287ae862f0c9c481831712490ca618f8317065229f2126cb6f049930c6144828701ae3f72614c2412461309e8c3898101fa43423b4c1b30ed130963cf87dd1ec90986130889a984701c44c9c06b005917d632a85f4891f264c6ac4473851204a414342df88e6123a16bc2df05ae2222609c04b2399250661c82849277304c49d8940983b09d4941483180b620c2609c4cf09b22ae2606cf3d005924ee266893a97e72fcc0188037181d2fce64e803317e903060be80c11371) (ReplayFast.packedGroup 6 0x36474741b9838e01440018db91b9a37440dc83910c3106e602882bb038e36e42268619066632c46e68ded0a6603641e58dd481b3119406c4051838e000c0ed81d703a206e40e081bb00a20aec60d8333089a36ec653852d034a36bc23283cb1b66036604281f280a305c40e381d10372075c1368c01105e014406c83ad1a62349c2d583c51a5e0dcc12440d980a207440dc81d704da4434600405182e2071c0e881b903ae09b4600882f0222324c00181db038206ec5db805117560f2c69d405182e214bc232803906c61be4341803d1a5a150c0f980771faa01441a882b307da120c24280d91a6507ce01e801700d600b406281f284fb04d41c541f3871604d47c741c1939a09b430841bb87320e7c6968db1119a370a0dcccaf1a4e0f945db804307ce1b7c49c41b184da45dc0d8822503823a6a0d8ce5d1bf60dd40d88e9b1f8a316c771919f1dc206b46e341b1a02e45dc025853b061e09441368e5d060a0d2c2dd91871e92033c0d88edf03e637ec3b69169226a3b6c2d5817104a2288455a82391b8e12bc15f81bb03723b3c294827d0add07ce21f81b903e50c16719828f1cb9070680b830f04a2078c72e81c1051e38ca0e0d19f202e078c8bb804b0a7616ec8c381f31e9106be0b88b7f0bb1057e0af91a48017002c66f8a5119ca33bc0058cdf07be0f6c5f68b5b19d5002e677831b0016016c67781af03be0c145f683cb066a0704671430587ca33ba0d7cc9719da002c67785a10ae233842a8861d0611002e6548cef19da15140d78ce1060a325c23783cb0d621acc67186c30d7a1a140058c6f196644c4672430599de33b42d08ca903a214cc19a8cb3060a05bc3ad83458d861af4005433599de0f942fb8bec835f33bc2d081d10726014c0d787db04721d6c659868306a20f2c1f685af19c50c6e1eb8ce486130f2c67141c186fa143c288883b03810c161828cec835f06bc3ed4305873e33a217dc29b051e0a7464a422d83da1df20a0c4d10c2a04640c286f30dde1a943758767028240841e9863483e707d40f98a12831f07b4182817718f105e65b18f8f046905c6331865906920c240b8818f06920b9c03a8179086a08b446e4171831e05c432c866106920c6c173807502f208b440d914d1f99063e0c781710a7a19648bf8500831f063c0d486630cb20d240f2830882e30c6c1a4817100ea10d20b8c38102e20bec8948b31052e2de20b8c171171d0626034806f005905c60b88189012611020c4c0a5031e0d141a4912916122de417d8b41066a2da41158239031226fa430c4751389211e1be823290773ed47d3477f810a0fdc04f84b10775158e512899d04b222da1dfc4b510c60efa2a5c2cd04f60a8a28bc0a50a962592227c543089e2d843ad80010efd113e2a183990ac510762dd918a86db113c1b642ed94a232041ed8b591919059606791a5230e05540b28747184d0bae17683cb07a607ac631841d0a2e20ea0f5c03d01870bb41e588471076030c29a80a50ea233f401b82a105320a7c7518e3b1cca23946fe85bb02ae06648ac917916a60bac5db81ea8ea3054c8ac8750908f2d6c41d4845813e2d8c051483b85da0f3c1e58ef1078a294478e40c390760bb41e783cb1de20f1478e80c31b4520ee17683d3079621146c08c6310760ccc67e483b85da0f2c1e98c6310763a8c136829d1cc921164228b5b0839211617683d316b6030c60b451788f24352176c2ed18ee0f9c7888b590a2d0bb64228ed707c23c44423826d0666343c73d887d05da218243ece7b1a1e08ac430c29d1d65211e1998d0f1776363c4238f8f010201fc601829f1cf5214e8ac872115e5211e0ab82a11d6521164228a511e112116208841d078a335c1ed8b5b1e2120ee11582ec883b10741ef89dc883b1074640432785f60c9a40ac25119091f6e29792628f5b0bec587479385f63df230ec3ab0c391e1e07c897c80cb197c032477386be1e1a096c12d14950c1e17d87ac83ef07dc051421384a2084a145c345060d035e06b828a8edb005c61247658846105c563474d89b643ea38dc5eb0c19071633e860d0d2e071221ac81511922484464835710290fce166888a827b02b408c83b3027a1a7438d874907e6193421a4725802e19dc2e5c5cb03f91c8607f8c32893320ec4ce832111fd125e24c84970a9a0e1a353cc4b1b0119263248d950a5e35e2324c5310a6e3b82315cb5f096a148458d92168c3b0fdc8f140098eb61a0c0044571807614c405281d7231a41a493144eb846e2f1223fc05b00ed113640a8041147631743928bc0880b10141058ab2883b0f4c78443578cfe0d5a200cb511ab90ee632e91c523810d1e2c8861c86670bec3ed4329927a307441942fb8cc619642d482fb04da0ca41c6828102e20d1c1a48179226e0e7c1278b8686530bec80b807514590bee17d831b8cc619641a483098b52092217dc18f035204440f242f7810a0ca2140c47f009904961a28177024a304a0d8c04b231211f429d91a50056431a0aec87f0899048e03a82fb002e01c403581b10fee01d4091912d021e21840ae83330056182c14082f71126273c120823085ef16dc274874b121618aa140c01700e201ac087889f0fed06c60ae815721f5057632481230c160b2c03a8121099200ac89390fd09be13ac928874b0772057414082f70cda0c2431987910f26))) (q (q (ReplayFast.packedGroup 6 0x2ce09185d88137004405d80e70132005c04d81b90f8a048410584e90962400c0a681ed048202ca0a6c01101f701d4075cfd10491039e11a80ba81cb137c2748011075a1ad429240bb802200647e8895c803301d4008c011109e0062059c74b035d006600c801101ca101c3cc401b80561762008c0e501f6010405980e7046203ac00c810f01ca196407d80b301ce137c62184b30022006c890867f202202ea00dca35049202e400d40eb81f6010407280b301d5052623284571a3103ee00c826d01ca02cc294814f01d708d4073c03d029a14a2059c01901ca13a480182e70bb102463118230803710bc39f401981ca005c00d817b00ae02cc08980190b26054c0aa8233003605ec00b8057003210d400d817b022603940aa80e709d202cc8b58c4320061764801802b03fe008200dc0fb01ca006c075811302ea13a40a48077012205640e990f310d1074e490886881230244072801b029203ac08980f9002e00b407d809903a613dc381842e83a716ac6b6409181ca006c0a480eb022603e400b802d01f6024404191c71f6e1092048c0fb01ca074c07d80e509be1b2c0a48017003603ac08980911886086a0a4c0e501f6137c6218013007a0eec0a4873f03a713dc808842e8293039400d80eb0226137c020806f01ce03f4274836b1886098c4b882170cc60c0a07dc0e509be039c89080fb00de315412440fb81ca13a4073900301f620dc2808657081a27045ae40fb81ca006c03b80eb022603e400b802d224203f40ba84df09d2039c1b58c43200603ec01586630292056419b81d30dee089418188d683a7039400d80eb022603e400b802d2006448427b80fb005613a40a48091076e05d40ac8077066e074c118438f99e20e6467e43038a0a180c1818291102233120e9c017033e1f1c30641498132020c39040fb8f32039200dc0170022006c07d8149103d0396621801709fa43ec32a80e503a6004400d806900b612bc40f8785028e25ec1e441d391a6039405984fd0cae194c80180170f6a03ac089869b01fa03e47f8803d0fda00b4207809901062d7428d838e81d7005c075810b03e502ce00b817b00ae02cc2a040e591a643ec27d8c43200604d400b811103a605dc02b80b307f6056c01e8575014200b40e381e3040e03142568c07141e00dc69e86b71eee0394178c4530bb1074e08884fb11a643ec62190030eae049c0e983f71e8e441c28885210ca217520e9c10f09f613f432b88d3081e074c037800283a7005c1ff805d03e5072e0e581d281cf137c274801701fe1f5c07380eb02d6015c3a3849715da146c2f8923a804b005c27490d31f3203b43eb80250ca6195c089803d01f603e462387ed148a11441d688d305e208223ccc4e90efb400c2ec46a783061eba0b3c22d02cd08763be87990efa1a9c10e8a388f6b03fc58b81f28f330b9c4b8477d92e20d5c46b444b81fe0fdc1fd844b03011a9e3538a1a8eef19ac819472185063d946b646a784ea21ea31bc82b030a060c42f41d393ce279435341cb8c6e072c39083e51b4e074c69d4721982e074c60046378c6e0f943e041cb8396076461083e51bd905c60b88720877f05c41df476d82e2214a315c1710c551d5e0b88c028dd705c43e9440582e2101236fc171105d1b260b88818811705c404540a182e2028210fc171043d0e560b883948aeb05c42ba438982e20e22332c1710d91198e0b88940857305c415c42df82e20b7a0a4c171029116f60b885bc8cc305c43ab420b82e2082a32cc171113d19460b88a2a8c6b05c44db451582e2145230cc171112512e60b884b880c705c4031461182e21f622cdc1710ff515be0b887f284a705c4129455f82e228a22a8c1710b3505ae0b8816a86d705c41b5454582e2272229ec17113fd14a60b88fd48a2f05c48e644d582e23d7a268c1711ef512be0b88f8a88df05c43e640cb82e2032a21ec1710cc906060b88180864f42fc21e8650832b468c8428083032a026c40f819501061f1407383270bb21d2c3cf802b07051106148829f199232f41c98cbe887f0a4414f8cc887db0a4414f8cbc870705c40458204870330c48004351880e00a219ac2e50bde458419a4349867600ac19b433592ba13946b6431b85ca1a5a184cb770abd0c165c98ab1131d0afe0b88c3683a3004c0e842bb8a622e9213ec32d03da08b4117425b865a063a116c1dd033e0674116424380ea10ba080c1b320b207bc08041f382e2209a0e8c02317b1073e3da87f0838319fc2b341bd87ee0e0a0ddc051038e20c20dcc017148103661558f9680a305c406c826d03722edc0e389cd00a2044459c8465037a12b4038806b000606ec1c8810f002e0704417802d018a09f45ba41c181b209b40dc8242837b036413681c718ba000c02881bb139a06e45db83910a2e2f0421a879903da45e488189c709a906e629c81b916ad06ee5928d8883730eb45c481c7075a06e40dd8539008616ac4ae822d067214048698b848377036413683ad00d614e40218111002e21940dd8ddf038e06e40de822d1a4e16ac2d1892c837b1a04840895c83771fac3bb41b98b56096a06cc1c70576069402880d91d2a073c6f640d981b201440dc81cf1b9a0f9461041b981b201448f240d980a20ccc0dc81cf1cca3a540de80d90372073c15d81c700062ca422640d999b639941c683cb1cf6) (ReplayFast.packedGroup 6 0xe6452d87070e26006c076800d1732005c7c7814d163e07fc366414d806a2e6c5d1839914b61c243a284f308c612a209cc333003504de00d8b230c562cba093c01b17aa18ac5dc4035806a048e29c8f75003500d600d8049001a0eb43d987a2801b003401a853922fe1e8201ac00d006a2e6a006c03500360034229845508b2049c7ad8751173d003601a84f3001a1ca43a18123027212a2091c53922fe14e400687290e0a006c7ba838d14b61ee2006c01b09ea13c42798a53086e0d54006850b06fe1c243a281230732074a093c01b1e5e2c7a01ac4f509e213cc01a84570722049c21b8355000a057a093c4f509e61ca439687050dfa0ddc1bc8503235100d600d803508be116c595875117a900d601a8a530243053c00d40358e521c1405d8bd6803705340938121003606f40b0814d024e00d427a84f109e6115c1c88137086e0d540afc00d0a0e0fc41bc4137824e06f40b083910036115c0a6803509ea13cc394872d0e0a1bf48b38376803706f40b0813702ca057c0cb801b024e2c9c5e78465018a2f420dec13702ca057c27b83f712122c0c2cd83ab0a29065e25a8b1b0cc90586093814d07ca2eca00dc127029a006c0b040c98e560322012c5ed00490596093814d02c30f341f28bbe829700443c5401b8036057a072c5670caa052a00dc01b0ff2049c0a683e5029a049c01a8bd316fa2f6c5f180c908ae3e8c162401b826e065c7a485bb2312006c072815f02ca004c0b0842712120ef42d78511083a419a0b0c7f909ea13cc0b08f79158505863fc84f109e60fec1fb8b1d159e12f4406415f824e05341f283e317bd039627a84f109e611f423b90ff1ef22b642138ace80373d2409b8127029a0e340b0801b08ee3de40de80e48037058401f91890b7646940af8331003505862dd819708fa00fc0b24137829a049c1f287a8824f049c29c8b4f026d052e3298326824f05341838ba7029a04dc09387bb071a02cc5c88ba307322e6a059c3f700ba02ca09cc399174504de0a6820b042e0cdc1b5814b026e13d4278862f085a400c5d3836d15b615ec56e4137963e18bc21684f509e204dc4a88953174e0f9c2bd8b9f09ba255209bc4f5027204dc04a8b9f1716232c3218b6d119d056e1508b4482970dac10b814d029613d42798427129e0254463414b86d6085c27a84f109e6052c21384df15b1052e1b58337042e082c0b084270296056a1b6c4df1bc90dae19b814d060e00441058337163e05345cd836d09e20e2c04a894706d625121c5c4f1117e0dac45d436d89e2136c4a38095117d0dae22c8b99096a0e2a19bca51042d0c0e54e8ba8842f082c0a687bb0606053410b87b6860704bc3d08a9d0f460db43d283d30f51085e1f387a88417085c0a6833706d6082c27a84f1158a137c4a180951171082e105830307ee0e2e0938ba686d705341058303029a0c1e1838b9e866f05341d5820a860f0f9c5d34303874e0a02105c20b04473d6c5c842179eb61eea105cf5b174e2e8c52d86830eb61c3435d85430a5a082c5a2822318be0764555420b9746467c04d414d84162bbc0a68f5b15f106be2818db70e8105360d78b05029a0e7c585414d960a13c42798b0b0a5e085c3a087450e4e1bf40a68b0108ae0d8c0028436829b082c0a68aee842f082c5778b0509e612a422b8b01029b16e455b814c819316c4064843a8417082c583821715f20f84586420b842e2be401c820b08a611c45808b0514a61cb437e8b0b058b0e7c2978362842f14e48bf87aa8417085c58384f3160a118c1058af900722c2c120c52f073e45d41b1414d829a2bf210bc7ab042e435457c4217842e1194582421784162be401c821715f6090458640c58726031480a42418a660f2c57e8241071a0d8c0628b0a848313d42788b0507222b0456484b5097a44846448acc842f2be43d583fd161a0f2c57e861d07ee153458184f70879082e86a87aa83ff016402b830683a70ccc59941af961a0f8458340ed810a020c07640e789ea13cc1c884a90e821d1434186fd01cd05665de83cb17c505565ed83cb1771054e0088ab2829f0ccc595414d87962c32093c3d307ca2e52091c4f3095104861f28bda81db2d9403e8b9481cf46a41bc40e587c62f541c88bae81ab005c2f440c59f1a296a05dc39314b502ce58184f70a29026e29680511ac502262d08570804b3f3483c867d21f612e441b40199ab60f946b340118022026c485867d0ca6291457a8427003202241de90030f91006604d812709be242c32984c3148a004457a84270cfa006440684d505d2009406a85211f4e154204dc09b002202cc07f80bb0cb213f427d8655058902ee00880b30c5e031405d80890775031605980ff0be2126c00c8002817702cc07f80190176026c19680111fa2031407287d700d6039c86980be81cb02cc04d80ed01c90316059809b08a60314072c1551fde31fc27e40c5802202cc07f80190176026c19687d700d6039c27d80e50189039e16283ab043217b436340c582ae1cfa059c09b00223f4480180c509d2055405940c5a1f6031480182f0818b02ec04d90fb002213ec2139003071a04d400b80e701da1b440358071075a1fdc507848110de114411580db0a560314603838b053222bc71c83cf1c61039e00880191fa202fa04dc01100ea0044038912b01ce0ccc05d809b045d)) (q (ReplayFast.packedGroup 6 0x39cc7018ef703c215ac08d8dd287433e3c040807f040e1d5c2cf8163038e054c73483a10ba20ccc1934379840e075c7a583c50ba239aa0b1cf8f02c60de4259416381463e3c259807f0102134415f91590796058a1f1c15308ca0c9a1edc4710ad1058e103816287970afc7c783db096601fc04084d107950f6e7c7807f0102134415f8ab322b20f6a1e5c38d0146081c559803d064e000c06181d70b42174473483cb1cb10f6e148829f16863fa48f74163871a000c1ed8291053e075467f8ccb01d221fc2dd845302c50f6e1c681991cce054c1938465189203a21e7c7ff145d0f361f988a8877b08c42d783d08777173449243a793aa054a019c3a7007600cc62d43a7924635e21d1c23104c502363a3802d011a102a1c9d0030e9500c6287851b0bd615fa017c773030200042fe83bd005e0e341d683a917e60f34018839300662fdc5fe8bf117fe208424283ce872700041d183a707760e4c242852d079f167c2a18b35056500c61e683bd0ee6060401783a9075a2fcc2fe803700620e8c1d383bb0726208424284590b3e15721e6d261006e1c02017c773030200bc54d43bd8ee6060401787b2877730640188ca4874f327c0188c108747328c0188c168727302c0188c9a83032bfc6048031193102360468180871716342c5884082c319d40b08192870b19a45ee8632851b15ec335838b051a169c32583848717193c326888d05e50e167df863086ff1214227437b80862a6c1bcd13b075a11e427d41a5834a013a149c00b199a0a7c1498d4c86ef02dc47441a580ea069210bc0d10b72085a1b9c6c901dd0db607e89da86d701ac038880e812f025404b882a86d3230c56a827515290d560a987e5140e0e847324337838e098a0a9c68902a639848bf8043203239fc8698e9107be0f1461f856d1ced054e748835f07963be40a98e7685db2744204845c85af021408141eb83d63492072c4db01c90b4e0f387e6801b0ffc00641c987be0bb202ac75905ae0b4a029c0530a8e072402a40dd802a03743c3880f06710cc601e804104690c260eb853106110b4e42b88b505a6225a193c331066e333c2938337064e333a19bccdd07ca2fac01e83310796334404290bd1566280c0dc433186622fac66c83e719b90cc666c8331199e0f8466e4331a21a0c9e19383ad19a50c9e1988beb064e333c66e83db16b63362198c3df19b90c9e1eb8cdc860f07441b9430380ea098a17bc3612489098e4ae906304c509a605686930a39090e30480490b8e17343ee41bf837e0142120c63b0c7e10f2111c243106d085e02589ef200603c2105c01701fe3f34089805d09661b320ffc5970e6d074e1b8870f074506f60c38b3a835f19ec2d491f9032f004415f4165896601f20b0c65b0bda0e220afcc0917de0a64615415b8d7e284a0acc123236105563218178829f2d0c665414d981a356a0a5d0030145051e1fd8c4c82733ed421a4137983a4a32097c12f11ea0c644c2412f864223ca093ccfb19fe0f9c5f741238c86190427e412189fe2fda076c0170f9d039e11b82690fb9032608587ac818b20f43224005800a1a2a05dc0050d590126320863d087901162e083350bea258c166895e806b32042d08c82801b125c1c24005801a00145cd85390069006e2fd89ca801b006c002800d175a1e8417b8154806b0014006801b175a1e840228b9a800b00d400287b8806b006c02482f701760016002803508ca00e427982408177056401a40498092003401a839f176101260068005006a119401c84f309521d1437e83630a662eca01ac005001a006c01a8b910a7201247ba86db071a11d41814035800a006c01a87bb007a244405280bb0e2a1aec0628b451f8a09b45c5829d170103160e38037231a2e8a05dc01b01da01f60088f8e806b001400d853900920114091838d153a24043d14005801a006c0028035025e2c7c5908539008b0e9c7ba4035800a00d400d8017008a01f40a3859b0fbd01f6002801b1f06011600d807f010a020440684d51e922d2c0228b5b01da2e640648b70808b13d427884f309822b6446d912115d209d45564035801a088a002c01b000a16e401a84771fca01f400d804508ee005c068814b005901f603f808109a900d6599801b000a00d422980110ed900d61cf852f025e003459083ab09e612a401a874516221d7c1368a3b16320dec58a400589e213cc09c8b2708ae2ccc1cf807d095200141b48740806b13cc01a407d89e6115c25484f109e61d043a287270dfa0d542838362806b45d43df400d8036003403e81d2801b00d4062839100fa13cc05d87090e8a003409781110f6217fc255400d80fa003400d80e706662c9a073c035018a0e4405d86830df21c243a2807d09e6039c22984770f7e129c58885ff04da2c62073c03501761a0c3ad8543018a01f4073812102722c642ff81db1fad048600d826d06662c42073c01b006a02ec341875b0df2150c062839100fa1efc230812101ce1b7c08881370796006c5ef8f85166d04862ff81d91fad039e03e801b06662c62062c12100fb00d4006807d179e1e845eb80c508a6119c09383cb17b501f601a84f509e60e4423284a9035e039a01ac035001a006c5cc87bb17462e6c1cc8a5b0e0e1c4c076814d08e23e143158b1f172a01f45b28a030bee056c5c5414d806a2e7c01a8b9b1746) (ReplayFast.packedGroup 6 0x252441a8275126510963238d66883b0a7c1488cca881b07b4468440b885e2e22204c03f0222005c36483fb0c69101e40e80950a3224ca144d15905111016423822e8033006460243ff8206021439a43f38b1e11ba176c2ed064d0fbe47a825910650fae238862a87d302942d1809687cf02fc0fc8aa907ce087412e88d487cf0fac1f384e507d10fae1ff8ae507de0fac30983f287d70ffc57283eb0de21dec33883ef21b62b821ffc2e707de43ec33e871b00ea2b2c5ae852716510fbe1f782e714010fc6045823087df0fbc1f883f380ea2b2a1f8c011002e0e34169c0ff00de051416980d107161ba21f7cae507d61bcc352801112ae235419087d700ea0784170879b14d60fbc573800f1502097410e81ed048d0fbe008895711aa3fcc37284c914122b8a1f5c6710022495c4ab43e9859a29aa1f3c2db15c90126024833885730ae47cb438980ba0e221dfc58900a10ece17389ec86cb0cbc3aa408f86ca2dbc3ea4087810e023c207438b8f16145c07880d100190df629d837c85bf091c32b84fc841b190c2b98c44828b004463a413d8716157a05ac0b5002223ea05ac0b5135e04f404085e3041a26a425088550306266419082db167504f609e89990636477a09ed0fb0cfa02d44d7820d135205140a9849f027a267a0a2d0fb0992266433e80b5135e08344d4885505ca25fc07b813d133e127c0a289b90dca26c404a8119091642220a2c0e3243e1bc4399836108d904f64cc8321041a26a407184c910aa49444d2813d012a26c40a184dd0d3e26e4377921e816b08344d48999028a26e426b8325016a29342f6883708622454165921f0de21bcc07187330d4a11a423583e5028502d64cc808105b60b7c42a8999028a26e410689a909ae0c9490f86f30d4a02d216fc20d01c626a20a2c20d135221543728b891362104404a814505be0204252899f0c5e2694056813d08ca0fa216fc6e5136219e410689a910aa2934071813d134a1224124414590aa025437289b1026a05c45c48ff30cf208344d483e7149a17b434383bf18e60ecc07189a517f2051416f43e78dca26c408c8855012a3fcc264899901020ca633882db211102d604a814281630ca481d80b511d202c407743298b2216543f7420d86f200443a788fb04c60ca44d884db1372098c19489b1041a04d412483e70262110c5a490fb1f8d0f9e42a8095133226e4192913d18a10ca642a899913720c9409a81190492443c34e86e10e9214744d280b90b2e3ed481d81e720b9083609a915901ca26bc42a809513320c94336818321f613f404086570c0e0974251871712ea267c4c481ed00e2083209bc329026e12421e5cf3b1422097445143c3843608c21ddc01123490e2e142838b0cc50c5e11a8b6300223e0a17ac5a103f3029404b415ba0b207bc0ad41bd848a2e84123409784c6025c1708d6d03f227ec04b82630ed227dc0de84a3077506f61318097050627a44358187212e17840fc89fb05b6099c4fe9003057606f20fcc2631012025e131809705ce07e44f489fb0ce2400c4158185012e0b2c15d92570e9e0bd437989f509ba1a9486289f885eb3fcc0fcc1f9012e098c17389fd13d20b2c4e989fb001e00444ec863710560cec88f86ef09fa1d9c798863913f107e604b84c913fa0b2c131801105ce18dc18b89fb13d2299c30a83eb13f1025e4e989e9059a35b44358011105607e44fa82f501be025c33c83c309ba27e4051813d13e63ed49288a3515ee10621e1c01110d635b441581f913ea0bd47f9809781be20ac4f489fd062e135c90f86f30d4a025c0a142f5802220ac6b681f913ea098c3eb807513ee27c424f815283f327a41318283002e1f443a78013004627f4106921f03ce07e437682f513b10eee03a89f080f3060c04a80788743205c48d8eb507863a921bcc01107960de41d088ff099a0eec47c43a187960de426c84cf074226d21e5c37909a623dc26c89ac87430e841ddc82911ea070413a88fa87430de426c8859133a070413a89b88733174c392437989923fca1b3c11300d60dca1aac5e303790c7e636805085a7008c38f41ab909206ac43a42bb86420c7c41542518cea0eea126c2510fd104f620b813c843f10843b241818ee6060210bc53910c1073623b82168323064410f413d899e04f20bdc4051f4d04e61c68c708237073415d40c390262092054d0cd1ea20932040c2650102004447e408190ae266c09a80a512d202044dd8325178621742c680c3016202d40bd80a90cda215c3e58fd11342108403f80ef02260b2c1b340c3a0763d94169898a810304d44cd88571786020406189a7015a1c7427384dd135626cc1f483611fa22682061c857085642042bc408190ae105c89089a680ff18b42ec40598cfe43543628059022611ec27e40798af61dda004cab300123e3c040807f007a1d5c0618e94801301e4004816303323e3c199807f01021d5c594835503ca1f5c482408387c603a203ccf8f010201fc3ab8f8f00fe020c0048163020601d403c8fb7086901e609c842e80130e6403c800914a23e3c040807f0eae046c051833306f20c9a1ccc38d2219002608d80790a62058c0e382bf02a639c41cc854314a23a145aa914f07de002203cc0791f1e01fc04087571cf901e603c811b8752443203cc03d2342028c10381631f1e01e41d08a51038e)))) (q (q (q (ReplayFast.packedGroup 6 0x4fa0b9c115086104fe2dd89db022504ee8d3832f02ee15cc0c7410186d2023c03d82db1782076c05dd003005a10c419380e30e9e24c2047cbc1112210d400b821b011d01ee01f80df11222f0421a87d5020204ec13a860f0cba222c0e780cf027e0da42f2827510da224421a833d24ae1bc437686cf017601ec2c1889d212622e209dc86d06d200fc06f8891086a1f540808275111604ec13c80cf21621e7c0f682a9048a10c40d4925722320d4a09dc88b0faa224421a813b027f20d4801825b03b504ee4368369112210d40c292570de21b3c03d889d081a0d9445f813f118901ee190818500f6152a080c7d506d2037c4488435118229940c381010276038492981dd0de209ec00786cf15ae0a8c801807b08610406460803f112210d40ad80cf216225243cf9046817b00fc4608891178210d405e80cf0f3e073c32f8101216203848238321086104061718100817b2f0421a80bd03660b0a05ec8c1086a224409d80e103ba299413d80bd022e03d209dc30f0622063c53f40bd97820b9c53282cd1c2a02f407ac011129102f646080e103ba299416680df030e2f0409a833907662b4430281730dba02f409d407b84f6045c19082cd1782071c21a823706d221b42f2925321c61bc437682b10db21b8407a82af00f60bba0adc27904ea121c532886d06d210d400b8f970642495c07086f103ba0a1c14286d9022e181428d85210a26007406981ff15a20e1c24e411b802e06cc17086bf02b6067204ec2790626045c87b86e70d4a0272070c891178209d40c3843503da018408d843101c2202c532822715a604c420691a71f2e09e456b82cd0cda0d3437886d9214612545684227823610c40708891178209d40c38435002e0464113818f065e2b5c3368615114a24c417380b0844f046c218811904ea2f04448843503da03844058a6521262b1c0568061030e09e4166821f82e6059e3438ad0823709d421a889121262b1c19682a92392200c31383c115a610bc10f922881c321b41b48435112207b40308bc104ea0b6c92b86f10dde1b643b380e120b2299408d8ad70c420cbc62b836482370b6c31c8ad3081a09e443f90a315a10386436836905b6495c378877b0db21b3c09a8891178209d412e8435014a059c1168ad71692024c3538ad3081a09e415382a501c20b8453285e523960d4c17980f50235086e1708bc0800b1b6400241ffa14a3ed40d481e710ce0d4a016c2e700590776538827514fd067621a802d05ce005c0f281b707b100b680181ff112210d4016821b033a077402781d10d7e429404f842f12d9086e801802d03fe224421a81671072086c113910d200619e40b884f90e9e322c434908b1f4e0e82113d003085e3ed40b882290daa1bda10dc02d03fe2244170874f046a190c847864107a20f741de83f908960e52016c1ff112210d400b802d043609dc621822684ef400c00b9159007a1f8c0e7422784ee0f220adc19d033e06cc0ad421b8faa023e0d9876b01fa1afc0cf82c6805b07fc21a908f005a023c3ea842f20b21dac2fb821a805b423c0ff89312006224421a8017044e09dc8ac914500de073c0168597085e0ffa13bc735083210bc05984dd0e61089e1e491591e5a413417683d506162bcc225842e83ff10d44e3835683bf29540078a9483b7222c461889d001e23120d8c7751b2506b66d28c1507ca35fa0d1c5550ab202020a8c2eb244104e62968f6b0e1504ce7ad805281370dec029c5ab06ea054404d80530e7e113c09c81e1060d014e04d80531dc2054462d81ad03460e340308133027208dc72e81ff0ed206c46bc81e504ee01740db823d06963a6c0ed844f00a6018402e81ed0266005c402833883b7058453641b1889e08940d841ad9dc214b477141a38272113c0d18d7903c639740d882251dc637ec0d6837e836306c472e41a3838e08dc7c382770d661a140b785610aca371c29f85fd03663fb472e8075090d054622781a302a2089c1148d791d36044414e4151889e04e40d182cb1dc6078c0a8822e8347113c72e81a3045606c60d88e9a834739746bc81a3053e33d20d1cd791dc239740ed809b052238cc2dd898106ea1dac05a409b8136068c74d8d7903be0a761508cf483bf026c22783170347026c6bc8053089e077c1ee873f0462068c8ab8aaf05fe38cc14c829119ea397430c882283bf026c771813903be0b2c0a8c1e1089e08a46fd8d791dc214b40e380a51b8e0d143588d3d0012054467a41df813635e472e829f066633d204dc13903be3a6c0f1809b1cb9077e09c81b103c639720d8c29d036233d209cc00300a7014c1ac83af0869026e22787bd045608946e38ee31dc2316c0d68dfa80a7014c04d81e300a6026c86691850a1e0ebc09c844c8137026c0ef85ab08a1077e72e81db1dc1026e763823700a60d647708543038e077c6e391330d7a1d6c04d8ee286ff077c6e340539d8e005c0528d790786014c0e380691dc219241ac84551cba116467a87930d9a3b7476d85ff06fd116677080a506ea174222ac0a51dc204441ba85d119e9014e2d58d7900a639740ea845186ea02d2029cd791dc614d411b8ec7014a044467a803708a2014c6e3445187860ebc63643c3a19a0f0c227cee31dc216ac17a443b848a092221bc33902fe00821e5cc630b423192130c3cb141609841e58a788863) (ReplayFast.packedGroup 6 0x440c1644029806a003401380411476005c08985290f8a00a414181d1015500a6020800d022603e401388e9101a135451d87f1009500360208a3b005200c400680770342015c112843a801b0694006404b849e206c0a9400d821628ec08880590bf201a401480110666010400b853b039a45dc0d38f4900c2023c1ee838b00961f440069268811f208c23e91d1031a3f3c066808e80b30014034802902220044199804114760d6405b80591f9e47e40d38f49048e012c1e8864308fa0ce40928a828097044400b804a816f00c401481110216010451d80170582256c13f83bb0b7e02dc217405980d20d6401481110666010451d8017034e208c16f83d100971b240a386348063044401a4029800a0044020853b039a45dc1408029006203c42ee86ab0b6e16d40948b5d086d00c680b80690666005c0184029a02e01a41408333002e00a4018c47d06e60f42014c28122ee00140888333046601640188029076a0082018c04b0022010407880cd1fc6405c8bb853b0222005c02c80290062171c3ae85e91fea0d1c09b81018632098202cc011008203c406680230096405c51d835b00b24294205400d901e111c1868625001a154a070d02503c9031e23b80d1028902ee005801f06f63a946b9839f08ca278a025c04b0775029e0638075014e052c80181550175029e33b814b202208ac053853b0809031e80191450f86005c3978356818b0b6416d80808177031405d81af06b502ee01e801101462acc0b1822b180e19dc00b86db0a72172a04fc5ef05ca458202cd08b0bb23f8c102405587d2399a00fcec306f63a8c02a83e5003e314a02ac37b1d863adc1eb8ea2803f3b0c1f08ec105d602147c2800b0a66007c72a829f00aa35c200fcec307c23b04175808509761a4430c8f8f200617643e4801e80ab3b040428f8500160fac75d8047013e04d41af8055071a031a02ac77f00420012027d179013900d62d5867f006a0164808842d009e16a40f2871d23d22bdc08940358cfe00d488185a922c22e3201ac42d002200d40b280e10cfe440c2d491610b121e1400280bb00a903d603780690c690386216867f0b520ff40704035885a10ac108916b0a9a082a019c53902b1001e2d5809b06be0f747d28c810066081c0808c0f006a0e340038c3b03b231f414f852301ea2fd2003c0350066081c04d835f18fa001c1d740358136320463e839f000900ce0528035012d001e04d8101181e14dc1af80330006071c0f0819b183e320401a86b3073e001a084d08b03210406640809b02020e7c63e4101817a026c1af810111be0012080c09b06be0e34351835881eb1fe463d40e19652001205ec075000902ee4788095079d02c64f58bb48143005c05180a10f690276149809385f60c9c15082971a95023e2dd85c7150501ee5ac90fa803b005c011801d188d00ae2dd836d0225003e5c18d12800b00148318434800b001404787d5001e0da403d8891178210d400b8011086200ac8498153005a1e9c16987d6805b005c3e885df21e100ae00887d514aa29c441c81df04f6045c54b81ff0815003e04e800506d219bc03d808f14aa22a44488bc1086a00b454b800f14e207b4849822d04fa08c4218894d01261a9c548840d1f2e1fd42908288800b004403d802b14e202ec0d4808f14aa240c45484350862060c08b80b104f60012058cbc1112210d405d81b703e208f400b83d900f622a42188183005629c44488bc1086a027454b866b0d1e2f92002c0611f6a1a1c5458a8f015a179c07b8005056900ae04e807b086a22445e090931516160c0f68061017606d40478a551206005c5e5802b00de1a1c0588431101e2a3c49880e3234e179c54b866b09962a4420691a5085e2c4a05dcbc105ce2f0444881e5033e10d400b86bf0bd2100a04eca9300f722445e08435002e01ec04e80bd017607b4030880b11160f3409d88c50646447c37886f30db21a9401582e701621a1c2188931117a431485188bf04f2103205dc09d017a230403d8bc1086a227418880bb00c2202c44583cd0ce61bc436c86050d0e22f205dc09d113a079c047888b079a02ec05ec185002220d205dc27b0622027446080f50ce6231437690030dc20bbc218409d80f62f0421a818704ea02f404e81dd01c2079c2728bc114ca0b3407a80bb15ad03d613d82cd0622042488f40e1813a077413a818700f62f0421a80611f6a202c5638a65015a0b34070894920062b5c88d816681c3299413d8117043d027613a807b11222f0421a81ed01c2202c080407b91222f0421a807b027e06cc04e81ed01c20914123830f02ee417a04ec435178204fc0d9807b04ea061c1b482db03ba0c4492986ed0dc2046c56b809d037a079c82d80f4813b0da416d807b030e09d408d8ad703ba0c4430b8a670992494c37686e1112210d45e0813f036607445b782790f2a02747ce905112922b4c0f3894b0772091a08dc435178204fc08d8890827f01ec13a818706d20b6c5e081c7086a08dc532813f03ba0c4413d800f24a62b5c37886ed200600b436c86e10862444c30282ef02b61b040f380611c3104fe03d8275112210d4070810182760c8c56b407b86d20b6c4368891086a023c080813b118a0c8c03d825b081a10c445f814124ad01ee1b4843517822244047810102762314460807b04fa05ca03dc08f00f6)) (q (ReplayFast.packedGroup 6 0x2a940c1834101ee43ec41b8b59109613742088aa702320084928842d15320f9c0568583214100865468b5d1652008414d82cf008621da073c5cf0b8e173407380ed11ad03f651b843d051607d406a40f186220c8449440598b9a01642e78013107a0b9c46b81b70185007647480f4802b005400e40eb8b9a059a03fc45300fd030e03a802c817b00440b840b180260992057c31d0e2d029e09e8660813f0294184408185ce004a038c07104c60b9c1ab807104c6004417382551ada029404b807503c20014852855508161a0419d801e80e3098c0388081060600b40db83350506027c80186750326196c053830f0406277c0fd828a814f02041418263060600b403881b7013e06d40b08005109601ec010409f81020c0c002834900221a04500867d00f63f3c1c48020810300d40408255014a01c4131874f04d601d4002802d094a06cc1d34081814a025c131808104aa0044340801f0aaa02f2040c011067501c601a8d6c808701d40064031883e0012016c00d03c900a6009804304920ba4014826301fa00b40288031000a01c402d83310222063c058813e806301441c68080805b004c021824905d203f4881802904c603ac0168081059100b6131801300520924053823b1a6a1f242ec822f046a2d1c1808917005a09241a1825d0b5620f43488031132e0044057809e814f029c83a8235049a14ec86340af805a09241a1825d0b56104489087fd13210206198847e805b09240168589122d00b602882491fa20924421800506f244844b78013010225ac3388011013e2f1c062925706521bc40b481290e761b4c4b9402980220924014802d077e41d2016c029005a09641378013144600a416e802d04b209bc12485630cd202bc8908fd10252286400280c30836156c1b883a5030902be0098029049202bc1748141018625dc10a85c500a102be057810700a102be16e8135018500b6124802901e200b4057801311060b7444288750cd2495c378877b0026220c4428669030a04a406140af8052004c44182dd0492098c19788750ce2495c378877b015e061442d80c2826b05040a940af91060b7443a867124ae1bc436c832f10e621c42f2827b055e06a4028402d8052098c12b8135005a0cbc45b402d8052004c1248257026a22d416e830f015e00b433b889b111206ac13d83530dae1b8c8598719072e0142057c013049200a412b88b506720e64890885b1fa222ac2eb80050f4e2cf42c280af0826156c0e941358052095c00988b5026a19a401482dd04ae09242eb81850f021cf439191211fa222ac0028585082612320c2d0db0283128c7e88004826b0924094c9e1122d03c6014882d04ae0fba014c0290022027e47788f504ba20a2038c4290b5500a60148043806a0922014c01300e208ec03f8013010201c411d81350672092417482cb061e448433f8fd1038213f400284c90052027c02185e3094647ec1c287810c9a185439e8723091a268a04fc67f13c23de415c821480e3004c12482e904c60cbc053801301023f4442d874f000a010c4b884a306860dec17b40438ec22142009c0130492004403d804304c601c404f826d1691027e30485c70282173407382330c3209040f781f10c3e221a038c2bf0085017e20a88aa8087098c8fc8fcf0cfa004434b860d0e36017c0f8812901aa03c40ca853b1691004e33d85a90b16161c4e3851f01e2004c01f80110b79004e009912b04c606bc11a82310cf616a42c58587138e28c408782530706313417e8756802744b433d85a904c6271c00985870a3e03c404f8343030a06bc543897111ea038c001804300e2009c002409f813e147c4e381be830b16ac4e3825d224225bc0c2842d0009061612e8185015a10440c38c6712f219ec51885a9059616043a986f30e460fd41b783710d0e25ca0c2c321064623bc8018978805b22dc0088339067600b489088eb04be424c442402d913222dc0088339067606841c688ed033e128c470879b061e17940ce883f030a069448b88eb04e221644b0802d03da42ea0cfc8ed1132067445b819f03421e0c0a9879705d20d5c47541a591b2129459d41a1918a3f44475827100ea21620cfc899033a23b418786f5116e494c0c28011107d067616888ec832331040c881ad04020f9414c8126832330b45fd82991829063e1368178831b0a5465e4189885e107c029417385d63ca2014c4b708261084890884c802f005c014416d802e308a07ac01701e9059e00b83f282b7005c0c44155802e0d9a046c0170119052e00b837681bb005c06e4147802e0daa0a0c017048504fe00b81f28277005c407412b802e311a094c01704a1049600b84c68237005c5f04117802e18d2080c017041d03e600b86cc81e3005c3f740ef802e1fb206bc017025502de00b858e8157005c077408f802e1f4202cc0170c35015e9328a208097054c193850508c60f8c57984490b72398c00a802309be2dcc4ca4041912a10742124031a1be1312014c67b03f9009e682838f07220e7c683400d805209b48fc9183222a00340208031037214ec51d88e90496009c0028137087219f403d85eb076a084c0808020805309b40144031808200c41368fcf001a23a451d89350096004410690fa809709b400681128063010451d80290f3a078c8c2816d021e08ac62e8513179214a406b824905d2) (ReplayFast.packedGroup 6 0x17c0134039816200e4006804480bf108c02f4045808a02fa01cc0790022003403784db0e9a13ec01c8411084e155c042901b0b5e45a41878082810b01bc2ab841102fe020e16e828d02f901e6008800d00de046408480d70306025426c807909b613f427d8667084e020c05781048107406c2d788d10262110c80d836d120e055415b805080f3003402585d880df004405a88f5109200344ce8079130a15ec48e837900de020c26d901b1566323a041c0b5001a267447a88490af624740c180b10cde265c24c880680df003405885fd0bb1018e2fe806280d70a7c005406580ea02d202cc2e11ef2256443c8069020201bc09d880c809f20dc33e80590d0e17b430840458bfa0bc2006c00d022201140068075006101167f98643001a3fcc3a890170062029403582350089011e68f8cff0a46346a006cff30c862e243a790d5001a1d3c5c48ff3009e03ac05c8597002e011c2d6824100ca16940898fed2149013e80182ad009e05e40518082809f05ac7f9400d9712013c3a780170cf2422c2d680910252109c006404f97121d3c86a8b891fe6400c0238083228a45648d18197007a205402740838afa1c440864043808608ca031c55b02e100e601c8a7b020e22d4008893f00f21b9455f4055807e165c05c90a50196018c3f04039826218a4058812f026a430c2068039098a241c0d983068073136c434401980320024035838d014a020c042832705420ab41af848f038e098c0eb85f300aa2abc09180110671006600c81c7001201ac1938039010a0e341568d670a660d8c37d868507ae35846b283ab0b42100200cc009055a0d7c02a801880d7042c035803f010e04ac2a2800906be055420c408780120ccc06a804b06be17640b58418810b0234004815308ae031c74583e5066630f2013c125082e0462012c08516be2acc2bb908302ae010a011c0111691007604080310cfa007462e8025015a003403d8005165221dc14f8026803b008c018801c804719f438d8023004a2d74037807b21f60c6c00880050062044c474814d1f9e47e421b820d010e0a2a012d0fb004a03fc1ed877882e3068c05a416b808e18fc28040218042062202bc02100ad05a601083e6816b008405a416780420bd20b1c02103f1025e010809682c30084879414d8042088a09bc021026d030601080c082970084182414180422cb209fc02112c102fe01080be827b008440d40b1804202c209ac02104a904be0108f34825300842cc412780422882092c021153d046e0108a3c823300844594109804224f2083c021157504160108a788207008455a40fd8042291a07bc021110103d60108a1081e3008448940ed80422812075c021085d035e0108abc81a3008452440b78042290a023c021008e190c26e8a35045e2c6c3904047a006011c05b80d0808f011c8a140d18c8608cc8c140b7921a18fc51a84e10121028611a8070808708bc021837c8133009c43b8299057a275c71d40918a7a042400b89ee811b0f8c004407d8022243a02ed21d156605ca02ac00906be00440b18ab3029901365a4802880130dec01a804d020639946ad81d71cce168402685ab016a079402d805307be30d4077805300aa399c6ad83df186a0b5c2d0800907aa024457884bb146a31a4222850507cd01366ad80a51cca075c73385a1009a0014594805d000607940708b4d0832002403e8099014101362ce8e65071a0eac72c81530a862d442e8875b0ec60c9c34186bb231a00041598483090a2d2c72f4035855a0032018c03109a20ccc088803509f6234c1fd814b009a0f4201ac03f006214a426884af022200d4006833300222bdc23e8c7501a202345c2850107f610642d980b71f9e005c09284ee816f208c630408d8446102c2ec4031806213f4088847d01cd00c606681770222042c199803f0caa195c33e8031011a13dc05b840f0d9210240ad805b0f0a25ec06ac37b079102de01f810b019a195c0888031011a13dc19983f706f60f42046c11b00ba0232018c67d0cf21954199803f006a0044217803111a6001c57b890908fa13bc06b805d00b604141ac8785080d02b65ae854d0c19024e093843308c22e5c6914059906e0eac34340218042418c014402192420d5a00bd0fb0b8e173400b8021009701d40094021906e008431d86430b9a19d4293842f016e10f430c80d50026012c02c88e9081e0edc07a405980d21d44204810c809719d42b791e3076a03aa010c5c70b9a008407686430cbe400c1a8818f080500862e6863b0cea10f406a85ed0bd6186451b86430042171c2e7900300b20aec188832101fa11cc4958919059a13745ac844901e2012a02cc63b0cea10f42f58619146e190c2e385cd015a11cc07b8059012503de2e7863b0c32400c0108675146e173432180ad01fa10f42f585c708e617b42718b5901aa3f94078c16b00b214240788153093e20e403a85490386072c09740f185360a3c6aa8d4f08ae354a073c17502ee05ac08940ad8b9a18ec33a843d01aa28dc32185c72006080c1c081fb09250166021878c804343ec33a90030b9e173402c80e70042190c05684dd099210f406a8619146e2d64078810d076228d41458967059a293c4478a69123e0c54513902e81e300f40fb40ad81e203f415d402180b219d4073843d0bda17ac30c8a370b9e400c456893714b2))) (q (q (ReplayFast.packedGroup 6 0x30e40bd8927023e05a2013c021001200f4003805900320e340528049033233fc02380e91f2e114c172877d1089008e0cc84ad000e02940248037054234f435c86b30dfe1a1401185a1016a05bc0f08dbf1b7a1194162402381763afa010c009032e001c02c8327054200142a7801e801f0ccc004c00703320282003c049033200841af8007001e00a41d68133022200241488f3900c9003e08581110089001e0118197033200840118027009200a41c683ad075200ac58980b503c2001c69281c9001d001e58980490a6200c40038f8707be1acc2e48d02800f14c458980a5009206640038be717f22fc40b78b7b0eb600bc3418217024100c65ff8d1504423422015c299005630bc1008e4c80570a6401b80a5009214c48c686b30d0a00ac2d080b50ba205bc0f08dac805739148a78e3e8053310c010402780f600ca011c02106be002414f804918860eb458980648043008c088802300420e340528049033200ac0748453066601d40388145002600a4066882321160154013402b80460ccc010802b00320a443c740238046065c010819900460e3401584ad014a01240c0819b0d661a1401880e908a6010405a801306f221a462c404180ea0082018c199095a01244578bcd0b4202d40b781e11541008e015802103320064020802305220a7c1f28b4307c22fa41a78cc68057008401580cf0062066459f83028063042c2a2816c805700841c680a50092066401580e908a601440cb812300621762028c021071a0294024802b09da1acc34280e908a6066400c829f024617642fe801300da014402d85651a3a05240f580db01dd016e14f838d014a012407484530d3247c41d5852302ba346c2d0814880a3114c5b380931852270c28685650b420472015c02b032e008400c829f19fe012467e85a100c900ae01080a5009206640c0802b095a066c35886b30d861a0c35e86850062056403a80b5142a01441c68c4f06ea0f2c2d083ab1b9a3b2c39c84ff1bfa20047734051871a3bd47778dcf02de0dd41d58ecd09fe0cfc06c8ee880630b943058609224e170c5578140805700841c680a50092006414f8cff17de14d462f86b30d0a33f402e9140804300840cb803100420444015800500d6014400183e5079d0146010810f033201c4118808b022200ac002803100d60204034815b07c20644321886908e20372018c021000a01c401581110332026400181e1154200c41148061002a08e465a82991bdd00c6010819902220014015807100be08c2015c021033201c40cb8aaf167e449c1708c5c804300c40158049033201040388005004201442d081710186008c044806f0452006c02d406f80460014038819906c205a400680110d5e023a011c3ed001100860cc802b00260014038804100a2030c01182290042006c044805b88820c9c14c8e188047066402080510b42401c00b80130bfa01c40c0809f0a7e008c949402b833200ac0858045808a013c0384045819e00fc1dd80ab0dd6016c02240218026030c034800500423ed40e2406b83321a341cf919680bf066404c815f0f1e22bc1e983df053233cc898805280af066402b405d99fa17fc67c4059853601aa028c199087e17ca027c79307e10126024804f03aa0062027c05100b6071c03b803f00923fa402881c7009e0044891800d03322d2419b404980a201640e3804f0332016c10c823f066e08d401481ed0022012202cc1c7009e06641d1405780ae0a845ce4057831a002a027c1d5009e065c00c404f838e0c7a00ac015009e288c0068057144a016403e84d91379016600a800d144a016443a87910d4a01f404a84d90656050a02cc059043a0054071807c80b3037c00a8875005201f402c8a230cfa01d4173807b0e36058450b808f0fae2d748fc809504120f3a02cc01510ea01f40c18127001a28943358059143e015c04a832b100d016600a80fb142e01f426d80e5143a128c00a800d144a015c26c8f26802b004400a800d00b204fc08a813680b3013c7998014809f00a433e82e706361c6c01a9292802b005400680d0802b013c00880f1064a0054076802900ea03f407b805905b6046c09e8354809f005418d80ec802b00a403a80f7030e001400a80fd05aa179402f8011043a03c490f86ef0ece099c31c84a3016e039408d4015800a18b401482e7002219f441b801500ba0aac19c80a70d51005601482e70556058c7e782cd02a6013c047801523de04b2027d0fb00520b9c10e80e7009e127c08d405f8ede0044078405d90e603d413a8a0a808b0be44ad90b0807309bc13a80b4804f0f441de8283141900760098027000a00740138011029600e405e835f00ba12fc0a88695072202cc78283e518d500e60138011029601bc0b28051204a0d7c1e783e501e6017200ec039004e003400e4039804e01bc0dd8027029601bc01c8051022233f401a8d8118ba016c14c8b6b1c7500e6013814b006a360403781d50011009e0088039001a0114013806f01620304139855711561dc44584027804e046408480d7024a040c04a818304d1011601c804500be00a4213800d017202a47b4880d014a28d40a381e9012d017e0378273084e003401c8013008a24ec03788b5116e155c2bd8c9100de22d42ab88330d2a22c42bd835f01360f1c81187490f1226f2022c4271f1e29842cb8028804f) (ReplayFast.packedGroup 4 0x3e00c801300090006000802b003e0e74007401380221f5c070400b8026006400282e70015004601a8028801700d400c803100d2002c085801100f6013c00b8015005202ac0ca802e801700c400b91f911d2009c0058011032a0052018c0c300d200c2015c39b00550066025801900ea002200cc0350032004403a8197001a0132000c001036100565a48014806308dc0e2402f80c20052015c001114100a60008876804f0d7400a4025800216ca011c0011ac9008611e8014803f00046cf400f800235f2005cf6500290026062801c800f018c0584001801e0dec00381990002007c300838d013a24bc004803d014a012402b802301d2148c005845308c20a544228cc7029e330c1c98b5e803f001c0008009003e443402b401f800e06640008005125e0e7c30040018002031c01f83bb08fa462487f80cf000e002406487930022010c35086ea80030dec00380a5009200841c680090002007c1508cfd1a3a009c07483e102920bac0128d208003001c02c802100320e3405280490046009c2d08001007613b407486b30d0a159409c85fd00fd0006010838d000e016400c8023004e059c0cc80490b4202d403980db01a6078400484ad014a33e46558cf702de1d6c3b186830d7a1aec27f819b19e200041d5818b00a60aac1e2912719e6)) (q (ReplayFast.packedGroup 2 0x400c800505020042006c035001a000400c8067007e0444085804f0bb603e408b801b09d60082006c001022200640164001806a00646218019001a0004002400d801a065c007400d802600641188235001e002c8b18033021e01a4045815b001a0372009c0190462001400891310049003e00780191885) (ReplayFast.packedGroup 1 0x388001003a00e4058800b0012001c00c8005006a000c01182e90022007c85781bb09462142003c0010032001c0024001801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26035 : (runProg 6 (evenMask 217) (s26035,get4 s26035 0) p26035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h26 h38 h68 h72 h76 h88 h90 h96 h102 h108 h112 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26035 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4532 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1072,Z5436,Z1072,Z1072⟩,⟨Z2013,Z6901,Z2013,Z2013⟩,⟨(R Z3093 u58 58),(R Z7459 u118 118),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4810 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1277,Z5690,Z1277,Z1277⟩,⟨(R Z2184 u108 108),(R Z7019 u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3317,Z7669,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z550 79),Z5073,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,Z6079,Z1490,Z1490⟩,⟨(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112),Z7137,(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112)⟩,⟨Z3641,(R Z7780 u118 118),Z3641,Z3641⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z5245,(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1796,Z6455,Z1796,Z1796⟩,⟨Z2806,(R Z7254 u116 116),Z2806,Z2806⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4688,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1092 24),(R Z5461 u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u38 Z2043 38),(R Z6929 u116 116),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z3154 127),(R Z7576 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4843 u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u26 Z1305 26),(R Z5730 u96 96),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2245,(R Z7048 u108 108),Z2245,Z2245⟩,⟨Z3454,Z7693,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z645 79),Z5121,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1512 26),Z6135,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2534 113),(R Z7167 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3684,(R (R Z7830 u116 116) u118 118),Z3684,Z3684⟩⟩,⟨⟨(R Z911 u90 90),Z5275,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1835,(R Z6558 u116 116),Z1835,Z1835⟩,⟨(R u24 Z2872 24),(R (R Z7285 u108 108) u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4768 u72 72),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1171,Z5498,Z1171,Z1171⟩,⟨Z2113,Z6978,Z2113,Z2113⟩,⟨(R u122 Z3216 122),Z7614,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u24 Z373 24),(R Z4865 u72 72),(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1388,Z5761,Z1388,Z1388⟩,⟨(R Z2343 u111 111),Z7099,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3505,(R Z7727 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z695,(R Z5147 u96 96),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6190,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),Z7192,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3725⟩,⟨⟨Z966,(R Z5316 u96 96),Z966,Z966⟩,⟨Z1923,Z6631,Z1923,Z1923⟩,⟨(R u113 Z2955 113),(R Z7350 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4789 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1192 24),(R Z5606 u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2147,Z6997,Z2147,Z2147⟩,⟨(R u127 Z3259 127),(R Z7647 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4893 u72 72),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u76 Z1428 76),Z5840,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2380,Z7119,Z2380,Z2380⟩,⟨Z3589,(R Z7751 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R Z723 u80 80),Z5196,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u38 Z1723 38),Z6298,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2670,Z7231,Z2670,Z2670⟩,Z3799⟩,⟨⟨(R u68 Z1004 68),(R Z5365 u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u38 Z1941 38),(R (R Z6702 u116 116) u118 118),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z3018,(R Z7381 u118 118),Z3018,Z3018⟩,(R Z4326 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4544 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1077 24),Z5442,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2024 u111 111),Z6907,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u122 Z3101 122),Z7470,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4827 u72 72) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1285 u90 90),Z5706,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2210,(R (R Z7028 u108 108) u116 116),Z2210,Z2210⟩,⟨Z3326,Z7674,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z557 79),Z5087,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,(R Z6090 u116 116),Z1496,Z1496⟩,⟨(R u49 Z2514 49),(R Z7143 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3647,(R Z7800 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5255,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1815,(R Z6486 u118 118),Z1815,Z1815⟩,⟨(R u127 Z2837 127),(R Z7262 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4751 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,Z5466,Z1110,Z1110⟩,⟨Z2062,(R Z6944 u118 118),Z2062,Z2062⟩,⟨(R u127 Z3166 127),(R Z7583 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z300,(R (R Z4849 u72 72) u96 96),Z300,Z300⟩,⟨(R (R u26 Z1312 26) u58 58),(R Z5735 u96 96),(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩,⟨(R (R Z2264 u12 12) u48 48),Z7057,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3460,(R Z7700 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z656 79),Z5131,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1518 26),(R Z6150 u108 108),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2540 113),Z7177,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3699,(R (R (R Z7846 u108 108) u116 116) u118 118),Z3699,Z3699⟩⟩,⟨⟨Z917,Z5295,Z917,Z917⟩,⟨(R u68 Z1848 68),Z6579,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7305 u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4773 u72 72) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1179 u88 88),Z5507,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2130,Z6983,Z2130,Z2130⟩,⟨(R u63 Z3233 63),(R Z7627 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4878 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,Z5769,Z1393,Z1393⟩,⟨Z2348,(R Z7104 u116 116),Z2348,Z2348⟩,⟨Z3546,(R Z7736 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z704,Z5154,Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6202,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),(R Z7200 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3733⟩,⟨⟨(R u24 Z971 24),Z5321,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z1929 38),(R Z6642 u116 116),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u122 Z2994 122),Z7356,(R u122 Z2994 122),(R u122 Z2994 122)⟩,Z4242⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R Z4794 u72 72),(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R u24 Z1196 24),Z5633,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2157 u58 58),(R Z7004 u108 108),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u63 Z3265 63),Z7652,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4901 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5854,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u112 Z2387 112),(R Z7123 u108 108),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3596,(R Z7757 u118 118),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z731 15),Z5206,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1761 u102 102),(R Z6338 u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2706 49),Z7238,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3827⟩,⟨⟨Z1046,(R Z5370 u96 96),Z1046,Z1046⟩,⟨(R u38 Z1946 38),Z6888,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u127 Z3045 127),(R Z7392 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4588,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1082,Z5451,Z1082,Z1082⟩,⟨Z2030,Z6911,Z2030,Z2030⟩,⟨(R u63 Z3125 63),(R Z7484 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z244,(R Z4832 u72 72),Z244,Z244⟩,⟨(R u26 Z1290 26),(R Z5712 u96 96),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2230,(R (R Z7034 u116 116) u118 118),Z2230,Z2230⟩,⟨Z3397,(R (R Z7680 u108 108) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z5096,(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨(R u26 Z1501 26),Z6103,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2526 113),(R Z7150 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3656,(R Z7812 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5260 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1820,Z6535,Z1820,Z1820⟩,⟨(R u127 Z2847 127),(R Z7270 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4756 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5482,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2083,(R Z6969 u118 118),Z2083,Z2083⟩,⟨(R Z3199 u58 58),Z7589,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4854 u72 72) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1364,(R Z5741 u96 96),Z1364,Z1364⟩,⟨Z2318,(R Z7065 u116 116),Z2318,Z2318⟩,⟨Z3488,Z7708,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z660 79),Z5137,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,(R Z6158 u116 116),Z1536,Z1536⟩,⟨(R u49 Z2545 49),Z7181,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3706⟩,⟨⟨Z941,Z5304,Z941,Z941⟩,⟨Z1871,(R Z6591 u116 116),Z1871,Z1871⟩,⟨(R u49 Z2932 49),Z7334,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨Z88,(R Z4778 u72 72),Z88,Z88⟩,⟨(R u24 Z1184 24),Z5593,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2135,Z6988,Z2135,Z2135⟩,⟨(R u63 Z3247 63),Z7635,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4883 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1398 26),Z5776,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2358,Z7110,Z2358,Z2358⟩,⟨Z3569,Z7742,Z3569,Z3569⟩⟩,⟨⟨Z714,Z5167,Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6222 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),Z7218,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3741⟩,⟨⟨(R u24 Z977 24),(R Z5341 u96 96),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z1933 38),(R Z6663 u116 116),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u122 Z3005 122),(R Z7367 u116 116),(R u122 Z3005 122),(R u122 Z3005 122)⟩,(R Z4270 u96 96)⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R Z4800 u72 72),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R u24 Z1200 24),(R Z5653 u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u122 Z2168 122),Z7010,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u63 Z3271 63),(R Z7658 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z510 u90 90),Z5060,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1469,Z6034,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7128,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3616,(R Z7763 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z737 15),Z5215,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1770,Z6411,Z1770,Z1770⟩,⟨(R u113 Z2739 113),(R Z7245 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3831⟩,⟨⟨Z1053,Z5379,Z1053,Z1053⟩,⟨Z1999,Z6892,Z1999,Z1999⟩,⟨(R u127 Z3056 127),Z7427,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4652,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1088 24),(R Z5456 u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2036,(R Z6915 u118 118),Z2036,Z2036⟩,⟨(R u63 Z3140 63),Z7569,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z281,(R Z4837 u72 72),Z281,Z281⟩,⟨(R u26 Z1296 26),(R Z5725 u96 96),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2238 u108 108) u111 111),Z7043,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3417,Z7689,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z622 15),Z5115,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1506 26),Z6123,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2530 113),(R Z7160 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3677,(R (R Z7824 u108 108) u116 116),Z3677,Z3677⟩⟩,⟨⟨Z864,(R Z5265 u96 96),Z864,Z864⟩,⟨Z1826,Z6547,Z1826,Z1826⟩,⟨Z2855,(R Z7278 u108 108),Z2855,Z2855⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4762 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1130 24),Z5491,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2108,Z6974,Z2108,Z2108⟩,⟨(R Z3203 u58 58),Z7593,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4860 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1371,(R Z5746 u96 96),Z1371,Z1371⟩,⟨Z2328,(R Z7077 u108 108),Z2328,Z2328⟩,⟨Z3495,(R Z7716 u118 118),Z3495,Z3495⟩⟩,⟨⟨Z689,(R Z5142 u96 96),Z689,Z689⟩,⟨(R (R Z1549 u90 90) u96 96),Z6170,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z7185 u116 116),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3718⟩,⟨⟨Z951,Z5311,Z951,Z951⟩,⟨(R Z1918 u102 102),(R Z6611 u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z7340 u116 116),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4783 u72 72),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z1188 24),(R Z5601 u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2140,Z6993,Z2140,Z2140⟩,⟨(R u127 Z3252 127),Z7643,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4888 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1405 26),Z5823,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u38 Z2368 38),Z7114,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3575,(R Z7746 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R Z718 u80 80),Z5178,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6254,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2666,Z7227,Z2666,Z2666⟩,Z3767⟩,⟨⟨Z985,Z5360,Z985,Z985⟩,⟨(R u38 Z1937 38),(R (R Z6682 u108 108) u118 118),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u122 (R Z3014 u90 90) 122),Z7377,(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩,Z4302⟩⟩,⟨⟨⟨Z194,(R Z4805 u72 72),Z194,Z194⟩,⟨Z1235,(R Z5660 u96 96),Z1235,Z1235⟩,⟨(R u122 Z2179 122),(R Z7014 u118 118),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7663,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5068,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1479,Z6063,Z1479,Z1479⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),(R Z7132 u108 108),(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨Z3632,(R Z7771 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z749 79),Z5221,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1787,(R Z6438 u116 116),Z1787,Z1787⟩,⟨(R Z2750 u118 118),Z7250,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3859⟩,⟨⟨Z1063,Z5409,Z1063,Z1063⟩,⟨Z2006,(R Z6896 u108 108),Z2006,Z2006⟩,⟨(R u127 Z3063 127),Z7445,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4515 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4536 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1074,Z5437,Z1074,Z1074⟩,⟨Z2015,Z6902,Z2015,Z2015⟩,⟨(R Z3094 u58 58),Z7461,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4811 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1280,Z5693,Z1280,Z1280⟩,⟨Z2189,(R Z7020 u118 118),Z2189,Z2189⟩,⟨Z3318,(R Z7670 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z551 79),Z5076,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,(R Z6082 u108 108),Z1491,Z1491⟩,⟨(R u49 Z2509 49),Z7138,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3642,(R (R Z7788 u108 108) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z760 15),Z5246,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1812,Z6467,Z1812,Z1812⟩,⟨(R u63 Z2814 63),(R Z7255 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4692,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R Z5462 u96 96),Z1095,Z1095⟩,⟨(R u38 Z2046 38),(R Z6930 u118 118),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3162 127),Z7578,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4846 u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u26 Z1309 26),(R Z5731 u96 96),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2250,(R Z7050 u116 116),Z2250,Z2250⟩,⟨Z3455,(R Z7694 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z646 79),Z5125,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1513 26),Z6139,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2536 113),(R Z7168 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3686,(R (R Z7835 u108 108) u118 118),Z3686,Z3686⟩⟩,⟨⟨Z913,Z5287,Z913,Z913⟩,⟨Z1839,(R Z6559 u116 116),Z1839,Z1839⟩,⟨(R u24 Z2875 24),(R Z7287 u116 116),(R u24 Z2875 24),(R u24 Z2875 24)⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4769 u72 72),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1174,Z5500,Z1174,Z1174⟩,⟨Z2115,(R Z6979 u116 116),Z2115,Z2115⟩,⟨(R u122 Z3222 122),(R Z7615 u116 116),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R Z375 u4 4),(R Z4866 u72 72),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1389,Z5762,Z1389,Z1389⟩,⟨(R Z2344 u111 111),Z7101,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3517,(R (R Z7730 u116 116) u118 118),Z3517,Z3517⟩⟩,⟨⟨Z696,Z5149,Z696,Z696⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6194,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),Z7195,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3726⟩,⟨⟨Z967,Z5317,Z967,Z967⟩,⟨(R u38 Z1925 38),(R Z6634 u108 108),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2956 113),Z7353,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4180⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4791 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1193 24),(R Z5607 u96 96),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2149,(R Z6998 u116 116),Z2149,Z2149⟩,⟨(R u127 Z3261 127),Z7648,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4895 u72 72),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1429,Z5844,Z1429,Z1429⟩,⟨Z2381,Z7120,Z2381,Z2381⟩,⟨Z3591,(R Z7752 u118 118),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z726 15),(R Z5197 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1736,Z6310,Z1736,Z1736⟩,⟨Z2671,(R Z7233 u108 108),Z2671,Z2671⟩,Z3800⟩,⟨⟨(R u68 Z1010 68),(R Z5366 u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u38 Z1942 38),(R (R Z6703 u116 116) u118 118),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z3024 63),(R Z7386 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4328 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4552 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1078 24),(R Z5443 u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2027 u111 111),Z6908,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u122 Z3110 122),(R Z7471 u116 116),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4828 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1286 u90 90),(R Z5709 u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2212,(R (R Z7029 u108 108) u118 118),Z2212,Z2212⟩,⟨Z3345,(R Z7676 u118 118),Z3345,Z3345⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z5089,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1497,(R Z6091 u116 116),Z1497,Z1497⟩,⟨(R u49 Z2515 49),Z7146,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3649,(R Z7801 u118 118),Z3649,Z3649⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5256,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,Z6495,Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R Z7263 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4752 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,Z5470,Z1119,Z1119⟩,⟨(R u112 Z2064 112),Z6961,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3175,(R Z7585 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4851 u72 72) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,(R Z5736 u96 96),Z1341,Z1341⟩,⟨(R (R Z2267 u12 12) u48 48),Z7058,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3463,(R Z7702 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z657 79),Z5132,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1519 26),(R Z6151 u108 108),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2541,Z7178,Z2541,Z2541⟩,⟨Z3701,(R (R Z7849 u116 116) u118 118),Z3701,Z3701⟩⟩,⟨⟨Z922,Z5296,Z922,Z922⟩,⟨(R u68 Z1851 68),(R Z6582 u108 108),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z7322,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,(R (R Z4008 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4774 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1180 u88 88),Z5508,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2131,Z6984,Z2131,Z2131⟩,⟨(R u63 Z3237 63),(R Z7628 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4880 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5771,Z1394,Z1394⟩,⟨Z2355,(R Z7105 u118 118),Z2355,Z2355⟩,⟨Z3547,(R Z7738 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z705,Z5155,Z705,Z705⟩,⟨(R u24 Z1617 24),Z6210,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2633 113),Z7215,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3735⟩,⟨⟨Z972,Z5324,Z972,Z972⟩,⟨(R u38 Z1930 38),(R Z6643 u116 116),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u122 Z2997 122),Z7358,(R u122 Z2997 122),(R u122 Z2997 122)⟩,Z4246⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),(R Z4796 u72 72),(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R u24 Z1197 24),Z5635,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2161 u58 58),(R Z7006 u116 116),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u63 Z3266 63),Z7653,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4902 u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1447,Z5867,Z1447,Z1447⟩,⟨(R u112 Z2390 112),Z7124,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3613,(R Z7759 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z732 15),(R Z5211 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1762,Z6406,Z1762,Z1762⟩,⟨(R u49 Z2707 49),Z7240,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3828⟩,⟨⟨Z1048,(R Z5371 u96 96),Z1048,Z1048⟩,⟨(R u38 Z1948 38),Z6889,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z3049 127),(R Z7393 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4628,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1083,Z5452,Z1083,Z1083⟩,⟨(R u38 Z2031 38),(R Z6912 u108 108),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u63 Z3126 63),(R (R Z7486 u116 116) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z247,(R Z4833 u72 72),Z247,Z247⟩,⟨(R u26 Z1291 26),(R Z5714 u96 96),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2235,Z7037,Z2235,Z2235⟩,⟨Z3399,(R Z7683 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z5099,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1503,Z6106,Z1503,Z1503⟩,⟨(R u113 Z2527 113),(R Z7155 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3665,(R Z7813 u118 118),Z3665,Z3665⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5261 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1821,Z6538,Z1821,Z1821⟩,⟨(R u127 Z2849 127),(R Z7273 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4757 u72 72) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5486,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2084,Z6971,Z2084,Z2084⟩,⟨(R Z3200 u58 58),Z7590,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4856 u72 72) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1366,(R Z5742 u96 96),Z1366,Z1366⟩,⟨Z2319,Z7071,Z2319,Z2319⟩,⟨Z3489,(R Z7709 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z669,(R Z5138 u96 96),Z669,Z669⟩,⟨Z1546,(R Z6159 u116 116),Z1546,Z1546⟩,⟨(R u49 Z2547 49),Z7182,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3710⟩,⟨⟨Z948,Z5305,Z948,Z948⟩,⟨(R u38 Z1873 38),(R Z6595 u118 118),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2935 u58 58),Z7335,(R Z2935 u58 58),(R Z2935 u58 58)⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4779 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1185 24),Z5596,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2136,(R Z6989 u116 116),Z2136,Z2136⟩,⟨(R u127 Z3248 127),(R Z7638 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4884 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1399,Z5780,Z1399,Z1399⟩,⟨(R u38 Z2365 38),Z7111,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3570,(R Z7743 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z715,Z5169,Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6226 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2645 u116 116),Z7221,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3756⟩,⟨⟨Z979,Z5349,Z979,Z979⟩,⟨(R u38 Z1934 38),(R Z6667 u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u122 Z3008 122),Z7370,(R u122 Z3008 122),(R u122 Z3008 122)⟩,(R Z4272 u96 96)⟩⟩,⟨⟨⟨(R u68 Z183 68),(R Z4801 u72 72),(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u24 Z1201 24),(R Z5655 u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2169,(R Z7011 u108 108),Z2169,Z2169⟩,⟨(R u63 Z3273 63),Z7660,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z512,Z5061,Z512,Z512⟩,⟨Z1470,Z6038,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7129,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3618,(R Z7764 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z741 15),Z5216,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1771,Z6414,Z1771,Z1771⟩,⟨(R u113 Z2743 113),(R Z7246 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3841⟩,⟨⟨Z1057,Z5394,Z1057,Z1057⟩,⟨Z2001,Z6893,Z2001,Z2001⟩,⟨(R u127 Z3057 127),Z7434,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1089 24),(R Z5457 u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2037,Z6920,Z2037,Z2037⟩,⟨(R u127 Z3151 127),Z7572,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z290,(R (R Z4838 u72 72) u96 96),Z290,Z290⟩,⟨(R u26 Z1299 26),(R Z5726 u96 96),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R (R Z2240 u108 108) u111 111),Z7044,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3418,Z7690,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z630 15),(R Z5116 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u26 Z1507 26),Z6126,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2531 113),(R Z7161 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3680,(R (R Z7825 u108 108) u118 118),Z3680,Z3680⟩⟩,⟨⟨Z887,(R Z5266 u96 96),Z887,Z887⟩,⟨Z1829,(R Z6551 u108 108),Z1829,Z1829⟩,⟨Z2859,(R Z7280 u116 116),Z2859,Z2859⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4765 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1136 24),Z5492,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2109,Z6975,Z2109,Z2109⟩,⟨(R u122 Z3209 122),(R Z7594 u116 116),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4861 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1375,(R Z5750 u96 96),Z1375,Z1375⟩,⟨Z2329,(R Z7080 u118 118),Z2329,Z2329⟩,⟨Z3496,(R Z7720 u116 116),Z3496,Z3496⟩⟩,⟨⟨Z692,(R Z5143 u96 96),Z692,Z692⟩,⟨(R (R Z1552 u90 90) u96 96),Z6174,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z7186 u118 118),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3719⟩,⟨⟨Z952,Z5312,Z952,Z952⟩,⟨(R Z1919 u102 102),(R Z6618 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z7341 u118 118),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,Z4152⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4784 u72 72),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u24 Z1189 24),(R Z5602 u96 96),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2141,Z6994,Z2141,Z2141⟩,⟨(R u127 Z3253 127),Z7644,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4889 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1407 26),Z5829,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u112 Z2375 112),(R Z7115 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3577,Z7748,Z3577,Z3577⟩⟩,⟨⟨(R Z719 u80 80),Z5191,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6262,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2667,Z7228,Z2667,Z2667⟩,Z3793⟩,⟨⟨(R u24 Z988 24),Z5361,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z1938 38),(R (R Z6683 u108 108) u118 118),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u122 (R Z3015 u90 90) 122),(R Z7378 u108 108),(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4806 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1236 26),(R Z5661 u96 96),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2180,Z7016,Z2180,Z2180⟩,⟨(R u127 Z3295 127),(R Z7664 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5070,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1480,Z6067,Z1480,Z1480⟩,⟨(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112),Z7133,(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112)⟩,⟨Z3633,(R Z7774 u118 118),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z751 79),(R Z5236 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1788,(R Z6442 u118 118),Z1788,Z1788⟩,⟨(R u38 Z2767 38),Z7251,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3860⟩,⟨⟨Z1064,Z5415,Z1064,Z1064⟩,⟨Z2007,Z6897,Z2007,Z2007⟩,⟨Z3068,Z7446,Z3068,Z3068⟩,(R Z4516 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4542 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1075,Z5440,Z1075,Z1075⟩,⟨Z2016,Z6905,Z2016,Z2016⟩,⟨Z3096,(R Z7466 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z227 65),(R Z4812 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1282 u90 90),Z5699,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2191,(R Z7025 u118 118),Z2191,Z2191⟩,⟨Z3320,(R Z7671 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z555 79),(R Z5077 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,(R Z6083 u108 108),Z1494,Z1494⟩,⟨(R u49 Z2510 49),(R Z7140 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3644,(R (R Z7794 u116 116) u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z761 15),(R Z5247 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1813,(R Z6474 u108 108),Z1813,Z1813⟩,⟨(R u63 Z2826 63),Z7257,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,(R Z5463 u96 96),Z1107,Z1107⟩,⟨Z2049,Z6936,Z2049,Z2049⟩,⟨(R u127 Z3163 127),Z7579,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4847 u72 72),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R u26 Z1310 26) u58 58),(R Z5732 u96 96),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2256,(R Z7051 u118 118),Z2256,Z2256⟩,⟨Z3456,(R Z7695 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z647 79),(R Z5127 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,Z6143,Z1516,Z1516⟩,⟨(R u113 Z2537 113),(R (R Z7170 u116 116) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3688,(R (R Z7840 u116 116) u118 118),Z3688,Z3688⟩⟩,⟨⟨(R Z914 u90 90),Z5289,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1843 u4 4),(R Z6562 u118 118),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u24 Z2878 24),(R Z7288 u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4771 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1176 u88 88),Z5502,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2116,(R Z6980 u118 118),Z2116,Z2116⟩,⟨(R Z3227 u118 118),(R Z7616 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z406,(R Z4867 u72 72),Z406,Z406⟩,⟨Z1390,Z5763,Z1390,Z1390⟩,⟨(R Z2345 u111 111),(R Z7102 u108 108),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3519,Z7733,Z3519,Z3519⟩⟩,⟨⟨Z697,Z5150,Z697,Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6195,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R Z7197 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3729⟩,⟨⟨Z969,Z5319,Z969,Z969⟩,⟨(R u38 Z1927 38),(R Z6635 u108 108),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2958 113),Z7354,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4792 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1194 24),Z5614,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2151,(R Z6999 u118 118),Z2151,Z2151⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7649 u116 116),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4896 u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1430 76),Z5850,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2384,Z7121,Z2384,Z2384⟩,⟨Z3593,Z7755,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z727 15),Z5198,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1759 u102 102),Z6311,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2672,(R Z7235 u116 116),Z2672,Z2672⟩,Z3813⟩,⟨⟨(R (R Z1018 u88 88) u116 116),(R Z5367 u96 96),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u38 Z1943 38),Z6884,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z3025 63),(R (R Z7389 u108 108) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4329⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4558,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1079 24),Z5444,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2028 u111 111),Z6909,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7472 u118 118),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4830 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,(R Z5710 u96 96),Z1287,Z1287⟩,⟨Z2214,(R Z7031 u116 116),Z2214,Z2214⟩,⟨Z3392,(R Z7678 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u76 Z594 76),Z5090,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1499,(R Z6095 u118 118),Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z7148,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3651,(R Z7806 u118 118),Z3651,Z3651⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5257,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1818,(R Z6514 u108 108),Z1818,Z1818⟩,⟨(R u127 Z2841 127),Z7268,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4753 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1123 u88 88),Z5471,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u112 Z2073 112),Z6967,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3177,(R Z7586 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4852 u72 72) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,(R Z5738 u96 96),Z1343,Z1343⟩,⟨Z2295,Z7061,Z2295,Z2295⟩,⟨Z3465,Z7705,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z658 79),Z5135,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1534,Z6154,Z1534,Z1534⟩,⟨(R u49 Z2542 49),Z7179,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3703⟩,⟨⟨Z939,Z5297,Z939,Z939⟩,⟨(R u68 Z1857 68),(R Z6583 u108 108),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7323,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R Z4010 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4776 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1181,(R Z5587 u96 96),Z1181,Z1181⟩,⟨Z2133,Z6985,Z2133,Z2133⟩,⟨(R u63 Z3238 63),(R (R Z7630 u116 116) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4881 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1395 26),Z5773,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u38 Z2356 38),Z7107,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3563,(R Z7739 u118 118),Z3563,Z3563⟩⟩,⟨⟨Z706,Z5156,Z706,Z706⟩,⟨Z1629,(R Z6214 u108 108),Z1629,Z1629⟩,⟨(R u113 Z2634 113),Z7216,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3738⟩,⟨⟨Z974,Z5325,Z974,Z974⟩,⟨(R u38 Z1931 38),(R Z6647 u118 118),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u122 Z3002 122),(R Z7359 u116 116),(R u122 Z3002 122),(R u122 Z3002 122)⟩,Z4252⟩⟩,⟨⟨⟨(R u68 Z177 68),(R Z4797 u72 72),(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u24 Z1198 24),Z5650,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2162 u58 58),(R Z7007 u118 118),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u63 Z3268 63),(R Z7655 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4903 u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1452,Z6030,Z1452,Z1452⟩,⟨Z2393,(R Z7125 u116 116),Z2393,Z2393⟩,⟨Z3614,(R (R Z7760 u108 108) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z734 15),Z5212,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1763 u102 102),Z6407,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2719 49),Z7241,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3829⟩,⟨⟨Z1051,(R Z5372 u96 96),Z1051,Z1051⟩,⟨Z1977,Z6890,Z1977,Z1977⟩,⟨(R u127 Z3050 127),(R (R Z7395 u116 116) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4638,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1086,Z5453,Z1086,Z1086⟩,⟨(R u38 Z2033 38),Z6913,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z3127 63),Z7567,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4835 u72 72),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u26 Z1293 26),(R Z5715 u96 96),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R Z2236 u108 108) u111 111),Z7040,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3412,(R (R Z7685 u116 116) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z618,Z5100,Z618,Z618⟩,⟨Z1504,Z6107,Z1504,Z1504⟩,⟨(R u113 Z2528 113),(R Z7156 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3670,(R (R Z7815 u116 116) u118 118),Z3670,Z3670⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5262 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1823,Z6539,Z1823,Z1823⟩,⟨(R u127 Z2850 127),(R Z7275 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4758 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5487,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2104,Z6972,Z2104,Z2104⟩,⟨Z3201,Z7591,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4857 u72 72) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1367,(R Z5744 u96 96),Z1367,Z1367⟩,⟨Z2326,Z7072,Z2326,Z2326⟩,⟨Z3491,(R Z7710 u118 118),Z3491,Z3491⟩⟩,⟨⟨Z671,(R Z5140 u96 96),Z671,Z671⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6162 u118 118),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2548 49),(R Z7183 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3713⟩,⟨⟨Z949,Z5306,Z949,Z949⟩,⟨Z1897,Z6603,Z1897,Z1897⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7336,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R Z113 u4 4),(R Z4781 u72 72),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R u24 Z1186 24),(R Z5598 u96 96),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2137,(R Z6990 u118 118),Z2137,Z2137⟩,⟨(R u127 Z3249 127),(R Z7640 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4886 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,Z5786,Z1401,Z1401⟩,⟨(R u38 Z2366 38),Z7112,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3572,Z7744,Z3572,Z3572⟩⟩,⟨⟨Z716,Z5171,Z716,Z716⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6242,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,(R Z7222 u108 108),Z2664,Z2664⟩,Z3763⟩,⟨⟨(R u24 Z981 24),Z5350,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1935 38),(R Z6675 u108 108),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u122 Z3012 122),(R Z7374 u116 116),(R u122 Z3012 122),(R u122 Z3012 122)⟩,Z4274⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R (R Z4802 u72 72) u96 96),(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨(R u24 Z1202 24),(R Z5657 u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u122 Z2170 122),Z7012,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3291 127),Z7661,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z5062 u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1471,Z6050,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7130,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3619,(R (R Z7766 u116 116) u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z747 79),Z5219,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1772,(R Z6430 u108 108),Z1772,Z1772⟩,⟨(R u113 Z2744 113),Z7248,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3854⟩,⟨⟨Z1058,Z5400,Z1058,Z1058⟩,⟨Z2002,Z6894,Z2002,Z2002⟩,⟨(R u127 Z3061 127),Z7437,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4472 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4676,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1090 24),(R Z5458 u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2040,Z6922,Z2040,Z2040⟩,⟨(R u127 Z3152 127),(R Z7573 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4839 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u26 Z1300 26),(R Z5727 u96 96),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2241 u111 111),Z7046,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3451,Z7691,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z632 15),Z5117,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1510,Z6130,Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R (R Z7164 u108 108) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3682,(R Z7827 u116 116),Z3682,Z3682⟩⟩,⟨⟨Z902,(R Z5267 u96 96),Z902,Z902⟩,⟨Z1830,Z6554,Z1830,Z1830⟩,⟨Z2860,(R Z7281 u118 118),Z2860,Z2860⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4766 u72 72),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1167,Z5496,Z1167,Z1167⟩,⟨Z2110,Z6976,Z2110,Z2110⟩,⟨(R u122 Z3210 122),(R Z7595 u118 118),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4862 u72 72),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1376,(R Z5751 u96 96),Z1376,Z1376⟩,⟨Z2330,Z7097,Z2330,Z2330⟩,⟨Z3498,(R (R Z7724 u108 108) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z693,(R Z5145 u96 96),Z693,Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6182,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2577 113),Z7190,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3722⟩,⟨⟨Z964,Z5314,Z964,Z964⟩,⟨(R Z1920 u102 102),(R Z6619 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2952 113),Z7343,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4164⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4786 u72 72),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z1190 24),(R Z5603 u96 96),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2143,Z6995,Z2143,Z2143⟩,⟨(R u127 Z3254 127),Z7645,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z455,(R Z4891 u72 72),Z455,Z455⟩,⟨(R u26 Z1409 26),Z5831,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u112 Z2377 112),(R Z7116 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3578,(R Z7749 u108 108),Z3578,Z3578⟩⟩,⟨⟨(R Z720 u80 80),Z5193,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6278,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2668,Z7229,Z2668,Z2668⟩,Z3794⟩,⟨⟨Z998,Z5362,Z998,Z998⟩,⟨(R u38 Z1939 38),(R Z6690 u116 116),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u122 (R Z3016 u90 90) 122),Z7379,(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4807 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,(R Z5662 u96 96),Z1273,Z1273⟩,⟨(R u122 Z2181 122),(R Z7017 u108 108),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7665 u118 118),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5071,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1481,Z6071,Z1481,Z1481⟩,⟨(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),(R Z7134 u116 116),(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112)⟩,⟨Z3637,(R Z7777 u108 108),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z752 79),Z5240,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1789,(R Z6443 u118 118),Z1789,Z1789⟩,⟨(R u38 Z2773 38),(R Z7252 u108 108),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3861⟩,⟨⟨Z1070,Z5416,Z1070,Z1070⟩,⟨Z2009,(R Z6898 u116 116),Z2009,Z2009⟩,⟨Z3071,(R Z7450 u116 116),Z3071,Z3071⟩,(R Z4524 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4543 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,Z5441,Z1076,Z1076⟩,⟨Z2022,Z6906,Z2022,Z2022⟩,⟨(R Z3097 u58 58),(R Z7469 u108 108),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4826 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1283 u90 90),Z5700,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2193,(R Z7027 u108 108),Z2193,Z2193⟩,⟨Z3324,(R Z7673 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z556 79),Z5085,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,Z6087,Z1495,Z1495⟩,⟨(R u49 Z2511 49),(R Z7142 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3645,Z7797,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z766 15),Z5253,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1814,(R Z6482 u116 116),Z1814,Z1814⟩,⟨(R u127 Z2834 127),(R Z7260 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4732,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,Z5465,Z1108,Z1108⟩,⟨(R u112 Z2061 112),Z6939,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u127 Z3165 127),Z7580,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4848 u72 72),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z5733 u96 96),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R Z2263 u48 48),Z7056,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3458,Z7697,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z648 79),Z5128,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1517 26),Z6147,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2538 113),Z7176,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3697,(R (R Z7844 u108 108) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R Z915 u90 90),Z5290,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1845,(R Z6563 u118 118),Z1845,Z1845⟩,⟨Z2880,(R (R Z7290 u116 116) u118 118),Z2880,Z2880⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4772 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1177 u88 88),Z5506,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2122,Z6982,Z2122,Z2122⟩,⟨(R u63 Z3232 63),(R (R Z7625 u108 108) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4877 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,Z5765,Z1392,Z1392⟩,⟨(R Z2347 u111 111),Z7103,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3524,Z7734,Z3524,Z3524⟩⟩,⟨⟨Z702,Z5152,Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6198,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),(R Z7199 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3730⟩,⟨⟨Z970,Z5320,Z970,Z970⟩,⟨(R u38 Z1928 38),Z6639,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u122 Z2992 122),Z7355,(R u122 Z2992 122),(R u122 Z2992 122)⟩,(R Z4212 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4793 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1195 24),Z5615,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2154,Z7001,Z2154,Z2154⟩,⟨Z3264,(R Z7650 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u76 Z486 76),(R Z4897 u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1440 76),Z5851,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u112 Z2386 112),Z7122,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3595,(R Z7756 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z728 15),Z5205,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1760 u102 102),(R Z6330 u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2673,(R Z7236 u118 118),Z2673,Z2673⟩,Z3823⟩,⟨⟨Z1023,(R Z5368 u96 96),Z1023,Z1023⟩,⟨(R u38 Z1944 38),Z6885,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z3037 63),(R (R Z7390 u108 108) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4568,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1080 24),Z5448,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2029 u111 111),Z6910,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3124,(R (R Z7481 u108 108) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z239 65),(R Z4831 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1289 26),(R Z5711 u96 96),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2229,(R Z7032 u118 118),Z2229,Z2229⟩,⟨Z3395,(R (R Z7679 u108 108) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z5091 u96 96),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1500,Z6102,Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R Z7149 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3652,(R (R Z7810 u108 108) u118 118),Z3652,Z3652⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5258 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1819,(R Z6522 u116 116),Z1819,Z1819⟩,⟨(R u127 Z2846 127),(R Z7269 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3876⟩⟩,⟨⟨⟨Z35,(R Z4755 u72 72),Z35,Z35⟩,⟨(R (R Z1124 u88 88) u118 118),Z5472,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z6968 u116 116),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R Z3198 u58 58),Z7588,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4853 u72 72) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1363,(R Z5740 u96 96),Z1363,Z1363⟩,⟨Z2300,(R Z7063 u108 108),Z2300,Z2300⟩,⟨Z3467,Z7706,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z659 79),Z5136,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1535,Z6155,Z1535,Z1535⟩,⟨(R u49 Z2544 49),Z7180,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3704⟩,⟨⟨Z940,Z5300,Z940,Z940⟩,⟨(R (R Z1865 u108 108) u116 116),Z6587,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z7333,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4777 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1183 24),Z5591,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2134,Z6986,Z2134,Z2134⟩,⟨(R u63 Z3241 63),Z7633,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4882 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1396 26),Z5774,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u38 Z2357 38),Z7108,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3566,Z7741,Z3566,Z3566⟩⟩,⟨⟨Z707,Z5166,Z707,Z707⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6218,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z7217,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3739⟩,⟨⟨(R u24 Z975 24),Z5326,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 Z1932 38),(R Z6655 u108 108),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u122 Z3003 122),(R Z7360 u118 118),(R u122 Z3003 122),(R u122 Z3003 122)⟩,Z4254⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),(R Z4798 u72 72),(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R u24 Z1199 24),Z5651,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2167,Z7009,Z2167,Z2167⟩,⟨(R u63 Z3269 63),(R Z7657 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u76 Z500 76),Z5058,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1468,Z6031,Z1468,Z1468⟩,⟨(R Z2399 u102 102),(R Z7126 u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3615,(R (R Z7761 u108 108) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z735 15),Z5214,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,Z6410,Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R Z7243 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3830⟩,⟨⟨Z1052,Z5374,Z1052,Z1052⟩,⟨Z1978,Z6891,Z1978,Z1978⟩,⟨(R u127 Z3051 127),Z7413,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4648,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1087 24),(R Z5454 u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u38 Z2034 38),(R Z6914 u116 116),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3128 63),Z7568,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4836 u72 72),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u26 Z1294 26),(R Z5716 u96 96),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R Z2237 u108 108) u111 111),Z7042,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3413,Z7688,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z621 15),Z5101,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1505 26),Z6118,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2529 113),Z7159,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3671,(R Z7821 u118 118),Z3671,Z3671⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5263 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1824,Z6543,Z1824,Z1824⟩,⟨(R u127 Z2852 127),(R Z7276 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4760 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,Z5488,Z1129,Z1129⟩,⟨Z2105,Z6973,Z2105,Z2105⟩,⟨(R Z3202 u58 58),(R Z7592 u108 108),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4858 u72 72) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R Z5745 u96 96),Z1369,Z1369⟩,⟨Z2327,Z7075,Z2327,Z2327⟩,⟨Z3493,(R Z7715 u116 116),Z3493,Z3493⟩⟩,⟨⟨Z688,(R Z5141 u96 96),Z688,Z688⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6163 u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2551 49),Z7184,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3716⟩,⟨⟨Z950,Z5310,Z950,Z950⟩,⟨Z1913,(R Z6610 u108 108),Z1913,Z1913⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7338 u108 108),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,Z4140⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4782 u72 72),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1187 24),(R Z5600 u96 96),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2138,Z6992,Z2138,Z2138⟩,⟨(R u127 Z3250 127),(R Z7641 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4887 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1403,Z5787,Z1403,Z1403⟩,⟨Z2367,(R Z7113 u108 108),Z2367,Z2367⟩,⟨Z3574,(R Z7745 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z717,Z5175,Z717,Z717⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6246,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2665,(R Z7225 u118 118),Z2665,Z2665⟩,Z3765⟩,⟨⟨(R u24 Z983 24),(R Z5352 u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z1936 38),(R (R Z6679 u108 108) u116 116),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u122 (R Z3013 u90 90) 122),(R Z7375 u118 118),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩,Z4286⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),(R Z4803 u72 72),(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R u24 Z1204 24),(R Z5658 u96 96),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u122 Z2172 122),(R Z7013 u116 116),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3292 127),(R Z7662 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z531 15),Z5066,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,Z6062,Z1478,Z1478⟩,⟨(R u112 Z2494 112),Z7131,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3620,Z7769,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z748 79),Z5220,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1786,Z6434,Z1786,Z1786⟩,⟨(R u113 Z2745 113),Z7249,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3858⟩,⟨⟨Z1059,Z5405,Z1059,Z1059⟩,⟨Z2004,Z6895,Z2004,Z2004⟩,⟨(R u127 Z3062 127),(R Z7442 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1091 24),(R Z5459 u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u38 Z2042 38),Z6925,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z3153 127),(R Z7575 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4841 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u26 Z1302 26),(R Z5729 u96 96),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2244,Z7047,Z2244,Z2244⟩,⟨Z3452,(R Z7692 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z634 15),Z5120,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1511 26),Z6131,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2533 113),(R (R Z7165 u108 108) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3683,(R Z7828 u118 118),Z3683,Z3683⟩⟩,⟨⟨Z903,Z5274,Z903,Z903⟩,⟨Z1832,Z6555,Z1832,Z1832⟩,⟨Z2871,(R (R Z7284 u108 108) u116 116),Z2871,Z2871⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4767 u72 72),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1168,Z5497,Z1168,Z1168⟩,⟨Z2112,(R Z6977 u108 108),Z2112,Z2112⟩,⟨(R u122 Z3215 122),(R Z7603 u118 118),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4863 u72 72),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1382,(R Z5752 u96 96),Z1382,Z1382⟩,⟨Z2339,Z7098,Z2339,Z2339⟩,⟨Z3500,(R (R Z7725 u108 108) u118 118),Z3500,Z3500⟩⟩,⟨⟨Z694,(R Z5146 u96 96),Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6186,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z7191,Z2594,Z2594⟩,Z3724⟩,⟨⟨Z965,Z5315,Z965,Z965⟩,⟨(R Z1922 u102 102),(R Z6623 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2953 113),(R Z7348 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4788 u72 72) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1191 24),(R Z5605 u96 96),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2145,(R Z6996 u108 108),Z2145,Z2145⟩,⟨(R u127 Z3257 127),Z7646,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z459,(R Z4892 u72 72),Z459,Z459⟩,⟨Z1412,Z5836,Z1412,Z1412⟩,⟨(R u112 Z2378 112),Z7118,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3579,Z7750,Z3579,Z3579⟩⟩,⟨⟨(R Z721 u80 80),Z5195,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1712,(R Z6286 u118 118),Z1712,Z1712⟩,⟨Z2669,Z7230,Z2669,Z2669⟩,Z3797⟩,⟨⟨(R u68 Z999 68),(R Z5363 u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u38 Z1940 38),(R Z6695 u118 118),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u122 (R Z3017 u90 90) 122),(R Z7380 u116 116),(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4808 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1274,Z5669,Z1274,Z1274⟩,⟨(R u122 Z2182 122),Z7018,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7668 u108 108),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5072,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1482,Z6075,Z1482,Z1482⟩,⟨(R u112 (R (R Z2504 u80 80) u111 111) 112),(R Z7135 u118 118),(R u112 (R (R Z2504 u80 80) u111 111) 112),(R u112 (R (R Z2504 u80 80) u111 111) 112)⟩,⟨Z3639,(R Z7779 u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z754 79),Z5244,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,Z6454,Z1791,Z1791⟩,⟨Z2775,Z7253,Z2775,Z2775⟩,Z3862⟩,⟨⟨Z1071,(R Z5432 u96 96),Z1071,Z1071⟩,⟨Z2010,(R Z6899 u118 118),Z2010,Z2010⟩,⟨Z3091,(R Z7451 u118 118),Z3091,Z3091⟩,(R Z4528 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26035 ok26035)
