import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s32743 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 8117414150532183326740) (lf 57349)) (node (lf 303139) (lf 9298113855443775946768) (lf 303139) (lf 303139)) (node (lf 8486466157489704943750) (lf 8043744288718243676218) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 122608700489796) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 13086818328) (lf 1098968476817162276) (lf 5033271307)) (node (lf 128105521160357) (lf 756690504137375772) (lf 128105521160357) (lf 128105521160357)) (node (lf 102157552558725185994768402) (lf 122608700391432) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9150697582724241866934) (lf 828739301008310280) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570207763) (lf 14228676692) (lf 7231970454783723536440) (lf 5570207763)) (node (lf 385041) (lf 138549740404776) (lf 385041) (lf 385041)) (node (lf 1794139) (lf 860278798225293332) (lf 1794139) (lf 1794139)) (node (lf 2056383) (lf 882808885621522440) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569877) (lf 6198808649475800924176) (lf 9002956971651933814852) (lf 51131384569877)) (node (lf 138001394393259) (lf 9298276000423524368428) (lf 138001394393259) (lf 138001394393259)) (node (lf 17248821469) (lf 882810541734133802) (lf 17248821469) (lf 17248821469)) (node (lf 3162411) (lf 7748434228663000907788) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3252619) (lf 1098959680724140052) (lf 1597579)) (node (lf 774711505958748292) (lf 774711497837576216) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6107521035) (lf 7896161339924160348238) (lf 6107521035) (lf 6107521035)) (node (lf 16040714415) (lf 108858027147334) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946263563) (lf 963877533110681628) (lf 882796791798988838) (lf 1946263563)) (node (lf 96218878664843) (lf 783712101901647900) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929206034056095482002) (lf 134153237331976) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445854497302812360888) (lf 909808493555515400) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46730922074117) (lf 107214866546746) (lf 8560181064089500958776) (lf 46730922074117)) (node (lf 837769598262853778) (lf 9298275998224501112872) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510321755) (lf 945860935041040404) (lf 6510321755) (lf 6510321755)) (node (lf 17249050849) (lf 1098987168514752520) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914654638221) (lf 7822176171160722800656) (lf 9002956974950468698186) (lf 103914654638221)) (node (lf 8389107741) (lf 8043708253324154880046) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 1004410480989077554) (lf 1925315) (lf 1925315)) (node (lf 3522875) (lf 8117414146134136815628) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 7305676355290286866468) (lf 11074117765)) (node (lf 127005875314855) (lf 954857684640038936) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241787973) (lf 9298140914424935563348) (lf 6241787973) (lf 6241787973)) (node (lf 16309182643) (lf 990902975072010314) (lf 16309182643) (lf 16309182643))) (node (node (lf 774704907278172292) (lf 11544059948) (lf 7305757423382114566186) (lf 774704907278172292)) (node (lf 24741897609229) (lf 1134992876326420508) (lf 24741897609229) (lf 24741897609229)) (node (lf 134705007206611) (lf 860288693293219852) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727731888189) (lf 1098968476816801800) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 5838921751) (lf 1008919577168183374) (lf 8117450201319434911804) (lf 5838921751)) (node (lf 135801968418983) (lf 119858310889516) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556701) (lf 860290893927120932) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326217) (lf 7453151215494289850380) (lf 3326217) (lf 3326217))) (node (node (lf 778267) (lf 9150368766067990708240) (lf 778267) (lf 778267)) (node (lf 466977) (lf 119859250413626) (lf 466977) (lf 466977)) (node (lf 7449927719) (lf 1004411580903374904) (lf 7449927719) (lf 7449927719)) (node (lf 3342663) (lf 9002920912068589207564) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13356032135) (lf 954870333050617872) (lf 8117414159328276348964) (lf 13356032135)) (node (lf 31338833174537) (lf 100060390408216) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092016033906830) (lf 134153237332063) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136355885498580) (lf 990907373118521426) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1140973577) (lf 1135014320024813612) (lf 9002839868166017318962) (lf 1140973577)) (node (lf 1433647) (lf 95668786282536) (lf 1433647) (lf 1433647)) (node (lf 16577650899) (lf 122604942393356) (lf 16577650899) (lf 16577650899)) (node (lf 139104664395965) (lf 1044928579017981960) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537361555) (lf 1135026965952036954) (lf 891820483728162884) (lf 10537361555)) (node (lf 12416630952) (lf 1116987273641525292) (lf 12416630952) (lf 12416630952)) (node (lf 1135030266232471708) (lf 1044925280483532836) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3522845) (lf 9002749775282748817420) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140627507527822) (lf 954842291477479440) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 116561454579844) (lf 136353804124246) (lf 116561454579844) (lf 116561454579844)) (node (lf 108807751456828358694338600) (lf 105015977574460) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342675) (lf 8560027921910960783380) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 882786896194338836) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 9298122862643030704144) (lf 1351843) (lf 1351843)) (node (lf 57729796874311) (lf 1117005965339246664) (lf 57729796874311) (lf 57729796874311)) (node (lf 16913350828) (lf 990899682979577924) (lf 16913350828) (lf 16913350828))) (node (node (lf 9597722763) (lf 117660831105048) (lf 9003001990056021557284) (lf 9597722763)) (node (lf 1044936279962468516) (lf 8264898035527627112476) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 120410953392339) (lf 111063492804616) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710259515448) (lf 909804095508938760) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10403094675) (lf 15033983072) (lf 8560136028093227171896) (lf 10403094675)) (node (lf 1369119578441187344) (lf 927833887450136616) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 121510733439179) (lf 1004403881905946644) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958111) (lf 1044938474622779400) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280076) (lf 7600761199080276983824) (lf 909835981749305414) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 113261375242286) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 909820589593149482) (lf 843877) (lf 843877)) (node (lf 3326257) (lf 7305739392490930634764) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1089541) (lf 3506553) (lf 9003001981259928535060) (lf 1089541)) (node (lf 30239724216359) (lf 837761893560287256) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509461643) (lf 9298113889528636407886) (lf 129206509461643) (lf 129206509461643)) (node (lf 1990771) (lf 990900782491205702) (lf 1990771) (lf 1990771))) (node (node (lf 80999653353768227677749252) (lf 774711505823563816) (lf 909818389563260966) (lf 80999653353768227677749252)) (node (lf 102816082649227) (lf 102265050841116) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995624981) (lf 666609717040283660) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 1044916484389896200) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981046451145187332) (lf 113262784528456) (lf 9002920936257845018680) (lf 10182981046451145187332)) (node (lf 8929061901273685835922) (lf 783720897994670124) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605909) (lf 990873288258060308) (lf 68725718605909) (lf 68725718605909)) (node (lf 3162371) (lf 120952453726216) (lf 3162371) (lf 3162371))) (node (node (lf 121506572181645) (lf 6420241635954756255760) (lf 990907372917112912) (lf 121506572181645)) (node (lf 139100906021021) (lf 8265096203806836424750) (lf 139100906021021) (lf 139100906021021)) (node (lf 1089999768120737954) (lf 105015306485810) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3408193) (lf 7453367388276404027404) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 13086818339) (lf 801730898994544676) (lf 13221798021)) (node (lf 8486322024707362447522) (lf 1116987273641295896) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1695823) (lf 12818571272) (lf 1695823) (lf 1695823)) (node (lf 68727597867109) (lf 1098989372571549770) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301985295) (lf 94562832187427) (lf 7305793452179133595690) (lf 5301985295)) (node (lf 33538124849165) (lf 8043744272225569259548) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443482325) (lf 1004406080392364044) (lf 16443482325) (lf 16443482325)) (node (lf 114852675792889672658288700) (lf 882796790993436680) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642887) (lf 981901280086278228) (lf 8117459208518689669180) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 819749695013699628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890977949) (lf 891817740586237988) (lf 123709890977949) (lf 123709890977949)) (node (lf 3490065) (lf 8559955859918876213260) (lf 3490065) (lf 3490065))) (node (node (lf 1319063) (lf 113259361976336) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 13825065032) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 945860937456959544) (lf 15638257863) (lf 15638257863)) (node (lf 3408207) (lf 1098955282677628940) (lf 3408207) (lf 3408207)))) (node (node (node (lf 22541666230281) (lf 1008885487811190800) (lf 882795692287361060) (lf 22541666230281)) (node (lf 2751766537) (lf 117653516124184) (lf 2751766537) (lf 2751766537)) (node (lf 53331750412361) (lf 105013292728328) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147479) (lf 1098993765584724050) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 878304193596047406) (lf 8560172053591711318066) (lf 5435957257)) (node (lf 7449468967) (lf 7822203205952626606120) (lf 7449468967) (lf 7449468967)) (node (lf 16577650839) (lf 990896930777956364) (lf 16577650839) (lf 16577650839)) (node (lf 1056863) (lf 990889780730806280) (lf 1056863) (lf 1056863))) (node (node (lf 12550627475) (lf 774698303697911824) (lf 9002902928456405270596) (lf 12550627475)) (node (lf 136351858475176) (lf 9150512896649229615148) (lf 136351858475176) (lf 136351858475176)) (node (lf 778327) (lf 860280998456541222) (lf 778327) (lf 778327)) (node (lf 3522847) (lf 7231871351402665394188) (lf 3522847) (lf 3522847))) (node (node (lf 270365) (lf 1116971880478736400) (lf 270365) (lf 270365)) (node (lf 56630687883271) (lf 136354475212896) (lf 56630687883271) (lf 56630687883271)) (node (lf 136355080093864) (lf 990896933999181884) (lf 136355080093864) (lf 136355080093864)) (node (lf 3539287) (lf 7748434233061047418900) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 9002893894868871446548) (lf 1335429)) (node (lf 1351717) (lf 9150593946049359642640) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 1117009263874179144) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958123) (lf 1044942872669577284) (lf 1958123) (lf 1958123))) (node (node (lf 11476787339) (lf 783715955829489692) (lf 6936804525309719674918) (lf 11476787339)) (node (lf 32438747504683) (lf 774704902646890524) (lf 32438747504683) (lf 32438747504683)) (node (lf 133604958691475) (lf 14965932040) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130793) (lf 1044912086343319560) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161207443) (lf 16913031292) (lf 882806687403638840) (lf 14161207443)) (node (lf 63225878437907) (lf 1116985074618269736) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139035) (lf 1004410478975811604) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658067577) (lf 945863679390810120) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186389) (lf 9297861653864642740240) (lf 8117513257211776352326) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 123156980039726) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 990896932791222314) (lf 942183) (lf 942183)) (node (lf 3309875) (lf 8117396131735627300876) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 6936723459416915230756) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 981877083783626776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053962173196812426) (lf 9298122896727891165262) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577896691) (lf 1098987173548294214) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720901) (lf 878301994170105896) (lf 8560235097389424853030) (lf 86321394720901)) (node (lf 8633859947400709554314) (lf 123155772080156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327672045637) (lf 1004392886252634124) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980598971) (lf 828752495148040200) (lf 16980598971) (lf 16980598971))) (node (node (lf 954848892909928580) (lf 123156241842248) (lf 1098979471933440056) (lf 954848892909928580)) (node (lf 65424633258023) (lf 9150368781461153497132) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605853) (lf 1098983322371915796) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 1098993765584617480) (lf 3285391) (lf 3285391))) (node (node (lf 8117288054694580748428) (lf 7600833256674315042832) (lf 1098999263142838352) (lf 8117288054694580748428)) (node (lf 138551150198940) (lf 12214403126) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564549) (lf 1044940128856637490) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 8560172032700990390284) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 878294295977984016) (lf 7305739405685070168100) (lf 2617319431)) (node (lf 1384489) (lf 981880382318559256) (lf 1384489) (lf 1384489)) (node (lf 131405532717255) (lf 105015306608690) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936101522781798484) (lf 120959097602128) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892722831) (lf 927836092177694764) (lf 891806190077001770) (lf 13892722831)) (node (lf 103915460059277) (lf 6715389554328785485864) (lf 103915460059277) (lf 103915460059277)) (node (lf 16443416725) (lf 891817738975625228) (lf 16443416725) (lf 16443416725)) (node (lf 16980599029) (lf 1044926379994693640) (lf 16980599029) (lf 16980599029))) (node (node (lf 18143619751945) (lf 1117009268907638868) (lf 9002920938456868274236) (lf 18143619751945)) (node (lf 3825655833) (lf 9150404810258172526636) (lf 3825655833) (lf 3825655833)) (node (lf 139103322218709) (lf 105014366961700) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326229) (lf 6936714439023520940044) (lf 3326229) (lf 3326229))) (node (node (lf 1269911) (lf 123154966773776) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 16643981384) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1098983324787834936) (lf 16577781959) (lf 16577781959)) (node (lf 3178833) (lf 8560280119092047478796) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79790579942186610048679940) (lf 107213658325016) (lf 891802891542118436) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 138546787188760) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436416017) (lf 122606552645640) (lf 5436416017) (lf 5436416017)) (node (lf 16712130791) (lf 1044957723861254236) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731948684) (lf 1008901984982138926) (lf 945853783786258482) (lf 9731948684)) (node (lf 131403384971407) (lf 102265856147496) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711950551) (lf 1044912086343999500) (lf 16711950551) (lf 16711950551)) (node (lf 14093889000144529899614) (lf 882806686598234120) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 14698373275) (lf 79169669234704) (lf 8560199085085080240196) (lf 14698373275)) (node (lf 67624059232307) (lf 8265105209906579554348) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827031) (lf 860290894061338662) (lf 1827031) (lf 1827031)) (node (lf 3260709) (lf 6789167508031340363788) (lf 3260709) (lf 3260709))) (node (node (lf 6509830169) (lf 8043708236831480463376) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 7896134305132256542774) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958123) (lf 1098981670956818492) (lf 1958123) (lf 1958123)) (node (lf 3539291) (lf 7453313349478921994260) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335431) (lf 3178869) (lf 9002920916466635718676) (lf 1335431)) (node (lf 10773348921001831055364) (lf 774704900767711256) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6107553867) (lf 1135024762163740744) (lf 6107553867) (lf 6107553867)) (node (lf 16040943823) (lf 1099000917779185732) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 878301993364799516) (lf 8560118003799113007142) (lf 13624500363)) (node (lf 90068884532267570048622626) (lf 8264916049926136627228) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8929206034056162730178) (lf 120959097602056) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114361) (lf 828743699054886920) (lf 16712114361) (lf 16712114361))) (node (node (lf 7748434236364146507923) (lf 981891933365026870) (lf 9002893914660080746552) (lf 7748434236364146507923)) (node (lf 102816619585683) (lf 9298113868637915480104) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675162) (lf 909808494965243924) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056889) (lf 909835981346619400) (lf 1056889) (lf 1056889))) (node (node (lf 121508719730843) (lf 6715371526736136437776) (lf 990902974870585418) (lf 121508719730843)) (node (lf 8389107771) (lf 9150422825756193669166) (lf 8389107771) (lf 8389107771)) (node (lf 1990887) (lf 1098971775352168490) (lf 1990887) (lf 1990887)) (node (lf 3506487) (lf 7305757406889440149516) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 8560036937906308562980) (lf 2483200005)) (node (lf 100617059377319) (lf 11543085080) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436432397) (lf 8043744303011894837332) (lf 5436432397) (lf 5436432397)) (node (lf 16577880275) (lf 111057050402890) (lf 16577880275) (lf 16577880275))) (node (node (lf 6346382602072256233604) (lf 963877533915988008) (lf 6936804527508742930474) (lf 6346382602072256233604)) (node (lf 3020251173) (lf 963856087936204828) (lf 3020251173) (lf 3020251173)) (node (lf 14832804051) (lf 765688908842614796) (lf 14832804051) (lf 14832804051)) (node (lf 16846250171) (lf 909817289648668680) (lf 16846250171) (lf 16846250171))) (node (node (lf 116558702747780) (lf 138551552344136) (lf 7305793462074738245692) (lf 116558702747780)) (node (lf 135802102669491) (lf 11543314476) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321693) (lf 860280998322323492) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 6051198665889813790732) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615890572) (lf 95667175669776) (lf 9003056058540317540434) (lf 8117414157133615890572)) (node (lf 1564859) (lf 138550679928886) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 882810542673657912) (lf 7449944167) (lf 7449944167)) (node (lf 3293509) (lf 909804095912099852) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 878301992559493136) (lf 7231970443788607258660) (lf 11208351879)) (node (lf 57727112241189) (lf 12214255640) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998051014) (lf 111063492976714) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104664576213) (lf 127550328922192) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13892706439) (lf 963877534184423468) (lf 1044928579018293290) (lf 13892706439)) (node (lf 12684992677) (lf 7895981175048344272936) (lf 12684992677) (lf 12684992677)) (node (lf 1761367) (lf 909804096918732812) (lf 1761367) (lf 1761367)) (node (lf 17249050845) (lf 882798990016725000) (lf 17249050845) (lf 17249050845))) (node (node (lf 1269787) (lf 1008923977362178134) (lf 9002956967253887303740) (lf 1269787)) (node (lf 8120639529) (lf 954857684640268332) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520916) (lf 1004418176631062564) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3522841) (lf 738667310071709708) (lf 3522841) (lf 3522841))) (node (node (lf 1237135) (lf 837748700360425488) (lf 1237135) (lf 1237135)) (node (lf 5704851525) (lf 123159530176596) (lf 5704851525) (lf 5704851525)) (node (lf 1908841) (lf 1004410481660166204) (lf 1908841) (lf 1908841)) (node (lf 3162451) (lf 7231862348601457147924) (lf 3162451) (lf 3162451)))) (node (node (node (lf 79791760605869320014209028) (lf 107214061027352) (lf 9002920925262728740900) (lf 79791760605869320014209028)) (node (lf 57728185999369) (lf 981901273039798296) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728595) (lf 122607894986760) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 666609712007053320) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 12483584058) (lf 8117513246216660074546) (lf 1204243)) (node (lf 1071961176664227982) (lf 117659019165736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 136354475983060) (lf 1099000914021089292) (lf 136354475983060) (lf 136354475983060)) (node (lf 2105567) (lf 945857082320945160) (lf 2105567) (lf 2105567))) (node (node (lf 18143888187405) (lf 981863889643962384) (lf 1044942872669454404) (lf 18143888187405)) (node (lf 103916399648939) (lf 9150566939844758159404) (lf 103916399648939) (lf 103916399648939)) (node (lf 12986944728738600452128) (lf 1098969576328912934) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211559) (lf 765688907835981836) (lf 3211559) (lf 3211559))) (node (node (lf 10805813393) (lf 7896161305839299887120) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575865442498) (lf 963872580610621498) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943819) (lf 909834889686761540) (lf 16040943819) (lf 16040943819)) (node (lf 3440993) (lf 9002839851673342902292) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 9002857866071852417044) (lf 155653)) (node (lf 319523) (lf 8043744265628499492880) (lf 319523) (lf 319523)) (node (lf 44535120453701) (lf 954876376337989704) (lf 44535120453701) (lf 44535120453701)) (node (lf 2072811) (lf 945863686705791044) (lf 2072811) (lf 2072811))) (node (node (lf 5033287691) (lf 113262784528408) (lf 8117513238520078680100) (lf 5033287691)) (node (lf 101166412513444) (lf 7600815248872875294748) (lf 101166412513444) (lf 101166412513444)) (node (lf 102158438002440724053245970) (lf 108864469516296) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 846753699786227720) (lf 2039929) (lf 2039929))) (node (node (lf 5570256915) (lf 14362894422) (lf 7305757431078695960632) (lf 5570256915)) (node (lf 368681) (lf 819747495990444072) (lf 368681) (lf 368681)) (node (lf 51133398278219) (lf 860280997248581652) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023663) (lf 891816085010481160) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569869) (lf 6346382602065745772560) (lf 8560280149878373056580) (lf 51131384569869)) (node (lf 138001394393243) (lf 100067235512366) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101304993) (lf 882798991828877354) (lf 15101304993) (lf 15101304993)) (node (lf 3195179) (lf 9002812825677532119052) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3375481) (lf 8117513229723985657876) (lf 1335443)) (node (lf 92370051022980) (lf 783718697226534936) (lf 92370051022980) (lf 92370051022980)) (node (lf 99740291233317385788735498) (lf 8043735292514105196622) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958121) (lf 945864786217418822) (lf 1958121) (lf 1958121))) (node (node (lf 1946296333) (lf 981891931620196380) (lf 8560172046994641551398) (lf 1946296333)) (node (lf 129204361732267) (lf 7600842270470639566876) (lf 129204361732267) (lf 129204361732267)) (node (lf 1744981) (lf 134148203995144) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 81369229328392) (lf 2056315) (lf 2056315))) (node (node (lf 10182728842672787832836) (lf 927848738104918074) (lf 9002902921859335503928) (lf 10182728842672787832836)) (node (lf 1089973376620322978) (lf 95669054717996) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057755) (lf 945837291984273428) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105593) (lf 111056043720712) (lf 2105593) (lf 2105593))) (node (node (lf 121506840682637) (lf 8264898028930557345808) (lf 8560280153176907939914) (lf 121506840682637)) (node (lf 68723570745373) (lf 8265069182209072152622) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925283) (lf 891817741525762098) (lf 1925283) (lf 1925283)) (node (lf 3277117) (lf 8560136003903971360780) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 7453250307880231714852) (lf 13221601413)) (node (lf 100617059360903) (lf 963864884028997656) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436383245) (lf 8265123247394833252438) (lf 5436383245) (lf 5436383245)) (node (lf 9224480056519836713138) (lf 1004423676739420234) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 774704907479523460) (lf 13087637548) (lf 7453331375972059414570) (lf 774704907479523460)) (node (lf 4094009381) (lf 7822347314543632957468) (lf 4094009381) (lf 4094009381)) (node (lf 121510330785941) (lf 1004403881369075724) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926889558077) (lf 765703198936973320) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12282159251) (lf 1008919579315667022) (lf 8560172059089269456956) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 123156845821996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369885) (lf 882810541331480612) (lf 8389369885) (lf 8389369885)) (node (lf 3195149) (lf 666609716033650700) (lf 3195149) (lf 3195149))) (node (node (lf 778263) (lf 100065222246416) (lf 778263) (lf 778263)) (node (lf 1441222253529727008) (lf 123157785346106) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 6912794663) (lf 909832140437930040) (lf 6912794663) (lf 6912794663)) (node (lf 3162443) (lf 945832893065330700) (lf 3162443) (lf 3162443)))) (node (node (node (lf 891803995751956615) (lf 963859940119330832) (lf 8560136017098110894116) (lf 891803995751956615)) (node (lf 57728185999399) (lf 1116992771199516696) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436465225) (lf 105012755791880) (lf 5436465225) (lf 5436465225)) (node (lf 138554908754132) (lf 1044950575089516626) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 1140957193) (lf 11678277678) (lf 7231970451485188653106) (lf 1140957193)) (node (lf 3154468903) (lf 6715398561528040243240) (lf 3154468903) (lf 3154468903)) (node (lf 14430134423) (lf 945860934504169484) (lf 14430134423) (lf 14430134423)) (node (lf 16980353213) (lf 1098971775351734280) (lf 16980353213) (lf 16980353213))) (node (node (lf 10537361547) (lf 1135030262339436640) (lf 7748524331441874059332) (lf 10537361547)) (node (lf 136351858475176) (lf 1135001672419442732) (lf 136351858475176) (lf 136351858475176)) (node (lf 1826911) (lf 1098983323445657636) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 6272640659568023879692) (lf 3359007) (lf 3359007))) (node (node (lf 1318945) (lf 963849490866438160) (lf 1318945) (lf 1318945)) (node (lf 116561454579844) (lf 123159932829786) (lf 116561454579844) (lf 116561454579844)) (node (lf 16712016103) (lf 103360469008444) (lf 16712016103) (lf 16712016103)) (node (lf 3359063) (lf 8560036929110215540756) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 7748515297854340235284) (lf 1106053)) (node (lf 1368227) (lf 8265123208911926280208) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 963886874261880904) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 990899676537126980) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 119859854393368) (lf 9003056033251550101540) (lf 10403029131)) (node (lf 127555698237606) (lf 9297915703657241051164) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605092925651) (lf 122609103093768) (lf 133605092925651) (lf 133605092925651)) (node (lf 13872528070710259417144) (lf 76971182751752) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12013707411) (lf 16644333688) (lf 9002857885863061717048) (lf 12013707411)) (node (lf 1466419) (lf 954855485617012776) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 860290892853379092) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958079) (lf 1098981670956531720) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663780156267462668) (lf 7822122127965194256400) (lf 990900775847329862) (lf 85837127663780156267462668)) (node (lf 9224227824150620029098) (lf 116559910174766) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 105014769614890) (lf 876645) (lf 876645)) (node (lf 3162419) (lf 7453313345080875483148) (lf 3162419) (lf 3162419)))) (node (node (node (lf 872488965) (lf 3539321) (lf 9003056024455457079316) (lf 872488965)) (node (lf 56627600613383) (lf 92363808899096) (lf 56627600613383) (lf 56627600613383)) (node (lf 1053962173398212802) (lf 8043744299713359953998) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679251) (lf 990900776048754758) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321394720907) (lf 878296496611885096) (lf 9002920926362240368678) (lf 86321394720907)) (node (lf 129205167055019) (lf 10469572636) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158341) (lf 1004384090159480844) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 1098959680723648520) (lf 16980599027) (lf 16980599027))) (node (node (lf 117108525670547) (lf 116559171977288) (lf 945857082321141816) (lf 117108525670547)) (node (lf 1499191) (lf 7600842279266732589100) (lf 1499191) (lf 1499191)) (node (lf 51133398294557) (lf 1004423673115541524) (lf 51133398294557) (lf 51133398294557)) (node (lf 3187075) (lf 127550328799240) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730837) (lf 94567664025616) (lf 1044950569250865232) (lf 121508719730837)) (node (lf 139100905906333) (lf 9150566940944269787182) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852597349) (lf 97862910869554) (lf 7852597349) (lf 7852597349)) (node (lf 3440961) (lf 882782498147827724) (lf 3440961) (lf 3440961)))) (node (node (node (lf 882795696851353733) (lf 89619861536784) (lf 9002812838871671652388) (lf 882795696851353733)) (node (lf 8486285992611741450374) (lf 1135001672419213336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523139655) (lf 105012756471820) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867093) (lf 1098989367538212938) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956875) (lf 94568939323436) (lf 882798990822244394) (lf 9731956875)) (node (lf 103915460059301) (lf 9298140883638609985564) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832803989) (lf 882810539720867852) (lf 14832803989) (lf 14832803989)) (node (lf 14020102025499227422780) (lf 891803990382395400) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14429905047) (lf 1008922875703066708) (lf 8560181066288524214332) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 7600878308063751618604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766869) (lf 1004411579561197604) (lf 139103053766869) (lf 139103053766869)) (node (lf 3178773) (lf 9002677717688710758412) (lf 3178773) (lf 3178773))) (node (node (lf 1319055) (lf 116557896908816) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 14227767368) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 1004418177973239864) (lf 15638257831) (lf 15638257831)) (node (lf 3440975) (lf 8117513225325939146764) (lf 3440975) (lf 3440975)))) (node (node (node (lf 40133852274697) (lf 1116999919636250640) (lf 7748515306650433257508) (lf 40133852274697)) (node (lf 7046766629) (lf 119852807815192) (lf 7046766629) (lf 7046766629)) (node (lf 44535523123217) (lf 81370235961352) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121147447) (lf 1099000918718709842) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907356971112272592904) (lf 107214061240366) (lf 9002893911361545863218) (lf 82209907356971112272592904)) (node (lf 25841409253391) (lf 8264925063722461151272) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 990868890211549196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007735) (lf 1044932977064558600) (lf 1007735) (lf 1007735))) (node (node (lf 14698111123) (lf 783705503086870544) (lf 909834882237677636) (lf 14698111123)) (node (lf 16644513960) (lf 9298086849239174463532) (lf 16644513960) (lf 16644513960)) (node (lf 778319) (lf 860285396503117862) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 747674509326467084) (lf 3178789) (lf 3178789))) (node (node (lf 6509830173) (lf 1134986279256653840) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768226848834) (lf 138553498501216) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925227) (lf 990895278490615868) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 9002812830075578630164) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 8117459186528457113620) (lf 1597573)) (node (lf 10773096719422698307588) (lf 9298167898639304491024) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729259970569) (lf 981902372551442504) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958119) (lf 1044957722250641476) (lf 1958119) (lf 1958119))) (node (node (lf 13624270987) (lf 878297595318222876) (lf 7231952430489609371686) (lf 13624270987)) (node (lf 32438747488267) (lf 7600833263271384809500) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361377491) (lf 115461539381256) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130745) (lf 1098955282677071880) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013756563) (lf 107214598111286) (lf 7748515317645549535288) (lf 12013756563)) (node (lf 11289668611578869858322) (lf 1134999473396187176) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003407855819) (lf 891817739512496148) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067553) (lf 990899676335603720) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572230805) (lf 6346436645261274316816) (lf 9003002008747719229510) (lf 121506572230805)) (node (lf 1548349) (lf 136351119769646) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 990885382885965866) (lf 942187) (lf 942187)) (node (lf 3326259) (lf 8560117989505461846028) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 7231871364596804927524) (lf 1409392645)) (node (lf 88859811120685952419553314) (lf 1116985074618007576) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8634058124478159274122) (lf 8265123242996786741326) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 1098987168514957382) (lf 16846332147) (lf 16846332147))) (node (node (lf 95117487743109) (lf 107213658587176) (lf 9002956955159259398182) (lf 95117487743109)) (node (lf 8633913990596238000266) (lf 136349911810076) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995510293) (lf 860278797688422412) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 846766893925957640) (lf 16846315739) (lf 16846315739))) (node (node (lf 116558702747794) (lf 123158389325896) (lf 8117513249515194957880) (lf 116558702747794)) (node (lf 11437512781245968695318) (lf 9297942734051098345516) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 6510321749) (lf 1098959680724262932) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 1044956066809085960) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939732) (lf 7822194185559232315408) (lf 1099005860212703312) (lf 8117414157133615939732)) (node (lf 1135011022429847708) (lf 116560447045686) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852564517) (lf 1098983324385181746) (lf 7852564517) (lf 7852564517)) (node (lf 3178821) (lf 9002893890470824935436) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 9663963152) (lf 828752496758816804) (lf 4764803079)) (node (lf 2751782949) (lf 1008901980485435416) (lf 2751782949) (lf 2751782949)) (node (lf 113813078204559) (lf 105015709261880) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250566740) (lf 120952655151184) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11745222795) (lf 927848737165393964) (lf 8560181056392919564330) (lf 11745222795)) (node (lf 12684992683) (lf 6862963506918730334248) (lf 12684992683) (lf 12684992683)) (node (lf 121510330671253) (lf 891789698409218060) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599005) (lf 801734195516096520) (lf 16980599005) (lf 16980599005))) (node (node (lf 31337759285257) (lf 1135023667417153620) (lf 945859281344397372) (lf 31337759285257)) (node (lf 8120639543) (lf 9297978762848117375020) (lf 8120639543) (lf 8120639543)) (node (lf 123709890928797) (lf 90166329475108) (lf 123709890928797) (lf 123709890928797)) (node (lf 3375385) (lf 7231862344203410636812) (lf 3375385) (lf 3375385))) (node (node (lf 1269903) (lf 136349106503696) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 16912449608) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1099000916973879352) (lf 16577781927) (lf 16577781927)) (node (lf 3211601) (lf 9003001976861882023948) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605864921497911300) (lf 94568939094040) (lf 8560181053094384680996) (lf 79791760605864921497911300)) (node (lf 3825541129) (lf 954876376337989656) (lf 3825541129) (lf 3825541129)) (node (lf 6510223377) (lf 105014769303560) (lf 6510223377) (lf 6510223377)) (node (lf 16712130775) (lf 1098999268176199772) (lf 16712130775) (lf 16712130775))) (node (node (lf 87970662170764) (lf 1116999921649516590) (lf 990889780731052082) (lf 87970662170764)) (node (lf 855780147877691534) (lf 11274879016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16711950549) (lf 1044957718492545036) (lf 16711950549) (lf 16711950549)) (node (lf 2105595) (lf 891813885987192840) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 927820693310210064) (lf 9002920942854914785348) (lf 1286173)) (node (lf 32439015923739) (lf 9150548925446248644652) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 882796792805621798) (lf 1827023) (lf 1827023)) (node (lf 3309861) (lf 6936741460621285212172) (lf 3309861) (lf 3309861))) (node (node (lf 270353) (lf 8265069165716397735952) (lf 270353) (lf 270353)) (node (lf 127008023109831) (lf 8265096208204882935862) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056427) (lf 891820491177246788) (lf 2056427) (lf 2056427)) (node (lf 3318163) (lf 828743700665794580) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 945837291111841812) (lf 1597575)) (node (lf 10773348923200854310916) (lf 783712100156669976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7181295691) (lf 1008926169741606984) (lf 7181295691) (lf 7181295691)) (node (lf 16040943791) (lf 909835989198389318) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 107212853280796) (lf 846767994779959334) (lf 7453250302387237781643)) (node (lf 90068884478223274941366282) (lf 9150359765465805717532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043744303020015894674) (lf 120952655151112) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17249018089) (lf 846758097832804360) (lf 17249018089) (lf 17249018089))) (node (node (lf 1220629) (lf 1008913531129298998) (lf 891813886658396216) (lf 1220629)) (node (lf 133603213631667) (lf 8265105207707556298792) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029609626) (lf 1004413777510744084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056865) (lf 108857020432392) (lf 1056865) (lf 1056865))) (node (node (lf 88521223348365) (lf 6862945479326081286160) (lf 1044946171204337738) (lf 88521223348365)) (node (lf 68723570860061) (lf 9297996778346138517550) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 860288695843356722) (lf 1892547) (lf 1892547)) (node (lf 3522871) (lf 7453331359479384997900) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 6789167521225479897124) (lf 4630683653)) (node (lf 96218610196615) (lf 819749693805658136) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241738821) (lf 8265105231896812109908) (lf 6241738821) (lf 6241738821)) (node (lf 16577880243) (lf 122609103142986) (lf 16577880243) (lf 16577880243))) (node (node (lf 702640716170477700) (lf 1008913530189774888) (lf 7231952432688632627242) (lf 702640716170477700)) (node (lf 4094009387) (lf 981870486714122268) (lf 4094009387) (lf 4094009387)) (node (lf 14295916741) (lf 860285394758287372) (lf 14295916741) (lf 14295916741)) (node (lf 16846119099) (lf 90165322481672) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910023) (lf 954876383787122766) (lf 7453367414664683094076) (lf 1677910023)) (node (lf 101717107859607) (lf 113261241024556) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 860285396368900132) (lf 68725987057693) (lf 68725987057693)) (node (lf 3211529) (lf 6789068428839538032652) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 783705504831881232) (lf 9003056064037875679324) (lf 270363)) (node (lf 1564855) (lf 12482838586) (lf 1564855) (lf 1564855)) (node (lf 7986815079) (lf 882806688410271800) (lf 7986815079) (lf 7986815079)) (node (lf 3342661) (lf 7748542315054057996300) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 107212047974416) (lf 7305757420083579682852) (lf 13355835527)) (node (lf 3825541159) (lf 589848) (lf 3825541159) (lf 3825541159)) (node (lf 999912930287337614) (lf 115461539487826) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028053) (lf 127558314950736) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13892968591) (lf 981891932693938220) (lf 1098971775352045610) (lf 13892968591)) (node (lf 11611185293) (lf 8264916056523206393896) (lf 11611185293) (lf 11611185293)) (node (lf 12618104422856248672278) (lf 1004413776973873164) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249050813) (lf 891806189405683720) (lf 17249050813) (lf 17249050813))) (node (node (lf 3959660571) (lf 1135024766928781398) (lf 8560280145480326545468) (lf 3959660571)) (node (lf 8120639513) (lf 963864884029227052) (lf 8120639513) (lf 8120639513)) (node (lf 1008927827197329564) (lf 990896932388569124) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3391773) (lf 7748371178268217606156) (lf 3391773) (lf 3391773))) (node (node (lf 1564823) (lf 7896044212248988041232) (lf 1564823) (lf 1564823)) (node (lf 97926681115941660810297348) (lf 136353669906516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757368004680) (lf 891817742196850748) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195219) (lf 7453223277486374420500) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1138699) (lf 1597464) (lf 945846087204864036) (lf 1138699)) (node (lf 101716168335525) (lf 981902372551442456) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033618231379) (lf 105015977410568) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781975) (lf 738667307118723080) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 13087752250) (lf 9002956961756329164850) (lf 1543675923)) (node (lf 385069) (lf 119858042454056) (lf 385069) (lf 385069)) (node (lf 16644751572) (lf 860277698713649172) (lf 16644751572) (lf 16644751572)) (node (lf 2105535) (lf 990893079265738760) (lf 2105535) (lf 2105535))) (node (node (lf 33537319477269) (lf 1008885487810838544) (lf 1098986069003206724) (lf 33537319477269)) (node (lf 103916399648923) (lf 9298140892434703007788) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450695200) (lf 860285396771553322) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227943) (lf 8117333081340843999244) (lf 3227943) (lf 3227943))) (node (node (lf 15100813469) (lf 8043735258429244735504) (lf 15100813469) (lf 15100813469)) (node (lf 963883583311200390) (lf 1008908577555415098) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943787) (lf 909834883244310596) (lf 16040943787) (lf 16040943787)) (node (lf 3473761) (lf 7231970434992514236436) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155655) (lf 3260771) (lf 7305793440084505690132) (lf 155655)) (node (lf 352291) (lf 8265105194513416765456) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 963883575726948424) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925293) (lf 945863680263340100) (lf 1925293) (lf 1925293))) (node (node (lf 5033385995) (lf 116559171977240) (lf 8560235096289913225252) (lf 5033385995)) (node (lf 1044936279962468516) (lf 7822176177757792567324) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 102158438020455122562727954) (lf 108858027065352) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926621122665) (lf 882782497342062600) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570453523) (lf 14631067738) (lf 7453331383668640809016) (lf 5570453523)) (node (lf 368657) (lf 9150404808059149271080) (lf 368657) (lf 368657)) (node (lf 104576584825608357357961242) (lf 860285395295158292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023647) (lf 103359462211592) (lf 2023647) (lf 2023647))) (node (node (lf 85835946946058649289785356) (lf 85771570872336) (lf 9003002007648207601732) (lf 85835946946058649289785356)) (node (lf 138001260109995) (lf 102266258800686) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248821409) (lf 891817740988891178) (lf 17248821409) (lf 17248821409)) (node (lf 3244331) (lf 6936804511016068513804) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3424633) (lf 9002956945263654748180) (lf 1597587)) (node (lf 94569074278532) (lf 11274616856) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314800843) (lf 8265096221399022469198) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105577) (lf 945864779774967878) (lf 2105577) (lf 2105577))) (node (node (lf 3020038157) (lf 1008895937198424092) (lf 9002893904764476096550) (lf 3020038157)) (node (lf 102815948431499) (lf 9297942725255005323292) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995625029) (lf 134155384815624) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 945837291111350280) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981044251920580612) (lf 981891933633462330) (lf 909828285167910968) (lf 10182981044251920580612)) (node (lf 1089971177395601554) (lf 6715398563727063498796) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555816989) (lf 1004418175557320724) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018081) (lf 1098989367538040840) (lf 17249018081) (lf 17249018081))) (node (node (lf 121508719763613) (lf 9150341744470226436112) (lf 9003002010946742485066) (lf 121508719763613)) (node (lf 11658900734477227884572) (lf 9150512897748741242926) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1990851) (lf 909832140035276850) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 9002857861673805905932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 765702101975515172) (lf 11074183301)) (node (lf 127005875364007) (lf 981879282806915096) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241787917) (lf 9150566962934502342742) (lf 6241787917) (lf 6241787917)) (node (lf 2007157) (lf 1044946177043005514) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 819749701120606252) (lf 846770193803214890) (lf 5301739535)) (node (lf 3020201997) (lf 7896134290838605381660) (lf 3020201997) (lf 3020201997)) (node (lf 134704470319253) (lf 860290892316508172) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329235005) (lf 828753594659684360) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642899) (lf 1117005970372755534) (lf 9002893916859104002108) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 136350985551916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890978005) (lf 882795693293994020) (lf 123709890978005) (lf 123709890978005)) (node (lf 3244301) (lf 7748299120674179547148) (lf 3244301) (lf 3244301))) (node (node (lf 10551960966120767406094) (lf 102264245534736) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1597507) (lf 136351925076026) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 105015709139000) (lf 16040927463) (lf 16040927463)) (node (lf 3342667) (lf 990868890010124300) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40133852209159) (lf 963877532305375248) (lf 7305793448880598712356) (lf 40133852209159)) (node (lf 57727112241161) (lf 113254932742168) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510223439) (lf 76972189384712) (lf 6510223439) (lf 6510223439)) (node (lf 138555110105300) (lf 1044950569250971730) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 44531361882121) (lf 13087653934) (lf 9002857882564526833714) (lf 44531361882121)) (node (lf 7449468971) (lf 783718698971414568) (lf 7449468971) (lf 7449468971)) (node (lf 16577650887) (lf 945832893937762316) (lf 16577650887) (lf 16577650887)) (node (lf 9445872513900345000124) (lf 882803388063301640) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550643867) (lf 702640708586242064) (lf 8117459212916736180292) (lf 12550643867)) (node (lf 16644513974) (lf 7896134299634698403884) (lf 16644513974) (lf 16644513974)) (node (lf 794719) (lf 1098968476817285156) (lf 794719) (lf 794719)) (node (lf 3473695) (lf 6789149493632830849036) (lf 3473695) (lf 3473695))) (node (node (lf 2214830105) (lf 981863889644355600) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 136354072559706) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 945860937725395004) (lf 15638257833) (lf 15638257833)) (node (lf 3408215) (lf 9002758786880050085908) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 8117450179329202356244) (lf 1138821)) (node (lf 1400995) (lf 9150566924451595370512) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 981901273039798344) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960527) (lf 1004423676336767044) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476770955) (lf 136352529055768) (lf 6936741474914936373286) (lf 11476770955)) (node (lf 127555698237604) (lf 6420241642551826022428) (lf 127555698237604) (lf 127555698237604)) (node (lf 118211795902611) (lf 12818448392) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710125199416) (lf 945832893064773640) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14161191059) (lf 16644595832) (lf 7305793459875714990136) (lf 14161191059)) (node (lf 32439284424723) (lf 981877083783888936) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139083) (lf 882810540257738772) (lf 138003542139083) (lf 138003542139083)) (node (lf 1827007) (lf 891820483057057800) (lf 1827007) (lf 1827007))) (node (node (lf 85837127663781805736230924) (lf 7895909104260166680592) (lf 1044943972181082182) (lf 85837127663781805736230924)) (node (lf 9224227824150620029082) (lf 117659421818926) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942181) (lf 93464864358442) (lf 942181) (lf 942181)) (node (lf 3195187) (lf 828739302619283468) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 6272640672762163413028) (lf 1409359877)) (node (lf 30239724199943) (lf 927833887449874456) (lf 30239724199943) (lf 30239724199943)) (node (lf 981897982089117834) (lf 8265105228598277226574) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679219) (lf 1044943978019749958) (lf 7852679219) (lf 7852679219))) (node (node (lf 95117487743115) (lf 878297596123529256) (lf 990883183661285414) (lf 95117487743115)) (node (lf 6862972516324592599178) (lf 113260167282716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 46734814781461) (lf 860277698176778252) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 747687700647411720) (lf 16980599019) (lf 16980599019))) (node (node (lf 117108525670533) (lf 117660831105096) (lf 990893079265935416) (lf 117108525670533)) (node (lf 31339772796967) (lf 7822203208151649861676) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369947) (lf 1044940126843371540) (lf 8389369947) (lf 8389369947)) (node (lf 3195139) (lf 134148203872264) (lf 3195139) (lf 3195139))) (node (node (lf 121508719730829) (lf 6715389541134645952528) (lf 1098993765584617552) (lf 121508719730829)) (node (lf 103916332482716) (lf 9298276001523035996206) (lf 103916332482716) (lf 103916332482716)) (node (lf 7047258181) (lf 945860937054306354) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 7748515293456293724172) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 107212047581200) (lf 6936804524210208047140) (lf 1105927)) (node (lf 8486322021408760414342) (lf 11677319192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465358) (lf 105013293342740) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724936103172250681444) (lf 115461539381328) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956871) (lf 94562832375852) (lf 8560172049193664806954) (lf 9731956871)) (node (lf 95119232770189) (lf 6420241649148895789096) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443416773) (lf 882782499154460684) (lf 16443416773) (lf 16443416773)) (node (lf 14020088513050675216444) (lf 91264834125832) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 963870385950048390) (lf 1008922877850550356) (lf 909830484191166524) (lf 963870385950048390)) (node (lf 1515577) (lf 7896026213243641315372) (lf 1515577) (lf 1515577)) (node (lf 121510733455517) (lf 909832139095752740) (lf 121510733455517) (lf 121510733455517)) (node (lf 3277077) (lf 6272631652368769122316) (lf 3277077) (lf 3277077))) (node (node (lf 1564833) (lf 117657408552976) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 14630469704) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 990896933730746424) (lf 16040911047) (lf 16040911047)) (node (lf 3457359) (lf 8560235083095773691916) (lf 3457359) (lf 3457359)))) (node (node (node (lf 40134926016521) (lf 1135014318145765392) (lf 8560172045895129923620) (lf 40134926016521)) (node (lf 31338833158153) (lf 123151745351704) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412305) (lf 122605478772744) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986667575) (lf 1044956072647655516) (lf 7986667575) (lf 7986667575))) (node (node (lf 87970662170764) (lf 927837191689322542) (lf 9002902918560800620594) (lf 87970662170764)) (node (lf 96218744414351) (lf 9297942731852075089960) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101255893) (lf 1004423672578670604) (lf 15101255893) (lf 15101255893)) (node (lf 1007711) (lf 1098976173398310920) (lf 1007711) (lf 1007711))) (node (node (lf 12550627467) (lf 9663873040) (lf 7748542345840383574084) (lf 12550627467)) (node (lf 1531963) (lf 8043735273822407524396) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 860288695038050342) (lf 1843423) (lf 1843423)) (node (lf 3195173) (lf 8560036924712169029644) (lf 3195173) (lf 3195173))) (node (node (lf 2214797329) (lf 7822347307946563190800) (lf 2214797329) (lf 2214797329)) (node (lf 98530627489893313900199942) (lf 138555109113976) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181262891) (lf 1044940129527726140) (lf 7181262891) (lf 7181262891)) (node (lf 3391835) (lf 7231952420594004721684) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 909808493958610964) (lf 1138823)) (node (lf 10773348923201055662114) (lf 9298275985030361579536) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 57729796874249) (lf 1008923970718318664) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958095) (lf 1098986074036666436) (lf 1958095) (lf 1958095))) (node (node (lf 11476885643) (lf 10940022812) (lf 7305739406784581795878) (lf 11476885643)) (node (lf 58827831894059) (lf 7895981168451274506268) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605092909203) (lf 115455096930312) (lf 133605092909203) (lf 133605092909203)) (node (lf 17249018101) (lf 738671705165299720) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161240211) (lf 927848737836482614) (lf 8117450199120411656248) (lf 14161240211)) (node (lf 11289920813158002606098) (lf 8265069178910537269288) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675210) (lf 1004411578487455764) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056893) (lf 1044942872669356040) (lf 1056893) (lf 1056893))) (node (node (lf 103914386186381) (lf 6420223621556246741008) (lf 9003056051943247773766) (lf 103914386186381)) (node (lf 4094124077) (lf 138550143057966) (lf 4094124077) (lf 4094124077)) (node (lf 106994141370981130044981282) (lf 1044940128319766570) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 9002839847275296391180) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 747687703466000420) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 1134999473395925016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436432453) (lf 9150566958536455831630) (lf 5436432453) (lf 5436432453)) (node (lf 16443662547) (lf 1099000917913403462) (lf 16443662547) (lf 16443662547))) (node (node (lf 95118293082253) (lf 927848736896958504) (lf 8560280133385698639910) (lf 95118293082253)) (node (lf 8633913991695749628042) (lf 138548935098396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045589) (lf 1004393985764278284) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315707) (lf 882795691481792520) (lf 16846315707) (lf 16846315707))) (node (node (lf 116558232961156) (lf 136350381572168) (lf 9002956965054864048184) (lf 116558232961156)) (node (lf 11437512781245968597014) (lf 100067101294636) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 68725987057749) (lf 1099000914557960212) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326211) (lf 1098999263142838280) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615939724) (lf 8264916043329066860560) (lf 8560280157574954451026) (lf 8117414157133615939724)) (node (lf 1135011022429847708) (lf 123157516910646) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 6778560549) (lf 1098976173398679602) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 8560181039900245147660) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764852231) (lf 10939924496) (lf 8117396144929766834212) (lf 4764852231)) (node (lf 31338833174565) (lf 1116988373152940056) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532717199) (lf 105015977697340) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028083) (lf 122610311200848) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706443) (lf 954870334929666092) (lf 8117477213021594533930) (lf 13892706443)) (node (lf 11611234445) (lf 774711499716657192) (lf 11611234445) (lf 11611234445)) (node (lf 134705007206549) (lf 1004411577950584844) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980598973) (lf 828755793682972680) (lf 16980598973) (lf 16980598973))) (node (node (lf 10330428900450345598996) (lf 981902379597906006) (lf 990895278289190972) (lf 10330428900450345598996)) (node (lf 66524279136281) (lf 837764093523214380) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218653) (lf 945860936114782244) (lf 139103322218653) (lf 139103322218653)) (node (lf 3424537) (lf 7305649320498383061004) (lf 3424537) (lf 3424537))) (node (node (lf 1564827) (lf 138548129792016) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 123159127523406) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 882810542942093372) (lf 15503777959) (lf 15503777959)) (node (lf 3244369) (lf 9003056020057410568204) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605869319544422404) (lf 107213926793240) (lf 909817290051633188) (lf 79791760605869319544422404)) (node (lf 7046897705) (lf 963883575726948376) (lf 7046897705) (lf 7046897705)) (node (lf 53331750363153) (lf 105015306240008) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 1098999263142862940) (lf 16712130743) (lf 16712130743))) (node (node (lf 10738606222) (lf 1135014320159031342) (lf 1044932977064804402) (lf 10738606222)) (node (lf 1071961176664260774) (lf 113260972589096) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136354475983060) (lf 1098983321835044876) (lf 136354475983060) (lf 136354475983060)) (node (lf 2105591) (lf 909828284765110280) (lf 2105591) (lf 2105591))) (node (node (lf 15944730714125) (lf 954842291477086224) (lf 945863679390908484) (lf 15944730714125)) (node (lf 11585104750433446281242) (lf 9298122878036193493036) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1843297) (lf 1004410480183771174) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 7231889365801174908940) (lf 3326245) (lf 3326245))) (node (node (lf 6509830161) (lf 9150512881256066826256) (lf 6509830161) (lf 6509830161)) (node (lf 118211393151111) (lf 9150593966940080570422) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925323) (lf 891820484734795844) (lf 1925323) (lf 1925323)) (node (lf 3375457) (lf 7748461254658811691028) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3309941) (lf 990873288056635412) (lf 1204363)) (node (lf 95119098552453) (lf 1008892084880637976) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302214667) (lf 1117012562409111624) (lf 5302214667) (lf 5302214667)) (node (lf 16040911055) (lf 909835982755938374) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 927848736091652124) (lf 8560136018197622521894) (lf 1155085)) (node (lf 90068884532266470469812234) (lf 95667980976156) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929188018558074372242) (lf 127556167467016) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249018041) (lf 882786895388639240) (lf 17249018041) (lf 17249018041))) (node (node (lf 46730922074131) (lf 1116999922186387510) (lf 7748524324844804292664) (lf 46730922074131)) (node (lf 133602945163411) (lf 8265123222106065813544) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956382669815962) (lf 105013293219860) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050873) (lf 990900775847247880) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914654638229) (lf 756683907067609104) (lf 1098989367538090058) (lf 103914654638229)) (node (lf 4094009373) (lf 1116988373153153070) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 860290894866645042) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 846753701128798220) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 6936741473815424745508) (lf 4630814725)) (node (lf 127005338443943) (lf 94562832187416) (lf 127005338443943) (lf 127005338443943)) (node (lf 5033730061) (lf 8265123246295321624660) (lf 5033730061) (lf 5033730061)) (node (lf 16846315731) (lf 945866978798223434) (lf 16846315731) (lf 16846315731))) (node (node (lf 774698310208405636) (lf 783720904101576748) (lf 828755795293700138) (lf 774698310208405636)) (node (lf 3020251149) (lf 1008892084880998428) (lf 3020251149) (lf 3020251149)) (node (lf 16443416787) (lf 801717705861644300) (lf 16443416787) (lf 16443416787)) (node (lf 9298289549712696230074) (lf 990882084149297160) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691192343) (lf 963883583041880142) (lf 882808886426894396) (lf 3691192343)) (node (lf 135802102669479) (lf 116559775957036) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369941) (lf 1004400584444756004) (lf 8389369941) (lf 8389369941)) (node (lf 3227913) (lf 6936642381429482881036) (lf 3227913) (lf 3227913))) (node (node (lf 778273) (lf 7822203192758487072784) (lf 778273) (lf 778273)) (node (lf 1564847) (lf 113262180548666) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 1004410481391730744) (lf 7047274567) (lf 7047274567)) (node (lf 3162439) (lf 8117477196528920117260) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 927848735286345744) (lf 7453331372673524531236) (lf 11208417415)) (node (lf 2751782921) (lf 15033171992) (lf 2751782921) (lf 2751782921)) (node (lf 1071978770998050958) (lf 120959097626716) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135043461982863572) (lf 134148203995216) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7600842263877932630150) (lf 1116987276527599660) (lf 9003056036550084984874) (lf 7600842263877932630150)) (node (lf 12684992653) (lf 9150359772062875484200) (lf 12684992653) (lf 12684992653)) (node (lf 12618104422856248573974) (lf 105012756348940) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549853) (lf 93463857414152) (lf 16980549853) (lf 16980549853))) (node (node (lf 6107144219) (lf 1008926176385433690) (lf 9003002003250161090620) (lf 6107144219)) (node (lf 66524279021593) (lf 981879282807144492) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135030266232520860) (lf 990882084351082532) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3440925) (lf 8117306059743079727116) (lf 3440925) (lf 3440925))) (node (node (lf 1826967) (lf 8264979093723850162192) (lf 1826967) (lf 1826967)) (node (lf 14228693186) (lf 138552693194836) (lf 14228693186) (lf 14228693186)) (node (lf 13282196222757368004648) (lf 909830485197799484) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3277139) (lf 738671708118220820) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1812045835) (lf 107214597963800) (lf 990882084149657636) (lf 1812045835)) (node (lf 128104447402149) (lf 6420223628153316507676) (lf 128104447402149) (lf 128104447402149)) (node (lf 63227757748243) (lf 107764957872136) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577781943) (lf 747674506507681800) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 1597512) (lf 9003001997752602951730) (lf 1812111379)) (node (lf 3154485265) (lf 123156577386536) (lf 3154485265) (lf 3154485265)) (node (lf 16644833494) (lf 738671709124853780) (lf 16644833494) (lf 16644833494)) (node (lf 2056439) (lf 1044936275599491080) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 1116971880478343184) (lf 8117513256112264724548) (lf 33537050976269)) (node (lf 138001394393267) (lf 9150593961442522431532) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095471648) (lf 860288695306485802) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3309863) (lf 8560054939110678544396) (lf 3309863) (lf 3309863))) (node (node (lf 15100813457) (lf 8265096187314162008080) (lf 15100813457) (lf 15100813457)) (node (lf 1035941177349128326) (lf 8043735281518988918842) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250187) (lf 1004413780731969604) (lf 16846250187) (lf 16846250187)) (node (lf 3490145) (lf 7453331363877431509012) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155659) (lf 3309923) (lf 7453367392674450538516) (lf 155659)) (node (lf 417827) (lf 9150548910053085855760) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 1008919572671742024) (lf 40136939708425) (lf 40136939708425)) (node (lf 2072749) (lf 1004418178778546244) (lf 2072749) (lf 2072749))) (node (node (lf 5033517067) (lf 117658683621400) (lf 8560280132286187012132) (lf 5033517067)) (node (lf 127554691580068) (lf 7895963154052764991516) (lf 127554691580068) (lf 127554691580068)) (node (lf 102158438020456222074355730) (lf 122608834625544) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306077753) (lf 891789696731021320) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 14631329882) (lf 846777890384609336) (lf 10134659219)) (node (lf 335889) (lf 837761894499958824) (lf 335889) (lf 335889)) (node (lf 104576584825608357357895706) (lf 860288693830090772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023615) (lf 990895278289027080) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 6862891436130552741904) (lf 9003056050843736145988) (lf 85837127663781805736280084)) (node (lf 138001260044443) (lf 11677532206) (lf 138001260044443) (lf 138001260044443)) (node (lf 1153045214564941984) (lf 909832139498405930) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244337) (lf 7231952416195958210572) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 8560280123490093989908) (lf 7158066364012550996100)) (node (lf 1368103) (lf 819747494782369816) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 9150539936938691559502) (lf 120410416439435) (lf 120410416439435)) (node (lf 17181819112) (lf 1004418178912763974) (lf 17181819112) (lf 17181819112))) (node (node (lf 3020136461) (lf 1135014318951071772) (lf 8560181054193896308774) (lf 3020136461)) (node (lf 129205167038635) (lf 100066027552796) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045651) (lf 860268902083624972) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 990873288056143880) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981046450943836164) (lf 1135014320964337722) (lf 8117477220718175928376) (lf 10182981046450943836164)) (node (lf 1089973376418857106) (lf 6862972516317008347180) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6241869909) (lf 990896931314827284) (lf 6241869909) (lf 6241869909)) (node (lf 2105569) (lf 115454224498696) (lf 2105569) (lf 2105569))) (node (node (lf 103914386137229) (lf 9297915697060171284496) (lf 9003056054142271029322) (lf 103914386137229)) (node (lf 103916399599773) (lf 8043735274921919152174) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990819) (lf 909824987639660594) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 7305793435686459179020) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 1597475) (lf 8560054952304818077732) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 1008900880973791256) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241689613) (lf 9298140915524447191126) (lf 6241689613) (lf 6241689613)) (node (lf 68727597867123) (lf 1044957722653294666) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154239499) (lf 878301994438541356) (lf 8560136020396645777450) (lf 3154239499)) (node (lf 4094009357) (lf 8043708243428550230044) (lf 4094009357) (lf 4094009357)) (node (lf 14832804037) (lf 846753702135431180) (lf 14832804037) (lf 14832804037)) (node (lf 14020102025499227619420) (lf 846767993437601800) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12282159239) (lf 1135020368882270286) (lf 891816085681651772) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 138550008840236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218715) (lf 1004410480049553444) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293453) (lf 8117234002149041668108) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 9664266256) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 138550948364346) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 101161445752888) (lf 16577798375) (lf 16577798375)) (node (lf 3359055) (lf 1044912086343876620) (lf 3359055) (lf 3359055)))) (node (node (node (lf 22541666164741) (lf 1008895936393117712) (lf 7453367401470543560740) (lf 22541666164741)) (node (lf 3825541157) (lf 116553870278680) (lf 3825541157) (lf 3825541157)) (node (lf 5436465169) (lf 122604941836296) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 1098993770618060882) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 837765199141748782) (lf 882803388868755506) (lf 5435957261)) (node (lf 3154436111) (lf 7600842277067709333544) (lf 3154436111) (lf 3154436111)) (node (lf 14430036119) (lf 1004418175020449804) (lf 14430036119) (lf 14430036119)) (node (lf 1056891) (lf 97861903990792) (lf 1056891) (lf 1056891))) (node (node (lf 14698127515) (lf 756683904919994384) (lf 8560181070686570725444) (lf 14698127515)) (node (lf 136351858475176) (lf 8265069181109560524844) (lf 136351858475176) (lf 136351858475176)) (node (lf 778331) (lf 1099000915631702052) (lf 778331) (lf 778331)) (node (lf 3490079) (lf 6936723446222775697420) (lf 3490079) (lf 3490079))) (node (node (lf 2214830097) (lf 1008885487811231760) (lf 2214830097) (lf 2214830097)) (node (lf 47834058006599) (lf 138553095848026) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016041) (lf 945859282216828988) (lf 16712016041) (lf 16712016041)) (node (lf 3424599) (lf 801722102901522452) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 8560172037099036901396) (lf 1204357)) (node (lf 1466531) (lf 9298140877041540218896) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 1008922871206674504) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449731119) (lf 1044942878508122180) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 878296495806578716) (lf 9002812839971183280166) (lf 13624254603)) (node (lf 1400875) (lf 94568469331996) (lf 1400875) (lf 1400875)) (node (lf 133605361361107) (lf 6375997448) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130805) (lf 990868890009567240) (lf 16712130805) (lf 16712130805))) (node (node (lf 12013723795) (lf 16912769148) (lf 7453367412465659838520) (lf 12013723795)) (node (lf 63225878470707) (lf 1008898681950765096) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733373595) (lf 882786897200971796) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445859000902036996286) (lf 107757508788232) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86322065875085) (lf 8264843985735028801552) (lf 1098987168514834502) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 119858445107246) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 945860936517435434) (lf 876647) (lf 876647)) (node (lf 3227955) (lf 7748461250260765179916) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 6789149506826970382372) (lf 2483101701)) (node (lf 56628540203047) (lf 963862685005709336) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053955576127045770) (lf 9150548944137946316878) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7718199347) (lf 1044943972181205062) (lf 7718199347) (lf 7718199347))) (node (node (lf 95118293049483) (lf 13087604776) (lf 8117513239619590307878) (lf 95118293049483)) (node (lf 8633913991695816810658) (lf 116558702215196) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135158293) (lf 738667311078342668) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 765702099425329160) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771907383428) (lf 119859854393416) (lf 1044936275599687736) (lf 85771907383428)) (node (lf 30239992635415) (lf 8264925065921484406828) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869853) (lf 1044916484390510612) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 990907372917112840) (lf 3219847) (lf 3219847))) (node (node (lf 6936696433977169445004) (lf 774698305577123856) (lf 1044956066809086032) (lf 6936696433977169445004)) (node (lf 138551150198956) (lf 102266795671606) (lf 138551150198956) (lf 138551150198956)) (node (lf 7047258149) (lf 990896933328093234) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 8117450174931155845132) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006706695) (lf 878287698908119056) (lf 7231952429390097743908) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 927837185984806936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929432590) (lf 105014769737770) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724918087124272316500) (lf 115455096930384) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745239183) (lf 107213927022636) (lf 9002893906963499352106) (lf 11745239183)) (node (lf 11611234469) (lf 94569274638376) (lf 11611234469) (lf 11611234469)) (node (lf 14295802005) (lf 1004410478438940684) (lf 14295802005) (lf 14295802005)) (node (lf 14020102025498824769596) (lf 990883183660941320) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 13745439023113) (lf 1117009266760155220) (lf 8117477222917199183932) (lf 13745439023113)) (node (lf 3825655849) (lf 8264961094718503436332) (lf 3825655849) (lf 3825655849)) (node (lf 139103053766813) (lf 909817291058266148) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293461) (lf 6789140486433576091660) (lf 3293461) (lf 3293461))) (node (node (lf 1826977) (lf 119856431841296) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 15033172040) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1044940129259290680) (lf 16040911015) (lf 16040911015)) (node (lf 3539279) (lf 9002956940865608237068) (lf 3539279) (lf 3539279)))) (node (node (node (lf 40134926082057) (lf 107212852920344) (lf 9002893903664964468772) (lf 40134926082057)) (node (lf 57728185999397) (lf 136347495497752) (lf 57728185999397) (lf 57728185999397)) (node (lf 6510223433) (lf 105014366601224) (lf 6510223433) (lf 6510223433)) (node (lf 16712130803) (lf 1044956066809110620) (lf 16712130803) (lf 16712130803))) (node (node (lf 87970662170764) (lf 927848737299611694) (lf 9002920932959310135346) (lf 87970662170764)) (node (lf 131403384971431) (lf 100066832859176) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711868629) (lf 1044940126306500620) (lf 16711868629) (lf 16711868629)) (node (lf 974943) (lf 846777889042399240) (lf 974943) (lf 974943))) (node (node (lf 14698111115) (lf 819734300642705424) (lf 8117477227315245695044) (lf 14698111115)) (node (lf 33539064487979) (lf 8043744281021662281772) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 1004403883113906214) (lf 1827035) (lf 1827035)) (node (lf 3227941) (lf 9002758782482003574796) (lf 3227941) (lf 3227941))) (node (node (lf 270361) (lf 7896134284241535614992) (lf 270361) (lf 270361)) (node (lf 98531217785703672605851654) (lf 1116992771199664182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355992209000575352874) (lf 1098983325056270396) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3490139) (lf 7305739396888977145876) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 7748542319452104507412) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 756690501989793816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 1117010363385823304) (lf 1663051) (lf 1663051)) (node (lf 1958063) (lf 1098986069003329604) (lf 1958063) (lf 1958063))) (node (node (lf 13624369291) (lf 13087506460) (lf 828753596270444582) (lf 13624369291)) (node (lf 90067113590792198824411146) (lf 8043555121041219354652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 133605361344659) (lf 122609640030216) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712114409) (lf 765693303332175880) (lf 16712114409) (lf 16712114409))) (node (node (lf 14161436819) (lf 954863187500105782) (lf 8560172056890246201400) (lf 14161436819)) (node (lf 11289920815357025861650) (lf 8265096200508301541416) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191345281055680184474) (lf 909832138022010900) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034785) (lf 1098986069003108360) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572230797) (lf 92368640737296) (lf 945866977925791818) (lf 121506572230797)) (node (lf 4094124061) (lf 6863008546213539004462) (lf 4094124061) (lf 4094124061)) (node (lf 1925351) (lf 1098983323848310826) (lf 1925351) (lf 1925351)) (node (lf 3424567) (lf 7231970430594467725324) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 8117315080136474017828) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 783720896249823256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241787979) (lf 9298140911126400680014) (lf 6241787979) (lf 6241787979)) (node (lf 16443662515) (lf 111063492853834) (lf 16443662515) (lf 16443662515))) (node (node (lf 95118293049477) (lf 954870334661230632) (lf 9003056034351061729318) (lf 95118293049477)) (node (lf 1417261) (lf 837755297430192156) (lf 1417261) (lf 1417261)) (node (lf 64327135043605) (lf 860280996711710732) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250203) (lf 891802890870751240) (lf 16846250203) (lf 16846250203))) (node (node (lf 954848892909928580) (lf 136352529055816) (lf 9003002001051137835064) (lf 954848892909928580)) (node (lf 101717107957927) (lf 102266124582956) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402717) (lf 860278799299035172) (lf 8389402717) (lf 8389402717)) (node (lf 3350935) (lf 1099005860212703240) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 9150359758868735950864) (lf 9003002015344788996178) (lf 8117414155484147122316)) (node (lf 138551150084252) (lf 136351656640566) (lf 138551150084252) (lf 138551150084252)) (node (lf 1892455) (lf 860290895269298232) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 9002902897670079692812) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 8560118002699601379364) (lf 4765048839)) (node (lf 22542605918217) (lf 1135002771930857496) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532684431) (lf 107764958093380) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641320661) (lf 127556167467088) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745222791) (lf 963864889196724268) (lf 990885382684540970) (lf 11745222791)) (node (lf 103915460010125) (lf 7600833269868454576168) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002017000365523092) (lf 909832137485139980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249050869) (lf 846770192460890120) (lf 17249050869) (lf 17249050869))) (node (node (lf 10330428900450345598984) (lf 1008923975214694486) (lf 1044938474622943292) (lf 10330428900450345598984)) (node (lf 3825541145) (lf 927836086473392172) (lf 3825541145) (lf 3825541145)) (node (lf 139103053717661) (lf 945846088077295652) (lf 139103053717661) (lf 139103053717661)) (node (lf 3490073) (lf 7453223273088327909388) (lf 3490073) (lf 3490073))) (node (node (lf 1826971) (lf 819734301850910736) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 136353267253326) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 882808887433527356) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342673) (lf 6789140490831622602772) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760605869320014209030) (lf 95668450738200) (lf 8117477209723059650596) (lf 79791760605869320014209030)) (node (lf 7046766601) (lf 981897974504865816) (lf 7046766601) (lf 7046766601)) (node (lf 12396644407632502259728) (lf 105015708942344) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577880279) (lf 1099005865245966440) (lf 16577880279) (lf 16577880279))) (node (node (lf 10738606220) (lf 13087719478) (lf 1098976173398556722) (lf 10738606220)) (node (lf 1071961176664260750) (lf 116559507521576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15034138836) (lf 1098955282677751820) (lf 15034138836) (lf 15034138836)) (node (lf 2105583) (lf 101160438923272) (lf 2105583) (lf 2105583))) (node (node (lf 33537051025429) (lf 963849490866044944) (lf 990899676335702084) (lf 33537051025429)) (node (lf 11585104750433446215706) (lf 8265123224305089069100) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12987084341976450695248) (lf 990883183862710310) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3162407) (lf 7305676342096147333132) (lf 3162407) (lf 3162407))) (node (node (lf 794657) (lf 9298086833846011674640) (lf 794657) (lf 794657)) (node (lf 127008023044231) (lf 954865381221662778) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925291) (lf 1004411581708681284) (lf 1925291) (lf 1925291)) (node (lf 3408225) (lf 8560117993903508357140) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335435) (lf 3342709) (lf 1044916484390387732) (lf 1335435)) (node (lf 94569275629730) (lf 1134992876326060056) (lf 94569275629730) (lf 94569275629730)) (node (lf 7181393995) (lf 1135030259721961544) (lf 7181393995) (lf 7181393995)) (node (lf 16040911023) (lf 108864469598278) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740957888523) (lf 954870333855924252) (lf 7453367402570055188518) (lf 24740957888523)) (node (lf 102816082665643) (lf 6862972507520915324956) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206032956583854226) (lf 127550328922120) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712016057) (lf 891794094777597960) (lf 16712016057) (lf 16712016057))) (node (node (lf 46731190542357) (lf 1135014320695902262) (lf 8117459206319666413624) (lf 46731190542357)) (node (lf 133603213598867) (lf 9298167911833444024360) (lf 133603213598867) (lf 133603213598867)) (node (lf 1810525) (lf 81370236452884) (lf 1810525) (lf 1810525)) (node (lf 2105597) (lf 1044943972181000200) (lf 2105597) (lf 2105597))) (node (node (lf 121506840682645) (lf 7600815242275805528080) (lf 8117513259410799607882) (lf 121506840682645)) (node (lf 8389107757) (lf 7822347324439237607470) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 882810542271004722) (lf 1990891) (lf 1990891)) (node (lf 3440955) (lf 7748479264659274694668) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 7231889378995314442276) (lf 10000375941)) (node (lf 100616656707719) (lf 927836086473162776) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241738765) (lf 9150566961834990714964) (lf 6241738765) (lf 6241738765)) (node (lf 16846315699) (lf 1004418179181199434) (lf 16846315699) (lf 16846315699))) (node (node (lf 774704907479523466) (lf 878297596391964716) (lf 7231970447087142141994) (lf 774704907479523466)) (node (lf 33538124898341) (lf 1116978477548503068) (lf 33538124898341) (lf 33538124898341)) (node (lf 14295916693) (lf 1004400582834143244) (lf 14295916693) (lf 14295916693)) (node (lf 2072701) (lf 1044925280483049480) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 981897981551394894) (lf 7748515319844572790844) (lf 5838675991)) (node (lf 100617327796375) (lf 117659287601196) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820701) (lf 860288694903832612) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 7231790286609372577804) (lf 3293449) (lf 3293449))) (node (node (lf 221207) (lf 8264925050528321617936) (lf 221207) (lf 221207)) (node (lf 499769) (lf 116560715481146) (lf 499769) (lf 499769)) (node (lf 7047274535) (lf 891817741928415288) (lf 7047274535) (lf 7047274535)) (node (lf 3211591) (lf 8560199054298754662412) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355901063) (lf 954852740864573456) (lf 846766895268331556) (lf 13355901063)) (node (lf 7046766631) (lf 16643981336) (lf 7046766631) (lf 7046766631)) (node (lf 1071978770998018190) (lf 127556167467103) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 138555110105330) (lf 990907379560972370) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1187857) (lf 1135001675037114412) (lf 828760193340211250) (lf 1187857)) (node (lf 846771849111306380) (lf 9297933724652820332584) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134471) (lf 76972189941772) (lf 14430134471) (lf 14430134471)) (node (lf 16980549821) (lf 990885382684229640) (lf 16980549821) (lf 16980549821))) (node (node (lf 6107389979) (lf 1117012567442522202) (lf 9003056046445689634876) (lf 6107389979)) (node (lf 136901614297257) (lf 1008900880974020652) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135028616763703452) (lf 1044940127917113380) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3490077) (lf 8560027917512914272268) (lf 3490077) (lf 3490077))) (node (node (lf 1564815) (lf 927820693310603280) (lf 1564815) (lf 1564815)) (node (lf 13222035588) (lf 123159664394326) (lf 13222035588) (lf 13222035588)) (node (lf 13282128667113555558440) (lf 1004413780195098684) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3293523) (lf 8117306064141126238228) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2885787659) (lf 10939334680) (lf 1044925280483409956) (lf 2885787659)) (node (lf 128105521160359) (lf 92369446043676) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438020456222141603906) (lf 107758515421192) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 765688905285599240) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 13826023502) (lf 9003056040948131495986) (lf 3422724115)) (node (lf 385065) (lf 136350717116456) (lf 385065) (lf 385065)) (node (lf 16644833492) (lf 1004392886789505044) (lf 16644833492) (lf 16644833492)) (node (lf 2056431) (lf 1098979471933243400) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 1134986279256260624) (lf 8560235113882099269700) (lf 51129237020685)) (node (lf 103916399583387) (lf 9298167914032467279916) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450596896) (lf 860290894329774122) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326247) (lf 9002776796880513089548) (lf 3326247) (lf 3326247))) (node (node (lf 123156108116112) (lf 9150539902853831098384) (lf 123156108116112) (lf 123156108116112)) (node (lf 1035945575395639430) (lf 8265096210403906191418) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250155) (lf 107758515519556) (lf 16846250155) (lf 16846250155)) (node (lf 3514795) (lf 846758099175309332) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p32743 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15cc22f434587760d121a4c3bb06910d2e1dd834a89330f5424c439187720e421c5c3b907150e261dc8388849b082c126424984160922127c20b049d0ace10682b28643083c1904325841e0c92250c3d50941126e1ea849a848f082c12343ff87a20ffa275c57109d50d0e1dd8342868f0eec1a34329841e0ca2191c20f06450c9e1078326856b083415a440187a210021fec3d107f90fe61e883f887f70f441fd442f87a610ba218c3d30861127e1ea849e8a3b15bc28e45198ade146228bc56f0a2d146e2b7851a8b0f15b42c352d387a24b4a953c3d5254d4a2e106928aa4e70824939520d8776483297ac04307bd47ce10591f2a5e7185c313525b81fe0c5492d8126a5e303d402c824aa5df0554976c7f90eab209c3aa52eb821a04da974c4d10cc91e5e4138796a5cf01640f052e5853e0e22971c165035d4b86123800b04454b7e32783db0f72207296ec0ff14c54b6e2658132a5b31d3c40e52d78c0616a296ac16f02714b4e03085d508014b4606b80d3004d0f6e1e383daa59f004c06152cd8b36006c12552cb8aca1c6c2bd51c982da472294dd29b14560d44581529b86ae4a6a964c6af0a9e1b9224ec3d509394b1e1de80cf23f14b1610485cb0186002c12652c383d20e5c0ad8186a58312bc8be52bf82de032c0f047618f621d8295ec15f0d5211ec282457f8aca15fa95dc5cb0bd14ae630986110b514ade3fc8825904e209295ac35906b60d4c51352b39e123a440be8ea8a5634ac49598181030639e2959cea702fa3a3a958ce9b1d0605fc783526ba052461425691b694c70f1c01d812524d60f6a24ec641093928ce5318a32a55f058c05781aea2b3400c8ac84ad2289127608b849ca55b0f4c30085a8960b010416d80c2871b0ee41c64a6386ae0d445824a3394c60d3c51952ab821a127a954c5710ada13e2953c56f0ae21262952c5d30b9e1c3a951c29f07150c561038314a5430f54086849ca53f1ac41c6522d8e3e48b294ec3d509394a6e1a78a60a53316f402985e100ea4a5e407873f8fe61cfa94ac3d10b920ff27dbcfb71f82112c7e45293a2d245cc225917aa523082c2e58248871f0ee41c7528f87721ac41c7528d82ca06d2945c60101320aca944c1f9016a03ca17cc3bd05f14a1e2d685e0852f081403f8296a50b0bd430dc61f0c3616a2941c20500fe0a72940c4130b5a0f6a93fc445088610e48b7527d81ce03a47404bb7a4fa0d441ad8bb6a4fb297c1a98a58a4f709dc12e8f6ca4f30ee43198637072149de1028087053949d610482d704491ee63f987b8a4e701241115271820200e42579207240204923a7c7f30e9d1f762d982010fba1f6440a882d0ee2206410c835d0c9d08960208224a4df1b7c32f526d8dc21324332526b8f761d463d28750a4d3012406152679e5e3cd42558f12a4cb165c2cc86bca3af17548eb52638b96490222ec56d01a21172930c0cf01e5497e38a83c2a38702d405791c300b2009a92ec7810ed5496e07b874aa4b3490438e870ea4af07f4110478b810e0a6a07bc82d0f1503c607b81cb01e1495610480450445494e06880eea067494c13682612065494e8498257209d494608b84a0a49f1cec3da524d806200ac7d5524b804e476c18e8346a4930b34923c04101854916047842ca48707340ef80ee8eb720d43ad52418d5a1aac2d44221819e03d2061c209044102fe05f800d0185092e105824aa47f023c21751d78416475a91ec5fd085e10ac00f923b8d6616a291cc15d0a0d47be2b980db23dd48de0478430a46b1acc2478518a4671eb43fec7ff0ff948c601f8107004d48be1dc86b9245b1844387522b8ade0ee435d870e8373196c37241b7836e071c0dc5229896e03fc09352278b5e0862912c2572447085c910c073243f1db439dc82f0e754876358870ea4371f8c41f8752a43309c410b52178e561eca90ac26b0572085a909c1ab0abd48460b98126a41f080415f821a8e631cc440d8650a41b19fc0a583468f871f0c416876aa4171894311870ea41312bc0808126a40f16cc10d5205879a18ac0808484a407049c900c7710e9b20543a651ff827e19a48fec1570d1647ee3ab87ff105147e630b82f8a3ef04f433583350d161e5441f882282731abc28c41338272003c09951f58d221a6c38751ed87a647b28f9c5cb04fe0cec02e824ca3e3041c09751ed8c02026421741098d720e2a083c109020e07823bbd1ed0eed47be310845c85ef0ef417b51c3831e066c05781e1020e082c05d8027031e066c8e1477f8ae6117239bc7370efd1ef641687c28e571cac3de51ed905a202a3c0c82d0f01203639887dc8f7f16f41f7472f8e5e20323c6c72f0f7d1de63bc882f0f1947ae417877885e70ef417951e98ef220bc3c151e7899e0f861e783e0a3cb20b43bb43df879e0f7a8f1c78f0f0b20843c251e1841208928efc10d097e04da8eec1450292009a8edc1470286009a8ecc6af02ce14628ebc061049947560858324a3a707240e881b4a3a3474488a843d224d474621f8447221d473e0e581d30369473619b8364842f080410b51cb8416166418d824ea3931bec37982a5071d471e37d86f302ca0e324f9c46f08e2118c4f951c580b2470e02e81e087c7010c1f151c1807e04da8dfd1bf238200ac0178f38a38346fc74a80351cf146fe0168033007239ea8dec1f70785) (ReplayFast.packedGroup 6 0x4ce639092a2a5db07d403590558afe4bb40ab4be197c24d3c82a8be90e4207f43718586a0ab4bf455981eb269e4d2c5a2905507261c6c29c857d05f620045c987af019e47e499c91bca69f4d2c5a2830513a54d363ba87baa697181c5f0534987b210648b553478d5210642835343816603c23abc3c30eae055a99fd1db06914cb6064844e97c32f841db53278d7614725f0d32717d24bf45f6932717d22acc0f5853b267e0ec49728b930e2641541c9890d121615f440087af24be0d345e88be117ae1854068845f265a07245db93430cf217449a2c6050b514d0e1a48347047e0c640789341816602b40134be195662fb45f4853b03d61c4c2be87f50f8e183c064844d089e105c20c83e717ca2f8435d81710a3a146c2448560a67f2acc5f6932717d214ec38981eb20aa0e4c4e983b108e615f4180880117261ebc30b829f24be4ce417a533d8282137299dc15b0a7607ac3fb875b0146062299cc239176d4c9e1db872715664c9c82a83b1266a274c05183011726185c14f82f50c4e0b7411c827f176e3e3299bc03f01754cd616e80f0863f1ad418f5333819a03d218fc169063e0e42998c0cf265f0a7c17b532d85ba03ca995c6cb10771d8441d5327a64e274c994c47117a14c9e0fe930b05ba0eda985c0f301a22f5c2318bd0a5f707f4930c0d101e9415697d8aff20aa4c2c5595055a64e4bec38f905524c22fa457f839303d614e438d857d04ce20043d791bca64f49845f492fd88de2f4297dd2fd24c22fa40fb8bed0e262bfc1c985370afa1fdc1818815168a4bec5e293018d4e1b2a97ed2fd24c22fa49808afe86870c641a1532586060bfc1838b451726274c0679288a60311cc23289d317ae03449449300a64714dc931d2630af949869308aff06064c863038b44a4c32bfc97e81fb0e4e161c0d69260a63f172c125531d8c2a034431392b508bd4c6e0b3851aa63317541ff40ef83a603ba98bc15d0a624c563528506a6271e9441c531182e21aec28d530f823e061a3acc7590fe14c363d687fd0afd1d263a487aca6170eac9805309819e0bda951c55525454c1e0ae8188a60b033c96f5303a46615f282acaff2602181c82a530186062d1297fc08f018148960fe8586a0ab41545f692ff24491d5e3ab87aca5ff415428f92fd254707ec2c35055a5fa2bfc82a81f9060e274a82aca5f17da2bfc1c9905517d21c4c0f8857b10021ebc1ab91bca0ab2bfc52f92fd17da0e4c1b5871506ae07bc92f87a9102a41549518aff24c30c1c17f89d324c22e4a97ecaff076e0ec497dc30705fe274c5c992e5819e0a7c96fc61705ed4afe31082f6a57b0c1c17f89d324ae2e4a95ac5c90bd14a8e16b9246a53320343db52858d4a1412940c43d20d149c62bd92638d96492e40a87f6a47b2054365505597da0e4c82a854917ca48e635286ca8ecf1ccc3b3522d8c2a117a914c5b125bd489e30a8626a44b14dc5f452158a7615ea907c61705e9481e41b875502ad470e01f91c2a3ef0eec9254a33877a4a12422c40d2531210e017922490830d548fb483f87724b9241ec56f257d20d62b392bc906700c494046ad8d5a48b2417c3bd254520b695a8a32904f082c9314821840249c23c5c5ed0f15206e2b392388f7f0f243df48178072481a3ffc5b3241d1fce10092268fdf0f4c91e471d807648a20dcc71d03711ec62d792148627081c18942138402084a14cc20505310a76102829c8537081414d44238796108a2bec5650af90fae1e483ea87e30f241f84237840608da119c203046508d610182348463080c11842198402086210ac2010429086e100821a862f081c18b4483879a120a1f6c3c907d90fbe1e483ee88ff0f3423f4487879a121a240c3cd0901141e2b38506889b15ac22647638f621d8a3d7c7b10f5d1e863d887a08f371ec43cd47598f621d620e2c7ff03891d7e3ff875e8f4b1ffc3f747498ffe1d223abc7ff0ead00263d280088f131e943c447758f4a1dd23a0c7a50e811e4e3d287928e671fcc39947478fe61d1a3efc7f30fbd17be40b85ee8f9b205c3e647e7904e1f9a40ac83510651fb641a87ec900b20fc4024735907e1cd23f5c83f0fd51f8e41f87e28f8f20fc3e3479d907e1e723cac83f0f29204e40a881a8f4720543d147d590421f523c3c8210f0d1d1641087448fa720bc3e94803905a200a394c82d0e511f6641687d88de321043784809908a1bc2403c8430de1201641e86f08bdf204c2f74595900a1652401c8030b291da640485948ecf201c2ca41c58ece07123b2c76503891d8e3b481c48e6b1d8c0e240098e6a0022399c73300111cb639680088e531ca400452f9808e134c1f045058ace141226dc56909b513762b484dc889f15ac2274485879a12122bdc5650af515de2b285768af315942bc52d58ade4b52965c1f725954b1613e92c4827315bc09c43e3879e0f8a956c20d25594a7e1dc929ea5570f5495542258412089293bc5ed24ed49161e99244a4a31904928523787a648da91fc3d3247d48d62b79234a3f30ef48fc4109877204228ecc54f23b1479e02391e685eb0ef417a42238412088a10fc209043d11862b98460855b083415642b1841a0ac2157c20d055d4bde1e983e28a2b15bc28a43dd879e0f72219c3d3086510b61e9842c88570f4c21551d5841e475222dc57308b511662b9845888bf)) (q (ReplayFast.packedGroup 6 0x88a9dfd3bf06c535b66b683bb077a2bbc17f8b82a78f16642f453c58c5a193a9e1c6df075d35b61dd8361278235b257bc34f15ed4f061a7835114494efe37d83bb0e0e4ef61b086a0a7771a9c40253b987322eea9dbc7950f4d4d369a68216892b16641fe8494a76b083410582f4892b125427553b388f61064293919ea6d318fc9b44ab3804e4b4455953b18072084a0f3c0a303ce06229d7c72724494db6064936ca75b19a409f84dca75700bc13685b3275301d49d3d21f04314e960b886bb0a310d9e3898366a747032c0668026a743056c3538374a73f19f41a5539d8a4210642329198a73719b40a08334a73304fc33484da8f3f1e5c3cf53978a862d161cd8b44a72b4e5413b826920ad4e5677e826b1d611e6e2bf93930f362002918c08d041a48c208ac35502294e4e1aa813d0cd60cd29c8c14b09d54e3e0f88156a71b19a43445389827a04fc5a64115827a4e22088c115022207829c5c48909f92b2e29b85390a422b2a50fc5370a72287a9c4c71720ab07c482a5387801600540605385877205940f053838a92161a9c0c165071d4dfe35a86b90b514df631080db08bd4af60a092bca6f70674083536b811a4d6e2fb82b0a6ab0ac4048808d01e54a3e1d4928ea6a71194239846f13bd4d2e0b2929e8f33050433681c50f320cca9a4c0d704860be29a1c051046d4afe31092be8ff717fc15947cd8f9a1fea995c161025606c2925c10b06410d9e2bd924b0d9108ee17c823b04860d9a985d2d105f14bf61ea83d30a2d4afe06d82f8a57b19b41994beda3de4a2c3ad4be9802e04ba3e5d34b0f951f3e09f87630f9d2f6e3af818697af1bcc37b851b17a3074c3bf4b93907606225a2c15b0d4e4cac0c4476780a216fc3b34aff90761b2205cc03f01712ace15082f68a0b057428249d383a6146a485c23905ea0bcc381890a921b08e417c890b83b20d223adc0db257d088611385d9051505660ac8be904424bf45f6933917ae2aca110c15917d22f6c4e981fd17a2242c57f822117260bec5a28607016a2fb43ad8ab29217056495e8be88f53185c16a82f68eb707a45ed89d30e2a05645f4872703fa161c28f8bd1013a2434485822117260bec5a280ad0166181416a82db2616074c3ad87a907860d3440ac81505054c2e0ac8be917b6274c0fe80f4a5fb2f6c4e983a126162aca0acd2fd02b14cee0fd9358a61707e40ac839f168a02d4985532983f203d2990c09905614a8e0838134a4c70ee49b55253a49615ea5ebc39d26412f469318bd102b211bc2318be917ae07f4929526393a62f6e994815997b605640fc92a3016a4d4a84dc1670a9206d21d5c10b026905665ed83ab1566056484d8b45073a0bec1818b9315fe033c30b871f23f2189c11c827f24c5426e303815997b605645a282fb17262f16067861705ee1fde2fb860882b32acc5f683a117b60eac0ac8be903fa1fdc05980ad0c0a0b5416d905f178a2bfc133836b220d2f161d590c517da2acc2a18bdb04422e4c171909b178a4c960e980f4978b027438a81e917b62434485875b0f520f0c1a6881581ea0a3406685e5049e16a433c91f68eb71c541d5875b102a4d743658bc50d460e3a3fbcbdb03fa0eac7ce80f3019603449a1860507be10bc89e843d229905665598bed0e2a0eac2a1915503d215d42be855d0fee1d6c951809d03124d740ac8bc50d760b541c752a381e22f6a931cbb7220d2f6e4e98bdb26a92f969a683da97b7274c0f983ab121a242c5f2932506022bfc5c9860717da2f6c05b80af25462f141cc926317d207ec39385870a92181491b91ef26914a8e30b816526ae0a7c1c786270d6a1ae42f285a8a4c7181c5f6871526760eac8aa819705aa498c35186a7071e2f125edc3011726181c5f6871503e60eac486890b25462f141cc86a724c62fa40fd87270b0e154c5ed8bd107ba0f6489e5263a676498a5f2c2b713a607cc1d58ab306022e4c30b860717da0e849bd809d17ca2fa4393862705aa0bdc5e892f501b6035c89e92951e0a101c8a34be5a6b614ec5f2537b8c0e2fb41d583a101463e729bcc6ff265d4dce0b08163004d1f263f687c8a51f059494752a3a546072c9b9537789a204d29bac10d097e04d29b9c165107e0a7c95181af02160b7c02292d0a67714dc99d53718cee1c3a9b7c41926db183c226536b8d6a0e349b4c63b0e1d4d9e02291e0a6cb17849b1c72f0ed94a8e0b292a2a6c31ae41c7535f8e521dac10d535d82b60e5c0c4533b8c0e2fb25f2cb450fee1d6c0f383ab07424cec0c48bc502b2057414f8be50d760e3a9adc53b0e2615f29abc29f0de61bdc1c781d3265d4a8e14f932f0dfe0e3a5f0c15b0d4e0dda1d5cbe1254607e41d5930b035a4d6c97e83ab97c24a8c0fc935707564d6e5f493598e4e161a1d5cbe1254607e41d59353968a088417d8b9294bf17dc15743ab97c20e4c1d583a717da2f1429b86a726a6297a9abcbe1254606b4078534997ae2f442a4855317ca10b45ed83e126914d4e38a81ef24c54c8e1628f78a547274c99489d317c24c8c39381fb0b0e4a8c28f854917da2f949a99355860a2d129a9c6a50e2a2f841c983a7178a057c1808b930c2e0b4c36582f71072036c3d2934717ad4d4691e87a8a6472f844e98be9060a2d141d58bed074e2f14353871b03ea0e4c991534f8a9a13d29a5c7e709b9) (ReplayFast.packedGroup 6 0x50647168c9d080e0ee4a1b8db1285637b416c93c2a8a350642d685ab1be631f4206944fa89e51446b68d8103be07341128ccb01da0af44d5545185b20b3c6ea8d81285650caa27cc7d01c651361128cca99131efc644944d0b5e16b46a1544d9c1e16d46af4c898f7e3224659544b86022b32a22c1050e5150b68fd81549caf17d491f4e238dba1972644cc891a86388c72b86991912350ca0c8d491abe10149ea8d3ea7834f045774e5787762edc72b4e239abe0eec6b18e2302b21a1c72bc3651a7d388ea1b8d3b1ac618b41038d5f0df60eec38386830d420d84a0c8d4918de014c01884050b7a0f1c12893dd1016203c39588030e7e0fbc2f580730892106c0718d4d247e32b2644d41907760ef46448e571c5a37cc71883c7007a50b43418c8304e2104c10c87730eda1ee43978833250e128c25584b70b6e388c689824f021a002c09a542da8320eec0ac868706ca36fa72bd445285a395c1dd8bb706ca373a72bd42d007a1bec38386a1193a014c203943d04a208643b9873f00e603a472b543d87760d8296ec4b725b950b61dd942d288e1a0ca1e825106c150f601e943d0431511e1dd8364a887014c03a542d880a16f401e86fb0e0e1a840ac944304e250b2a21cca10d0e31daa18c3bf1ba9386e01c815304da4ea2644c645288e00f4a188c891c36014c203944327ea373c136944d043236543b98d6d05aa512aa26c3b904da50ac10c8ded0ee61b7c1d782dd28971cfc677944981c601caa21c03d2885386e3229431007a0f1ca0c8e2d04e2104c10c87730f7220cc2518e1b1b0a4fd4a0c83bb077a50ac6ed86df0cc60a342cc8248a8570ee41b78bba9c3735b416a942919a210f470d4c89a83232746419447191209bc9fa8c7699131014a15803d078e080438081d507760ef410c876b0ee61db439587b90e5e0f6c9ee84a30d06199433086dd0b3218a42cf8635049e200c28c804d002a0fbc218841b1911511ea0c8df3288b383c63e85bd077609c4017840d04321db439785e10d062edc1b28db8a88716f4138840d285b0864a16876c898b0434262929ca88306ac0d38d5b088e32b2a1fc00b002e04d2a18d437283236cca188db1287e09c463a543fa88200f4a1f8216a8830ee415b8d6d1af60afc9e18d9ca87f10143b9876d0f721cbc1ed93dd09461a0c33086650c6a1b746d684a51b5d4efe1dd93bea87b1db439793dca8772f9410c4da587720eec1de82470492005c6d2543980a6054c03a543787720eec1de943586460c842cc8017049d50c61dc83bb286150ce1dc83bb1c2a50146cf54319b465014718542f811a0ad2a16c72f0bbd50aea0c85bd190550a61dc83bd284f180404c82b4a84b093ca11c00b07bd506e13d9254a7c71a0c1b28d9aa6a71ca43b582189b4b166419447bf996636941ee87bf07bd38a62d793650fe50dd61ba92769b0f357c13d8dce92df0d4c4b74c9981fe4f8a3dfc4a328320ee41dd83bd001600340078029008e01240218247049e09442cb85990b6e172c15a83290f7e32647168d851a2635246d185af058203fc10b87730e9e049c0bf84c71c51326668e83b907760ca41de82b50946361c6378c7318ea0b0407f82130ee61d3c093817f098e32626c3c3b907760ca41de82b5283610c46c3843f0102508c9a9840d098e39b29a9c20100a60f241dc83bb06524d4c395872907e2040407f84d9094236b2a11c4c71ab5507e3b587730e521d3c05081268f7f0ee41de82b519de33446318cad283e1034029842f0fe611243b5872b0f7d50863ef8772a6a71ce43b58073014a4ec26d2d35307b9361e68b8e1b1b0e32246a68da507920814160807f00a603fca0e93b0a83f33bc6538cd11976335c6318cad196e0f2410380ff00a6021c3f9941d8e661dca9a9c1df0e16506422f86fb039a0f7c0219243180e131c2c34c07a6a627cc603846713cd506e38081d50976131c28c541987760ef4a0bc5d500c2093aa0ac03902a64f8aa09c597002a093aa08c5f5246d503e00a80baa81b2f9410d43eb8b7a0faaa05c509246d50260b986bf0765501e26383e08c9b1dc4409864ca8070ee41dd81170c820ca29f2c3b9077a4f926b8c04907c12d461a88b509adb0ee41de8a5e9ad3049469bc35b0c9d340609292d90c9d32ce6b48d6d1a6e0ee4a018cb305b20eba659d4031ada34dc1128cb31a020ee40e681d51ae206bc0be93e6a80b18dc19154039ada34dca0193e9844a0ee40e681d505b21b8c9f454039ada34dc1128d01077207340ea8d71280606bc55483950c0e2a3a112c2db0449500e6b68d37077205f41cb839d19660b6c59b4d6b872e2f1a6b4cd6d1a6e01148f083bb0772492c6b58d6d1a6e077c0e683bd280635a416c82db1ae20dbc5c2830101da2712a01cd6d059e34daa00c4d527ff06a409953fd803a04d29fdc7450edd4f4625183dca79b4f3410c4d6da7a235b49fcc3bb27ef1a7c1b253f587764fce34c8364a7e306a48e053ef8dba19929f6c63527d71b7433153e983620eb29f3caa907322ad26b6cd6d04220a1a9f2c08d05594f8e09292010fe54f8620685bd00a60fc29efc039024a480410c53dd880a16f494352a189be4a829edc4df27b317241ff53d78c5e041424153d587764f4e5d8835114b54f4610882831ad94f3e10d93cd8c9e4f2e4098770a7930ee41dd8321001e))) (q (q (ReplayFast.packedGroup 6 0x16f43a247bf80e64a5c2ef47458812177a39ec73d006200ac665473d98fa00dc63143f1857231ca188c6352539091e1dc83bd098901d665983bb077a1efc123929104fa0c4403a83f10e8a1cf401e803118dd1cf61dd83bd0b96093c00b800b252209f439e8d6319065104268813690a70d441ad8bee8e7b16d41dd83bd2522094410c87730f720eec1de85cb049e005c005873d26ee328239ec3bb077a172c1278017001650644298e31080e1cf41ed485387760ef42e5824f002e002c9bb474587e201d41dd83bd0b96093c00b800b26ee38521f8c07506220fc470a83bb0e89203e0808d4887e30eec1de92910b96093c00b8015009a002c128941910a60fc43a28d3087e300f42da82190ee61d3c39f87b919120f6c4078125025203fc08081731a920fc463a480f82a6203a6a4c3b90776500c19486371ccd32262da8c8907b2386a644c3bb0e8a32821f8c3f100e2037c05d485387760ef4948827d1ac61d1634b8bb680eb0c441dd83bd0b96093c00a804d00164a44128827d2832214c64485b100ea35246378cfb080e00c40a984b72886493c1ed407580ea1d140a98d13080e4f52649c6830c9d01d62d8803d04321dcc39f874f00ea037c0388c69096e049407f810118ea500c64940758b6200f410c87730e7e1d3c03a874598d212dc3a2407580ea0fc420380bb1a2605cc25b81289913350c63e8d0d0b6600bc0a982190ee61d3c39f807101be038c66580bd01760adc0b988210246380c07f94031b3d214e18883bb077a172c127801700164a44128827d10a6350c6448d37899604d2644c5b318fa00bc10c877110261dcc39f8017002a01340058c891a6e01c406f8d85017534de2d98d371b0b069ca184d378262128c09884bf1c0618ac69b4c899c1216cc63e802f04321dc440987730e8e005c0058ccb058a038c6448d85015205cc2a181310ca212fc3158e029b0b01fc0408d81285237e2644c01700161cf2429c3bb077a172c1278017002a0134005929104a209f4a0c873d0b621d14018885307b620443dd80df0eea322410c80e31959322605e80bb056e069c10b8c83877e3502429c4070822387a3a2c5b118de320c01e82190ee61ee43a283da902300c41ed924f00e5203e64187458806323239ec4a30269131616f85f705690fc603a8071080e038c668431187760ef4948827f1b720eec1de929104fe31dc13e8d3f007a0944a0c8dbf080e172c127804d0b6a0c4410b87730e7e01cc0748dc486230adc15c94131af9091e3df8cb328320eec1de8c8928a21cf43a282b7048e2044128827b1b7231dc6df9437078e36942de80531b36081c6c2872b07e2136418885eb0b2e167c401824f0c5a18bc00b8dd11b9212f494e4311a83236fc63b80530e560fc426c82071b7200c41e383bb077a214c6e8831100f60054394824f020a16646e484c501fe341a188cdbf0e560fbc2248781040e0ee41de82b5101e10bc6be88031b86021c93b83110e51214ea0c8dbf18ee014c39583f1040e36e401883c70c5a214c6838803101e13641038c77283236fc0298db900620f1c1dd83bd00f6005400e824f0b321ca40828dc9097e4a726c2c0310e720b6ca2e48538c5a081c1e380ff096e0f6c3d9872b10061ca403d880f87720ef415a8dbf1afa0fbc2f68449085e370a123c20b07760ef497094190e7a37cc6d28745286e091c63a82cf05b231cca158c7a848f1d14a1b94190e7a37cc6d282471b460b3c16c8d852856376a123c745286e094439e8df3048e51440ef81cd250e0b6c0768cbb101e038c42952879be6514439e82510e8a091c10382db101d38b63308683250d203e01894191b4a50e41ed880f1c5950e62de83bb0f6a1cbca1c4e2d8776128c71680530b7a00c41e383bb077a4f74422880b02a61cac65383ef026a112407c801d002e1ca4127841d0b2e10bc66b480f8b7a50646d283bb101e50e67169286901f014c018880f0e7e51226f9c7450e7a50646f98c7d00a6103413c8811287250dc4078d9f0e7e513c665802b2891513e16b82cd1baa50ac6c0481184160eec1de92e0848f0eec1de800b043a091a3a2c73d28a250643a2825104f620446dc8df318fa014c2069439101e1cfc8f08029008a01d40a98d0ca87350646f98c7d081a16f413d8db904a251442f08687289d2046a0c8da51022516c8f08031283236943a2827b04a20114020945d28be038c653943919a1517e039807900a6054c689545d9b7e33040299448a8b74784a098c7303be07341de804118c603b415e94599356515e1808b229b4b10142098c8290231d0440894190e8a094413d8da5130e36fa6d2c74110223692a29c3bb176d36961dd8da51c5b1a0c5db4da58e8a09441dd83bd250e16dc127800b23c1261e2de85de8e7b1cf4a2a89871b29361e2cb8608930f1d141088d8723c232740ef81cd008a01046968cef01da054c15e80e312d11d161dd83bd048e002c061473da8a2383ca2a8d95040a50647168c9d080e014c01883c703be073415b82d905b637b467780ed00fe038c4c380730e721cf43a087290e8a1eec07c80a907b605cc0be84a31a5a011409b498799de32740718ded077207340ea825104e636946e78db128360dbc69681af02fa261aa09c3b907760ef4157941305595146a2894531b2a51561678d6ca8a7514470785b11cee) (ReplayFast.packedGroup 6 0xef45d98bbf17160c3c14a4247852203840e681d516da332c65d8ca7035e00f42da8d3b04361dac3b9874f048d08be03a820307720ef4117424781fe01d4407832d198235546ad8397078e01d410183b9077a2e14116872900f6091a117c22f045a1da439485eb00f60ad26adc3bb0e3a4fcc67a4d558772353659b8397151d34ee15b82bf1ada32da5b6c0e116da34ea69fc2b7057e4f946c04d3b81c2367c03a83b9077a31bc6c0870d86de1c3267dc2b7057e4f946bd4cb38882349a656c5f50c112ff6659807496db2db41dc83bd177e2e2c1ca8397167a2abc05a830113952db65b68d05096e36cc2568dad0c6a12cc9f58dae96db2db45fe84ad096e12cc6378d971b1e4fb46c84c838d321982634c6990cc92ff66378d0296db0dbc1dc83d9177520ae3d7882a85230ee41488d4101c234ec6568c6f1a720dbc03a83bd0e1b0b8c5c2429181c234ec6a182911a7e32b41dc870d19f6069c553c2dd07591c36656870d17fa20746348d630c5a2a9c5b64c6987720ca25feccad07721d3c5fe83291ac52ff61dc871d154e05cc1d64b6d8b620ee432886bf076606b46ad84411aa12a9e16e8cac8e1b2a9c6aa84a307721c346ad81ad07621b846b184b719f604348e04aa789564fd46b1470d896633ec01f870c901f0ee41dd8baf072e2a9a386c1a723bd0ca636f870c85230a4465643238466164418a42919a7601d419683bb077a31bc69c82e3170503860708329195a500c1dc83bb077a0c849258323003a167c31b82b51a72203c148870d85ba0eba148cd551a8633ec25683b90e1a0ef416e83ad035a47646ad84d7282235342818bfd174e0a445b6480f8772167c1de82b51a7235546a18cfb095a01d46a082e307720ef45c58b8509ae0e641cb8b950aae2a723acc1530eb10ca66d280e10652203ca264c63859a4f92407c3c71a92500c03a9455044a338c65b84ab101e33049e482510502318c6778051106616fc17187b31053479411a480f8772203c16c93e9075d203e1df8cc48eb3104c53143299ac6089467a40e1861603842da85b3286503863ac8d491b0a373c0708e311b0a35243ac8dcf01c2329ca018ce3095a0404625803d0c56368c10c8d6910510386a01807501c20ca4731880f04a612b40808c5f007a086441487730e9e04940a98c9c901f369473b432980ea31a4341921104a6500c641880f007a0ee41dd82190ee61d3c092812702e61e6419486371942054c34f8dd0a42300f41dc83bb096e368c10c87730ee21d3c409864f0c520ca407c92110f31320e25686971ccd31a6a018c69095a12dc6d28e6698d300f4a0183bb288e368c63482190ee61d3c641817324122edc6e44c89802a02f2641c3b907761e641904c699b4600f41088075044e0ee41dd880f04321dcc3a7812702e61e64194859919051e66007801d017503861dc83bb0646500c690924f1b4a34c431584ab0616167c6448d03189a00f403a820304a60b8c15c82170ed61dbc3c091e50fb21e1c3c58d17246e1404242847f061231a4002810303e603843cc8230a49f493c1df8d0aa49f500c1dc83bb280a348469884ab00ea0ef416e93e5017e340c0d682e30572135c5964dcf9b0a00f46a4940300ea373c12a924f1a42369469884ab0c5608643b88813250d493e03a8dcf04aa361401e82190ee2204c92192e100ea00f412a82190ede1e1c927480f81f2203a927c07504aa493c06f80750b3e18dc6448d9705c60ae418452e1896e493c31492878c9e1a0ca29524f87720eec1914e4d8dc618226e7cd851a921d646d18dce9c63369467a4dcf81be00f4a0183bb1c62373c72684b7249e4fdc731524f84321dac3ec8101105218ac2b484829c9b36941dd93f71ced373e01e821100ea089c6e78c531b9231dc256882900a220446e884071b7e1a5c2e48c82905320a410c4e319a5a4fe46834df38776376e34f83689b8710444084da587720eeca024da384a601d26c2cd490eb2500c03a8c571c06343401c8d851b4632cc414c62b095e04041e6807504061dac3b987710fb21d3c4098483090a4824092864f0ca219a409f86a50a6205740f287110d1647fc41480510f4a071439480830a0d368e31584af0072040403a8255043235a63b987710e9e204c6b44d85861650ca6a4c3b90776492a14ac22f052a200a659c253043132261dc83bd285d320e14185e88eb30ee41dd924b0eb1206e343864e8eb3320ca0183b907761d64690881b09565014698481b807a0ee41dd83bd06420c8c00e859f056a340c40d83db0f761ec63ba87b09037103c68e4759990600f41e380750b7e0964a0182030fe61dac3b987710e9e1ee44098c89096e20cc1ed840f1c9a1f64080862b241204944018483090a193c32881e5027e107c352852f10361a1c3ac815699130ee41dd8c89280a33d2644c03d00ea09643f987730f72322465983b907760ef404682b50b3e0c8a659d4031b1e12b41ed840f1b15322601e807504b21fcca0183b907763224a028e66991301d42df83b90776040425683230c5218dc1e3807504061dac3ec8803090a17b428094111c91320ea018e03079a332c03a85bf04b20c2c10183b907760ef4190924b064650cc07c801d1a1a18a42cf8039095e0ad43f98d810ed61f6440184850bda1404a088df898eb0b8c6c04c6f87720ef42fb942e8e8b)) (q (ReplayFast.packedGroup 6 0xc5c260862f19c503ee09485b5007a128c07d8d0b17fa03fc3b587730fb21d3c09384a3097a13246f2830f1bd103ee09485b5007a128c03a83bb17fa1dac3b987d90e9e03ec196822d01fe049c9f98372845b01d41dc83bd089104a62da803d1a0a36745fe87730e9e1e3c0c0882a81f70ee40e681d5077604a2063c5b5007a128c1dc81cd03aa0eec19480c71b3a33ec6d98bfd0ee61dc43a787b910261e8c1ed80fb0253203c5d781b30aae0e645dc40fb9b3a341425180fb025236b4904862b045d04a66ce8d05065e367468284a302520eec1cc822c81f7367468284a3077207340ea8b37053203ec329812915520e941a881b30aa602d43618bc3138a1c7623792ec8ca734140808dad065f060463a42998776049c09283a1045b0d449f18652818f16d401e84a300ea0ee41de82991a6237bc63080ff17fa1dcc3a787b9024e0f6c0b9818102f605dc4078e73065e0e5c5c283a1045a2f1c06385510ec62f0c400846f0af10a6603a83b9077a0a64685844998de1c3468142998c5a16d401e8075077603fc14c8bfd0ed61dc407b8813062a193c196868306ca36da14cc0ff0c5a16d401e829917f90ca62da803d1976329c6628d3b19ea03fc10d862d05331dac3b9877101ee1d3c40983170e3a08be1cd86508313091c02684a3052203841178299065232ec653818919e90ca614c84a308921dc440987730e9e16d401e83b907760b7464983ad075e05cc35f812701fe36cc6cd8bb70d06194a14cc5b5007a0ee41948298905713246d7478f8946049c08084bd1b5911262da803d17f90dce25184bd099237246e6830f8a5e0a5214cc0751976329c66080ff065a095410c876b01ee0c5431784bd19c508be14882470b6a00f402684a301c208bc65d8ca701fe062467a844924021e3a0c4c62d01fe0e4c2da803d00ea0a6415b82d3043632dc3b587730ee2062412980f70e9e204c64c83170e3a194432781e506e50a661878074845f0a44123804d0946038464986e1045e36bc2208da8845f0b7414c875d0b6a00f403a83bd045e365c15c82e316450fc61e1882b0d1108be07f82dd0eba01d4316822f1ac6095c1f8821a99270b746598d17086a347263ac4b91b5d1e3e1dc83bb0436086415b8251075e196c1b1444989460ee41dd812702e61e3a123c04d09460a440708d9f1996343422482468f1f0ec432d8364889303fc03a82dd05323854316830f84a608ba14cc3b92785091e6cf80751a1a091c1968db901fe00e46ea830f17fa162c2c68c6f1b020afc1b793b1062e08a43c7878505310c3e6ea8d9f1a1a03fc01c84a307761dcc3b8874f1026049c0c08e09099238541b285b30c5a324a123c07504a603fc01c8aa71c2a091c6ea830f1a7e084a187c0ff09461dac3b980f70e9e0c54093862f0302380c2608e08848f00e407f8075089208ca026c29101c201d4123804d1b3e332c686875d007203fc6c0830f1b460b8c1194b6d803a02f2553c5b30c5a086418a832381ee1daa119c3230ed608642c68589062a1de41194323a3ca03dc191430f861e332c0708d9f00ea0cb46dc8aa71c2a1a6436f8664954f12d470486e1835a2a9a224c75d18e90c3e665830f077a2e2a187c75d052736041718074845f00e42d98d6304310136123829101c201d401e85b516da32ec65380ff052632dc1178cc1065a095410c876b23ca03dc18a85910c5218bc11b8ce3009a015c66883b9077a137c1ff929d0b2e007415a422f845e12cc25b8ce919ea1b84634422f81c232ec1498cb701fe16d401e83c700ea0ee41dd83bd17662efc5c5830f045208643b58775045d0a4e07f829300ea0ee41dd83bd17662efc6aa8b8a852703fc2da803d095a12cc25b8ce319d233d431a829319820c4e34c926c852701d4196825504321dac8f280f70f7a0c5418985930b2208cc11b8293009a015c66884df07f6126422485010a12108c66b4b6d9ab6328468284b3096e36bc5b68db29943356c6b48d07194212cc25884a51a5a34c46938d209943356c6b48d071a2612b425b8ca11ce639b472f8d278c6a1a5c3304ca1896e12b407f8d690b6a00f41e3807504061c2c0ef8da304321dac5b68e671942014439480871c921424a0592450b3e126426f845e9a2701d46938b6d1a62094c2558d210b6a00f403a82191b0a1dac2c785b70b861ef468984df07f20ffc2248017093614042848d17010e108a683c07504b216fc6c78d071a4e36145b68d309b0b16d401e83c700ea080c31684ab043234843b588030bd617b4a058d169a0f01d42df82590b6a00f42588d3127ea341c19682190ed647946c24d8f80ea09642da803d077612cc25b82190ed6479455381ad1ce64fcc03a85bf1b9a0cb46c2c2e304652a9e1dc8aa69ad31d7468184b3096e36445b68d969ab70b746ad4d6387721dcc3b8874f1026049ca0486509ab70ef45c582fb16791d7616893e486e7150c3888b44831318b407f876b0ee61dc407b874f10260c5418b871d024a1944327832d06620dcc0f285430e22062434588250eb93556149822c996717d430486e319663472116c5b5007a0f1c1018229045a4d4a14ac10505292db61dc81ad0dc20ec214ac62f0909091e14880e1048e3754662803d0b6a36746858bfd0ed60f1c6378d7f052a12b425984b71bca37a49f68dee852b01d410183b90776) (q (ReplayFast.packedGroup 6 0x10e41ae4cc98ade15cc9228e47086e39c40219406998715b42b88cbf898e13da65ac56d194f15c427b4c9983e21c5c2bd8c93a56e1a2a633c13f03e21c4c977857a97c315b40e781d70ade156c1d281ae8f2b131c1ee473380920f7a398c8250d1517862b8856f0bc115661a583648943011c267813486eb15b42b884fc86e74b64328435d8b26391a175c6dd09aa199207fccf306ba16b41758cc90e661564655803b17c20f6c3d987bb0f6a47943a887750e5e0dd434192a901fe0dcc67c84c919da060409343738d061a1c10c8cc319620dac1b2827b065632d41b98c6681ff15c42b780f9020203fc6738cbf0c8212822acccf30e621e54175856d039e075c2b78133036a1b742ac47958e621e546738cf30e660d742d6856d0ae233e464984ab07b61ed439783750d0613e23cac5710ade1e52398ccf305d633241ae85ad0946132c26884bf19da33e467386c50c56324c1ed87310f6d324e0188c6697c3128c25b84ad19f2339c3cec635254d1e56086849a8e6709dc63345e187aa4942175c2eb04a216541358cb08b2b0b6410f42eb8bc20d742d685950b261ecc3dd87b505d603dc3a887750e5e33b41ba873319561e54661879d17c208646584be1843e09ec65a87dd8b7e177a3cec2b705b2085c65847958d061a1c67c86df24de199431486350c6e128c6738cbf02020c541aa81248ed31a0c27e473389960e922f0c03d007632c465585c185b24d9a2cac59305d633b41d284a309960f6c01d8caa8b2715bc2b985078bea10aa1d2c56d0ade1b8c2ac43758b5a15c42b993dd19aa4b4c65a85bf0bc20d762098c6685d710ec2238cda838b1374206868a82f31aec0b8838e82770b7405f40ef80c24c6204fc71f243901560e380ee801301241ee8009098e3af42228eba8013164c31583dd094600a410085b306ba027c55482eb0616002416088170ed61dcc3b887810fb21d3c409848524121944327817502fe1c4435286cb107220c43d2879d06ea141a004c02906ba164c2d983dd0946027c55482010c560f34004881710421dac3b987710fb21d3c409848509064824328864f0ace04fc0bc817502fe1c4435286690d9620dc41c87e70f4a137428380810e6601540e2400985d600a41ae859307ba128c04f80090c56010c023800d056e165409d874f241232641598379098e4ac209dc5b3103a04ea175c02906ba164c2d983dd0946027c004862b001a0bac15b82c1074a165615b85b30c5605fc09386090e9e1afc40e8650874b128c1d28c9905660db418b80f7103204ea175c0290b66128c55482010c56205c410876b0ee61dc48f280f70fb21d3c409848509064824328864f0ace04fc0bc817502fe1a943888669074a0c5c18a835523fe055c3a987950f3a1f8c39a880527362f8426e82eb0b8209641f4c05704690e962638ee8813f0d742c985b3001218ac1ee84a3008e00a400682c504361dac3ec84850a0210c47508503013d0d761ee80470202131c75384451d4508ae9d2851902ce0ec209dc6510d7e1822004c3dd008e17d400481011d4210fc04fc4c71d4d00261ee85930bea18ac2518049008e00a400580091d2a3a8410085b3010204ec3b5809e8277165c2f583cd0fb2200c394848309b20fa4653409f84360b042fb8e9680130f742fa80491926164c2d983dd0012081c2f5862b094600a41e682c5102e20843b587730ee203dc3ec88030e9e204c18a8483241219443278355013e05e438885bd23fd002625180490052335c67185b3155204ec3ba8009102e0b042fb8ed68277338c2d9804919ae165c2f5862b094600a41e687e1103e1da4241864f0d06027c2de83e9283e205c10c82c104a217a42fb8ee0813f002c2cb84d907fe17d478c843f19a100260148ce30b66128c554804919ae17ac31583cd0ea21dd49048125102e08640bc817f0582027c004813b04561654409880d0ca2193c24286a50e220d7490386ca845709442cb800b04561f7467a85f71da60e947614cf59df631d476a47dd8c56128c014800b0fba120c26c83e907fe3342671c0490bea324a66bc201040a17dc7574c939d7210fc6494cd1898e3c7264cc4c71dbd324e2638ebc8b27334479280491d82011c755810107ba128c014800f001a11e42fa84310a02335c3c087d9090a0a542c9858d0c523bb45548f0b1932324c771928306da0c9a66bc3dd008e3aac08080290e96128c66b812699a30f7421f8cd099af05fc668c4c71e69324e15b82c11dc617dc6494aa985922aa2659c127090a1f643a54ca787fe3a7a3c8c7df0f213286164821a993317dc1698c75274a0aca649c379056531d63718bb898c305f49044bfd8d5e14525dcc5f705a618225d7c67b0b512aa60be9203043520ae2fa842e8f7318042184103a6c6085a03ec3cd020601f439447a389fe194c3c7c7230e1d1b0e0b3851c8ca713fc33984f6889316f4206805307dd0e9619b824c86e716fc9a1432f8b7a10342f0429da4ba0a72194c33706490c8e3f0875102490c3e34184fa854b19fc9c84299807a086a123c035005e3a120b6c2a502da0e22117c105062e0c8c10d422d846a0c243c3877a831300fc09b8129803a030207dc253042d031e28492aa809b0a44070804d0946091c01e85b50312031c07d8cbb194e331469d80ff04361dac3b980f70e9e049c0c0839719d2) (ReplayFast.packedGroup 6 0x432aa2fc14b0695517628e84b90ac1516e0a084daa8a72a3c08f8b3ca8a304f43aa882502ae09dc90c4d5b9ab64a5aa27c2390509513602993e10e8201caa24d4491e9e0ae47b85449858a0af481d5447857a3d4aa21ce8b1f8e104c7d547cb8b0e071c28c444f8f96113aa20c13f09ba486e90d8156a87714ec1d09232a8730d4c90c4ec19cb645ea26ec13f09b91cee09e8ec08e5b01cc39d872ca86f146c28a816b25394c0e38d93031e3550ce38b943089bb0f9c33484dca86307c43cd542f8a8e146aa15c2870472507e1b2828ca833104c2069064a82b3aec834841320fd4e9e9d380709c5316f4714541380a649444c34107820e0532a04c66b06aa1a2aa03c53d0d9d501638d9054a80719ac09e91fca7f30d4459a53ed85c642f29c5d38b09fd08161718204a7d700bc681840d00a648828fdc15723f61a229f4c14b06914f9673f8f77081a3df2695c4cb1a554f8e01e8218905320a43b5468d8c961a321f4c5c307d143468888ef7080e446a5c9d0cb21a2101c76e437b82260dea0ddc1e90742497a0c6c15d172648e20c5c18b037606329eec1bf030d4f569b780610c42398a9e4c4d909f94f0e27f84fd097213aa9dbc1ad076d25be0ac896f06aa270a9d4c05d04994e869d08efd04be3b129d0c27704ba42629cdc27304b63ab23abc1ef0ead4e4604780bca70710347aa537782e20e429b7c06104954dae756825f1d7d1dde2df8d050eee177a969c71903de4b4a9aec1ef0e6141c675d907120d14d4e02f84e707fd0dee1bd83269ab700b46ad534783de11a492e53439eb2038c75d53198e2e07c42bf530d88ca4a9a958d04f25623ac2976c13d20a947a63528804846b47a411a52e180c20ff296cc1ff03c141c62039070a5a74e4c9db83c2a563101c82852ab86a628ea954c4bb05492b5e56b92a915a9370e0748dc2a5530f9c56c4c938e2e324a398c3c30e621eaa953c1ef24b94a860fb8c92a52f4bbc2bf528783ee105492e528383ee4972937c557017d49b60ec80eca4674b2c9198f1aa4bb1c6c9868f1aa4a34a5c039524f835a02fa649cc930afd487634c84fea43319ac345521187322c9a569cadf07322b4a903c0cf2651480e04680bca3ef06a40c44b37968e0e6459b51df8062104c6adc0511a0a356c03951d983f206ba8e1c0950561470610591c286e712bc1b9422f8c5e08ba3acc5ad0eb12ace9da8ab28477035c11d51bd8b4a47da40dc5ab1035363e2548d8e955300d4554519584f250526c2c5af1b09463601c8218813f0ee404f4c61806631828b3c0c926dd426e0af93469e6b1c5c4204e47828e391a681c02f1a05091e01e82469e4b0e6c9d04f1f897e4a8278ec1fb270520ce0fd909a8f170f1c4194205840a1e2a40bc201102d3c6e38d91bc9e330b549b54d1d82363472786c0d124593bee2b791d88e930b0c15c90c481d7119c06281f324be1d2407548a985f60bfc4544ee9841e0834771c3af1dbf0edc0b283909da74e5413382751d7d3b0e28484309ad316b401e8d688b8b17142e3870e9d2f153474b4ec18cd60cca75cc54926753a86046808905ed3a7e2be87cd089d3a5e2448e9582ce1462739c7030dfe190c95c4e7180be0fea733c1d1039206c224ac017028a1252731c5cd07f9397e02d81e09c8f08fc1a44e3183f203340f04e1b9cbe386c723840d1c61386e72f8e1b1e1e102478a4e5f9cc6391c72f8e309cc7386c7864e5f9c8e10548b04e319c6245e2723c4111c8d396e72d8405080646ca72dd195081e463a724c5bf0469391e2098407231938c620a840b22cd386e70d8f2b080a3c6a70dc40f08063c7a70ad369064d384e2b980d103c138260f781549113082c1e885d52481221e44388890b51380e1cb8ab09bdf189c1438de98c26093a6f2c6190b5137462c381c70396146c37f877e9b9f025c28784309b9b02341594dc983fa03ca6d7c1e926b936b638b938c9b5318dc32f4da58072480c10c4bb38fc6208a57bcaf71765368e37183b699e715c42b98cf29b2f09c42d79415000a386a05cc1a701713646257864e9b1f060436283729b0b09c410c4d75a79608626b7c5d91a4135a613782189ac715c42b98dc125a635ba6add1e50e7135562cf86089a7f00f4a1d4d3b811a0ac23a0c7410f81333e02893a881ff03fc6674d318b5e09ac2ef4d218e121be43134cab844a32aa2adc1a90ada15bc265855a9a3b347465581a90ada15bc2ad84cb1a3932ae68e83a51a4232aa695c1ab0265348607f92f9199d34761d28d1d044a32aa68ecd1d044a33b268ecd1d087608948f38cce9a3b164c1128cda8f3b13043ce4d1b85c608b268bc01d026d210e0288842874b164c1d24d13821604ba671c0350b5e0b141358216874b338c1d28d0b899632d2683c105062d0fbe22583ee9a0b16fc02882650469340e2d7921899f716bc10b4cf98c5e0cb418a4cf58bee0aca673c63709aa4faa1d2cce31a3602740e781d719ce06bc67a84c70749339e6738cf5887a3442673c56d0ade131c2ad4ce399c6339c2678cb499cf339c223843f1bf933ce6ba92d31bed339e7218cb5099e10f470643e1808e0f82671cd2b087e346a66bc5af006a086a66ac50305293346085832699930b3c9b342998b6a0a621f7c0570b860fba1b9c62b06e648221aec35d1c26164c72384351cb50d7672d8cc919e6))))) (q (q (q (ReplayFast.packedGroup 6 0x22f4a2b8a390c22185430988c90aea13dc43a8b3d27f2021243ac7031c8e48340a58e6310ea13aa464ca39069a0d7c59e80858aea1854a39871b03e2037c2f382510c2a182c2bf87f50f8e021459d8b23265a0f9454a408583e22d5c59488cd11922d2409e808491af233c46585a8917b185ca3a47cd91b2235c95c4121917e22f495c411d88d20f9c3e6857e810b15942bf929720aa1fd408e812101091f363e6932c936311d44d84a9581e24bd470d444f819211a42274a939cb63b024d9c0f107c6386a4c1c20b04120a0a0c2c4930c85055651c8159030a0554a2b8611275e15543044155830a05543089457275e154430441c5827e19a40f787190742497c3ab87ab0fce20940e243718ad6426c35486f0837f07941b883c282ab2a540c286150c22185c099945302aa52dc5498983275e151c54b842b08322a44231901482ab514c099947f152a061430a861102aa0d94a2b93af0a8e10ac7f88b3b08322d020aad47f152a061430b815503ca514c9d7851f0a8e1c645a983c316821eb40ae8bda82ab0794a29861713661c645a983c30f561eb43aa875f02aa06fc29f8186952b184c30886170dfe2a525b7c14b09f526ce596830113652a56a3f83b70266514c332947720063fe459b8a9506c9238608f81ef0742150492f83718f561eb43aa875f27b9061651c8159168623840c286150c2e0dc45b786351df651cc0f8944b0fea1f1c5bd8b2296df23840c286150e2e07c430b86ff0dee2dbc1c992c90dca147c2bd87f50f8e2c8c59d846516f52cd623291668a4b491c07841858e2e07c447094570e161bfc38486f70e0651fc2928365030a2dbc1c98b3506e21964372851f241615ec3fc879728a24e4c113828b159d0dc6309861106e12dbea5a92a6830b1c5c0f886ff0dee514c0c28393166a04f4335815528c61d5432287f90dca147c2bd4525a8fe238430b84ff0a4a2d4e6a683930c26184437f8a95a3860dc2292c6130c2a184437f86f72466147c29283ad0dca196454a45259e361eac3f392330c2618543088525152b4c3426d45258dfe1c0c32c831b0c8611e4247848b27322dbc2928a94830b514c0f88f1b0f561eb43aa875f02aa06fc078809d030a2a3a599c539246523865a1947f28ae52f459984ff0c2e0d9430a88e115da2d4ca39822091c31bfc7748b372466147c29188e111822dd2774c61103f2185c37f8165290a48cc28f852326aa4e0477488e116eb1bfc5ba92b8a90b0e4c9aa838e96eb48cc5ba851f1ab52dd6a4292329667185c30a94bb16ea2ccaa5dd457297a185430b94c1166e52eaa60c61103f21bfc0b2872d07263ba4919851f0a464d54470839106364ae2a5fc347068a051c12554bd968e50ec54751c386360e2c8e1838ca97751cc95354b983b203d2a5ac61528e5231e46388c525714ade37f8703063652d41a548e187aa0f4c28a88da91bf237c47085a8844307c4a2592b70441515e4d5861728ad52b62ab94ac8e5b184437f816527020e3410682b106361cb2a5bc3011519088638b82208e5b008495c40858f8e0324996936d0e6a014c042872ca96b07441c85477a8ee2d1aa59c03f025d52c6105820f06894f769ee81548de31fb437854afa7460782a35c3fd0549379630e8de4a43307b4a3546898e22192c344433582960cd41524e49802600840604d5b891e3a523bcc825028219149c64371918623042d443358c820d2a199d453167e195c0a041578cd604f41ad81ef0ff21fd440087550f2e209440287af02aa055c19a833328720f0c08e805106e239243bc831696a30d6c5a848d19ab6486243ac20f07aa19042d44221a862088490c487390e621d42d444db91a2234c2d441418cda050437f87030fce1e5c26d54ad8cb21b92839d073080e41b295ec48b09fd136e26d92bd08f20c2c32154ab8cd21a2a769ced304e64e52a50c2fb294152a65948301135d51a6a3489b4a94f029c6d754a585fe2c8aa51c3990d4e192c36440dd81ba0782a50c305137526c64d88469135d527e04882b096eb2d8c5b5846316ea13fa576d49f05f60c0c576549f96660bfc56f549d96fe11a45b547c9a1361f248b34b7b9676459c5a04b758dfe182c3818b8116fe2dac38b81f10afe1fe43fa87e70f8e13748b3932d26da2dd45bd83e5082e1224a4dc51d03a213aa2bcc1f1027a15e2a4cc0c9089f0504227483b9076061aa4bcaf308c62bd2a4ac64b17152e362768b8ca927002c00a81f90181524617d830315d53a7e2328e9ea91f0e7c1ad925ea4a7494c9804def81ea03346f752a786b64a9a227c3e70cda113aa46c4b90a39522e18182fb15c951c6a3884fea913520c51e548784d6094c76854858a5a14dc5bb548388c628faa40d12f22361014888547f86b628e2a3ec1011b4951ee25d84eaa8f30e8454c4e5b9cb6461c2049168a8e751cc5a14b2b85fe2cac2318b28a8ef192c59e547596460bfc5675473967611a459c547189120a92a37c27704ba09a481c52e19c364b8414354078e22192ca0340eb81460e8407549bf85f626faa36c2fb12d551ae0359440a8d30c045975467931e11944c45465936211944da5463a85a1a22a30c46717112e8e23984671745512e38b857ea5df007400b80dc8af34bbc2bc49a9a896518418182ff13515186a25899305f62652a25c307060a512a86cd0d90826) (ReplayFast.packedGroup 6 0x182c18081f310ee294c5d185a90a6e15f43fa87c7089a105c20c84f914a1201e3618b910d86055c30a83011746181c0ac8a5711ca2a5a361c1570c0e071430a86130c22125437f880712fe25ec426896b12fa25cc42585370e2207dc23285a90afa1fd43e3936d22ce105c4bc84f98d86050424984f8952f055c31181c50c26184407586ff02ca0e9c9c0838d0ef20b3c2d4831b283d201e24a861502ae0714303862301d61bfc4038165074e4e041c68779059e507c18d88572571295e1ad8a96900f49b44e889d5139227141cc930c838b055c3038807038a4a8250dc3011435293e1808a4e900f12544b681c5838a12544c28301153907967c680e31ded07160ac8ba503ca295c1808807171a0d6c0e28b86971b2e345c54ba583ca11e61808b9483cb056452b80eb092a2e9477d926d03ca0ec442b885508f107960ab885703ca1de6106820905bd079630a8807139215ac0f2925f0f4e11e4388860b1396271427693bb0cd2273223cc1e524be1eac40387110c2618442d488250fce272c27689cd0ef211e418d89c2974b12544ea49f593ea0c045d24a15975a285252bc4950c2a295c95e8b90846f015c11b52bd892a185452b92c902b1295e4e8926d03ee25b477d871b07861eb43fe8159254e4b9c52b9466a42b132c27f4b338a824c3a52bc711242922460518f848e13154437241b98602295a075c0eb0c2a055c0dc81fb0c46125444882db26763c6c0cb8b3316de1c22599c23f050d224607581b903f6184c311933b032e2ccc44841b983722e440dc849513a111e69cc938d08f2191473940eb82ae181c990815906024af45268615153a2e545c48b8700d603aa46bc28d06760a1a384c70b0e12235c06e5321892a18543118d5b1cc64bd470d89c6a60f13ac27d52e788ca27da970c1f528954b2695e8301153a50ec5ca4a9783ea0c0492e8b8507322e520dcc1570c4606e4479c2db051906e60ab862305b60d9430a8575050e082c19d8a97037121ae479886a96671c2c3848b3325ce093a5d6c30117594af61ad92a186022932946c117093d3bfe77f8407223149b60ac835b12d9494e8bd918f080e3cb2801c66b2005470e1d090558cd60d4c39850038e324a8278dc55326753bee4ea83a1130923ce18088f29dd3071c2c34ec1860221e272dc3f500c5062e3af818a9c8f0e843984a55860229525c8c3011721380e008801f017537be1d0857a9ab7002ca074d078c5a341a0dac1b5099606ba199c33309f5237e46f846508de24a26a6c6ff0e06526a5edc405130d2ea61a9887c974f07a4398491d86a224725d0c43b088e3efa5cfc11705492dee02b822c96eb14ec92949438e320f0a0a2c14509f9125607881570e161bfc38486f70e0602d405980ad05b623b445e86150c26181c90592f5051a0a1c970834d04162a5c0dc93af03fa12546f784fb066e1cb44408943113510062e684008e631c643984b5385c60fa25a0c02f24452cf638c935c967700bc9108212966701746f44aad8b9a0fe20a3c0cd028e018a551c019002a002c11f91db00c52a5e0308e62952b391c8de49c182b20d6c43d49b3928a118c49b494382b223f448181c512210c7610785a9063a4d020dcc1b909f923b60e494b883731c0c27581b907aa4ae2474ce031785239e1ad8a5a91bf250c231893291b317e421744958e06125246bc70b0e12022e045808903c111a64d18469133d234602d83fc919b17ec15848c9812a07820abc1570c2e021417d8a4c917b071c992489186ca0a2a0abc08505f6055a3a4c74920be0aec822449589d60f5430a870b0e121c0c95c91dd092a52ba396c4c9097239ca360caad08c62aaa2bdc35b16650cce2a993ae82af05643cd86c10c2e0ccc0ab8a9d117a2e420abc3330c2202140ab872d07260e5446488910af607e42ab928f1a764a32464c6ff0dee52b454e472d86b6185437f9233261a14844768aa311de2e840a092b882af021418183330c2a23241ca8157112215ec947820d11ca4ae22bdc8e911ce4ae20abc61511920e4c3058629153a1cb45c5856503de1c6429981570af51cb65c1872d170923261ad9233261a14cc5cf48bd8aaa4eba199c085117a0ccc5c888c78aa24eba199c71906b607941ce83c30f5a1d7c19993af0a3e151c0df811f174e029c983433386b61c641998ba8917b0d6c042839d166522464488893257121d60e4926c90e70d6c0e2480786b623823e6c30528d91e6e30886088d83021418286c10c2e26e2360c2fb0109196e17d83051381113e2fd932086670e7408f853f037d0886a16868a83734af4275415583e2512c3fc88250e2e04f43cd88d1022905062a68d5a82430d54110408582aa02142798b4302aa22f404285e70c26185430886170dee182c38181410d4213bc32b865b0f9a21cc26d812111ae237c0f88713023905060aa88bd010a185c30a860b06be13bc0a08a37147e28ec51e844f1485050630586170c2a22f40aa8085069a0d7c43a84ef0cae1c6c0fb84f30dfe4e2459c88c7028252d492e857f252e0e4c3fc83330aae06e20a0c71b03ee15943058b3f0cda050440387ab0ff23c6c965857f0d825272463cb4b164a04745a648758c261854308860b09b6048446b88c7089e13bc3e6408582aa22f404294570c2a179c43a861307f226cc59c487589e22d0a042c61702aa)) (q (ReplayFast.packedGroup 6 0x15a4315847e9acb105463f4d33902e4b6c6874cf7833e4baa651cca328c6385a651ccf70822328a67bcd791a66159c2b494631c2e00ec2218441086a33dc73a8e4b0bea502c7348101095a120440687b707b616d41128d64a8c70f7497a84c719ee111473a40898112023c3bf43eb8ad615a41f5522384de4632719d2991b6b159c2b48101090135e66bc8e171b6a0f826f8c35b28c536d66bc84cf1c2d35e6a3d8d650b6a328ca3a8d791c66014c2218441086a33dc73a8e4b007e06a40478269244536660d392fe9af351ec6b28ca328ee35e403083d1041600f42da8443088210d467b8e751c9600fc0d4808f28224bfc0138509056e0b7416a810b1cd237c46cc822f1b69520623b87d58faa1dbaa3dc44319ee011422084351cea392c16d81a925fd51de2da947504ae01440748dc31086128c15b82c5088233dc8fb8e74a8eb10448f38e16862b18bc18a546f859e4d6a14bc2c706de0b8c14b40fb8b6a03eaa36c02b00e5488e01780c101760adc06f9222a8cf01248f0530383ee4c0aa30c3bb0cea1c3aa2bc61724411ee604c87b8a8a70184a2b54198bc616a28e2c7270c2a161c0e5845e96db003c5b650cda38a093a864d2f523ce06c276cd0c9219a103476c5073a8a6506483954578baa0ff2a29cebf1d6a101475b47fb87021feaa07c61723f2503c17a54378b2e17a25e5cbd3286e2f2a9e7c5b3279d514648894371201512e00a80d3049a47e2a1bc64b02b150768f6941d085d50be31e86390e1d50b633b870f0c7a13aa927c2dd249d507e41591ed283b034c17b540f81a60acaa06d2950b92234403091f8a7f70a0410f53f98b9609329f4c6330c621c3a9eec27f25754f563588390a71b04ac09692d0a71328241cc89daa6df19c433785a8a6db1c8c96b866f0caa1a829b5c23912160b3c142535d83b2117a9aac61526971c9c313532d813a06ba994c6e303614c9600f8430a6430344994530f8e3e1ab438786af246d4c366e28cc1088636e203cc1b1013a013203bc4970a39000603c800100ed4b9e1fc8aad224717443874eff9dfe448a8dcc0ef05f2188455651a7894a12c48dc4503a34e46ec28191b8a40300e410c920102454b5659c88cf873e2f4a465c8cb119e009a964c59911a14af61ff805b0efd4aae2fe842aa543178c920528d8bca4902910c5e723bf1c8c31351678b6a12b408093de9d83038c1628ec100e1455e100825700a244d6a0e821292e752044b99117080644825c6c1a917194366357942e8e770d5439d43358cfe0cd285ac60f265936160178d8482831acc0a050998cfe4fa2845c5d526dd2fbe1d4934a96072c0c1ac8bee8b9f173c9ea4bef869e2fba83cc44708823e327dcc43b1f713d5e7ac84351ead41ae01e940c8e871f4c3a14fdba86e20ac00e929d25a91f3e064856b22ce05743e74bf5869e0d645fa4fb59fb63ed4138825721692c462e7824896072c441a98b02a0af2c441ad8a2a84c73a441318e7c837f047c0df503994420d6c56e503595a22b6c510811515b93a1e74384051d2108be1b7822ea01f416421e905c9feb4b544154f31896212947984fdb9d9e3af412c8f329f6b421c132903697470b8c5d14edda8de521c9b54ec1a43e084a5f2c2990b6a00f45f24ead8b62422a5d6cfed1ff212ac7fa4a63820212b45314bab895648a25d2cbab174a3afc75682631d612e965d2826f04aa3b425d2cba51df92eae5d5827904c209b481c4bab975640bc1329056975709c412b90989753173c1254ba584b23b125d1c26523bd2e665cc84b7095a44d25ccd119095e444a5cacb951d3a3a942558eaa972b2e5425b84ad1e612e5678b84af1e21294612b8a50971f18b43284b8d807e130c9754129801e04a25c4c62b0ca12e1e5c38f091d6609647634b87970e418c1329030970f095c138909c96f72dec8358fd9095e41ba5bdc4351fb612dc83c4ae785f62b9a5aac2a509f92d4647688bd01ea384c4684a6d956e2d445368eba96a309841369034956f425c82982571ded2a5e897909704ca3bda536c2551d99295e8888ef7082644ba52ad00f08223aa241dc83b1db23b842078edc9077436420a883a94a7294c7848f01081e3c12529ca53082a104c89e4a53a28610448ab4a5180a2293a466c2ef1199293e01792210431287601d84b724512856320928c93eb4fec10949cf939e0e741cb8b54939f2a441ca8ab693932d449558a4892f313fca3d84fc92e752042078409221925ae008801f018124760fb81ef14d912564358494911b408c255900c90ef13ac27e486b86b62ea2425c4071f6920ee20890cc900f42fc76b841121891b2e3658441086e44ea365d14f086a4502361c1f703de07a450e457d89fe123427e41b98a5a06e229ac6a702b620ec36544f98b862dea24ac91d111911361808b86882f123c2b04367887a44920e2c4c71ae103ae325853506cd031607581c5018a055c30386150c220c0478d8eb90856199420b8b95292a2e24a308b8f0832467220bc1c5018a4cec28f8eb901d60c040ab86070c2a12544358a1513ea2eac54b81b9173103ae0e280c502ae181c0fd861501d6125499d8f1b1d72147c20b8165074e2a5c0d78013004a04d220bc9d51392273c4e281b98e2a0e6484d9313260103160ab81c50c2a184c30886070d86201c0dc8a4f018a29543888ec10dfe) (q (ReplayFast.packedGroup 6 0x130c42084b700760f6c23887d11896013416d86088fa3185438784e90fbe384c42f44c38f661f643e884c31a451f463dd87750f661f6425b8d7919ca182415b82db102e355a370c7dd0bea1cdc28683d30dc2132c2a689410fa221066268563088632a490584e50fbe3c3470147d192821cdc65187d10b62143401d8e17080610446428c4909ca21024a0cca30dc21f44265822f0e6e16c4442cd2f0076207670b87d38822327a3e8c6e10a9a13bc3ee87370a1e143428485f5045e39941e9881d18b6158c3e880df0fa520762b284e50fbe389420189308fa7185440e87d28fa3316c3e846e199461cdc28486e1096e12ac6918885122f110c6724885835200fc2b0860725fd1b863ee8ca3045e17d439b83d70a120f4c2b185651296110c370888519e239946bc854f0fc20adc16d877505323582370c5650772312c63780e1189e31445ff86e106de3152442c3d30bea14342b2894b0fbe21062b1920a8fbb08bc2fa87370a1a0f4c2b1842f247e007c2218cf118961f723eac6430b511ed62e285a88e6f143428485f507a608bc65185630e6e128c3ca8e1118ae38142578d0f0f6a16042a487d5085e185438787df0047004401181308fab003468b47b58e6e128c28685f5045e0f7470887b518ae158c30a87a28f6b315c1e9856b0ac6159442047378a1a17d41e9822f0ad6158c2b287370f6a131c7088c570faa21064a087dd8fbe482a3eac3d30bea08bc286850f0e6e1ed42638e110aca1f7449887df18ae153427785630c2a1f543e980df103b139c22992d88fbf171c33b85a88fbb11c43eac50d0e6e1ed42638c57045e38442fa83d30fa318943e847d3a6ba4f0a3e8c6150ac615942e2870f0cee13942d48f0d10cd1ed6117856b0ac6159461284ff0ce60f747088c570d361ec630a870e8e6f143428485f5045e328c2b184ed0b0213c41ee8e1118ae38142e28d790bd21f84128873718ae38441e985630dd2482c33b867f09ca16a495689171bea253c4428d8316a621023c4cc350c9630da31ccc1b0bdb11c4505449989be12e42848ec30b3e1262211c5670ad2304a117c423045d136e2f985f50a2911de2fa85a888474f44651842307be01241ee84c70976326c6ae8e611b0a50846bc442387be328c02184231af21114672844f89760f72211c049008632543f087751b0a1114657422fa53211dc65185ab045e10d421184430882113c16d808f09b617b425b85ab086a108c16d808f09b617d415b86392816379c7348d57007e06a405d80df0fa918e66ae8e2b193517b616d82b70bda41ac6ae45ed85b617d415b940b20d6355a26dc5ab0ad615942558e171af200a401e803b0fb6357467e87d30352518c05d444f886a108c2fa85ab19d6113c6728e1700623192227c5091d86003400e8093012e312c2b184b91c96126c25b84e3195233dc0f044238846110c66c442388820adc2d5809d05b6353c01e8e1717ca0afe25b8788845f328c2d58443088210d411782bf1c82113c2fb84230bda136c6ee45ed8ad61594a31924e884716ac3e887d30e561f643da83eb0bda35e41ed803b084517b625b84ab0845136e2d586391c7a136c25b85ec89b716ac31c8e3d0f62136c1ed87b309721cac24e83eb09be38723d8c3931b12369c084836f09722fda31cce1709b700f401d8d4f26ce3462227cc590b56158c304871f0d7e1b8c6ee844f0c52136ca1787dd1c79136e30b8f190fbe3622227c56b089e185c30a86131e32136c15d8d88889f182438f85d90c4d0afe2d5856307a617d4a08923f0c12185438f87d7002200a4020803f1c2e0134987854f057e502ca178d5d0b5217443d842bf8ad215947308d230a8e152c25b8c3a845f158c66c8c4b19d617d4304871f0d7e1b8c3698cc7057e08bc31c870f0c2e113c65c87df8576021231cc6290c7233943eec4ab1af219443ef881c857f1c7c62585630ad21594309870f0ba219ec15f845f012610c476185470a9633942558c3a857f15ac2b485650856151c616422f87a64ab42d48cb9003e08241078ec3195e32f4672803d057e08ba3ebd2ff011e48fc99080bc8f1333647208e3d0bdb2e3468c44238b3e17d471e8e1d1e3e3462043c56b0ace021c2f684228e87185422e4477a5321f7423b82251999153e30486150e3e1abc3878677175d11de2b385650f12343c23b87430fae306c21c80a7088a37ec55e8e0b0bea153c30447d78fae17d421c8dfa8faf1d0c30493390ace029c2228abb0a8e382a3a1c5670aca2d745af8439088a37ec70585f50a8e182223bc0330ad6159415b82cf05b2360c6eb80e700fe05f423b874301511e262b58565008a17046eb9367056e0b3c6c180e708ee1f5c3c4822304a20c2417183bf1ae6506c6dd47dda532351463f8d851a8a09c40178ca30b561dac3b6872b0e5e0fac6fa94751c0a137c07787dd1ae551d63b9873f0ed61f642b385690c56121c00280e900e5518e06f8476a533103c20a8c9518fd39d63158d790fb2206440d4c9587be4bd41ee8c65001212ec64a4e2b8ad6159407494811a051f562b5856504d60b0c23b87d504291f0625384b50f8238126ccc03f1b311f0678f8d0e8f6300f4715937d07d63c643e087b11b25379e16e8ddd2816379a734cd192816348a725c5671819130e2558d78818f130c0634e1789560f6c94c8d798ace) (ReplayFast.packedGroup 6 0x1e26011822f19460afc70886230f110afe22084ab088610d415f4789804608bc65185631c22315c6fd8439086e333470586d30f821714387896b1c9219dc96b41898e4e062235bc4590efe137c1f981d30d6614720c4c7b109da0f742a784f1004608bc651856b0ace0f647088dfb087210dc6668e0b0c4606242af81a91a1e12bc70284df08b21e220c4c4ed07ba315c2b18f1d0f8218240c486b71a1e1c3c25784e11c091f0615b82db05aa35146c180870f8634ca3d8cca309e213b45e545859a9a11622a7c4f109da08bc2a785848d671acc35b85a88a9f153c27884ed004608bc377856b037a245c2a385490f62205c5398c290f822b0a40bc56b004613b4278854f045e245c3d885490a8e1bbc0de84710c2a11744ba8a0113161f061ad8e468f63309c238874313fd153e11784ed09e21614011856b08e21ec439385870396088630a877e804708bc01187c10a9e13b427888630442245c40b85858b0a304240bc56b0ac611c424987b1a75e27b2249c3d3128210943938587244a071c0e6885f0926179491d85188b0b15ac6018a6706b61ec407492fb13c1088601187c10a9e13b443183dd07a608bc651856b0ace158c4a788170b0a192c1108a6b14ca29c443f84250e421abc3ef85870c460734387422186b6088240bcca300461f042a784ed07ba0f6470584a7088a38145fb84df0bea471491f458589da0f749ac856b09e230242b38c1d084a24d42b181cd0b0a07ec2498abf102e2eba2a7c023045e153c73788410a9e08bc6118023045e153c2228e6e902f12ac2588e608a9f1f040118ca30ac6205c220844517ee4bd462b941116a6023c41594110bea315c1e985630aca38142538d790fb22064612894b0a9e0b7416d8dd718163512612ce05094e35e43ec881909ae08946a28c0b1bae0b746cc4c0b8b66129c3628b8897ef0f4c2b18ccd18960f7c2fa83dd001a00440148049086210bc25184bb195e153c67285b3056e35e4a10821a902f1f0401183d31946158c62e8bf723ce0f7c69483dd001a004402484a30976357473085f5105635e421887e10a9e1dd415b881697ef008c6518e0b0b62110c6758bf7044a357401e8e170822326a5fbd411004631743e085631cc22d4e27085132415255e6c982e31aed218e1178e6f0882111470892f719e121062208e108f83218c2b28569181630ec5a98567188610944ab802307a608bc651856309ea305442083dd0f1e4dbc1ec84511c16315c34d8bf70f81302e5a985670aca15a44318c43084a255c01183d3045e30544208471140a302c2d485c91cde11042228e1118474bd46784c0b917a48d2431cb53045e15a46118863181613cc60b8a6906b61ec407492fb13c5218e1178b530046308c1e986ef0ace06f42b484710e4e161c91281c703f61f54501886312ee48d44c684f3238a10942d48a070b920d6c737822103021cc2611cb530046328c25183dd129e109a5fbc6b30e1d109e25185670ad213ec3928587244a07ec5fb8c1313c62ae421380a30a7e33ac99b8d2897ef15a423883d9131a2ebe29f8e0a861f128c1874b5380462aee2b58569180a15a42b2856b185a11c49d789ee8f6b15a42b2856b185a1c949128c0508e227ba249c3d30a26124c3da494f896e12d470549418bd217248e242218dde06f40e186e90441245e27685670dc230fc53c8c0d06b61ec403592fb13f52216068845e8f1f39bc25884b51c220f8469744c38b62385a011c0230ad6159c2b484c310821e3c6158c1308e23c3450148418ad615a42b28c2d182a11c47868a048f1f130c011856b0ad215141ee878f184230141ec8df5081631fa3c7c023098614242a283dd0f1e328c28685810a8e18542b1856908be077c068870f0d221f5440e84711832192c60b481d9412192c50347d5981611c44fc478f845e328c2b48e651c5e384425584031815130e01183d30ad615a42b284c30a12143440e8841185a11443ea85690aca255c2b184fd26de1e3a3eacca30f2a1f52420c50f0a1a1424011822f1946158c2a285830b020f74420845308a222149a981e10fab315c3ea8031189122162b185c90ba2317c38748418ac60fe497385c918bd20762cb842507f1130e01185670ad2304c2388a030bea15a42b3856b1856114c2b28c43246e3722011c3d3045e159c2b185650bea008c261881d085610c4006801f01260f7c7088c570fbe185422f87370b06306c2388a0b03f2482c369855c903b008c3eec5f51039130e01185f50fba130c40ec09708611f762b280230b061f462b38be28f631bbc0de81c30dd247f2271c70308a213aa261c0230bea10ac26184df09c6077c385845e89c7130c27185f50ac607840498ec28987008c2fa8ca30ace158c26184cb246e10ac48b84ab08863034625840319a61cde273845303c1130e65180230bea130a370c56b0ace159461984ed1845130e91b84310126245c22185b10ac632a4625803b03c2385c273840319a5008e2fa822f19461424286850f0e6e16c43ee84270dc213b42c185810a8e15242618e65110a08bc7328c5f07a6158c01187b123ba0784229845509d650b45d747b1994616c411780291039130e1e98ca30ac6130c01187df0fa200a43d887d58b62316c62484111c2d1f4601187df23ba04c4275810b0b921f52261cca30b620f5c1e985630886)))) (q (q (ReplayFast.packedGroup 6 0x5bc42f430f8f1e04e601181390d2a0c3c36b865e861f04e421287210e4a008c3228637061e0fc4276866487e31bbc2b381bd0dd215a46238c4508aa07041f844558ace15a41c983a107322b248e38c00884b1594187856702721bd437b80230c6a15a462181891836167c37d856308e2282c06887230e3e1dfc3dc8431012e49e439b81f90aba109427f430f88ae04e437980230c6a0c3c9d28e9508aa1a5427f445782721bcc0118635061e4e9474a84550e4a1c8433244558e4e109601186590aca13341d888e91bae11046f5430f80461324187442388b2114c3bf430f8272008c34a858109fd062640e845e8273008c2b2818902720c3c211842508ae13243a144258046108c09c81890ace159422a8023084613240118425084604e40c486150c6218dc2b1856527d248ac1dd80752852313c6288bff17e60dbc1968c550626314a212c423061e04e40c480230aca117423b84c91296379435b84250b5219ec4e9861c88ef0f541e983d10b09117621181390312115e01185670aca11562648c3c884704e424e830f08461f0c26f87d088470c3c09c842303a611544e986fd09c21462211c425061e04e401185650c3a108c31986af08ee0834105845d12c64c144788609251222942a189568847158c011830f08ae187409c81890aca11dc211894a88af18d428c81d103aa138c9f44423861e158c244851903a20754271870f09ca117a187c8170273008c09c84c9061e06242b4842325f627e2211c56903120c3c06f87d4861f04e401184c90312108c2b384f1187e303453c80230c8a1bbc0de81c30dd20c3c48b442389e204e45008022861f0d6c20a91fa8273062401186450dde159c2b181bd03861ba4912813909da13c418789fb12ea27fc4f0835b07ba47ec2a784110fa6124c6fd430f8b0e072c09c861d09e213b40e681c70312008c32286ef0ace158c0de81c30dd20c3c97e847112561854431430f94f2303461f806b08ad04e69128189004619143778567037a070c37485690272280c53d8c39084613cc0358457188904e62c381c7244a0624187813888af0d6c8fd41398046191437781bd03861ba42b489f912ee13cc25e89e3140e04e49d2835b27122502187c587038e062491281fb061e15a43ea80a308e2008c0de86e90ad212f409c93a518324e5c5fc430f8ad226342388ab88383159c2b4835b14f506260e08189061d109e31986351d2908be0b886bb071907060c48817031208bc78e81c10312008c25183dd09f61a5c3e942bf8d5e151c38781cd0b0d070601184a307ba191437681c1037a1ba42b48ab914d2047c22b82bf1832151c213445787421502117c1890ace15a4622894f004506262b3822f01a227b422b85ed09e2062460e45ed8ace159431c44578aca159c4f68457183627b411784570ace15942f6445789460f7422b89ed10fe219c63f84031909219e208840b1be9115e11781cb0b0e1a0c0ef84a30046158c22b93e91c451f4e43387d31c2127b611781cb0946008c4f684f10b0e28062a3866493db08bc30a89d309c2185411789d30ce61bf40ef856300464fa40e984a31c4614624e9c0d103be07642b1870f13a60f441f9856508ba1aca4e9c4eb0a2611624c5c4a309fd08be011822f129f1a5c913422f894608bc27f4941a3f6105459e45418a822bfc5994935823e37c2117c22f126a151c2c381c70272137c8e2493589e2128c498c665004508be117822090ff159c5e6461d8c3a0fcc22f422f8c2a117c1f9822e90cf103c6b2422f88be139449884a310ce21fc0118563126a1c3c2fe83d3045d24d60e68e230b0d24c625184ff10ff159c2b284f117c5219e011856310ce18549f448678c6a18dc31485670ad201d462d8c51020a121c9fa87e118a61e4c67c447787a611da431c6b30e1e1dfc33b84250b51217e0b5802688a7074c229851c8f834d441e1422fa64a16a20c4c4711419008e01181890ad6159c2b2822f1866306c3e0877f0bdb03442f6484188b2116c381881d83b213aa3e0c6150f81205e2b4856517bd1f4622c845b0dfe274a3e1c5150a2e1bfc5e847c183121e3e2b5856517a91e260b893268e87252c4a686150d6d12762b287d0845f06242b5856517aa008c0c4822f0aca18543bf845901a20f4435b845d926211c4433422f8ad215940c480230ad630b460a822f0efe03442388a04845f15a42b2856b0c2a30b20c4c0230ad615a40c4845d09e61e2415f822f0f810afe3d8856b0ad2306461884710e862822117c45d0e4a1e2478e84f30312008c1178ca30ad615a415f81c70392072c2c1851b0a2e1e3c37e86ff093a1a7c3bf834714ea2b145f8835111c10afe0c480230ad615a415f8a6914ea11c43a18976857f11743928587004606243c48f1d057e15ac2b48ab9158a11c43a1898c857f1174279878907ba328c3928f1d0046047c96d82bf1a1d1e260c480230f111ec639087b08a9f10d421b8e0a88bb0624011856b0ad2153c3c485470a8a11743e0cc210e861f5222ec45d1946192c3e0445d8ad615a46178c170c2a11c422e8a068f83328c2b58569183230c4238861508ba20723c4c5670ad2304c2b485670ad630ac23887431405153e0c485670ad2153c6098471275e280a2a7c0230a9e2f5c6e8454f957606262a784ed07ba062499c87210f111ec62a38ee921b1) (ReplayFast.packedGroup 6 0x197c4e088c302b221ec0f7948f0f561eb43aa87fd17e224245ef889709da23f4439890297bf0f3c1ea855309ae13b408d8bdf12052fc696585232876241c5ea889697bf04fc704411d8c1e04725ebc35928752f562a6816692370f441ea86690cd6246a306c06b03da0d6ca2045b987a20f5448a82a51279112601685b9020248243a5872b0fb2200c241860d08924eb21b9c5ab06e5247e335891e91330f441ea86690cd622625e8c955054a24625cbc62f172d03460688460979b10f48a84baf83ae1c3a5d6c5b527c52e6633a8344972f04141b7831723c649da5c4c5690ace121a538c201006a02049af494b929629c222ec03508b92d4e45c83e7116908de2e18236923f247c152895a966714843e44aff87a20f4c53b4ac98a8e2b124acc33d049924be1e983d512421e24497491b92360a944ac4ac7883224ea44cc899054a2282562c3d307aa2ff2561c54902cd2afe1cd9300957718841e883d301b6118255cc1d1039206ca53dc4af201929e61e883d308b529de30a845890df240401283cf00264ebc99d884f113621bc098806b14ee29e478984ad1d4d29e625484a51d3929de1e783d51d4a3cbc2598f1082cf059c97e4a758a7a149c4b04a73860e26ba538cd6b27cd29ae1ac815881d70e640754a69a57e398c17c4a678db21b4c38748c99192413a478c8f1222d29961808ae4941b4ad43134a07874e4b8a502c6d51b0d28068bd9021095a46b24ffca8d28762cba4fdc7d506c1142e28586bc93f314dc2998b1893db0c0ca5249e38a26135a2f8c5f10be61c3a064c0c90c1e3a7a06ec08b01b9274e4cb830115c1253e2da894e937b185c43f498d8c3616a42fb82f692ef1bcc32149758be217dc9844957a57e23644ab49638cda04fc90d933c92af47b417a442981aa10a24a7c03d269a0f6a4a5c3a127cd250610290ca926b1c8c011493185fe0c1c4de48638bee218a495c2d326b51ed62cf87b4922f0344065842e91e344bc2218f9291933d3c2219052914b055c304887f8e3e189a062c617018905de0bb80fd024d219e37a87030c4d218e67a82af01220be2214c4290efd217e2da8d3e880318542004829819e0be240ec0d10441205e2fb82d51b991fb63f68817132601bc4b4481780da01ac51047ed95aa26bc0348a3c8fab19fca2f47d38d720e423dac2a3146511f602983cd0e561ca423e93e0898313043da47d18bfa143421847cb8f721d6c21647c3849a4a4402c82f68f6b18d4284849e8f6308e417c418d8a6206323c7c27127d51e0e1dc81cd03aa0b641d69329075d1d0e631804c8e7b15c49b84737829619fc906834b04720daa392c62b02023402377c5b319411bb60808aa90b1a32ca345c26104ca1a2a374c22501e11b8658892910c4d1ade2cc8662855b0ab404888c88c732e645d646339b0e17a2318c36b0691187e33f84fa89bb23f40ac88ff09ba240a18ac1050629187630e928120e9187621c844320cd17b62fa8430820f041c0f045a3888610f471b458f8b4618222c5c3650b132edc2a7c3671f0e3e3421a8f8a86cf0d9c8888439221d0d9e2218366861b16b475642978cea0d1a149d373035d08ce1de854f046635b46c0829305762c8a147d32d01c108ce2a78393039a07541de8233059e0b6c6c0829319960a3c6cf8d491a1a06bc0be8a9c851f332c1c98075077207340ea83bb077a0dbc14b8b970f060cb48f58db9051e495468681af02fa2a7a147c075050231f46828e0e8467153c1dc83bd04660a4c2fb82d5056a332c6a1803500ea094c15b82130ee61d1c147830d02e6161600e800d025d0c366a18035077a0ee414994271bf2020405480e318f90a3e1de83b90526509c6fc8081056e34340be8301015108ce6a182b70a9e0ee41de828f1b02509c2fb82d51bf20ad466583cb0102332c01a801d00ea094c2c28d9f061a084c119876b000a4794118458587720eec190430d99960ee41de8b8500ea00d4186915718f90a3e1c983b9077a0a3c16f809d01c2367c2b1c36f1709153e03a8dd50a5636041498c7d00a209742a782b705ba0b64665873d08ba350a2a7cdd50a5636042b182b90a9e350a2b1cdd50a560a4c2a0454f877207340ea85c1075e0eb411293288a830ef4591452b85a635b2294c70b03be1dfa282c6970bd1138e3079498893b15c42b983f08927124c24e92f51c1912762b984930ade12749228e42893b10d472a449399da164c72184391ca912262d98d751711121608084af0c56121223bc4771fd612ac7f44477896e12b487d445d80fe0a6e22e858b0b1208d611a829a88bb085c22b876b0b1e1e0414d432f8b5e09c46819363065d115e414821688ab422c212c0db28a50c3e2948834857f14ac28241c38fda1f920dec6570b5104e61de861f0e1d008e95c8626803f15a437481c3037a159c2b586ef0046191409c830f003e30ac37084f114ee30d415f8935158d0afe2b5801f0272159c1878569185613c427682bf00450fc62e483f8803f0c3c1f8801f09da115215fd3390cc9007e1f8830f0272008c2b184250e421abc3d8858707a6071c28c86351fb620ac2fa84e1003e16a430982be884b0fc4212830f0046197439386330c6a1f2a22ac13915751096187813909e21ed21f8c30f0272008c2b585690a8a0f741f884f10d2e1f4c60243f1861e151c2a2893082df)) (q (ReplayFast.packedGroup 6 0x465a0b3c3d32339057e07580d106aa04542d283cf07a60f54291815f0a021e24564865d124e192c15f917a82bf148c57f80eb06aa04542d2815f0cba062c32581670042004c0e193af267602ea0e1c3cf07aa157c0d48a0082cf0f3c0e181668317258420c894682bf03442918aff031603ac08a85a502be15541b6830f0c0e388c20c88a303ce236a1b6c5550042004c30380c0861f2bfc2aa889d01d604542d286071c46234c0f3c0a702cd062e49284191245057e9d782e501d604540128021079e004c99d80bb0316057c36f813703ce12ac53d415f8d621c9c0af86e485cb03ac08a851f0a7e21ba15fc3d9125d079e8c2843d1fa5070e21e917a82cf0f3c1ea844882b7056c29e8167114d06fe8e88f9083170f3c1e983d5233e45f421e8fca82bf04542d2866082ab1bf4372411fa3063ec421f917081a30344075c1151201034606881e706aa03ac48440d186aa03440f3811f112e2b0c0aa853d0c961c4435386690cd6057a0aac53d0e22528c41b882510d61a2208fc18b037e0f441ea82a503ce14f41aa864b0e221a9c06885a5022a047c32e82bf158622842b481c3100a182c1e783d107a6116444e815525250afe1e883d5054a045427a418b837e079c1aa80d111322b0c075891a82bf18340af82bf03164c5215fc41915fe16e20dfc3d107aa0a940f3835515fe06fc48341c38e22070a0dfc53d0c961c440df893d21361fac0e1c831294506fe29e86a7061e062e3f588310d8d03ae35381f701d5061e23d81c3061d059e28f816714e903460f3839b0d4e047c0b9811501a2157c0ad85a50cba0d540108013030e25240c581bf057e4ebc05d42bf87a63ef457f8ac6837f028c9d788608317079c1cd83550e2204544a681eb16e9061e38883cf07a60f5432591a5236e4614364843d095a062c41c40d181a21a9c0f3415b8a8614fc4a940d18a46047c1aa83d307aa06fc0c386fd0e06147428a851f02b6034402a41bf87a60f5437985810a29061e29183d307aa061c97e851d0dfe056c28f811f06aa03440df41e7823e2442068c09d01a2495c38c81e91b5e2d143af84dd128e23d42b5860f101106fe08a83d107aa21d4983415b82e6169408a811f0cba0d5401083cf00260f441e980bb15fe056c430886d10ba192c7db9293087a110c8ce415b95fe028c28f815b0b4a045408f865d06aa0e5c0f3875f107206fc4a98711157d06fe1e983cf07a20f54a03894708ce3edc7e184ab1f55061e29181c70b0e061c1e881d50ade169408a811f0cba0f3c288870f2416514454980c510b60c1c459418787a20f540e884eb03aa074c291856f023e0d549d78dc90a3e144404e870f0c161c640f48daf272e1d7c26e895b0ad2202208fc11f1592148a0aac3d91135047e48385230e420454010801307a20f4c99c81870b0e48940e580bb08b6047c44f889d109e149c20c84672331047e08a852f023e218449d80a308ce3f1208fc3970a5e0d542d285a10b36047c0df888702aa220a0dfc71906b606fa0c3c187077a1a2c28f85232672241c2b681150b4a495c30b86070dc6388c53382bf109e0c1444742bf86da00842d082b306aa2aec2d2859b03d20e5c08f82bf0d021eb44a1834d06b2242c455830510a1061e28f85232672241c0c3889315fe23bc84d87f10ec2529c30388be830f147c2919339120e0d540c3889915fe2274307871906e1061e345851f120e0d541cb8aff023e061c49e87c908c624b20c3c71902be1aa42b38669106a1fc43d287a110120b941bb411f872e07a41aa871902be0f441ea82a5092a0f0c3d6875f0f4a061c84d811f11051a2e28f85232672241c08a889f15fe24ec84d87f10ec2181ca5388d488933eac2248fc2857f0e5c35483cf07aa1d7c3d292c3057e046c257915888f711eca2d464988ca2cca306c3d107aa19a43358bd086ab0d54291c11509fd0d5608a895106aa148a2bbc4b71f7606a480b452395fe251408a89510b4a00941e7801307a20f4c1ea852312be2b24561865d252626cc8ba84af02624022291caff128a0f3c1e98419136645aa224c4ab1f910d561ec893682ab0f4c1ea93b2822b056422483d10ea60f4c1ea8841054a192448487170a4618341e788df02aa17641aa80df022a15dc98c87f9104a502448c8915083246248b58647880e3c8a2bbc717111621f429085770ff22094a1c43558e2e1e5c3fc882506aa191ca1c887c8c8f0f4ca04891910b2191c48a43559102502448941558892168430388a4822b220498c87f50f8e1fe441287171102244c494813d06aa19aca189409022a1d54345802d02aa513485a4797a6324b84426475583e24a5a3a9c4fd0c93148c224860d0b4a16842cd83d309da25544968887118e2bfc432893d08d6191e03584191e4503461e883d301a1148e291887a8c1b152c5624523a7921124390855111fa148c91288568a47183457f88fe89bb0f441ea8669123d1126488887b02b21c4442387ab0946169401283d107aa0d6c0f784dd12121594a1d8bf1112e1fe440087fd17aa1d543f38797104a1ebc483925f0d4a148c1c9839911f605942248903054a0c9447b883f0cd64e4c47282e9101111262b28711078a19a409f8dad18ce4e64a558809271e1924323844889bb05641ad85a50cbe13b447e890310e6225c5ef87530fc62bfc26e47ab8b4a) (q (ReplayFast.packedGroup 6 0x1d8600993408ebf004c40a475580264b5a3a9c01325711cee0098a328ddf004c8e046ed8026209a373c01324b11b3e00992408d9b004c8ed46c980264772013c013004d16a600985a88d8f1b1c15c93228d8f411415e8f588d7318b49e746a98dfe189a353c1d5175d1a562ce85e8892b08943c140fb807a03ea23ec5a70929116e245847c86ab169c22d416982d20d52346c6170f611a2e01a86ee861b16d418646898b5e488a0b5c4cd07b901de0b580768c3322a41e943c3811a0f0a214c619085119b600f8d1e8c1b007c6ff45db803e323a2dcc01f1cb1169600f8e528b43007c6d5459b803e371a2c7c01f1b1915fe00f8d528af3007c66f4577803e38e229ac01f1c9d149e00f8e5c8a47007c710451d80260b841e992d087370e6c29a44dd86b62cf224ac679152911f62cc946a88f71c44346445b8cf246f220ec35125a501b620e88c10c0e01b2224c8c1083b0bec1e9406d80da0adc2c7406d9182243c3bc806d016a06361e9830110a901b638a8779013a107444a81e9031a2414036939711f110761d088948837007c6f143d58416083490741878cda061a1e9c20d0416483c471429b80ae0a6a1e8cf7b05723d721e7cf51057a40f21e2c2b9058a3dca0c6c209041a0b7c04e818c86ef1abc37241718e761e7c792406d82e201b21b8c1fb0aa606c21b6c6cf0dce1b321aac31907210c3e2da841114a10b9626f80ee857f0e341c485ff1a750a76a558bb3275907b634786950e1d079e0d4808f266d070e02985c304ba346a0d9c1cb03a606c40d980b7075d062e391869f0c4d059e00986b50d725062076c61523bd02ee7ce915502fe3ffa036c20f041a1aec1c8406997ba0e84557406782fa1bb2012c0251e0210348a14025880e101478440218b620f6a009c1670025006e99781d3107d004e0098021004a01a400d806710b5006e00d859b049a4b1c17f806711d501a6183802480cf062c05d83cf07a2386c34f8ef1053a3bca012c021002622c401288511166019c2358aff1169019e459818b017621c409e81ed00ce22ec2788aff11722d4c4b1406783165012012c3d11e1a22d405d83cf1166386c34f83548043004c010806700d20db400d859b049a4b1c076806d03860f44786818b01760f3c203840b081a2d4c88b84f10d2e009477f40ed83160f3c1e89095080e424a034c01b0b36093496388b305fe23aa033c0210036004c2cd824d01760f4434c869f00d222cc4408913258e019c475822901da09dc85340eda58e23ac1e88f0d1252004c489822910920f3c07681e704ee428a0f3c013122608a405d868307aa09dc1b890b081db02ec34183c5079e0f4c1ea90ab216642dc852841b083a16f42d685db101611f4401406980d202ea036c06f10f208a443e4025831602ec4388b53117622c427788b70a6612bc2bc4021804a21c40368880802703b405d802106be004c111869f0d3a22cc76e92f3259903b605d802100d30f441e7869f1c350096012885b00d222ca012c06f00d62142010c2bf01760f441ea82a5004203b406892cd15760092036c06d109903b60ec8a7907a20f54152802583160f44012887110a222cc5a9830e804b062c1e8830710ca213442e82e510b5008615f837707a23c3405d88ed01a24b3430b925701da033c0c580250036008400988cb125224cc48e92892662226c490839708ca4972076c0bb01a24b3406793050c2e0a5c39186750776169401281e701da073c3878385064d079e1e8818b0176034496693050c2e089c14b8f0d0e4619d41ea82a5077649240f384490e1e358c2038c7888930e1440b43c385a21fea172c06f05c90dde15f82b7259e0f4478683d5054a062c1bb82fb060621c445a88ad16a6495c82888bb05864d1a1bbc30311650dc63158baa86db062c1e783d1221a104488d435583160f441e98ef31dea112c77b430f80d63bca172c3e71de50afe05d85e703160f3c1e8897311f90a762018ef683cf062c1e783d1221a3bc4827826916a5070e0c583cf07a20f5488e9113080e3be20c5c87b06ae22bc0b3c8fd01760f3c1e885e71c35057e39185e70d41056e01e93ce82631bfc37241158826434a075c57f0fea1f1c59a40d18cea0d2205dc0d107a60f540af8aff017614043c4892308c624ba05dc0eb02be169408a81310cba056c29180bb15fe0d541e983d50abe059c0c5844303ce46840e18fc083cf0f4c1ea84ab0aed062e1e783d322e6192c4a384631271059e098811501d6057c2d2865d02b6148c05d855f15fe03441aa85a1079e0f441e983d5086a10e40c5864b1f664a4c30482db035224fc15b80b505aa2dec8088421083e21748678307053a4ec205dc021079e004c1e9927f02ce4ebc99d843501763eba098c15f15fe04c446f413788860b92098c1e702be03ac08a85a507a60f54098813708860afc7dd8e2305cb12ac7e042bf86da079a09bc3d3079e04c41ea916d2672079c07581150b4a00940098e2322e612bc09b90068263057c99c81e701d604542d28025079e004c1ea843508720db47d68e231f6612bc0988f3e83cf079c0af8021079e004c1e9927f0a464ce49d780bb1f7a10d47d741e781d6147c299852705ca2b144ae41c3895a06a480c4167879e0f4c1ea916f233e12ac8d2415f82be03ac08a85a5038619840b341c3879e0f4c1ea916b0956) (ReplayFast.packedGroup 6 0x12742d448b3856e26a2456c8ad05860aec163903b1e323d3a458c10b004d22be456826704e63aca456d04d05720b1485c8f191f0910ce35984329157275c1a989e8915328ec51b8a3d147e138c521446b88d65192453c6c909d5228e36a8592914307540e681b088db1acc28a446b88d611b45ab446b936211ac5b3489fa0a2094c84a446d88da2d7a44ec5b323190a6e171829a912b26ec17f899c912715c419244338bfa10ca1c3c3870569059e1dc816703ad11a6234846b08ea2c52446c43b088212c48ce429d853a102c8ff488b8b8a4e1a441d2f501e122060a1811890f73b7c1c54879a4724c4c942486b84d209ac79b481580ba01640e74809806605fc90447bb89aa4fc23d1c7a30f764094258900a8f77129425390108f472234814479d8daa18223c1c095039d1da60e787eb03b903fe577835302b1017e07f805e8b9b03fc2e6475981fe20520f6c0ff03d9037607f80dc8be303fc2f8475181fe299a083c0ff020d1c9607f92a28e1f03fc8fa42ad81fe0ab209cc0ff02711c1607f942c8df303fc70a408b81fe022a377c0ff285d1b9e07f93e88d5b03fc973462d81fe43322f0c0ff28c1171607f8e308b2703fc2e2409f81fe027a2b9c0ff0f4515c607f93688adb03fc9bd455b81fe4e12269c0ff0f05044607f8110893b03fc931449381fe1ab21f3c0ff25490e9607f86ee86eb03fc373435d81fe482a0f0c0ff245d077607f91f083af03fc38741cf81fe07820e2c34d1da505d65848ae5161e2c1c3248b0c823703fc02f83fc81fb03f40ba812681ff07142c984930ada15c465f85930926342c08d8c8101fe32942d981d70b26124c2b6857118da13dc27e855b09721a0c64b862b0c9e207c3ba82671759046e07f81d7069a164c24986f90ada15c4382802f04da071408d8cb50946131c25c84fd0d061a8424e888b0b664f34435862b080e389a08dc56d194e07140eb80ff04da164c24984a30996131c42f8d111c32054c0eb80ff04da128c42f8593092616cc9d581dd000a35bc02993df06ba33cc24e84d31a2903fe07f8c7103ae164c24983750236054c66186831a8e073c1ae849d0d2e352c6b384070c5a287208dc0ff19fe03fc08d83a507ce32c22b7d2331685156e2c98493096e12b4652879d192d075e0eb88791a410f9e2c9855b0925073e2c984931a8e16b42098a631ab21e742f08d67039e34f21b9c76d0e5e261a0ebcc790b26124c2b6857109ee13240eb41dd805e095c66741cf8b624b7207fc1c501fe073c65a8c7903af374c2c984930df215b42b887050972132c27e8dcb1a12131c34186a10c5636f424e8a1d080e37020e7c1dd04e6071438280ff0df20dd4350849d196a1a0c0eb85930926132c26388810972073c25185710ae628bc5168a2b11160f9c68a8e271bee16c439241d7996a164c24984cb098e220425c81dd0946071407f856d0ae2054c4418cab1a22349424e862b03ae34520eec1c501fe1be438281dd0d420dd20eec56d0ae213f40e28ca50b26124c65a84b9192e18ac263849d190e132c44084a30d0621ec44e41d7880e1da491441cf838a03fc382815f0b26124c65a84b9098e128c0e280ff03ba1c140ac8bb7069209f41ae8cab0d0e329470c8e6b02021d620e2c56d0ae2225427b40ff81fe0a0469040ff90e232ac1ae88090b26124c2b785730a0e165458281c5110203fc0e781d7094612e41b9878b0f761d4444985730ade141c0be8127020210f471f4373887a322a0ebc809160a164c5f08492839f073c0eb81af06ba220407f8dd902fa164c249856d0ade2f842ae84c909721afc70c83731c0d227664092291949226e34f93dc91332bcc18389c6912f0d7c27e48958b2613242494893887a377a447c00b17d1222e6528e19080e38d2443c00b0495220e6e98d3502a63292440c881007600c463648819a2200b4640487d84ba370a404c8091a3921ee43d8e01080e324243dc4030816320243cc56d0ae21a7c27e48758b662e3a316c62b0c5a35642f08d3c90e31a7c1b5486f83624bd426b45938b2621bc4388e3b25ea111466d48719bfa110471d486f887610fc21b8e0125ea3382423c84717d521b60058c8890d718ac3168e070bc23682338c6710cde1eb2432c50d13c521860f7841d20aa089c2ec828690bb008c2f287ac90b7151c9124859873248ca42bd2f12926092a42ac537260521460f787192805213e180830715d521360a98724909314dc2968be2908f2ac42988be290830ffc70d483f8faa0d9236fc6df00d901e60ea81cd00f1017e02f8e5e8c031fac0d842b181321804158483981b2009a41bd48b060a033c4ce4835816e02bc3644827a11647bca29482584d616bc017874580a603a49288744902b17d42e483df001600341ff84310fbe1acc9054809850249521c1c3830761201638186f70d41200610091348ffb179c07645cd8b9a448a009c01312691fe6009898c8feb004c98547b580261ed20dec01303791ace00986b28fbf004c3ef416f802605ba149c0130525008e00980228fe3004c9c647eb80264dca3f3c01325191f8e00992a08f93004c9b647c780264dba3d8c013267d1ebe00994188f5b004c9a247ab80262a8a18ec01306391e960098de48e5b004c39647a1802639ca3cfc01315651e5e00993a28f07004c918461b8026186a3bcc01326fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c6365842d2279030618188ae80e709343f586cd039d00c60398031079e01b415b80c10c2e189490791f90bee08c440b40c180620f3c97a82c300e60a1c472883723f100c603983cf0062172c31288bf25ea0b0c15b80bf119e036c1768e570e9222e44754031879e4bd41618073056e23940608eb320b2417c83180310b5a09dc3a2905b28a62fb43ad82ab0ae5030616183cf25ea239403986170c4e1c9c3798ea1137a01b415b88e3240e030417d800b08964df460387490bee15ca225c617077a0ffca2991ef08965042472d41511ca3ad420a906c91cb103c2088ebe91c70e7c1ce8ac091ab068c0cb81ce91730b0c46f82bb1171233e30b806d25be1fe440b8165093922fe03680cf117e1fe2060c0bd240e0302461c005024d22fe30b9305117a127440b43cf81e20f3a45ac9bd119d0f3e45a83cf058e0b0c03983bd00da3d6445f8f531cf6235420588c31ea9235616183cf058e3d6473d88cb81d2271a45fc2c3079e0b1c7ac8e7b01d210444e348b585860f3c1638f5f1eb2232c16183cf058e3d640398e7b01d226f41cf89ea879f0f3c16188d5117d0f3e45f8073116a0b0c1e785f7056e47e4a0781d3118220da45fc8e3058622fc83148e3916a01cc8fc8287106d235675982c300e60ef4036905f0822102c82c905b11871d648f7940c916b0b0c1e785f7116a01b42e585a900e60ef415b88c328a603bc5f687df0d6a0d72461c2c320be3d441e7807326fa47b421c905c916b0b0c1e78073116717dc15b8572878b05340e742c380e601b415b83c50bee185c16188171166189445a91f90463074c1184837860620da45ac625102e185c2fb806d0b9616a424e88bd02ca02fa456d14b08263c0a2b9c9bd0c11112e74b8572885b1b2c45642c380e6185c1e285f7058a0b0c03682b711864b1ca0791f9257e3d9c15481d304a622cc31288b5093a16a42e385c9245610b42258305133d230e0398617078a17dc16282c3077a01b415b88b30c4a172c2d486e70dde3e947cf86090d7e1bb43728e83005e09a424484ab095e3e5c97c8f3c916701cc4de88b291771cf43aa48b3878a17dc15b8608915f0c144ce48ada2aa10ec8a6488584d609a478447fda28e3c14203913c8eef1f1c1ba47398dae1b9a1e2c2b9058601cc3ad83c525ea42fc72b90c3086a43121f7c04301790c3e19c8892846312742d485c701e7027c304407381e60c3c44282b70eee027478c92f50e9223ac148823105761ff406f88bd1d5e00c4208948b04a209fc2f2902d00a201cc39c872b104a273c0fc80ab24c22d4441583ef2081209603688c28ffb08c415d830f0eee4bd478c88eb11763aba118c30f0eee027497a82911e3223ac07987490bb2221481e87fd01be3acc01884112916094413f85e50bce40c402882e300e62e7439c91e507d208c482d8b5103c641523fec30f0eee4bd478c88ae8eef03cc18782b7079e22b44718776857f1b9c2d440f3861e03cc78c92f511d6027414888e50ffa0aec8238eaf0b5a104c018948b050e0c3c15d8eaf04ee221415b8749117a1d1482085d5282e2d4419b81f9057e273a3fec30f01e63c6497a88eb11de522c1878eb301e63c6497a88eb20c6239406f903d174640c415b87490ffa23521f7c3ef20850bee2cb859900262292079c8e5061e209418782b7079e22cc163935b012203cc7ac81f911f20e7417d8aa091f3103c4418f5291670adc18783cf26b6003445948f789ce0fea1e7c3cf05760b1c7a648f586062b9a472c8e5294123be83184131d65239618788e51e324bd43a488eb081e418c15d904691d7416415d903e91cb0c3c41288bf058e3d64465c4151cf522fe82f84151d65209683182c71ebd0bf602885bf04ee00c42d682fc861f232c06f882505720b0c44280f11e324bd485f88bf04fe3b5c846830f0e9122fe16188cb01e23c6415c88be9197209415c82c3110a0adc4d4827f1196238e311935b0bee218c04a88b4904b238c78c88e511c60ae416182b70e92431c97a90bf081e522c14388250ffb514c40e87fd0bea2292472c8e305720b0ca508f1925ea1d24863840f217d238e16182c51f463e7407882c3058a528420a8e828eef03c44d442fd8eee177c17e9250904b0ae41618749218e3b5c41290c091a70cdca0b47bf80a216fc3df48b39ea20ac41ef900e910b221478c80f11165230631188b491670adc44288b3051a0a0c456c5cb00da4d6c2fb8015012a0abc2d491cb0d6a0e32225cf9b1f32112c7ce4885915a01b446088851a8240f415e8f5125ea4164469828d0506417c46d88d491bf10d482e48db8b96514c07784e5103a0d74359941091ab3c3421a8e5720b9234e44288ad207a0af47a892f5115f416445d8eb2910b2304456806d05720f146bf88af25ea42fc46982830b96188c3128749110a514c0779417103a48342fa85710b51234e45682b911970f1497a90bf1dae22eea5084110e9122164428e57086a430a457c8ad05720f1446088af00da0adc86392f5217e1d2420788cb11764882465c2b9078a4bd485f82b702ae189c39384ff0946217a460c8ad118240f415e8f5120be522c97a905908223aca461c779071d230645682b9078a22fe3a4948b25ea42fc2088ed69177184c30887c90c1122e621a9042916f0f9c127408b811602f2456c3bf115922d603685e50c4a) (ReplayFast.packedGroup 6 0x20ee3e6835b0cb51a76373865e82eb0c1493640ff81fe1a7415b81751351165e2e683ff0cee1d521c0d20d01dd0cf649282b9058a3dd217dc381055d05d607f818d0d3a00c415b817505f6519c2e0849523c2002c006892b067a1c7c36a94a112361734422875507fe185439e442d8dde4a7219ec69d00620adc17d91e1001a24ac007800b0b821254a33817501fe06341d794a11236361c304877907fe167c43d83250cfe17c43938169107611bc15e944285f705d407f869d00620a1c146822700ea528417d871f0daa0cf41f3942512290bee34e80ff29420a341438175031a00c415b83af1b0e10b45dc877911a621ea0bac69d00620894143828d044e01d40ba871f0daa0cf445b83e7034206543164175844a0a1c146869d1e3203fc01882b7076e0ebc0ca94a125ea22cc46986a9072105a618289be81ff03c445281f924c2395c01881ad0d524c6c15b819511f623b444580f512524ebc058869d1e32089430c88f529220bec3cb824b1dba03fc1d492f50b2e05d207fc6a900620adc3cd83af0e4605a41b180ff08ca0f3a494c031114a0654058869d1e32089405581f9050e0a34105822700ea2054013822700ea082c34e8031056e1aa417d862d067a05a41d7479b8f36189a452c0f10d3a3c640188945056e0edc1d686190e3e180c45e82fb0c4e008c45288570e064adc4944845917e28141fe442d80622ee4216409f876e0eb442286030cfa027a4a2c8b701e1250e38f83b6916f0adc9c3869d00620894143828d044e01d41db871f0daa0cf445b46a98de61aa2472c05f07fd165e459869d056e23945a882b90b2e34ec41d49158d3a0a1ca0b9073058a212a19ec031056e0cf2459c69d20e60ae478c8114867b1b5436d822700ea0cf41af815703ad1a764598915260a0304459875b241e514c48a82b70d3a49a4582891b822a0af4425469d9166483c3ad94530d3a4bd4216c91b058a0af42168923081a3aba49fc6030e3e1b5449ec67d03ad24be1de82f505ee0164497493b80b20932494d2792779212e4948e870826212a49cc5610aba12e43c44937a5062c3a49ac129296524ce499896687a7185c17083d3077a1c8c3e381d692670d444cc457b951628d4590857b163d24be1f3824c925b075c1f3867d049924a67d38fb1081a3a12493c33d03ad2496a23903e92473d5415e9040922b0adc48a8031137a0eba490c1b913c9247e25987a2923b1e8c25b926a92374f9415c842d270639ea48cc0e701d239ec15c8e7e922b22cc907823d25be074c30b82e107a60ef448a871f27aa15c43aa491591661d6c9079453047208f496f81d90396074c30b82e107a60ef401882b7076e24542e0822523c21de40d8800f07220c94449863b0e461c9c9e149159166483c11c828d1227515c1b249118d6a16a2487c73d0cf616a2484c3511385194e32984d709c213f2483c413081a458c8b484a722c9238e1c083ae8d0305644e1841d12d912465ee885517b1123637784d685530b841e983bd05520e0401381d7023212342488680830b1acc0c248cf897a320a088c6ef02224a72460c1a50b0607fa45fc5cd07f922d677b912f081a446a422c3ad076e1b6c44993d48cfb19f433c85a8900f1acc0b7851a8bfb17f40eb47fd8afa04623a2cf8d058a414a34ec75b28a641cc15c81148d27218c17a456d8bee16a2274d41f0a9d10b682382bd1ebd0f3e82982b921790f1627484fc832315b40ce819107890dfe1bf809519e90c3e1bf81ce85fb1b5436d81d6858f0d9415dc6930d3a075a079c7fd01e63c0c2018f0081e7102c2089138806300c407982b7043d03ce0798907056e00c4a3391e1001a51bc15d880701e6241c16342bb920e03cc01882b723c20034a3782bb05020c3a15dc0f300620adc8f0800d28de241ca3382bb11c61d144678413058f03c4a5042bb81e600c415b91e1001a51bc483946705760b1c73f8f751efa104c17e827b061f0efc1e740f380620adc8f0800d11820c3c01882b723c2003400588b528ce0a2c11e8617085a00941fe80ef0eb613942fb80f319e910b615b890700624784187828b01e208e40149367116a519c12889090eb60f3c47188cf0e8a514c2d688bf115e504c34180e3085a2112484c2b70bee515c45248b580620adc8f0800d116a230613e920f23f217dc67a81d3118122d618782c70576241c14588b511661d6ca2993e4861f0adc018827b077a47840078617241e47e42fb886303a6182438f830f013d241e1128030920b483427e490389be0fe2403c74511c6201c20882bd1f3924067779101080e440a47fce811f0e101c7c448fda20e3bbc208910091f707340ef80f491f33b5485e8411217523be84c84fc91d717c430448e39f2e0af485f48cf9f460af486348bf9f320af486048b99afe2e8c6f641159db222e408a8eda917310142038ee08d57182435585a890ef15f443b48af860a25ba456c7c70d41009601288ad227120de3bf94531c351fae8809105086a441a3a8c5f10ea2182202ac05523b10d0e17c87f503b202441a182b285fb0aec1638f631efa39fc17e8f74861f0c3c94f46cb8d963e723a4c09710551d1676b82bd1d051b2e07380e31e0915ce2e98958879f0f3c15d82c71ee1112e11380750ae20d042f885a8885b3a0c0a98f3c879f3e1415e90b8858715742b086b32919)) (q (ReplayFast.packedGroup 6 0x3bc42078efc860b09943df4303805a213217dc20d0bc61a4438781e1055f17fc15742c5877616a433e8571297d0afe02f88f7039d0af61b588ee8573515ca0b42a9917a089c03a81f9240e18b20d6c85314de0d4c53041918c061b3c49e41758daa17cc304409f8c46027c27e414d955614e45e740ff835a368a060c0cf0d1a0d9205cc5e50c4606342d48c070bea1dfa046c5710f5d012633e8346806300c402485c10172023407f86250c32053406081750eb64b7c363940d03960c0c18792f90b0d05d62fb81750daa2ee20a6c0310092170405c808d01fe18642f38191029a483a0c8c0ff0bce00c405c86230c32063415b819104fe11a41bc869283230adc07f8619031a02e42f285f70b5206442f38031009217040468283044e08e48f382a9176e1d1447f82c512290aa601880490b82023430c8393060a22bc3a2927d13d210744eb4049817203fc31186250c32063401882b700920ae496f920f03b2035c2e592bb27f2112c0b4c69f052d012605c861901fe02342f38049241e09f40a6c27f04721b1ca24891912dd012607f85e50bce05a405c83bd0c46189430c818d056e17dc2d481910f2a012413f846923f21c140e5814c80930adc01880ff0c32063405c81690092179c04683930506089c11c8bb70e8a49f434040498c4a188c1de85e50bee16a42b8837f0bce4fec13e80491ae21a4c8fc834303b2035c15441698172023407f86230c4a18640c68031056e05a406082b90eb64b7c907940d03b2035c2e592bb27f2112c18793fb052d0ae62fb81750daa238a0bac3bd0c4a0f4c2c985e882d302e404680ff0c32179c0b481750eb6483c363940d04fe08e448c830f115651220bac0ff0bca179c05c83bd0c46189430c818d00620adc2fb85a9032205d424684ff09f6161c0e4870483230ef43118625281a036c5f688f5237105a607f85e50bce02e431186250c32063401882b704fa1a4c8fc920f055607840e585a90fbe05d40a6c58709f904e65ca8411172a102c8b49005095e458a05cc61901fe0adc4d485e5011a188c312818d006202e42e091e7057a34ac09c86c7067a110422183d0827317dc9ad8a5f293e0bec2d4800d002a00740f0873d0cf2064409740b98c320adc4d480ff2942179c0468625017204e40e6883b029a1e542c381690e6611bc363414d811a03fc15b82bd04664fec49a8dc48273186415b89a901fe1f342f3865b0c4618940c685d900620e4c09c879505724cec45b814d06b90ae607f86250c4618643e682b71352179c15c859f006213f43ce873c8573186407f82b71352179c32d85e50c4a06342ec8031072616a42f8814d8cce137209cc619056e26a407f85e70c4618940c68031027205d424684ff09f64cec0a641758b3e39320a6c8b70e7904e605c8619056e26a407f94a10bce1794046818d0b5217d40a693fb0271053604686c7067a10d420884431d1104e60ba854e8173186415b89a901fe179c2f286230c4a06340188d6d06fe17dc9ad8a5f293e0bec2d4800d002a00740f086e70dde1cf433c84fb029a073c46083df09ad023605c88cd01fe189430c8031018202342f492bb0b8e24a409c408d856e03fc05c92470c32188c4668ea107de0ef4018924f0c4a0634445883f0d225034046882905724cec18140b98062186405c924f267604ea05cc0ff0bca179c15b80310c32188c4668ea101720fbc1de924f0c4a063427f848d0b520afc48885f0857f03fc31188cd0bce13f448682b70062186411282831d4202e41de82bf26fa17940c687f905da301c45783ce926b104463b48cd8c3203fc3128031249e24d42c38169294211bc15b8619119a26a215fd2f50bca179c92786230c4a063449a858709fe13f427284df0be20afc26b4935834204ea494c3c3241d11a60ec91f305f10c0e30c830308d12496159940f0b96512a069c3bd05f20bd438780d30ff520fe1de883f05e90de61b282ab06f2248e33e834a9237179c1b2490d8cfe2432246c6e7091924567588411209d244627e867f06c90c1630c830512e1233630c87cd01fe179c32d803107264a9c0b448b78bca1bf43f388b68c331864078431f8b520c7c3cb48a384d2097481b4417882e1572414c5e302ce0dd41d94619856e00c430c81a71269186607f88290c46189401882b70c32491c04e92f5009a228c2f188cd0eee1822466c2b7006203fc41486251146188c2f9870e914750dc2f488a30c1122ee3bc83908c5b172c31642b9a0e20ae45c948b783c20ed2046c3c3011a2334387488b877a1d6c310883f87861c3a414c0ff00620adc2f385e502ae03c445b92f5105206b40d380790c4a15f60d693af09fa06540d380ab016207e44768b5111161c142be820b041e20fc4c1457d89fe009c3aa857d0d3a135a414c0f1056e03fc2f381570062027c27e84fb118e0eda04fd387025225ac47d88bd117620a478c809e83c30ee40eb81e1122122ee31285e5122a0ed437688ba922b1de41ae87df0cfe093c155930491eb1de439e48b7806249d407847918f224f5a35ac6b5072122ce89590df224a44c48968d070f223352422c4fd21322eda187c845067a100c36342ad861e0ab22cbc71f0b2e075a15ec2b71ada0af2452c4351f790af645282b9057a0a42452cd39058a32da17dc5ff05f51aee35d9376908b248c15c82c51eed) (ReplayFast.packedGroup 6 0x2d842318b6881d728f4a4188a9222213b41ec8a40819300c40ab82a901d604f4064822881d7127c52340c985f6119451b88f7147e03ac38c81f70191127e1ad8b7c855308a41dd815703220214037803111060aa488884ff09fa128c84c820b0b9603c477b885704fa414c4a7840711b6446a154c031027a51ca114c03102ae02144e4819100de037c31286091b0e04f42fb9473217a37142f884fd09ca446c0fc9097055222dc12741f985c613e2090c9c9148e08a4443411d96c204845a440eb81d651c408e419183f202140c8446586b6056217dc22906b62d842378b7c845328f42378a4683f31a540788d8710ad0646374828c82af055c0c885e704524a420c8c1570416355400941578d2a179c018806f14422b3404281570e46188c1148ad106a2371484b82fb27d9055e391879b00de00c42f3815704522b420abc5e7006201bc56a8a21010a07bc2f1835108de2b6c9d781fd09e21e5493083f915b22b5c886841112c504a648781d6813f089c03a88bd1029021604f80310eee09fc04280c18e3e1c6a042c09f0eee09fc04280ab8e4e1d5a042c777010a515c0604085813e1ddc13f80f10d5222f41a680311e3202148e683910c6607e493080aa810b00c40429220815728e45a18159166e4a9c2329232813f02ac38f8695113e17942f383650776027c9d781fd118e216c2aa80f116a213ec09482a5066a127a04fc695113e179c1b280ab0bca027c0368623028f0eec38f8190813f0eec2f385e5028e03c42f3809e828f03c438f888302ae15f2055c695113e179c2f2803111460eec2e293af03fa03c497a8b51028e4edc03680ab167203cc43bc8ff168d02ae19980ab173e1f522e2c89f11460eec34a85e70bca17641a680310c6623b445e80f1006207e42e2926116a251cc51c815916864a0c0f88393192601b433388770155228e34a891b113f21c434a48879476400c52446958d2a1dde0378031159d1a56374828681930f940644633a97a2d0a318d04920f641d48228b9720bd156e0e28eb104ba40ba18fc31f041e0e421b3c61716210716129826904ce3b12037c06f016300c4042406f84a20d9c0e2871f11da01bc3138695286e4aec33e8630815702ac05880268a4b228c76782531d79071612881c506ce18ca0e2c52506ce09446c3855b03891b8627e84ff097e0a922adcbc5110e030a292cedd04a2087a20ecb0501e10da61be86f886cf033c311806f0cea0eec1b38493019e178c224877686cf01bc114c6750e460eec47540cf8e461d5a037c25104520da40678031083a0d9c2ec82ff25764b1c5988b25146e2ca4037885086cf1c7c12889bd0dc22432114c031083a09442ad92c70452149434f8ab706ce07f49308b2a86cf09442ad82290a4a00c420e869f156e4b1c17f8b2f08de2ca2114c25106c22432067c25106ce0da406780310452495c39386e1121a176417f8aed16622a3459281e9238508a61b380cf006208a45e2889e916f4e1c078489f85fe09445768b3117ae2a32114c367019e00c447a822886cf033c018841d04a2156c963836709e60bfc5768a8d146e2384596436784a2156c96380cf006210741b3455b8e46082c37093050c2e25d4979834312490d9e17f89ff15d904f6656881c819f00c420e825103f204f41c9806d0ab60da406793af24ae1c9c78e86e106664984441890d286e10ac2a78367015602c49238197035201343648ab70b8a4a5445b889f05fe100c594490d84a22432067c25103f249842ad80310e321074a3980ce921b14945d2455b827a0e4c036803104a21c8c48692570ab6178c348808505fe2bb40f092108ab71c8c38d40cf85fe156c6c380ce8ab72cbc5928a37165201bc97640cf83f24c1406792c728964ea42ad8cf4921b1c8c0fc8031083a094493087570a4a1a7c1549473156d1d5e018871b810a189a09ec13d24ae27b209ec031027a10761ab834f147508a60188a4716fa2d3c20e822704524b1c597413d827a00c4941871b246504f65238b4f16fe04f438a875700de2d7a47fc3a1151d11ee5b0847b16b11c6e237853716c503ae51b8a47147e291438d81f701d5047608e8a4691ef14dc52548f5a8f22dfa38cc7190e2a2e02232c4650a6e2daa08ec1f70e36290c51b811d147923965b183a115211abe30483df0d5e238e00685ec823b047451f425584aa09b4130903084ab3acc12a8ec6919b2334471906304da3c22471c26f04f23aca466d109209a09c477748ab96c222ac3348b5a9183102c83248b7a0663bc2457c35906ae2922455cb61174e2a42445cb6120aa2d22124c22704920f9e03a83e690a71734472484d837a0f7241fc35706b229ba41dd17724fe3eba414d09304ca3bc228bc7770bd105be0b785168f9b4184783827122b51efe0e8809b0d991e761cf8ab48af729fc51281590af637bc57e46198a6e18623a2c39f16251c4e5e08bc3273a2ef2346c865282101de013882b00ed1a062ae84f30abd18767a8905f088a41821bfc61d06fe3d4a33dc4351f7d197638992708cb7111421b84411f51192658e852f151107160e2836b272918b6373865c8c33150c54443ef95e22bd457e8ae10c922bea1e8c4470886394201dc03b1e710f3e33d85d686ff18747ab4379a0f244b42218f9086871f1c0b3433d805e4e9a187ca57061e10542089116861f))) (q (q (ReplayFast.packedGroup 6 0x1b43cb80b524c2495c9d784fb0a8a499418c8085105a156c3f581c115de2b8457a8af9292e138a012c06f0c0e01bc3028169027a12a433a80ad0e460a7444186a90c4e07bc20e92f301e222f44768615071a02d491f834b104e009420c857a82d323b40b445c594ba0d5c57e457d86ae296a0b4c4a9027a02b40b4457b910a3acc13b90628aeb3ca4134907c8a370d1ca5886cc895302b414e813d06d62412090c65b02410f8e254891f23010d4677b826920a5055e00a824a815b04f41dd806f0c0a055c30a80ad0e4602343134157827a0eec0378605015a055c046c723041e188c046415780de03c405a80ad027a395c16e820f0c0e004c354831b117a252c0ab8350804b2bcc4a5802486a34bd411840ad80de03c416a9305027a02b410780b30d9a181433e829d06d60d241a882c58c4618942e582c486a301bc078829d05ba0dac16a80b50c0e2c141f18ed306a1125e12291f886a3252c2bd42eba0a6253c888429d827a0d441af80f103de01b414e881d0a3601bc05980ad0d9a1814a08867d0696090411f88bd0f5a1acc3b084970a32220417586428a3701b403782db06be0eec8e682870bca188c31285710f590a76037813d03de01b4302867d01e24bd472b82db0c0e02cc05a835106be0eec27f851b239a344c14385e50c4618943d6829d0919146e27e87d50416090411f87ad08b713f422d84fe86a304f4037860501e202cc05682dd08fa01b43d6867d04821ec212ad4b10f6107e60fc90ba827b04f412a80f106a213fc27e806f016602b42f280850c0a0b5416e82db260a01b43d686c90fbe122c2759417050507e688681f921250cce1bc8333088a3e1a12ac06f027a021412a45119596211a1f7c94b220d0d4609e808500de179c12ac8f301e105e652e8351176904f6037860700de03c41f78255105a04f2089c113039d04f628d813d00de03c416a82dd04aa02d404285751cae4bd42aa8179127214448939115086a44b22bac6252639146e078806f027a0b6c9488255010a29b42ba851b160515d6042813d01e201bc16d92910ab5095603780f104aa0fbe98292e5102d095609e92910bc61c8c03780f1016a0214302862305ba0b6c03687c7068623ec1ae86b3282220741f7855b129609522aac94b0fd5146e2378bf484130484104413d83de04f4078806f05aa0f8a288cacb0c910f8e35483e289f31c8c350413d810a01bc01880df027a03c405a841d076220b47698afd129641348848eef0b5e1e3c88191d721224a1c421447ba21209dc777441988f61062199c379222904f6391808500de181407880b5015a0b7403688ad00da1c8c31380230c2a236432b894b066502160378607027a4ebc39381fd01e20d8404285e5117a23ec47680f516a2124634f806f01660b74311806d10ba1e5c38285710dde046426584fa810b1c9c0fe806f010a0b6c143447b85fe0e841cb8b9a88330bfc54f8399154904f69fb806f01e20b5416e86a9027a0f8e45e838e827b03c403782dd027a02d44748883013a1b0c5298c1f17f62af438a9396866715841f1823082e305645e98a5b17622eec0b88aaa857307a415c42fb86c248841b2429d85860a7435342b98e2a1f02154c6b30c8504f6037860706ca01bc07882d505b602d40f783610bce0a1c15c8f0d1cae04f214ec5110ab904f62f3828705721a0c2ba8031117a1aa41c781570a3604f2114c069092104f6565894b027a3c1a104cfc5233210f48bb41f7a4d6247496087a283df4cd403741c195560e845e94157a8ba1572031c6c909be018a09ed15b20c20cbc8a44121907649fc45240c988de027e7949177082646ba03bc83d00ed02169798627013e37a2037c03100de064409081570eee032404285e50c46260c0a3412182ae1ddc2f2806f01920214311888302424ebc0fe88c70aaa1b8c930849f09f601b408e83b91b6e37141198dbf0806273a090c0c902ae188c03787770bca17640428031024207040f794731b8a04f20f7c1570c4601bc3bb85e50192498427e81cd02390706104806d118a23741c98860832351fc0ac41578192030601880c0827b13f408ec71f0eaa1b3c39e406f819202140378031159e179c38f86270c26201436f87c881d728f408e8b5e81932f140c88157010a00c406493af03fa04f4075849f05520ccc27d8545045207dc0e081ef06b62cc45b48b7315361f3c5bc41c18e3229245258a37147e290c50c8a450382183c33486a508321bc498b41f783ee0d6ca44422981924ebc0ab8085032203ac0fe813d093e0aa419987950bb200c414e9111223608a42038ef6853b02140c880c901d607f409e849f053a0aa61dd8727213219fc90684ed054a082c2e58a150c821acc3a981d6853b00c4064813d291207bc0ab871903ee06442ec833304520a742318b648453239445540eb819204f40fe819102ae0214037803101be272424f80eb223618246c385f7217a07e484b809f049d03ae018815701921c9c09e81f7032207f424f8085275e1e544e480eb0b3617640f782a909da08a423d82fb10a111ee2318b4a84531c645948b6316ae2d24114847b0c1e19ac78e882323d22d7224fd33325290aa6018808501924ebc0c88795027a055c4e480eb03de1c640fb85d906660fc411482a905f71044205910c855307bc42891ff169908a6472888a83ef) (ReplayFast.packedGroup 6 0x1d5c0fc4357817e4ce4304413b8cf602b40128f1b027602fc30382d5241e1af447e83590de211c40358ef684eb26a495f84e884cb0eec1198af707b24a6a0c3c35704c9043e018819081d728d45138a291462061c51740d3899218b2056c025031a03ac39180d305161cec3038605115a1d541a783bb1732034431b81c903b21d4c331810f23f2178426884c906fa2ae44e985c504e609d40568f328eab03ac069873b27421814012828b0d520f4c4e9473b81a6033c07546eb9c36127a36fc6df159d19264d3839913350e161c2864881a703ac06983bb1732034433a81430c4619ae3918025031a059c37c40d381d6179c3918025031a1bac1a7862301a6181c30282dd068619aa069c0d313511bae07585e70e4600940c6834f0c461bac39d920f0bee0d0c3d788170ebd1cee2f3802513a51bae33d86688d8705243aa466b83ca009433489a71336268c29b885886eb0dd4475455b8d8609cc12d8ecd08063b2a23ac4df1559091e2018f208413239c0ac40eb908a03ac18780eb05164e840188209048e0aae01282d5241e01ba104c02511de11d2075c025031a1764311862501d6079415586050c0e19ac27e90990fbe156c90788f90cd21bac14185e505b2078447e820908de425c17189b88dd726644d28967134626541718f348ab70094167855b0506265a335c2ab0c0e181407581e50bb200944b889e913ce27ac0f883330a9e19a429b8dcf133a326414185e50dd60b64167882506161972155c0eb03ca176401282ab09fa426401889b712d226d44d681f10cd611bc64942ab81d607940128031135d03ae3128623004a19ec07582db05aa0a0c9078a0d00de1cb486840eb8cf6188c012803101d613f484c84750506179402080bd002a02241fe82aa8cf70944582855a855711ac86840eb806218943118025135e03ac9078301165103ae0c68f19102e4afc155846b01d61cea123d3a10516009435481e50666153c4d1851f0bea373c018824713260b6430382cf134e0e3c42c899a8cd319a43b084430cf51d86740825d1ec91d7e986854f0ae2106604c84188eaf44440748ef08eab036472d41f98cd207e2378c9810742269a23ac6f115aa2b6c23a89928e77491c2ad86f08e5b11c423789a28de31fb481a4247974a23c446485af0de2091c10b471b83b21efa38cc251160a2e92378c76d0e5e177c2df9093212e110c7b246e98126073a36fc39f16011abe095818f00be009a155c2ab08ba19f41c2834483eb00940c681e10dfa4e020f5c1f503d6259232cc6590b510d66357896680df01bc35e435786ae0d644be431d8c2e0c72153c2a70b511b0e12d82731d911af6532899c8d5f0c04511469584ce09cc75d468182561e7a33dcef704ba425a334cef104ba424a1a7c34f2781196e95e83f08caf4ab424e928a8c9317fc35e4641835202fa053d453014d18ce22f80d9263d07162ad81c52735079693e81e48ba3164c2d443498cfa0d22053d09907f239c42e88348814b029c05289808c2326742398b0e84cb259c1ad89a484c74d842d4426184ca098c13c82611ed9183e2e587c28bfb20a488b45f98cfa0d122e0d4bf252109967c98e8104ca3d921bcd12f1dee09c4829434f86ae0d3c52c410f821e0c9a199c33306f244422c0cbc307322faa257c3a105710c2e9dc8bd28413284c1cc89dc82430484104830b095d123e2c0848f0abd15f6221867a8af7438c18a913e896b44ec89e84391f2d0c2e2238fb8834307441854195834a06640e74113834206540e7410f821e044a247c6b303ad0f8e8fc89a883ef07dc3d184b507c506fe8e881bf091e10ec7c545618b5e4d9410b4555806209ac4a7454594720d5c56744e3886217e42fe449b8a12126a257cfab087e45aa254c5af02050c668bc83192335127e2be8af288cb29ac2328a24892b0b8c14e4491877619d42f8448fa3a23e1a1f3c03d07cd11b629c8ac088bb0eec49e441da2aa3f140be901c8833255c1174319887a3f1a14cc29907ce084a059c0b31ed610f485442a385460c6201dc03700750f9e01a80391e7d08be3dc822f284d0f2e247846c871b13c42b0431f907e415a18ed3490f3d0c6612285a884ab19f412a430b839206ba0b3c72302cd0c26028887c860712bc18142c187aa1fe214ec2c108b90a4e036829281eb09a407a422d8bea1aba07ec03301f907f69da87f483df0f5439d41c380620c220b8c5c1092903ee01880fa82d3180c012818d0b5104f611383e6826f0f2c5384117886a04da07ac02f1d810336018822c819700c40e140678072019a059d0a1213e10e47b440ad943e14e429b835715150216457903880ef24c44d0830115d101be1838894804b01bc3038025275e07f4393806f010a4d2c354870b0c2a184c308888301e203d445e88ed03de2d4405a80b305aa033418f806d1c36008c03b86810abe1cb4185831d02e1021601293af00de021427985e30d2207bc47d80f100da0d7405a86b30abd02160129257275e07f4393806f0c0a07bc07a926111f603c445e88ed00da032c24f80b305b60214248875e810b01bc01280f105b60b5405a81fd24c2127c30280f5122e03340f788ed117a23ec44192570e4e17a498f85c70b2602b41c4939f010a20b42aa40ad80de009407880b303fa03d4036879711da045c275806f004a03c405981fd01ea)) (q (ReplayFast.packedGroup 6 0x105e0f080ac85ff105c17f479d84724afa1cec39d0f3920e61e88ce90882337209acb6d02691f3e8e686428d2b1f3c449452180625162045c0bf007e022a230d2df12760bd2200c4010c4d0de67e88e8f04e23d7206cc0d908c10c661bc831889d3148427443518d2a0d423eec98f0a6e264209ac03f02691da609e824e8c3313346b84521909214845f3455d8c32157454546cb9e12097484e41b993b6280c50481b913dd17f61808ae28afb15f4505852d1425157629c8b1e874b04ac1d24417860e274a17fc99705fe26e2154c55d082e0aa22a3c5470ed115f629b8521141d129e25385fc86f315f4365426f86f21f74795826f1d751f7613c826d20fd1ed6578839916011c8603f808121a90cbe8c58f2920fa0cbc8d747098a4214dc62041f983f241c2181c69706051bfe390870886d31bcc1b4450b8be6142a2fdc3d50f690bc62fd82f0841f083c458456d841a15b228bc6230a2d01ce105807280c7002c03143438e460d0a05cc0250171112e107844a86d31bfc1b4409b83a2076404d471b85f21a4c0e9929e8a772d1c547853b1685058e318816303691076096812b004d02ee05d841c8a8f03a40738e8e852707ec149452f8e360d1a0f8c52f153107ae0f881ea86ef1c842a3837685e30bc4a4f46e98fba1ba42f6461b8b3219e4a5f451d8a3a186c17b43a5844e01d41d2481d903a05621acc6f506b120a686b836f21e5208e8268be5220117162e29266903b0d6c52648179d16002479342a783960a9a40ac40d231520164a5915485df0d7c14382ef1bd11fe67d08439229d1fd63fa803300723d623facfdd006a3d0a0c1c7210d9e1c2205dc18301751fbe9198bce8cd312fc5aa430d8cd20c3483785ab20d91fae17a82f905aa1be231ec6f708bd045e31e84b50956045c8a947cf87720c823e4d41105bd193632682148f8716bc55444e789ce13f23e0c28706d51efe01780708f630bcca0b47a5a372035c06d83fa8f473e0c22190ea8f37402480f84131d451e5e0718faa8f1f253c46f46af83361aba0b6c31b02d9060e0c081831e8503d67948fc5215a41f402880f48f072f3c52d815928662ec23bbc2f321151da67e280e31e511d8675380e31e8d18f631e91448ebf2f4c2a18aaa8eaf0a1c1af94168d0304b434040d981b2093a3aac33728691d165e98bcf28762aaa39dc0e3138d0bce3ad945303de4b24179416d82da0d2a38cc239050d1c0e127835f04951be60e981cb035d024e049882a8def035441c405980b2117a1e7c7a5079d1bc68bb894f20f91bae22f80d50bd904c637b813082ab1bd40aa43f39fea141a1e7c3f3079d045e2218435022d1986877843d1f0518f65e68fa4833f067c0c981ce8c6300349fe450b8da618f428543f18cc218c44a783f08137026c36446cba2e210e47d84117822e3eea22bc5bf08ad1af692591d50c7f18fc9c0434b8d9a0d2a33dc17d1fa119a618685b30b5e461a330d05f17ca44f2325d061129e4502253d1a7094d192629f853d1515129e8bf84a7230d17f68dd9183095646d22e2cf311e22129c78b455ba3063f4421e91a28aa346a48d884ab22ed13a64248bea87e3432c873916b172e45d21bac0371eb10d6637e87030e0e04a21abc82b0241022e0cd808a81bb068c0cb80dc868b2bc41cb8a7e86670c0453e407787b201da153c1d303be214a130c49d054e0982181c4d10cc10ab602f81cf0236035401342ab8d96039c0748e82851300c4a54427583a6117a132c0910f05098e23784711369098624e826283f307e44608eb483f3100c2088eb681d73ffc82f913d22ce454a069d49f055902b608586f8814f034c056828b01d61c9c3138615014e1baa09dc6870b560c0a053caad014e13c441640eb81a60a2c012830f01d607d4069830f02760a2c155413b81a60c3c069828b0276034c075802503eb07944ce413b81a603ac0568727004a02fc78e93392676504492787eb02760894144413b8e8a2b52075c7190bfa09842218a9681a702b43938025031a188c06985e70bca03ac09d86050f5a2edc22e867d0c7e0d1209dc0eb01a6179c08740eb81a60a0c2f285e7015a188c3938025031a03ac15b86070f5a0b3c16c82db043a079409d8efb1e3607ec78e81f50cca0c2c4e5930d0a9e0f6437785ed03f218e400a809326a61da209dd1072202110c7c240eb81a60a0c2f38623015a1c9c012818d044a0ccc2a785f50c12154427d930d0fbe1d42069c0ad01a604ec2798265015a04ec012818d0e4e188c06985e304ea181427984f10686181c387808d0d662e6415c929b15ee156c1ec80eb126601ac2388f0e84eb13cc348826506e904ee23280d3815a188c3938025031a034c2f1813b261a09d430287c703ae13c435982b90a9e17b43f7809308bd0ae61f883ff002a03642f6877e8277034c05686230e4e00940c6867b02760ae4303860505ba0b541a1920f00ee01bc1ec88fd0eae192215ccb05013a188c3938025017e4cec0d48691009a1d42069c0ad0c461c9c0128a0d06ae079498683590c0e13a40698eff057219a44d289a70c96268215cc0ad0e4e00941ab85e9261a164c1ac86070d46079478d83330cd2147c4d386f105722602069c72701a60cca274c1e50cd226721acc623004a09d21abd437015a1c9c3118a0d004a04ec1ab82b705aa483c037807707b2) (q (ReplayFast.packedGroup 6 0xcec012818d078e19f42fb86050797242c29043c78d222eda19dc5c70d2217a2103c7d922ee00f41e38e510c461894012818d0be20d742d486b30dde46a42a88207052a01ec21084e323310afe12e8f2882df166491a8749079504ce268921d02664ce4634415583b20d1c49d4131815a02fa05ec6c9107d02b6265933b007e02f404784cb031a21b4124808b03b2480c0cd81a7031e13440b7813101120afc60380ac820f386c41d40ad89961344098815503b21c7c24986e504da02b433487e309f20cec2eb40ada51e132c26881310e3e02b425f84a3020e13bc1b28bb70c82441a0b7c03f017a023c265818d097e21b40b782490116076490181a70442301c34484770d7a13a4389882922a91a26124808b1b0e4d4c0d384d1099606343348723092209b2103c2072889190685e88b306de437a310cbcb25aa442a0d4c1a909961e649f844eb865a203a124c075044e13ac1248225050d0926275824900ea089c9df91e7014d13ae275853f80ea089c1dd91e71bb6029a275c53f0bce00940ed870b03be1bec0e68707007e4e443bf86410b0e13fc27e84bf09d621b494a453f8bca179c012818d04921c04383803f013a4bd43d680e10c8612fc97584ff171a4cea124c24905b64d9a124c53f0e021bec1de91e7049114fe9fa8075044e0a0a283c02505fd12a601289d0873f1c9c9794395873e2d1c1ca8bc6873f1afc1cf8b3688ef059435e838888831e949be413f82b22d0c09f8b3e87874de441743458c563642184c9e108e6303a06ec86d01ba02fa02cc0ef26fa0162168c2b90dd6141a13dc733084909b612c86e50c1109662f986aa84af0b4c3f542198c4a00940c6835d0b261f1c2f4400184e21a240a9800084274aec05341e78b6600bc13682188003487c0004057805a09c4244401b84f6412c00d908f21ee015c87f82590b7e3bb40178415006212a4698405783ce015c06f821307be43aa109c27b2096006c84790f71dda110c7c184110b6a014412b82131022210c2518441056e47dc87e41e7842643dc01f80470f45015e109805721d643dc2208435088643f487781e71f05084e10984a305a243bc18483dd21d50c267f590f708ee12cc87e84430a1250447c142d1a1ee015c21a90ea842743dc00d908f04f6412c02b90eb0b6a0c24776405780ae084c87790f725ea10e47c142139b664bd4078818d0eb1015e13d904b21ee006c84790ed00ae00c41298eed01d2102c59d4123806203a444541138b7e03ec3b6872f0b6a094c20985de8037044c06f827b2096006c87f812321d643dc073840f1f061554220843521fa43bc0f385f5281611da091c1131dda038c43b41139dda006c87f8893004a271a00dceed00363e0c018827b209600d413481130ee6084a089c11321d6006c7c18eed01c609ec82582690e7e048c87680530f7e479c7f58153110d048e08990eb00363e0c1058db321ee10e43ac90ee8227006c4408f8281ff014c203946c80373bb400d803104f6412c134811325ea0b7407f90eb21fa253c259853f1fd6069c5474113803636cc09190ed28a60d148f9827f2116475c22a85cf05ee044c1e182d1128620f21a2c12321da01842e583ff28a6006c0188db321c24834a0b87b10c420f0c168920d0e1e272200dd0e5110a227c776812321da018413d889b1fd6412c018826921ca2b3c84584550b9e006c99780b70689048e2038894803709ec825826900622b3c9d8876f0f0e1dcc3a7803921ca4c7c9fc82e10c2e0c740e1801b01f201ac0918af0913f3bb4872827b209609a4579888584fe221244dceed23ce43ac87b827b209600c41348411129e110425193ff21f9225697a90ea82470e5c0914893882a43da1b9c5af04e2340c20683729117102c5a0488791364382330c69f0bd109ee13d82d9110e0274a3390eb04f6111c33090fd0bea3932443c2251f0509ee872827b110b0efc870430581de48343d8427b8e663bb444290ff04ee08947c1802b01c643ac20985ad110e09ec182908e910f00944ce4885844a3e0c140927321d6220622190f690fb0b8c5724877a5ea3e0a430c0251351214e094838687231de42b6844b07211fee0368835034109261dd93f50492029a212c28108491eaea2980a68e3b1394429471786ca1eac1b542f18ff60bc40eb413f8e2e28e4341813f167200944d58a3903221c7239cc6dd0c59174638f86d10c06188c39c85d090b74bd41b8403b87ce00ea326c5b30c9921667ca9119087a44a2339c673114d20de2d982150ee2204c32793c50c5643c22e1c03513ea02a211ac5c3046911ae22c845f03b21ba2212c27d014d0a2601a821680ef02c4018822700ee0a245af8b4916c228f48f7846b286501de70d8837084a505a02cd41700b2093a037c07700dd0e861d08a1b12c90e8605183a112fd215e4d689b710c225a2428cf2f00123a3a424d44b19e917164ef89d9124227aa26dc4db0a21129e2e28907094d20f695f8621124d1b2e365827704be3b1a37ac6f512ed156e41e8ee721ea104c87341f18a7207c21c2c571070a075a11ac2e300ae08d21c3c5cd07fd047e2ad8ba1023d025604a86a70bfe0e1a423d08b1c350c8e1919204908b082c0308026907f0d64275483d907a3bac2078ee4907b105420890e8907700c459c439d873a21da0f8c1f116ed14b65ae852d16c5) (ReplayFast.packedGroup 6 0x2e460381d303961c7453b416f804a06342f282590b5217d498d816901ce4bd40b780b90363074c0e581b082df039c0aec4e900f9050613d802500ca188c312859f028210c405682bd25ea0f7c733800b03c502b68f380ad0241019607385e70bca188c3128025031a181442e827b00ca04dc0a0843102ba05bc00583df057a12fc27e80bd28a6029c1b283bb0ae21f520b7c3fd083a0af497a84bb1cce20fc27e415d8c461894012818d14ee14a43bf865b09be0fd437381d303961074437406581ce179c27f827b0c4a00940c6885d0c46019497a933704d9019613d8625004a063442e86050c46039c2f385e504a20194102826c81eb03d41ac84fc80cb18143118625004a063425d83df0016019437e870710a605740b782750a31057630286230c0e0094288843100fa1164603406587be00a425d84cd0c0a188c30382b70c4a00940c681e101ea1444218807d10a2151c6038a770a5247bc32d8129098a0ad4351839303d621a44c78a0b142225ec50989dd13ce07a40ae80650e222d141cd88790e4210e4080880120ed07ae23781eb0cba27aa136c48d009a0f4411942058c4600940c685a90c4a479c27e87df01ea10c409041e3804a179407385e70c4618940f192f5084a02fc97a809d004a06342d484ff042a107402641e381ce179c012818d03c608140db841d09fd081607385e709fe078c012818d0bca16a40a082050fbe122c136883e857b01e4246420581ce179c27e41e3804a06342f285a901ce179c0f18205057a122c27e42bd81ce179c27e8025031a17942d486230c4a1f7c41f80f504db0ff430482078c460bf42188528840b078c012818d0bca039c2f386230c4a13d43ef81e10759078e2f28625026e18240dcc025031a1964136413781ce179c27f40e78bce17943118625004a06342c3933b038e07240e581cd01ce13ec08e8137032232b499d86250b0e071c0e481cb039a179c07384fb026e064401280bf01ce0f7409041918bca188c3128025031a181442e826104f604a438286b303061dfc94a940d002a356c26241838f721f2209bc6230c4a161c0e680e70bce1794012818d09f604740e3933b040a188c012818d09f604741db40e78c4a161c0e6933b0bce188c2ec8025026e039c1c981830372181c17e82150cce151c01881908373188c3128587039a4cec0e380e7030615c46aa82d3037106464db84dd12d1060e2f28625004a063442e8169076d039e09b807d267617943128025031a039c42e85a902d20e7405f85f50ff1039e09b807d09da18942c381cd038e4cec2f385e50c4600940c686e7093a060c4a5803103224bd47d0815901ce27544e6896d130a21cc4e34191894617941288425091a4504325888f08060ffc8a44137804a06342f386250b0e073409b86fd040e0af433381c703c64cec2f286230bb2064430282610cfa252c5db82be83234cec012818d0bce18942c381cd026e1bf410382bd073a199c0f185d90062064415fc73102b10af62e886fe840f04dc37e86250b0e073499d85e70bca188c012818d0726081c1db8147058e2edc012933b017e09ec2f381e50062215a10ad2f502621232103c6250b0e07340e3933b0c4600940c68607040b2174169857103731ad41d8413789da18942c381cd267617943118025031a17c40f081d70b521f9c09b8205091a0ec497a86250b0e188c012818d0bca1acc3f381cb2676179c4a582d105561dfc0dc81590d821d7c4ea887312d90816012818d0bca18942c381cd0c46075c3f381e109da4cec8f383b11296223c2c283ff238a10cc11841378c4a161c0e686230ae207242f3813727ba156209bc025031a18942c381cd0c46075c3f385e503c215c42cf81c92676179c02483b1176e0fba07ac6b30d4e48d2066c5e5004a06342d4816909b5032e906844b213101f6012803100fa032c97a85471355032e8bb807d057a1a7c9ee90ad057e3ca401880cb0bd209ec83e8bad0b6a1dac3b88781102603346aa86090ada17d486b82052331033672886230c4a00940c686bf0ba205a48d886290dde154432840cb806200942f287ec80fb009415e869f27ba42b415f8f291ca2188c3128605040e08642f48a0d0d4616dc8c5807d22ee101c4ce854705aa435c17a887c80fb0f2485682031e52014401885a523ce4bd4399816b089e40743fa8fc50a8e03d483e91b123524ec406680cb02a2053c2d9862b02021dac17382e9026e200c03e85ef0ec9081e3118025057a1a7c9ee90ad057e3ca40188e510c4a17640c6885d04f61bbc373857120fa46a48d890f30b66085401781050ee61dc4553874f10260cc410391e725ea40747e280f5068a318426e4207804a0af434f93dd215a0afc31186251ca2063442e86e7236209ec83e85b3006208543b587d90ae243cc37791a90bca1814794805122ee15443788207080e0a541ac918b0a020ae215ec2bd0062009419d87ed1e510cee728833b06ba00940c685e504b10af62108e5106760d7431285f1225a188c012818d0c0e0d0c1be817326760af42d4857108ee17e41a3920d23a62ae41d284f688ef00c416c82dd05a641f47e290d704ce01fc2a385c2857b172c2f182bc86fb0df440243438c4600940c687790686179423242bd8bca0af21bec3b10ef20df42e585f8884344b41e3c623069e48845db433ba25a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5413d80250352013492785e70bca188c3128251031a022415b860510ba0b540488d5b0136071c0e481cb0b060b0c0c8923f07fe117a04dc0251ab606a49278623013a1e5402686250ae2128c0c6809b0dfa19f4429838b12960d945db80f31045026e012924f099206a4311809d0f2a013431285710972128c0c681e106ba0aa44a586b30d1a13b415c80f308d6271c1f884671791024604e924f035201342b884b90346065c2a992af016e02440a2811881230634013805f017a13f2044c06500f2016404e879504f600940d4804d249e179c2f286230c4a06343a880bf04b218246aa81a3032e15342a985f726c21c7405683c508d603743498239044e0e54079878280f3016404e80650f2a09ec01281a9009a493c2f385e50c4618940c6873909f6047403c8751017e1824272867f032e17dc9b08bb706ca0e54480862080f3179402c809d00ca1e5413d8025035201340c686230bce13ec08e84ff0b0601e492786250c0a21743ef8571091e065c3fd80b702320ab4382407980b20274032879504f600940d4804d0c4618940c686ef10ba1d445b684e10859016613d85e700b20eec03a822706ca0a0a02cc06500f2132c2f386230c4a00940c680590ae2042c42e87510c3e1a5202cc5e70c461894032807909961e542f28025031a016442e85a90ada05a43a88091013613ec27283950111026e0d583b48123042435d921280b3179c03280790996016427d408981e601ee15589c680b3188c31285e700ca01e426587390bca00940c6811d012a157c012818d0bca179c03280790c4618943778677023a485403d858303c209ec02c859f0f2a064c6aa82df01121c14152809108d21622048c2df0b3e058c15a4089a6a6046c13291ef056901ee012818d0c4a188c2f285e700ca09ec03c80590dde1b8c0d584cb0abe1e241d840598b3e132c39c8dcf00b206ac63a86e311760ec202cc59f00b20964304812905a20ddc27a407980ca09ec2f286230c4a00940c6807900f602242cf86e70ae202446e780590cae14843ad941c80b30b7c0c18059012b19dc0c240918c4a01e4311808900f601942b88025031a17943ca80310bce024430381470a42272438d93dd0a9d0246032827b0f2a0dfc2f3862500f2188c03d80890dce15c40ac86ef0b3e00940c685e5006209446aa82df012a098404d82b5001a0054048877f07fa02ec2a780a701960a4c104894b01e502ee9ee836508b61f5414984fb1296128c25a80f310bd026e1bf82990ede1e1c17081c30136153c9ee8469009604640fe409b86fe0a643b580f706a60efc1ad857b022e03ac238878e812b02246aa80650f2a0944012818d0c4a188c13d803100f60dfc14c876f0f0e167c2f381d3012a0b848fc81c327ba07941df82aa812b0b7c04d8094811300940c686250bca01ec0b4856d10ba00c4044882501730e5415589aa8113074c160852080f700940c686250bca019463a86e300f621742d48259011202e43e983ae817318942f3806518ea188c03c807b004a063442e85e50b5209642fa87950ea200c405c854f0796272205cc339058d02261bd819910f60ed203dc5e700ca00940c687950b3e01ec6e78089013719f42c5408980f201ec03286e303320e0c1ae407b80ca1b8c31180790c4a15c437785e718ea00940c685e50f2a09ec03d808901364d4c08c804b055a06942c182c281370634382804b013501ae035847101333a2c787843d1e4502262f28025031a22ec2f383b109f60dc427e407b98ea15c437188bb00f60b441d88549269d01ee2b886e70dde19dc39e818525561f440c4800d003a03549a982ad032a160c1544059883208bc8f6823900b101e6032827b0f2a0134119825100ea0ee41de84430b463544646942700a212546c5406580ca007400a800d01ce179c2f286230c4a00940c6827b07be01e4303885d0f3e032c05c8c070112035431e877f07fe4f6c04c867705be078403d83bb039a1c041d883210c024ba4321407b802a0ffc2b8807a817300940c686250c4617942f380e700ca005403c801d001a1e7c065885d07be09ec03e80b9046620e42238249009902e62b8800d07be13f403dc7d506ca029a03cc065001a0f7c00e801500f6039c2f385e50c461894012818d017201f403c85a90ada05a428e85f50852201c94a85f50bd60944018852d0176458486582352142032e9ee824f019613f205dc43b0c8e462203cc0b9004a06342f2825900ca00341ef827b002a01ec07385e70c4618941288d5500f24a5405d8075046635b46a88e1f1b1600f4018829a81773554012818d023a1bbc27a83f3042a048203cc01d002a0034012818d011201e431e40b9804a06342f2825900ca00341ef801d002a039c3118c07015a022431e8d5500f3165c41c823280cb039c2f286230c4a00940c6806500f2096409b80b90b3e35540dc80bb0862033460382070efe29dc1ac82a6819b01f401881f1151d02ee31285e50172167c09b80e70bce188c012818d01e902e609b802500f2019405f827b031a179412c80e70b5215b40b485f5015a01f43638511019a2a3c98884bf076602ea056c0b903be078a03cc0e70bce13fc012818d0bca01940a085a90bea02b40738025031a17940328259028209ec0b7807906ba05a42f3865f0ca5078e1ae8025031a17942d485f50c4a) (ReplayFast.packedGroup 6 0x1342cb425d809a22fa039c04d00e5017e026805e84b701342e64253809a1d62124c04d0be108f60268724846b01343774233809a1b9a117c04d0d59089e0268592842b01342b841dd809a07720ebc04d03ad073e02681ce8223013408840f7809a24b2060c0f7116902ae05580251da60304018899315be2b6c23986df10a908265c884a8840f0c641bf810382061772102c04d0e1d07f62d7845683c3181430b83d5053e4cbc90781d3047a16a40f0863b117507c602683d50ce2179c39186170d421b9c3d6823d051507b602682ba83ab0134105845d03aa075a0bec20b0c6e36a42d486d10dae04f2069c94b01a60e7202ac05504be07f40be81f108863b320eac7c706c501560be81f1013a3b741288ed103da495410f82cf2566483c77082e300aa2a720bec27704ba3b740f880e303aa3f8c04e82510b2a1b2c0be8055004a26120fecedd04a207f413b825d24e6428a0fecedd04a207f412f92731d9107f676e825124e63c520f8c1f11dba09440fe825f160a39f20fec1f11dba09445828e9083e33b741288b0524f507b612885951db9076e31a88ce83ab094492a41cd82161eea0dac61526fa18ca0b8c16b0195037674d80dd25ea3cf41ee84c7200211147ff40dd81ba3fec0188fff082203a401289ae81bb3fec06e82d51ffe104421a8ffd1cae03ee3ad811881c30b8408c40dd9ff63cf42218ffe81a70a7c1c481d3078502d670d811880eb09f4923404d8e16013437d8090809b0ef40698861016a01d402683b9039a075430383df001a131426390c90761034e97a804c816b0f7402640758e66013603a809d04920894026407583fa034c05a80750bb2089ca1e9455050d034e069823301ba0a442218d5081bb07f41dd836500ea02d42df823301f61db4397825f0b5a1a0c2ee40d3816a08cc1de80d318e6104c08c40d380ea0b8c06980b50bb208cc0b88cc518f6038c06e40d380620ef4591839304660ee40e681d5077a181c4a5811907b206d45c540b5846601d41dc83bd016a034c677843d1c8a509c6ca82e3004a327407189b881a702d410a807507720ef404e822f01c236543868db0816b02d40ed81fc816b07b405a820501a608cc1dc83bd05be509c2d141ed816a03840f881ed009902d610a8205013a092411780e1009a076c05a8209040d02d60ed80b500ea08246bd84eb1af90856069807507760ef46f68235013a092411780e1009a35fc6ce81db05c608546db423581a608cc66284431bc108160698235040a37b211ac235040b0ef4102423587721c2c03a822710c6034c0e681d5077a365401882e3164e0dbc1cb8db1151e3524147422f813a09243a14215865a2e0a104c07505c60ee41de83bf0ac6366a0f8d24303b632ec0f88cc0840f076c6bd81f11af9081602c886083fb01d411380a683e301d41dd83bd04b60cb421285fd1331076e1408df281a7076c06941ed80b214fa0edc3bd00b2141a069c23301a607b42238d2b1cd9034e0f682330772034c2238e6d0dc60eba069c07502e207b411383b9077a034c73b8507050a076c30383b083b7027418988a081a701d411981711abe03ec3b9874f04a634b40f6803703b60ee40e683bd096e034c3038d9507620b8c0b988c3053907b6018807519de09243ae804d1b2a0b5c171854083d718d478f41e98b9617020f1c20b0ea6185c30d836683bf1d4c0f641c789be0c4202ac0550df247e417f40ff8e8203fa0dcc4df037102a607180a8837312e424d801d093106060dc818102fe3e8a0dcc67b22b506a60808322834b2c2c18389e083470c1c1994199830205f47e94197933a119c58440dd917201d206cc79b14aa1e6c20a80dc805b03647ee802d1d75064e0188a7315a906469ef80050679006600a80188117092404541898a661c2204ac5a70129061601283e283070924269403b87ae00ea0b7c70106d105b610582c482d30bbc1464163a96214ba0a3c06d02d9051601f86ae80c71d5c14640198032018a0a0c091141902562cc8094826f0834151411b8f3a0d9208cc025022f11344e341098c2a02960128c068147029454780a3132503de07b912108163bf207bc409082a3bca07ac3650e320daa075c4e50f49034e2fb82d30a56034a073c5f7041a181c02c86231ada145c10c85cb0d621a4c15740dd9d52103c74e40d9805e00e475140d5a57e17549be40cb81960944755825d04ee09cc7f2902b1ff2172c33040cb81aa3d2c97a90110196408206ac0d51d56038c012899681ab3aac012805920561cec20a9020819b00f42d7803104d633ec9b18bda8197032c01288cb1d55032e2088eaa817b21448da840d2321026e04d85430a6e2af204dc46d183d02266c38d550c1215b42fa87b10eb60362035c05910ce1aa403c8025011218142638e1b0972132404d8287044a0b641678a53241e01ac9c080bb073202b205dc47913a902b65c28301138901ae529894b1df60e3c2388dcf288601ac1d0409b804a06342ea80ef0f5a13bc3e7408980f201640448da3073a131c5294089898e154c2a680791b0e355402c80890d520d34012809b07260e542b69380813700c470d8d8726a6294c0d281990dd2046c8f7946904c64a0a044c6fb0111024602c862681131c2c31340798c0e0196058887f00b30094032805900f20224303926e811301e402c809d00ca)) (q (ReplayFast.packedGroup 6 0x940c6801d135202c438f81850c060754367849706c100760128607003a4b7c4d4401d8c0e031c012818d0bee00743588bef021602c438f829c803b00c430380c719ea4a2c00e84a10a8a18c42ab81be819f00fc0cd8131047901ce1768072818f031c1d48607004a06344d480b10e3e1b54141826d0d2624bc2e98848818f00c43038545019e087c012818d01621c7c97a8603000621b41b580a7018e02aa067c607006200940c69339036e1b4c36c89a90162180c1e98129027d0336001836a818f1bb407b40a984b20812047c30908de11c44fe406f8c2a236400a8e63001a188c30b804d87be02d201bc6170c362c4405340218de61c7c7714003804a063400180210caa1b4402640218042000c391868f04921822010c02100061c8c012818d25ea1a5c8ef80230c6e23cc0f180a680431a64001401f86be1a52001c01f0006033a00fc623040a00940c685e304b2000e3918025031a4bd430287c700061a840af85e3011a029c0aa87a903d1000e34f802525ea1c8c8ef80ed25e6184c00181191c364d4c1fe88d104f6356a001c025031a1c8c011862901da395c8ef861325e60b7497a82db0d0600c411880030212007c01091b120fa46bc01e80cd279e462c48185508043223421d919d02b641d200fc03122ee45ec83491790d8a09ac3264003a3be13c455680b4800300040e680210b920352000c0030a46176c08e80a90afe16e42cd80370c1a104c000801f0a6a12942aa401f806e183401081eb038e19b407c84b3232900062dc85db006e1834209811d0afe16bc054859b003e09bc047802100de14d40f581c70cda03e40a980012402037c082406f828219b40638bad284201ba0e3c4bd038d02a605485db023a00842bf85b90d3209c420981db0cda050429a8635097a217c2598e230b49076e2ed85b9082604742bf808f004207ac2aa94010a6a12942d241cd8006148a0dcc5f50fad05062568e330f150476112808e820b05cc3cc40038bb600840018535097a041469385b8820b00dc30682a90e56202c2038021000614d425e86350b7a38b4010827903b6166a001c08f25ea000c30640d580b21412001c003094a12b408280d500dd041633680c7811e00842d081cd0b49000e00187b30e56031a001c0210ace15a406a8db5090211fc001858d0c520f6c202840718d60c0c64f40d58fb61e34063c2a90bb5023e08e853501aa031c047841b004219b467385a109aa02a42b38569020a18bc24387e10f261dd49f780210d2e1a642dc859b062e35a41b7858f199215fa06ac0d50a6a047605483d7028202a40108579023a10f42bb411d8bea3b0c00e84c081ab02a401084ad1b6a20343db80c701aa06e42dc40d58dba132431286230d2e0a12063c0a907ae0502054c02102d61832015c031005602a2043c2c919ad01be3178105171100de0b58021806e008403785790aee10f4306403780de00842bc8577087e1e542d24021810e01bc29385690aca17d42bc80210c1a32b411683dd0e660f7c38f85db00f215fc005800d002208642f6882b0b72152c30a827104be04a48e28b1a804317d406a85b9195a111c2d286d9004212ac06385350a1208d430a842a804300dc0108523023a1edc0dcc78b0bb5031e25b84ab0cda031c29a411d901a35e410640d58bea18242fa84470b4a1b4c10440878a4e021c15b83dd07be1ccc25180290afe16cc10d876b0fb235e425d8534810f01bc2938087023a15e430685b1087a15dc14485b901aa14d46bc862b0fb22064327868300b2084a06ac06f0b3618342bc81410372148c06a85da8513021c03785790c1a149c21e8577006e04742cd80210a46050473a820d837214d208ec06f023a05062bc85a5088e183208ec605010e01bc29385790c1a10f401b8577023a14342848535098605042dc820980b208620a0c4130bb50476012818d0ace15943dc842b08621d6c30a800d003a18f40c581410e4e30f45058c1b00d6213a043c06f0a4e021c30640ff8b66099c1444087810e12c42d240d584e6038c07f82a8810f021c2bc408f9a5619b2043c4ab01e214d42b383d9087a15dc28489e501c6176a010c4050042485c1f5406f81aa149c2c7803125ea18342d882090e4e01bc058811d012215dc58280870afe1f1401e8775042e09a42ed406f84121c9c97a860d01aa163c012852705b60b74302857f083600f43ff876b0f7a021c2bb8e57011e504430a875b26aa3ae40488219266e21940374209a5ea183406a858f0a4e159410682db05ba15fc20d803d0ffe1dac3de80870aee395c3ad8208841b00c4012856b0aca2d9c3ad9468823b0094a088eb9017d035616a8f190bee02c4018820d0ad615a42b282ad16ce2dc406a811d0c110ab616a85f71e320e7c0738608855315ac2b48053080e0fb2153c03104d2085a151c34f052e1192091c053024505965df839917b9017e02f83f9045e0594932405f80be0fea14fc0c501210a7622e869483bf19442d585b3210e3d7c7f088092109013602681de853701341784299809a214a10cc04d04310a4e0268386852301341c2428f809a105a142c04d0c590a0e026893e828b01340a2419f809a067a140c04d0cd509ee02688d484eb01342714195809a0652046c04d01190476026811c84db013417e4129809a04a2132c04d09190986026869c84bf) (q (ReplayFast.packedGroup 6 0x9c47a440578196066408081270e9a1dc402b808100ce021c28085ed0a05020674982711fa9015e9d887f305923f52027c16b0e66479c0558005089e001c01683dd09460374080804f1f4a457c785817f0b5e09c46d2404f894602ac399803904a223345c380ef09de0daa016c04f005a1872027cf61088a4202016d1bf009e3f8479c85ab088a00b2027cd8f0b563d7c222907e800f0f341ef800d0e6646fc1ee84a310a2001c7ae90611fbe42248438c61020218ac2d5874b0fb21214241850109b217b40779077206e020420f80c2800f46fc1f2800701ba1f348ae915b02022274244862b0b661dac3b893df0fb2204c2428483068a1a949d68685247a1f92003c007019646ec7e981010f85001e8df83e50b66013c080800715521d347e887711b09013e0db91bf204e09c424486bf004a1d8477d40078c560f34080920918c205dc092818102f60de40a78d8500ae1dac1d187d9279e12142418501275a17b43f48fbd0106033a002c44f000e3f2c8f3902302d646dc399908307ba128c1ef8851015646d46c287730e9e03f43b888130e7e09c42d5800f2352039420a81911b2e51b45288151029e44cc002804f215e369406b87a70376420c0ef88750c520ca487c400787ba128c05591e7089e1ccc0b580071f9e3d6c7e68e8d0b56361413887730ee21db43a788130e5e3f0c20a80d101c23e7c36281df0b22177a070c44f07ba0f7c007800b01c23e040b7875f029a1b6c276829281c3113c1ee84a30e663d6c0558fcd02d63f3c7468aab1b0a1dc4409813e81a33f0c7468f4502e6369400280e9149d001e39991e707ba128c055844f088a46ac83d8f27203616bc138817f1b0a36943b980070e8e00aa055c0ab07b900b60168fdd1b1e417a041c04f01062002061c2030ecd02fe3968610815717241ef80a9001613bc9ec40a980b217a2051c7910629027613585af020501067f9809d1e76010497a8fec813b3a640208fed013a1ccc7eb409d80823fb404e85b302e1027613480a31fee0274078818d00823fb409184391fde094c7f840a380823fb42ec80a2808301047eb803d0b6a3a6420880e9021e0a9c3b7878701c2070a020c4431e76010421a8ff105b606e2051cff71fe6105407482770e66220c146899c80eb009404289a900ea039c4de40759b0e021403a89a90062064c2f4839f04c5021622480b123be178c0544075816201d40c5836b00eb02ac22480b100621894051835101a201d406192690b964b14005825901ee17842fa80850a9d028e0558449016200c4095801d039a02fc05180851f1904ae018899303e618942ec89a9089202c43048d871aaa09242fb82c10cce1a440f7846103a6021456e839115a61cc2055c0b10062477c042836b225e3bdc13b899303ca089405540e781ce4aec9e381ee821f09a41398fd681a309440539269038902ee09e8411048d02b6393829e80030344000808b004a01cc5db834d26d62074180926c8117000408740499cce25e2000c01d0256167c304812b004a06341a680730e46167c45686370b3206f40458003003a000428f8e67084e4cec024818902f100061a680d1030a00940c6812b0b3e16641a680730e4622b442682b70cde03b406894570c6e08cc322808b00061a0c128801d28a604b414b81c90342281c1c982d300de0b640b180290232182c8398319017616bc1b6820710621c542dd8001015904b670d93d2825701cc012818d0025022e1a6801d00e603440458025031a19c40f884f909a20a34331821d0c621adca1f847d049e0a2a068c465069a01cc0688605016e0d3a068c4650e4600741a784910c1102de33a84f9004a0634354801307a618dc30d407380b2119409681d70e4604ac02c834d01a2029c2e58025031a00741e386750c46178435981d5048607a41508073052204a405b8297059606820f4c7230cea172c02c81db85ee112c0aa41d58cea01640ea81e883af0d3406880a703920f1c14b862303ab1c8c2e5844a825b0164096412b81260164232409382560d34391805901a2029c2e58025031a00741a7943f0c62495424f86750496024c30b800f03ae059c140920d02aa03bc17b85ff05660b4c0fc80f304ce1ed2095c34d00b20344053834f025604b60188544825719d402c812b025a1c8c2e58025031a0c740f48623051d03468f381d503b601641a692f50f2a399c068834e83b701640ed942327f1076e8f381d5069a4bd42f1872300b2188c3ca844b1cce0a8a0eac059069a20b402c8025031a479ca1b92bb069242640e884fd10b613ea0e6c7e30409071e02c8286830b0164145415f8bf609520adc1d70d6609d20a0c47108de0a7c39384a8827f150c43a413da2f645a42058f16825302dc025411d8a9a108c22981ff0a1e073a048c7a1012100e601c889d0ee61d3c3b587d9091212142989208821722743b888130ee61d3c3b587d90b6604043158489090648244398344821315f474a81058fba14e42a18a1281f31c9c04840dfa39a1f0206dc13d0495000600093ba81af000439a40cf80021d8a063c0590519024e107851a81174d9c146401d80f2181c00e80b103160daa00ec0310c0e151400e80c7004a063404589a901621c7c30187f101b6035c1f08093037e029c36980f6811700740ec8607018e0094045401d818e181c01280cf0c0e) (ReplayFast.packedGroup 6 0x13b40ac835b1502486404e81a2816f02042a18b00813b1104541406d89da2a1a01fc06d007e000c27d406d804a089409883a5038e033201fc03f00da0094098406d804a04d401fc03f26ea02742788365007e13b41d5819b031e069c0368835039e1f54152845528a609fc9aa409d815e069c036809d09de05143708364813b08940cd818f034e01b441a81cf015e00fc1d584ff0d3e19cc04e845513f502761af828700c60bb43d84093806203fa042c059036900ee2ce83ce806700ec019407f804a0372021c0430179015e0b69290808f19e40a3404586d6029a01ec40d1b2d00ae850823722c1007e30a818a80230e045cc400f801e011c01e80790c0a007c0228011001604cc015835f01ae071c14f91cd1c36090417286f50f5900ae354836b0e46477c1e980ed00462ea4309811904ba0cd4420401b8e4e1aa49aa839f04ba02d2007c0e5003e011c007800b0056029c1a0801b263e185c14082128037011c05380e50036211c08c401b808e011401580a7007a1814072801f016e05f43038ed3068200fc0788031002200340058245073e1eb405f831b00fe0ec402b841d1c362f2c00d407f8f6a294c579402b803e4834072803d008e00fc00680a701de00ac14b81d90c0a078c05b845f017620ac04992db024100ae00f920d008e029c077803f01e20394022802b1da6386c4ce831f03c900ae02380e50425007e00f836501cd007e073869f01ce02140749457008a0a1c3d8803d007e011c3918607002219c416f868304a200c4014800f001a002c3818de90ed204642db801f20e6212c08a81331a56027403f830d1526047c10b85ed0ee648ac28987470762129c0b986b900563baa074c085001601140b4922081cf0214072c045018d025e30a8e62810b0d840058047014e475c9fc834f008a3b4c0128047007e25cc0fa403d808a00f401280cf010a03d4290403d808a031c03a4035812e00f401a8faa812f0dd483440278dee009c04b877e80670f9c7a980331fb1038630b86130c2a055c46c4097812e073a06ec6170c2a4bba06bd42b0231030e2de856081571a1c71440a98b9202a2043c03105d5017604380ab00ba172c02c8b6f049902ae04380ab019e0adc061805d23e607640e485cb0d06009402c8723263e093430b814b02864b7c9a981110f3e04dc014862907ba18e40d28eff279e0b3c958408780b24aec02e80c3019e01642e5824d0286076498f81d101ae172c105831d25be185c0e6872309e6081409b86b3010e131c016815c810f003427985cb041604a413280870585035e2e5805d00b2093419f91f30186033c10581c903b2052c98f81d124e62c149ec81e325be073427982cb035e034c480874481a3172c05440cf80b201d2061c1d900ba016498f92df01860a8403a40c380ba016498f91f303b2072496f81830c2e479c05dc5cb041617a4043854e8157172c06a40a38176494a04ac205044e02a2043c69b0d22056a03cc69f00b20daa033c02d07b900e67c88f8f1f2a00e47a7402d805a131c25d80051e36019c041807880cf00b478d801d099e131c97a81b7000a0f7c02c80a500ea185422f83a7036500b626392f5000a019c39980f100b201d401680a5017e06d42928607013611c4082402d80ce016403a92f501e2131c00284f326b2471439392bb0152072c11391f90d46045c016860708c6061c4fb89890a8612ba033c4c70976001403380838d52145428c81d3245a1d22033c00500ce01e605283df11c629da033c4f300ce01e4040c60700e9019e012839f26aa1c9c08c802d053e118c4fb8989030e27c42a186a5095d013e7948815235d006e796918f21020dcc8d94009864218fc192400793f22c7c29e8b16800b4bd43ca80ab23ce1ccc0b583dd07be002c00280070012006c5dc804f05e6020c25187270e460204033408384a2422c7da4081804a04640a080be80cf46fc80e91b120fa15d4363882102160462027c3df001602ac91380ab1cc6189a004c3df0016001c004801b8db61b54149825d09ca1854136400987be002c055800908020f7c0058009003600441ee80ab02d613b402785990045013e1fe87ad0c2a085404a84e88013001c5dc82f30012113c3798733004a1c9c0849343005b11c408c401b800e0f7c00583dd23ce113c0ba804f1b0e14541ff83fd09da14440d88220801305ac8f3802d0196001c00283df001a002c39991bf07ba02ac00d800912562ee416980eb14d21b6c14d400990d600c4033800902fe020467d87730e8e00ac222807f21b5020685b90dd00a21252033c86b1d263f547bf8f6f00a20b8c0fe401b894603bca2984d909ca015c14680670eb61ec4469832b0146006a033c079177100b6003800507be002c1ee84a301561ccc016803904a23b4c02a857300af173c3bb826d177100b68f3802d0156001c02b8f41086e3d0a02bcf491cf20f7c00685f5085e3d0c20a804f05a603ea027c5f507be003421784510022002c033402d800a0f7c007800d00160f7425191e7089e00b402785f5086214049d2805680cf05d465686db0531015e3158ce3088a1dac3ec847f052a13647f383ff0b320c9a027d1e7088a10fc80a402d8156479c222901e800f00141ef800d0e66479c8df83dd094602ac227816b000e00b402780570b66302c3628d8f103e12243ba868b1cf2)))) (q (q (ReplayFast.packedGroup 6 0x3497a83dd07be12ec40b400d802e479c97a800907ba113c3ca83df0e66128c016800d0052420483d90531eb23f7483e8153087e06a483a85010bd9005e0048211002e0f740168350802f0f741088009002e01b4146801700b201b200bc4c7005a005c8d784c7005a01f200bc02f23ce001497a80090bb209c42d7801d089e0f7425184c700360f7c00c80170c56007c0f393cb1035007e108804100720284a3e401d84e217641088009051a01b200dd137232600f406540178032005c0209013081a02aa00bc201113a005c3b54019808644cc0559190802f0f34080813b0e52014c88f401380f203542e58012802b01cc02e401382d6029a005d16b12824282004c00b00120094290400b8012004c00e8d87002a002c30b803700b2005c17c88d1020d005e00a800b006e08e430b941f001201640129457073e01da00ac0370f3a244a007c7f70eb5002e005800928ce00dc02c942a8017515c01b4009802600dc02c8867001e002c00492f507ba479c3ca80051e360122005c00f002600dc02c839f0c2e13fc1b2823b04721a0412b920e8013003c01b80590d52002c0098365002a514c0e382db059e0b64004804b2702398c1fe87d501f21664668801a802b00dc02c80b4801f00dc02c86a90016000c1af945703da00246f48e6300aa02d2005c03700b24d54009800b05b64bd416e82d5000602bc01f875b02321aa470d938109ce071c05d875502c21ff2005c6150012004c012818d006e01640c586270016005400b800f00320b640d5819d038e235c06f8241004e1eb4995810d008e1bd200cc009004a00dc00a80170016479c3ce80590c2a189c0c586a926aa004c00e818d09fe13f4265841d1d2e472408c8a5309d203242c04017806e00543ce80590c2a062c9aa80130032005c00dc1b7003613fa00cc02307b9005e00582d9002a0064012818d002e1eb431480370f3a0cac30a818b00b24d54009801d02e600cc27f84a30916007c26b8da90232036492d855a803f00dc00dc06b0231006601b801500b24d5444b4017806e005402c93550076225a00ac61505f5002e30a818b006e046c00593670c2a062c01b805926aa004c00e86090bea08840d8883b006e01ac27f400b802a00dc02c86150c4e1aa40048013003a071c6c3824f066e002a00ac5f70562527c110400b804a008443d8031017100260058037001247840e3806107be00dc02c81068013002400583df006e016400a86170169005600a82fa80130054009803700c2071c167801705b2002402d836527e6006400a8365003e2ab40c540198e4600940c680190121005600583df0026181400b8015004a063401b835f047e0c7436681c712460b6400d804b0d860fdc3d6804d09fe04640358356809b00dc39380c50429012e00e8059112e1c9c9aa81fb1066017a00dc01700161c5c8e78d370df1004e0128013001e006c02581ff025e077403f818a8097012c009800f004a18140c6803700b2344c2c2812f06ca043433e834b04821eb435481330c85006e01b80590026479c447801a802701340258607006e0d3403280630282012c0268037069a181c032829f00c601ac39380590d52013c04f851127164e941158012809f12ec00280830a22013a032c03700b2012c30382b7004a1a0ca2b922101da13bc2798119155a27cc0358e1b0e6612ec19780830a21018e02c81c102320e7c04d87ee80ab00dc39981c6809b012c02a8063006e02b40264063806e016402583dd0c0e515c03481191c36018c16c8a5280ab00dc02c804b07ba181c02a9457244203b463480b508ea2ab41c681f680ab00dc056898a809b181c012834d011e08a2025c03700ca012c1ce834d006214ec2b7404b806e02c407c40478c0e199201dc599048200ea022c0e3133900de03a8871000d008e27e80052551004e4a58a52800f219c012818d0046001c00991df09f218dc0b58036800f001c0228047063e037470d4047808a001c0118025018226740f28b0525ea011c1cf8118808f02fc27f84a3010d011600380230c0e009476980550e660b6c16c8e1b063e079423d89eb0732153c08c89d901c202f2003c005000d008e02280230c2e035c026804a808b001c1ef800b012e008e8ef836a800f181430386a9004a001c84591d70eee514c2e780ef00c2209c1cf83d3054204dc39b814b0f960dac6d48355001e0272003c055014e001c1b582d30c0a1aa4012818d0e4603b41e9802304ba002c00a82b5008e0d82003c0a7069a01bc30386a9004a0634022872301da477c011825b045e097446884ef0292002c111836105be4adc1c983b109e206540528007013e24da037c00305aa1ddc022404b80964bd406680a680971814354806f014e012c1e9836a80df00944cb806d0131012e053804b06d601bc0c5404b94ee035c01280db009602cc06ec06d0f2a019c02740b380da00944ce80998f2a151a025c00f1c36012c0cb8ae5133a0b3c059809905c6038c7bc40db87be386c1118197133a0c64059837f0132044c3cb40d780aa01361b5908b0d521c8c06d800b009902f69ab86268177071c0948844816f0a0c1db409d89fe0b9408e84d68103242c150815e80db01b400e806d0a3e020499d800681032c0429b8afd1e3601b6012806d010219245428543163101b6040855d016e285c279806d1302) (ReplayFast.packedGroup 4 0x7670d8019804a226441d81190c2e0164303800926d607c40d6801f138e0064393935504c2507c479801d0042154c00b81be80430c2c0d683b111222aaa00ec00917960f7442c4019823200240f880590c0e4dac0d6801f003a00645e7401f823207849ab83a700c500764e38473179d00660d6830b2505005e0b5800c8017006400b800b003a0d3402c908b014d00760049110802f005c0049111003a005c003801b8012031a00cc0170012444400582f305a60062005c01f0016005c004801b0c0a015c053401f80b2006a00ec2d90031006e05a800b8012006c0129111001608947d58f0f04e60072005d11100364df41709161004a063400b803104a2087400f827d214217ec0408f0f00a20fa43be877b0e7e1e1401082cd247e002a010c0251f564934071890900e1007e00b801b05b63eac70d80250e763c3a00dc0090036444400b82dd0031006e0048fab20d24444133801b02b2007c70d85d9002645ec049876b23ca0efc1e0905501a200aa00fc01f20d244441338fab004a0114787401f8036444402c8e1b289e06b200dd0692222099c01a80310d06006c02c90692222099c7d580251e1e00760718996803745848bc8e1b018500661df913c802f005c0678009222202c4313871f077e0edc89e40178012022c888400d80ce)) (q (ReplayFast.packedGroup 3 0x142c41b40058c0a000400482cf0e66029c00c8e1b00b2188c31280950b96015c30786fd03b50006004800128a6001405340018012001c02c828b000e003c2ea806100b2007c012818d0012004416c82cf0f5a0b6c00287b112160c148e58021129600041854011801e519c00380090022089402c801f004a008496a839d00030004187402194a601ea008c00f044a185400f8025031a00240028609011217d405b808b0a9d003e00d80078c2a001c0048625012a02a42f9808d0022475c00740078012001c845800f802e029a003c01f000e003a00fc025031a0024002801f0c2a029c030888904bd007e00280090f55) (q (ReplayFast.packedGroup 2 0x59c05286b302aa08d427992df05a6003406981650616005499d819f0271003615580f30b89002e00b80010039001600280078032000403a80591c36003430c801a800b006400b80050c0a0adc00480a7018e0004012818d001607e470d835107b2188c3128013012a172c068806d01461de4341808d00fa) (ReplayFast.packedGroup 1 0x140008025031a002400386070c0a005c00580590c46189400980950dfa029c109808500ae172c001808d0f5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32743 : (runProg 6 (evenMask 217) (s32743,get4 s32743 0) p32743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h68 h76 h88 h90 h96 h100 h102 h104 h108 h114 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s32743 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,Z7124,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4888,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,Z5693,Z1817,Z1817⟩,⟨(R u113 Z2745 113),(R Z6544 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4084 u76 76) u100 100),(R Z7277 u104 104),(R u1 Z201 1)⟩,⟨Z1011,(R Z5063 u100 100),Z1011,Z1011⟩,⟨Z2105,(R Z5992 u68 68),Z2105,Z2105⟩,⟨Z3068,(R Z6719 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4396 u26 26) u90 90),Z7633,(R u1 Z415 1)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R (R Z5234 u26 26) u90 90),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2295,Z6106,Z2295,Z2295⟩,⟨(R u127 Z3256 127),(R Z6829 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z690,Z4751,Z7758,Z690⟩,⟨Z1482,Z5417,Z1482,Z1482⟩,⟨(R u108 Z2492 108),Z6310,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3517,Z6965,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R Z7157 u104 104),(R u65 Z30 65)⟩,⟨(R Z913 u114 114),(R Z4921 u76 76),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u38 Z1880 38),Z5817,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 Z2852 127),(R Z6575 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u38 Z256 38),Z4168,(R Z7355 u104 104),(R u38 Z256 38)⟩,⟨Z1052,(R Z5092 u100 100),Z1052,Z1052⟩,⟨Z2135,(R Z6026 u68 68),Z2135,Z2135⟩,⟨Z3119,(R Z6740 u68 68),Z3119,Z3119⟩⟩,⟨⟨Z474,(R Z4476 u100 100),Z7657,Z474⟩,⟨(R Z1282 u90 90),Z5312,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2350 38),Z6146,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3293 127),(R Z6855 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z711,Z4777,Z7807,Z711⟩,⟨(R u32 Z1516 32),Z5483,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2535 113),Z6412,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3596,Z6988,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,Z7193,(R u65 Z67 65)⟩,⟨Z952,(R Z4945 u76 76),Z952,Z952⟩,⟨(R u38 Z1935 38),Z5846,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2958 113),Z6615,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4258 u26 26) u90 90),Z7435,(R Z298 u102 102)⟩,⟨Z1082,(R Z5156 u100 100),Z1082,Z1082⟩,⟨Z2168,Z6054,Z2168,Z2168⟩,⟨Z3187,(R Z6763 u68 68),Z3187,Z3187⟩⟩,⟨⟨(R u15 Z531 15),Z4634,Z7693,(R u15 Z531 15)⟩,⟨Z1382,(R (R Z5335 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2367,Z6190,Z2367,Z2367⟩,⟨Z3359,Z6893,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z734 15),Z4811,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u32 (R u24 Z1623 24) 32),(R (R Z5527 u26 26) u90 90),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u49 Z2607 49),Z6460,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3651,Z7015,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4024,Z7244,(R u65 Z130 65)⟩,⟨Z978,(R (R Z4981 u76 76) u100 100),Z978,Z978⟩,⟨Z2029,Z5951,Z2029,Z2029⟩,⟨(R (R Z3015 u90 90) u114 114),Z6659,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u24 Z359 24),Z4312,Z7577,(R u24 Z359 24)⟩,⟨Z1129,(R (R Z5208 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u108 Z2218 108),(R Z6076 u104 104),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3222,(R Z6790 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z645 79),Z4708,(R Z7734 u104 104),(R u79 Z645 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5380 u100 100),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2400 u102 102),Z6223,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3458,Z6916,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z757 79),(R Z4861 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5575 u26 26) u90 90),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2671,(R Z6506 u104 104),Z2671,Z2671⟩,⟨Z3706,Z7050,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R Z7130 u104 104),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4893,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1824,(R Z5766 u100 100),Z1824,Z1824⟩,⟨(R u118 (R (R Z2804 u102 102) u114 114) 118),Z6554,(R u118 (R (R Z2804 u102 102) u114 114) 118),(R u118 (R (R Z2804 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4100 u76 76),Z7289,(R u65 Z221 65)⟩,⟨(R Z1020 u68 68),Z5069,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2110,(R Z5998 u68 68),Z2110,Z2110⟩,⟨(R Z3094 u44 44),(R Z6723 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4408 u26 26) u90 90),Z7640,(R u65 Z437 65)⟩,⟨(R (R u24 Z1205 24) u56 56),(R Z5269 u100 100),(R (R u24 Z1205 24) u56 56),(R (R u24 Z1205 24) u56 56)⟩,⟨Z2326,Z6124,Z2326,Z2326⟩,⟨(R u127 Z3260 127),(R Z6836 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z695,Z4760,(R Z7769 u104 104),Z695⟩,⟨Z1494,(R (R Z5423 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u49 Z2509 49),Z6319,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3551,Z6973,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z35,Z3863,Z7169,Z35⟩,⟨Z922,(R Z4925 u76 76),Z922,Z922⟩,⟨Z1913,Z5822,Z1913,Z1913⟩,⟨Z2912,Z6586,Z2912,Z2912⟩⟩,⟨⟨Z268,Z4190,(R Z7370 u104 104),Z268⟩,⟨Z1063,(R (R Z5103 u26 26) u90 90),Z1063,Z1063⟩,⟨Z2143,Z6031,Z2143,Z2143⟩,⟨(R u63 Z3140 63),(R Z6745 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4560 u100 100),Z7666,(R Z485 u26 26)⟩,⟨Z1287,(R Z5317 u100 100),Z1287,Z1287⟩,⟨Z2354,Z6155,Z2354,Z2354⟩,⟨Z3317,(R (R Z6865 u68 68) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z715,Z4784,(R Z7819 u104 104),Z715⟩,⟨Z1536,Z5490,Z1536,Z1536⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z6422 u104 104),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3615,Z6993,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3934 u100 100),(R Z7220 u104 104),(R u65 Z71 65)⟩,⟨Z965,(R Z4950 u76 76),Z965,Z965⟩,⟨Z1977,(R Z5875 u68 68),Z1977,Z1977⟩,⟨Z2976,Z6626,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z320 15),(R Z4273 u100 100),Z7444,(R u15 Z320 15)⟩,⟨Z1093,Z5178,Z1093,Z1093⟩,⟨(R u108 Z2174 108),Z6060,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3200,(R Z6769 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z556 79),Z4656,Z7701,(R u79 Z556 79)⟩,⟨Z1392,(R Z5342 u100 100),Z1392,Z1392⟩,⟨Z2378,Z6198,Z2378,Z2378⟩,⟨Z3397,Z6898,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4818 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),Z6470,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3682,(R Z7021 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z158,Z4035,(R Z7250 u104 104),Z158⟩,⟨(R u24 Z982 24),(R (R Z5015 u76 76) u100 100),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2035,(R Z5958 u68 68),Z2035,Z2035⟩,⟨(R u63 Z3024 63),Z6671,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u24 Z372 24),Z4324,Z7594,(R u24 Z372 24)⟩,⟨(R u24 Z1136 24),Z5215,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u108 Z2225 108),Z6086,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3235 63),(R Z6814 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4735 u76 76),Z7740,(R u79 Z656 79)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5395,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6234,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3467,Z6922,Z3467,Z3467⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4866 u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1785,(R (R Z5582 u26 26) u90 90),Z1785,Z1785⟩,⟨(R (R Z2697 u100 100) u114 114),Z6518,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3724,Z7101,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,Z7136,(R u65 Z22 65)⟩,⟨Z864,Z4899,Z864,Z864⟩,⟨Z1831,(R Z5772 u100 100),Z1831,Z1831⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6559,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4130,Z7332,(R u65 Z232 65)⟩,⟨Z1025,(R Z5078 u100 100),Z1025,Z1025⟩,⟨Z2119,(R (R Z6004 u68 68) u104 104),Z2119,Z2119⟩,⟨(R u108 Z3105 108),(R Z6728 u68 68),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4420 u26 26) u90 90),(R Z7645 u104 104),(R u65 Z447 65)⟩,⟨Z1254,(R Z5275 u100 100),Z1254,Z1254⟩,⟨Z2331,Z6132,Z2331,Z2331⟩,⟨(R u63 Z3265 63),(R Z6842 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z703,Z4767,Z7783,Z703⟩,⟨Z1499,(R (R Z5427 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u49 Z2515 49),Z6334,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3560,Z6978,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,Z7177,(R u1 Z39 1)⟩,⟨Z938,(R Z4932 u76 76),Z938,Z938⟩,⟨(R Z1922 u102 102),Z5827,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2940 113),Z6598,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z284,Z4204,Z7385,Z284⟩,⟨Z1072,(R (R Z5111 u26 26) u90 90),Z1072,Z1072⟩,⟨Z2153,Z6036,Z2153,Z2153⟩,⟨(R u127 Z3154 127),(R Z6752 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4574 u100 100),(R Z7672 u104 104),(R Z507 u76 76)⟩,⟨Z1356,Z5325,Z1356,Z1356⟩,⟨Z2358,Z6166,Z2358,Z2358⟩,⟨Z3324,(R Z6873 u68 68),Z3324,Z3324⟩⟩,⟨⟨Z719,Z4791,(R Z7829 u104 104),Z719⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R (R Z5511 u26 26) u90 90) u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2549 49),Z6438,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3620,Z6998,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3984,Z7229,(R u1 Z91 1)⟩,⟨Z970,(R Z4961 u76 76),Z970,Z970⟩,⟨Z2015,Z5903,Z2015,Z2015⟩,⟨(R Z2990 u26 26),(R Z6638 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),Z4282,(R Z7454 u104 104),(R u79 Z335 79)⟩,⟨Z1110,Z5195,Z1110,Z1110⟩,⟨(R u108 Z2178 108),Z6066,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u118 Z3208 118),(R Z6776 u68 68),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z576,Z4668,Z7711,Z576⟩,⟨(R u32 Z1400 32),Z5350,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2386,(R Z6206 u104 104),Z2386,Z2386⟩,⟨Z3420,Z6906,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4822 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5549 u26 26) u90 90) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6490,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3689,Z7031,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z162,(R Z4056 u76 76),(R Z7258 u104 104),Z162⟩,⟨Z986,(R (R Z5020 u76 76) u100 100),Z986,Z986⟩,⟨(R u38 Z2043 38),(R Z5964 u68 68),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z3049 127),Z6692,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4354,(R Z7612 u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1171,(R (R Z5223 u26 26) u90 90),Z1171,Z1171⟩,⟨(R u108 Z2274 108),Z6091,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6819 u68 68),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4741 u76 76) u100 100),Z7745,(R u79 Z660 79)⟩,⟨Z1454,Z5404,Z1454,Z1454⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6250,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3493,Z6934,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z765 15),Z4878,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1789,Z5626,Z1789,Z1789⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6531,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3741,Z7110,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3842,Z7151,(R u65 Z26 65)⟩,⟨(R Z888 u26 26),(R Z4905 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1873 38),(R Z5778 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2846 127),Z6568,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4140,Z7340,(R u65 Z239 65)⟩,⟨Z1045,Z5084,Z1045,Z1045⟩,⟨Z2130,(R Z6014 u68 68),Z2130,Z2130⟩,⟨(R u108 Z3113 108),(R Z6736 u68 68),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z455,Z4452,Z7651,Z455⟩,⟨Z1273,Z5297,Z1273,Z1273⟩,⟨Z2344,Z6139,Z2344,Z2344⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6848 u68 68),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z707,Z4771,(R Z7799 u104 104),Z707⟩,⟨(R u32 Z1504 32),Z5452,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2531 113),Z6347,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3578,Z6983,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,Z7185,(R u1 Z43 1)⟩,⟨Z948,(R (R (R Z4938 u26 26) u76 76) u90 90),Z948,Z948⟩,⟨(R u38 Z1928 38),Z5838,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2952 113),(R Z6603 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z294,Z4232,Z7423,Z294⟩,⟨(R u24 Z1077 24),(R Z5151 u100 100),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u108 Z2163 108),Z6043,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3165 127),(R Z6756 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4588 u100 100),Z7688,(R (R Z511 u76 76) u90 90)⟩,⟨Z1371,(R (R (R Z5330 u26 26) u90 90) u100 100),Z1371,Z1371⟩,⟨(R u38 Z2363 38),Z6174,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3351,Z6884,Z3351,Z3351⟩⟩,⟨⟨Z723,(R (R Z4799 u26 26) u90 90),Z7841,Z723⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5520 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2595 49),Z6454,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3639,(R Z7009 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,Z7238,(R u65 Z126 65)⟩,⟨Z974,(R (R (R Z4966 u26 26) u76 76) u90 90),Z974,Z974⟩,⟨(R Z2024 u104 104),Z5923,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2997,(R Z6643 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z344 79),Z4292,(R Z7471 u104 104),(R u79 Z344 79)⟩,⟨(R u118 Z1120 118),Z5202,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2189,Z6071,Z2189,Z2189⟩,⟨(R u118 Z3217 118),(R Z6783 u68 68),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z618,Z4680,Z7722,Z618⟩,⟨(R u32 Z1412 32),(R Z5375 u100 100),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2395 u102 102),Z6212,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3439,(R Z6910 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z751 79),(R Z4839 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1723 38),(R (R Z5568 u26 26) u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2647,Z6496,Z2647,Z2647⟩,⟨Z3697,Z7043,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z167,(R Z4064 u76 76),Z7271,Z167⟩,⟨Z990,(R Z5037 u76 76),Z990,Z990⟩,⟨Z2083,(R Z5984 u68 68),Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R Z6713 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,(R (R Z4374 u26 26) u90 90),Z7619,Z406⟩,⟨(R Z1180 u88 88),(R (R Z5229 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6100,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u127 Z3251 127),(R Z6823 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z682,(R Z4746 u76 76),(R Z7751 u104 104),Z682⟩,⟨Z1478,Z5410,Z1478,Z1478⟩,⟨(R Z2476 u44 44),Z6291,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3500,(R Z6939 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z786 79),Z4883,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1812 u100 100),(R Z5666 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2738 113),Z6538,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3760,Z7117,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,Z7127,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4889,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1819,(R Z5761 u100 100),Z1819,Z1819⟩,⟨(R u120 (R u118 Z2781 118) 120),Z6546,(R u120 (R u118 Z2781 118) 120),(R u120 (R u118 Z2781 118) 120)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4092 u76 76),Z7279,(R u1 Z207 1)⟩,⟨(R (R Z1017 u68 68) u88 88),Z5065,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2107,(R Z5994 u68 68),Z2107,Z2107⟩,⟨Z3071,(R Z6720 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4400 u26 26) u90 90),Z7634,(R u1 Z424 1)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5237 u100 100),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2300,Z6110,Z2300,Z2300⟩,⟨(R u127 Z3257 127),(R Z6830 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z691,Z4752,Z7763,Z691⟩,⟨Z1483,(R (R Z5418 u26 26) u90 90),Z1483,Z1483⟩,⟨(R u108 Z2493 108),Z6311,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3519,Z6970,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,Z7159,(R u65 Z31 65)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z4922 u76 76),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1897,Z5818,Z1897,Z1897⟩,⟨(R u120 (R u118 Z2886 118) 120),Z6578,(R u120 (R u118 Z2886 118) 120),(R u120 (R u118 Z2886 118) 120)⟩⟩,⟨⟨(R u38 Z262 38),Z4172,Z7359,(R u38 Z262 38)⟩,⟨Z1053,Z5094,Z1053,Z1053⟩,⟨Z2136,(R Z6027 u68 68),Z2136,Z2136⟩,⟨Z3124,(R (R Z6741 u68 68) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R Z480 u26 26),Z4484,Z7659,(R Z480 u26 26)⟩,⟨(R Z1283 u90 90),(R (R Z5313 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2351,Z6147,Z2351,Z2351⟩,⟨(R u127 (R u120 Z3295 120) 127),(R (R Z6856 u68 68) u104 104),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨Z712,Z4780,Z7812,Z712⟩,⟨Z1520,Z5484,Z1520,Z1520⟩,⟨(R u113 Z2536 113),Z6414,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3602,Z6989,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,Z7194,(R u65 Z68 65)⟩,⟨Z960,(R Z4946 u76 76),Z960,Z960⟩,⟨(R u38 Z1937 38),Z5853,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2961,Z6616,Z2961,Z2961⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4260 u26 26) u90 90),Z7436,(R Z299 u102 102)⟩,⟨(R u24 Z1087 24),Z5165,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2169,Z6056,Z2169,Z2169⟩,⟨Z3190,(R Z6764 u68 68),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z550 79),Z4636,Z7694,(R u79 Z550 79)⟩,⟨Z1388,(R (R Z5336 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u38 Z2368 38),Z6194,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3373,(R Z6894 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4813 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5528 u26 26) u90 90),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2610 49),Z6462,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3661,(R Z7016 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4026,Z7245,(R Z139 u68 68)⟩,⟨Z979,(R Z4989 u76 76),Z979,Z979⟩,⟨(R u38 Z2031 38),(R Z5954 u68 68),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R Z3016 u90 90) u114 114),Z6662,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4314 u26 26) u90 90),Z7578,(R u24 Z365 24)⟩,⟨(R u24 Z1130 24),Z5209,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 Z2219 108),Z6078,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u118 Z3223 118),(R Z6792 u68 68),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z646 79),Z4718,Z7735,(R u79 Z646 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5381 u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2401,Z6230,Z2401,Z2401⟩,⟨Z3460,Z6917,Z3460,Z3460⟩⟩,⟨⟨Z758,(R Z4862 u100 100),Z758,Z758⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5577 u26 26) u90 90),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u120 Z2678 120),(R Z6507 u104 104),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3716,Z7065,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,Z7131,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4894,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1825,(R Z5768 u100 100),Z1825,Z1825⟩,⟨Z2806,Z6555,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z225 65),(R Z4104 u76 76),Z7291,(R u65 Z225 65)⟩,⟨(R (R Z1021 u68 68) u88 88),Z5072,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2112,(R Z6000 u68 68),Z2112,Z2112⟩,⟨(R Z3096 u44 44),(R (R Z6724 u68 68) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4414 u26 26) u90 90),Z7642,(R u65 Z440 65)⟩,⟨Z1235,(R Z5270 u100 100),Z1235,Z1235⟩,⟨Z2327,Z6126,Z2327,Z2327⟩,⟨(R u127 Z3261 127),(R Z6838 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z696,Z4761,(R Z7778 u104 104),Z696⟩,⟨Z1495,(R (R Z5424 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u49 Z2510 49),(R Z6322 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3553,Z6974,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,Z7171,(R u1 Z36 1)⟩,⟨Z927,(R (R Z4927 u76 76) u100 100),Z927,Z927⟩,⟨(R Z1918 u102 102),Z5823,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2920 49),Z6587,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z275,Z4192,Z7376,Z275⟩,⟨Z1064,(R (R (R Z5105 u26 26) u90 90) u100 100),Z1064,Z1064⟩,⟨Z2144,Z6032,Z2144,Z2144⟩,⟨(R u127 Z3151 127),(R Z6747 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z492,(R Z4562 u100 100),(R Z7667 u104 104),Z492⟩,⟨Z1341,Z5319,Z1341,Z1341⟩,⟨Z2355,Z6156,Z2355,Z2355⟩,⟨Z3318,(R (R Z6866 u68 68) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z716,(R (R Z4785 u26 26) u90 90),(R Z7820 u104 104),Z716⟩,⟨Z1546,Z5501,Z1546,Z1546⟩,⟨(R u49 Z2543 49),(R Z6423 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3616,(R Z6994 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z3974 u76 76),Z7226,(R Z87 u68 68)⟩,⟨Z966,(R Z4951 u76 76),Z966,Z966⟩,⟨Z1978,Z5879,Z1978,Z1978⟩,⟨Z2977,Z6627,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z328 79),(R Z4274 u100 100),(R Z7446 u104 104),(R u79 Z328 79)⟩,⟨Z1107,Z5186,Z1107,Z1107⟩,⟨(R u108 Z2175 108),Z6062,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3201 u54 54),(R Z6770 u68 68),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z557 79),Z4658,Z7702,(R u79 Z557 79)⟩,⟨Z1393,Z5344,Z1393,Z1393⟩,⟨Z2380,Z6200,Z2380,Z2380⟩,⟨Z3412,Z6900,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4819 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5544 u26 26) u90 90) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),Z6472,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3683,Z7023,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z159,Z4044,Z7251,Z159⟩,⟨(R u24 Z983 24),(R (R Z5016 u76 76) u100 100),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2037,(R Z5959 u68 68),Z2037,Z2037⟩,⟨(R u63 Z3025 63),Z6672,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z375,(R Z4332 u100 100),Z7596,Z375⟩,⟨Z1141,Z5218,Z1141,Z1141⟩,⟨Z2241,Z6087,Z2241,Z2241⟩,⟨(R u63 Z3237 63),(R Z6815 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4736 u76 76),(R Z7741 u104 104),(R u79 Z657 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5396,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6242,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3488,(R Z6925 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z762 15),(R Z4867 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1786,(R (R Z5583 u26 26) u90 90),Z1786,Z1786⟩,⟨Z2700,Z6519,Z2700,Z2700⟩,⟨Z3733,Z7106,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,Z7141,(R u65 Z23 65)⟩,⟨(R Z885 u26 26),Z4900,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1834,(R Z5774 u100 100),Z1834,Z1834⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6560,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4132,Z7333,(R u65 Z233 65)⟩,⟨Z1037,Z5080,Z1037,Z1037⟩,⟨Z2121,(R Z6006 u68 68),Z2121,Z2121⟩,⟨(R u108 Z3107 108),(R Z6730 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4432 u100 100),Z7646,(R u65 Z449 65)⟩,⟨(R Z1256 u26 26),(R Z5276 u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2338,Z6134,Z2338,Z2338⟩,⟨(R u63 Z3267 63),(R Z6844 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z704,Z4768,Z7793,Z704⟩,⟨Z1500,(R (R Z5429 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u49 Z2518 49),Z6335,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3561,Z6979,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,Z7178,(R u1 Z40 1)⟩,⟨Z939,(R Z4935 u76 76),Z939,Z939⟩,⟨Z1923,Z5828,Z1923,Z1923⟩,⟨(R u113 Z2943 113),Z6599,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z285,(R Z4216 u100 100),Z7387,Z285⟩,⟨Z1074,(R (R Z5113 u26 26) u90 90),Z1074,Z1074⟩,⟨Z2154,Z6038,Z2154,Z2154⟩,⟨(R u127 Z3162 127),(R Z6753 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4576 u100 100),Z7674,(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1364 u31 31),Z5326,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u38 Z2359 38),Z6167,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3325,(R Z6878 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z720,Z4792,(R Z7831 u104 104),Z720⟩,⟨(R Z1550 u96 96),(R (R Z5514 u26 26) u90 90),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2550 49),Z6446,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3632,Z7000,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3993 u26 26) u90 90),(R Z7231 u104 104),(R u1 Z92 1)⟩,⟨(R u24 Z971 24),(R Z4962 u76 76),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2016,Z5907,Z2016,Z2016⟩,⟨(R Z2991 u26 26),(R Z6639 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),Z4284,Z7458,(R u79 Z340 79)⟩,⟨(R u118 Z1111 118),Z5196,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2180,Z6067,Z2180,Z2180⟩,⟨(R u118 Z3211 118),(R Z6780 u68 68),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z579,Z4672,(R Z7712 u104 104),Z579⟩,⟨(R u32 Z1401 32),Z5351,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2387,(R Z6207 u104 104),Z2387,Z2387⟩,⟨Z3432,Z6907,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4824 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z6492,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3690,Z7033,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z164,(R Z4058 u76 76),Z7262,Z164⟩,⟨(R u24 Z987 24),(R Z5029 u76 76),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u38 Z2045 38),(R Z5970 u68 68),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3050 127),Z6698,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4364,(R Z7614 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1176 u88 88),(R (R (R Z5225 u26 26) u90 90) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2280 108),Z6092,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3248 127),(R Z6820 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,(R Z4743 u76 76),Z7747,Z671⟩,⟨Z1464,Z5406,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6255,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3495,Z6935,Z3495,Z3495⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4879,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1808,Z5634,Z1808,Z1808⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6534,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3756,(R Z7111 u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R Z7152 u104 104),(R u65 Z27 65)⟩,⟨(R Z889 u26 26),(R Z4906 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z1874 38),(R Z5779 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2847 127),Z6570,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z244,(R Z4152 u100 100),(R Z7346 u104 104),Z244⟩,⟨Z1046,Z5086,Z1046,Z1046⟩,⟨Z2131,(R Z6015 u68 68),Z2131,Z2131⟩,⟨(R u108 Z3114 108),(R Z6737 u68 68),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z459,Z4456,(R Z7653 u104 104),Z459⟩,⟨Z1274,Z5299,Z1274,Z1274⟩,⟨Z2345,Z6140,Z2345,Z2345⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z6849 u68 68) u104 104),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z708,Z4772,(R Z7800 u104 104),Z708⟩,⟨Z1510,Z5453,Z1510,Z1510⟩,⟨(R u113 Z2532 113),Z6402,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3579,Z6984,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,Z7190,(R u1 Z44 1)⟩,⟨Z949,(R Z4939 u76 76),Z949,Z949⟩,⟨(R u38 Z1929 38),Z5839,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2953 113),(R Z6604 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4240,Z7424,(R Z295 u102 102)⟩,⟨(R u24 Z1078 24),(R Z5152 u100 100),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u108 Z2164 108),Z6050,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3166 127),(R (R Z6757 u68 68) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4624,Z7689,(R u15 Z517 15)⟩,⟨Z1375,(R (R Z5332 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2364,Z6182,Z2364,Z2364⟩,⟨Z3352,Z6889,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),(R Z4803 u100 100),Z7850,(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5522 u26 26) u90 90) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2596 49),Z6455,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3641,Z7010,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4012 u100 100),Z7239,(R u65 Z127 65)⟩,⟨(R u24 Z975 24),(R (R (R (R Z4969 u26 26) u76 76) u90 90) u100 100),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2025 u104 104),Z5931,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3003,(R Z6644 u104 104),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z346 79),Z4296,(R Z7473 u104 104),(R u79 Z346 79)⟩,⟨(R u118 Z1121 118),Z5204,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R Z2212 u44 44),Z6072,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u118 Z3218 118),(R Z6784 u68 68),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z621 15),Z4692,Z7727,(R u15 Z621 15)⟩,⟨(R u32 Z1413 32),(R Z5376 u100 100),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2396 u102 102),Z6218,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3452,Z6911,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z752 79),Z4843,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1736,(R (R Z5570 u26 26) u90 90),Z1736,Z1736⟩,⟨(R Z2668 u56 56),Z6498,(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3699,Z7045,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4068 u26 26) u76 76) u90 90),(R Z7272 u104 104),Z194⟩,⟨Z998,(R Z5042 u76 76),Z998,Z998⟩,⟨Z2084,(R Z5986 u68 68),Z2084,Z2084⟩,⟨(R u127 Z3061 127),(R Z6714 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4376 u26 26) u90 90),Z7622,(R u1 Z408 1)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R (R Z5230 u26 26) u90 90),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6102,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3252 127),(R Z6825 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z683,(R Z4747 u76 76),(R Z7753 u104 104),Z683⟩,⟨Z1479,Z5411,Z1479,Z1479⟩,⟨(R Z2477 u44 44),Z6298,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3501,Z6942,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z788 79),Z4884,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1813 u100 100),(R Z5668 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2739 113),Z6539,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3761,Z7118,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3771,Z7128,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4890,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1821,(R Z5762 u100 100),Z1821,Z1821⟩,⟨(R u120 (R u118 Z2783 118) 120),Z6547,(R u120 (R u118 Z2783 118) 120),(R u120 (R u118 Z2783 118) 120)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4094 u76 76),Z7280,(R u1 Z212 1)⟩,⟨(R Z1018 u88 88),Z5066,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2108,(R Z5995 u68 68),Z2108,Z2108⟩,⟨Z3082,(R Z6721 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4402 u26 26) u90 90),Z7635,(R u1 Z426 1)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5245,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2318,Z6118,Z2318,Z2318⟩,⟨(R u127 Z3258 127),(R (R Z6832 u68 68) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z692,(R (R Z4754 u26 26) u90 90),Z7765,Z692⟩,⟨Z1491,(R (R Z5419 u26 26) u90 90),Z1491,Z1491⟩,⟨(R u108 Z2499 108),Z6314,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3521,Z6971,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,Z7162,(R u65 Z32 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R (R Z4923 u26 26) u76 76) u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1911,Z5819,Z1911,Z1911⟩,⟨(R u120 (R u118 Z2896 118) 120),Z6579,(R u120 (R u118 Z2896 118) 120),(R u120 (R u118 Z2896 118) 120)⟩⟩,⟨⟨(R u38 Z263 38),Z4174,Z7361,(R u38 Z263 38)⟩,⟨Z1057,Z5101,Z1057,Z1057⟩,⟨Z2141,(R Z6028 u68 68),Z2141,Z2141⟩,⟨(R u63 Z3127 63),(R Z6742 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4496,(R Z7660 u104 104),(R Z483 u26 26)⟩,⟨(R Z1285 u90 90),Z5314,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2352,Z6148,Z2352,Z2352⟩,⟨(R u127 Z3296 127),(R Z6862 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z713,Z4782,Z7814,Z713⟩,⟨(R Z1525 u26 26),Z5486,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2537 113),Z6418,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3613,Z6991,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R Z7195 u104 104),(R u65 Z69 65)⟩,⟨Z961,(R Z4947 u76 76),Z961,Z961⟩,⟨(R u38 Z1939 38),Z5855,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2965,Z6618,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z309 15),Z4262,(R Z7437 u104 104),(R u15 Z309 15)⟩,⟨(R u24 Z1088 24),Z5166,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2172,Z6058,Z2172,Z2172⟩,⟨Z3196,(R Z6767 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z551 79),Z4644,Z7696,(R u79 Z551 79)⟩,⟨Z1389,(R (R Z5338 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2375,Z6195,Z2375,Z2375⟩,⟨Z3375,Z6895,Z3375,Z3375⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4814 u26 26) u90 90),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1659,(R (R Z5530 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u113 Z2621 113),(R Z6466 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3670,(R Z7018 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z150,Z4028,Z7248,Z150⟩,⟨Z980,(R (R Z5013 u76 76) u100 100),Z980,Z980⟩,⟨(R u38 Z2032 38),(R Z5955 u68 68),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R Z3017 u90 90) u114 114),Z6663,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨Z366,(R (R Z4316 u26 26) u90 90),Z7587,Z366⟩,⟨(R u24 Z1133 24),(R Z5212 u100 100),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u108 Z2223 108),Z6079,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3226,(R Z6808 u68 68),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z647 79),(R Z4733 u76 76),Z7737,(R u79 Z647 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5391,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6231,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3464,Z6920,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z759 15),(R Z4863 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,(R (R Z5579 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u120 Z2680 120),Z6510,(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3718,Z7067,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,Z7133,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4896,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1828,(R Z5769 u100 100),Z1828,Z1828⟩,⟨(R u63 Z2820 63),Z6556,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4116 u76 76),Z7296,(R u65 Z226 65)⟩,⟨(R (R Z1022 u68 68) u88 88),Z5073,(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2113,(R (R Z6002 u68 68) u104 104),Z2113,Z2113⟩,⟨(R Z3097 u44 44),(R Z6725 u68 68),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4416 u26 26) u90 90),Z7643,(R u65 Z441 65)⟩,⟨Z1247,(R Z5272 u100 100),Z1247,Z1247⟩,⟨Z2329,Z6130,Z2329,Z2329⟩,⟨(R u127 Z3262 127),(R Z6839 u68 68),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z697,Z4762,(R Z7779 u104 104),Z697⟩,⟨Z1496,(R (R Z5425 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u49 Z2511 49),(R Z6323 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3555,(R Z6975 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,Z7173,(R u1 Z37 1)⟩,⟨Z934,(R Z4929 u76 76),Z934,Z934⟩,⟨(R Z1919 u102 102),Z5824,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2921 49),Z6590,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z276,Z4196,(R Z7379 u104 104),Z276⟩,⟨Z1070,(R (R Z5107 u26 26) u90 90),Z1070,Z1070⟩,⟨Z2145,Z6034,Z2145,Z2145⟩,⟨(R u127 Z3152 127),(R Z6748 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z503,(R Z4568 u100 100),(R Z7669 u104 104),Z503⟩,⟨Z1343,Z5320,Z1343,Z1343⟩,⟨(R u38 Z2356 38),Z6158,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3319,(R (R Z6868 u68 68) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z717,Z4786,(R Z7822 u104 104),Z717⟩,⟨(R (R Z1547 u90 90) u96 96),Z5508,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),Z6426,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3618,Z6995,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,(R Z3976 u76 76),Z7227,Z88⟩,⟨Z967,(R (R (R Z4952 u26 26) u76 76) u90 90),Z967,Z967⟩,⟨Z2001,Z5883,Z2001,Z2001⟩,⟨(R Z2987 u26 26),(R Z6630 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4275 u100 100),Z7450,(R u79 Z331 79)⟩,⟨Z1108,Z5193,Z1108,Z1108⟩,⟨(R u108 Z2176 108),Z6063,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3202 u54 54),(R (R Z6772 u68 68) u104 104),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R Z562 u76 76),Z4660,(R Z7705 u104 104),(R Z562 u76 76)⟩,⟨Z1394,Z5346,Z1394,Z1394⟩,⟨Z2381,Z6202,Z2381,Z2381⟩,⟨Z3417,Z6902,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4820 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z6478,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3684,Z7024,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z160,Z4048,Z7254,Z160⟩,⟨Z984,(R (R Z5017 u76 76) u100 100),Z984,Z984⟩,⟨Z2039,(R Z5960 u68 68),Z2039,Z2039⟩,⟨(R u63 Z3037 63),Z6690,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4338,Z7604,(R (R Z400 u68 68) u88 88)⟩,⟨Z1167,Z5221,Z1167,Z1167⟩,⟨(R u108 Z2269 108),Z6088,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3239 63),(R Z6817 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4737 u26 26) u76 76) u90 90),Z7742,(R u79 Z658 79)⟩,⟨Z1447,Z5398,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6246,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3489,Z6929,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z763 15),Z4876,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1787,(R (R Z5586 u26 26) u90 90),Z1787,Z1787⟩,⟨(R u49 Z2719 49),Z6522,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3735,Z7108,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R Z7145 u104 104),(R u65 Z24 65)⟩,⟨(R Z886 u26 26),Z4903,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1837,(R Z5775 u100 100),Z1837,Z1837⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6566,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4134 u26 26) u90 90),Z7334,(R u65 Z237 65)⟩,⟨Z1038,Z5082,Z1038,Z1038⟩,⟨Z2125,(R Z6007 u68 68),Z2125,Z2125⟩,⟨(R u108 Z3109 108),(R Z6731 u68 68),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4440,Z7648,(R u65 Z450 65)⟩,⟨(R Z1259 u26 26),Z5288,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2342,Z6136,Z2342,Z2342⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6845 u68 68),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z705,Z4769,Z7795,Z705⟩,⟨(R u32 Z1502 32),(R (R Z5430 u26 26) u90 90),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2524 49),Z6338,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3572,Z6981,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R Z7181 u104 104),(R u1 Z41 1)⟩,⟨Z940,(R Z4936 u76 76),Z940,Z940⟩,⟨(R u38 Z1925 38),Z5830,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2946 113),Z6600,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z287,Z4224,Z7392,Z287⟩,⟨Z1075,(R (R Z5114 u26 26) u90 90),Z1075,Z1075⟩,⟨Z2155,Z6040,Z2155,Z2155⟩,⟨(R u127 Z3163 127),(R Z6754 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4582 u100 100),Z7677,(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1366 u31 31),(R (R Z5327 u26 26) u90 90),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2360,Z6168,Z2360,Z2360⟩,⟨Z3327,(R Z6880 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z721,Z4795,Z7837,Z721⟩,⟨(R Z1551 u90 90),(R (R Z5517 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2551 49),Z6447,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3633,Z7006,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3994 u26 26) u90 90),Z7234,(R u1 Z101 1)⟩,⟨Z972,(R Z4964 u76 76),Z972,Z972⟩,⟨Z2019,Z5911,Z2019,Z2019⟩,⟨Z2992,(R Z6640 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z341 79),Z4288,Z7464,(R u79 Z341 79)⟩,⟨(R u118 Z1112 118),(R Z5198 u100 100),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2181,Z6068,Z2181,Z2181⟩,⟨(R u118 Z3212 118),(R Z6781 u68 68),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R Z588 u44 44),Z4676,(R Z7714 u104 104),(R Z588 u44 44)⟩,⟨Z1404,(R Z5353 u100 100),Z1404,Z1404⟩,⟨Z2390,Z6210,Z2390,Z2390⟩,⟨Z3434,Z6908,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4825 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5562 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z6494,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3691,Z7035,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z165,(R Z4060 u76 76),(R Z7265 u104 104),Z165⟩,⟨(R u24 Z988 24),(R Z5030 u76 76),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2048,(R Z5978 u68 68),Z2048,Z2048⟩,⟨(R u127 Z3051 127),Z6699,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z4368,(R Z7615 u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R Z1177 u88 88),(R (R Z5227 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6098,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3249 127),(R Z6821 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z676,(R Z4744 u76 76),(R Z7748 u104 104),Z676⟩,⟨(R Z1470 u31 31),Z5407,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2454,Z6256,Z2454,Z2454⟩,⟨Z3496,Z6936,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z767 15),Z4881,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1809,Z5648,Z1809,Z1809⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6535,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3758,Z7112,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3848,(R Z7154 u104 104),(R u65 Z28 65)⟩,⟨Z902,(R Z4917 u76 76),Z902,Z902⟩,⟨(R u38 Z1875 38),(R Z5781 u100 100),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2849 127),Z6571,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z247,Z4160,Z7350,Z247⟩,⟨Z1048,(R (R Z5088 u26 26) u90 90),Z1048,Z1048⟩,⟨Z2133,(R Z6018 u68 68),Z2133,Z2133⟩,⟨(R u108 Z3116 108),(R Z6738 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z463,Z4464,Z7654,Z463⟩,⟨Z1277,Z5303,Z1277,Z1277⟩,⟨Z2347,(R Z6142 u104 104),Z2347,Z2347⟩,⟨(R u127 Z3291 127),(R Z6852 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z709,(R Z4774 u100 100),(R Z7802 u104 104),Z709⟩,⟨(R u32 Z1514 32),(R Z5471 u100 100),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2533 113),Z6406,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3589,(R Z6985 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,Z7191,(R u1 Z45 1)⟩,⟨Z950,(R (R Z4942 u76 76) u100 100),Z950,Z950⟩,⟨(R u38 Z1931 38),Z5843,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2955 113),Z6607,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4254,(R Z7427 u104 104),(R Z296 u102 102)⟩,⟨(R u24 Z1079 24),(R Z5153 u100 100),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u108 Z2165 108),Z6051,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3175,(R Z6760 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z518 15),Z4628,(R Z7690 u104 104),(R u15 Z518 15)⟩,⟨Z1376,(R (R Z5333 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u38 Z2365 38),Z6184,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3353,Z6890,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z730 15),Z4806,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5524 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),Z6456,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3642,Z7012,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4020,Z7240,(R u65 Z128 65)⟩,⟨(R u24 Z976 24),(R (R (R Z4975 u26 26) u76 76) u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z2027 u104 104),Z5939,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3012 u114 114),(R Z6651 u104 104),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z349,Z4306,Z7487,Z349⟩,⟨(R u118 Z1122 118),Z5206,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R Z2214 u44 44),(R Z6074 u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u118 Z3220 118),(R (R Z6786 u68 68) u104 104),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u15 Z622 15),Z4696,Z7729,(R u15 Z622 15)⟩,⟨Z1414,(R Z5377 u100 100),Z1414,Z1414⟩,⟨(R Z2398 u102 102),Z6219,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3454,Z6913,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z753 79),Z4845,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z5571 u26 26) u90 90),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R Z2669 u56 56),Z6503,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3703,(R Z7046 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4072 u76 76),(R Z7274 u104 104),(R u1 Z199 1)⟩,⟨Z1000,Z5058,Z1000,Z1000⟩,⟨Z2099,(R Z5990 u68 68),Z2099,Z2099⟩,⟨(R u127 Z3062 127),(R Z6715 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4384 u26 26) u90 90) u100 100),Z7629,(R u1 Z411 1)⟩,⟨(R u24 Z1185 24),(R (R Z5231 u26 26) u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6103,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3253 127),(R Z6826 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,(R Z4749 u76 76),Z7755,Z688⟩,⟨Z1480,Z5413,Z1480,Z1480⟩,⟨Z2478,Z6302,Z2478,Z2478⟩,⟨Z3505,Z6943,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z793 79),Z4885,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1814 u100 100),Z5688,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2743 113),Z6540,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3762,Z7120,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3773,Z7129,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4892,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1822,(R Z5764 u100 100),Z1822,Z1822⟩,⟨(R u120 (R u118 Z2794 118) 120),Z6548,(R u120 (R u118 Z2794 118) 120),(R u120 (R u118 Z2794 118) 120)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4098 u76 76),Z7287,(R u1 Z213 1)⟩,⟨(R (R Z1019 u68 68) u88 88),Z5067,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2109,(R Z5996 u68 68),Z2109,Z2109⟩,⟨Z3086,(R Z6722 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4404 u26 26) u90 90),(R Z7636 u104 104),(R u65 Z434 65)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5248 u100 100),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2319,Z6122,Z2319,Z2319⟩,⟨(R u127 Z3259 127),(R Z6835 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,Z4756,Z7767,Z694⟩,⟨Z1493,(R (R (R Z5421 u26 26) u90 90) u100 100),Z1493,Z1493⟩,⟨(R Z2504 u104 104),Z6318,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3547,Z6972,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,Z7167,(R u65 Z34 65)⟩,⟨Z917,(R Z4924 u76 76),Z917,Z917⟩,⟨Z1912,Z5821,Z1912,Z1912⟩,⟨(R u120 (R (R Z2910 u88 88) u104 104) 120),Z6580,(R u120 (R (R Z2910 u88 88) u104 104) 120),(R u120 (R (R Z2910 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u38 Z267 38),Z4188,Z7367,(R u38 Z267 38)⟩,⟨Z1058,(R (R Z5102 u26 26) u90 90),Z1058,Z1058⟩,⟨Z2142,Z6030,Z2142,Z2142⟩,⟨(R u63 Z3128 63),(R Z6744 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4512,Z7663,(R Z484 u26 26)⟩,⟨(R Z1286 u90 90),Z5315,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2353 38),Z6154,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R (R Z6863 u68 68) u104 104),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z714,Z4783,Z7816,Z714⟩,⟨Z1534,Z5489,Z1534,Z1534⟩,⟨(R u113 Z2538 113),Z6419,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3614,Z6992,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3918 u26 26) u90 90),Z7199,(R u65 Z70 65)⟩,⟨Z964,(R Z4948 u76 76),Z964,Z964⟩,⟨(R u38 Z1942 38),Z5856,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2966,Z6620,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z314 15),Z4264,Z7441,(R u15 Z314 15)⟩,⟨(R u24 Z1090 24),Z5167,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u108 Z2173 108),Z6059,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3198 u54 54),(R Z6768 u68 68),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z555 79),Z4648,(R Z7698 u104 104),(R u79 Z555 79)⟩,⟨Z1390,(R (R Z5339 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2377,Z6196,Z2377,Z2377⟩,⟨Z3378,Z6897,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4816 u26 26) u90 90) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5531 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6467 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3680,(R Z7019 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z155,Z4034,Z7249,Z155⟩,⟨(R u24 Z981 24),(R (R Z5014 u76 76) u100 100),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z2034 38),(R Z5956 u68 68),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3018,Z6670,Z3018,Z3018⟩⟩,⟨⟨(R u24 Z369 24),Z4322,(R Z7590 u104 104),(R u24 Z369 24)⟩,⟨(R u24 Z1135 24),Z5214,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u108 Z2224 108),Z6080,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3232 63),(R (R Z6811 u68 68) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4734 u76 76),Z7738,(R u79 Z648 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5393,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6232,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3465,Z6921,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z760 15),(R Z4864 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1770,(R (R Z5580 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u120 Z2691 120),Z6511,(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3719,(R Z7100 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,Z7134,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4897,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1830,(R Z5770 u100 100),Z1830,Z1830⟩,⟨(R u63 Z2826 63),Z6558,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4128,Z7331,(R u65 Z227 65)⟩,⟨Z1023,(R (R Z5074 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2115,(R (R Z6003 u68 68) u104 104),Z2115,Z2115⟩,⟨(R u108 Z3100 108),(R Z6727 u68 68),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4418 u26 26) u90 90),Z7644,(R u65 Z446 65)⟩,⟨Z1248,(R Z5273 u100 100),Z1248,Z1248⟩,⟨Z2330,Z6131,Z2330,Z2330⟩,⟨(R u127 Z3263 127),(R (R Z6841 u68 68) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z702,Z4764,(R Z7781 u104 104),Z702⟩,⟨Z1497,(R (R Z5426 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u49 Z2514 49),Z6326,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3557,Z6976,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,Z7176,(R u1 Z38 1)⟩,⟨Z935,(R Z4931 u76 76),Z935,Z935⟩,⟨(R Z1920 u102 102),Z5826,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2932 49),Z6591,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z281,(R (R Z4200 u26 26) u90 90),Z7384,Z281⟩,⟨Z1071,(R (R Z5108 u26 26) u90 90),Z1071,Z1071⟩,⟨Z2146,Z6035,Z2146,Z2146⟩,⟨(R u127 Z3153 127),(R Z6749 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4572 u100 100),(R Z7670 u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨Z1355,Z5323,Z1355,Z1355⟩,⟨(R u38 Z2357 38),Z6159,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3320,(R Z6870 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z718,(R Z4789 u100 100),(R Z7827 u104 104),Z718⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5509 u26 26) u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2545 49),Z6434,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3619,Z6997,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3980,Z7228,(R u1 Z89 1)⟩,⟨Z969,(R Z4958 u76 76),Z969,Z969⟩,⟨Z2002,Z5895,Z2002,Z2002⟩,⟨(R Z2989 u26 26),(R Z6631 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4276 u100 100),Z7452,(R u79 Z334 79)⟩,⟨(R u118 Z1109 118),(R (R Z5194 u26 26) u90 90),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u108 Z2177 108),Z6064,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3203 u54 54),(R Z6775 u68 68),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z567,Z4666,Z7708,Z567⟩,⟨(R u32 Z1399 32),Z5348,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2384,Z6203,Z2384,Z2384⟩,⟨Z3418,Z6905,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4821 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5547 u26 26) u90 90) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),Z6482,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3688,Z7026,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z161,(R Z4052 u76 76),Z7256,Z161⟩,⟨Z985,(R (R Z5019 u76 76) u100 100),Z985,Z985⟩,⟨(R u38 Z2041 38),(R Z5962 u68 68),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z3045 127),Z6691,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4340,Z7611,(R (R Z401 u68 68) u104 104)⟩,⟨Z1168,(R (R Z5222 u26 26) u90 90),Z1168,Z1168⟩,⟨(R u108 Z2271 108),Z6090,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3242 63),(R Z6818 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4738 u76 76),Z7744,(R u79 Z659 79)⟩,⟨Z1452,Z5403,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6248,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3491,Z6931,Z3491,Z3491⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4877,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1788,(R Z5615 u100 100),Z1788,Z1788⟩,⟨(R Z2724 u54 54),Z6530,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3739,Z7109,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,Z7146,(R u65 Z25 65)⟩,⟨Z887,(R Z4904 u76 76),Z887,Z887⟩,⟨Z1871,(R Z5777 u100 100),Z1871,Z1871⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6567,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4136 u26 26) u90 90),(R Z7336 u104 104),(R u65 Z238 65)⟩,⟨Z1044,Z5083,Z1044,Z1044⟩,⟨Z2128,(R Z6008 u68 68),Z2128,Z2128⟩,⟨(R u108 Z3111 108),(R Z6733 u68 68),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4442,Z7649,(R u65 Z452 65)⟩,⟨(R Z1260 u26 26),Z5294,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2343,Z6138,Z2343,Z2343⟩,⟨(R u63 Z3270 63),(R Z6847 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z706,(R (R Z4770 u26 26) u90 90),(R Z7797 u104 104),Z706⟩,⟨(R u32 Z1503 32),Z5431,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2530 113),Z6346,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3575,Z6982,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,Z7184,(R u1 Z42 1)⟩,⟨Z941,(R Z4937 u76 76),Z941,Z941⟩,⟨(R u38 Z1926 38),Z5831,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2947 113),(R Z6602 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z290,Z4228,Z7396,Z290⟩,⟨Z1076,(R Z5128 u100 100),Z1076,Z1076⟩,⟨Z2156,Z6042,Z2156,Z2156⟩,⟨(R u127 Z3164 127),(R Z6755 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4584 u100 100),Z7684,(R Z510 u90 90)⟩,⟨Z1369,(R (R Z5328 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u38 Z2362 38),Z6170,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3328,(R Z6882 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z722,Z4797,Z7839,Z722⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5519 u26 26) u90 90),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2594,Z6450,Z2594,Z2594⟩,⟨Z3637,Z7008,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3996 u26 26) u90 90),Z7235,(R u1 Z104 1)⟩,⟨Z973,(R Z4965 u76 76),Z973,Z973⟩,⟨Z2022,Z5915,Z2022,Z2022⟩,⟨Z2994,(R Z6642 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z343 79),Z4290,(R Z7470 u104 104),(R u79 Z343 79)⟩,⟨Z1119,Z5200,Z1119,Z1119⟩,⟨Z2187,Z6070,Z2187,Z2187⟩,⟨(R u118 Z3214 118),(R Z6782 u68 68),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R Z590 u44 44),Z4678,(R Z7715 u104 104),(R Z590 u44 44)⟩,⟨(R u32 Z1411 32),(R Z5374 u100 100),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2393,Z6211,Z2393,Z2393⟩,⟨Z3437,Z6909,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z750 79),(R Z4828 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,(R (R Z5564 u26 26) u90 90),Z1712,Z1712⟩,⟨Z2645,Z6495,Z2645,Z2645⟩,⟨Z3696,Z7041,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z166,(R Z4062 u76 76),Z7268,Z166⟩,⟨(R u24 Z989 24),(R Z5031 u76 76),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2055 u56 56),(R Z5982 u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u127 Z3056 127),Z6706,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R (R Z4372 u26 26) u90 90),(R Z7617 u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R Z1179 u88 88),(R (R Z5228 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6099,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3250 127),(R (R Z6822 u68 68) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z677,(R Z4745 u76 76),(R Z7750 u104 104),Z677⟩,⟨(R Z1471 u31 31),Z5408,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2475 u44 44),Z6279,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3498,Z6937,Z3498,Z3498⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4882,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1811,(R Z5665 u100 100),Z1811,Z1811⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6536,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3759,Z7115,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3849,(R Z7155 u104 104),(R u65 Z29 65)⟩,⟨(R (R Z912 u90 90) u114 114),(R Z4920 u76 76),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨(R u38 Z1879 38),(R Z5785 u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2850 127),(R Z6574 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z255,Z4164,Z7354,Z255⟩,⟨Z1051,Z5090,Z1051,Z1051⟩,⟨Z2134,(R Z6019 u68 68),Z2134,Z2134⟩,⟨(R u108 Z3117 108),(R Z6739 u68 68),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z472,Z4468,Z7656,Z472⟩,⟨Z1280,Z5309,Z1280,Z1280⟩,⟨Z2348,(R Z6143 u104 104),Z2348,Z2348⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z6853 u68 68),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨Z710,Z4776,Z7804,Z710⟩,⟨(R u32 Z1515 32),Z5481,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2534 113),Z6410,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3593,Z6986,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,Z7192,(R u65 Z66 65)⟩,⟨Z951,(R Z4944 u76 76),Z951,Z951⟩,⟨(R u38 Z1933 38),Z5845,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2956 113),Z6608,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4256,Z7434,(R Z297 u102 102)⟩,⟨Z1081,(R Z5155 u100 100),Z1081,Z1081⟩,⟨(R u108 Z2166 108),Z6052,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3177,(R Z6761 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),Z4632,Z7691,(R u15 Z519 15)⟩,⟨Z1381,(R (R Z5334 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u38 Z2366 38),Z6186,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3357,Z6891,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z731 15),Z4809,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R Z5525 u26 26) u90 90),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u49 Z2598 49),Z6458,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3644,Z7013,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4022,(R Z7241 u104 104),(R u65 Z129 65)⟩,⟨(R u24 Z977 24),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2028 u104 104),Z5943,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3013 u90 90) u114 114),Z6658,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨Z353,Z4310,(R Z7571 u104 104),Z353⟩,⟨(R Z1123 u88 88),Z5207,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 Z2217 108),(R Z6075 u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u118 Z3221 118),(R Z6789 u68 68),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z634 15),Z4704,Z7731,(R u15 Z634 15)⟩,⟨Z1429,(R Z5378 u100 100),Z1429,Z1429⟩,⟨(R Z2399 u102 102),Z6222,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3456,Z6914,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z754 79),(R Z4860 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R Z5573 u26 26) u90 90),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R Z2670 u56 56),Z6504,(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3704,Z7049,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4082 u76 76) u100 100),(R Z7275 u104 104),(R u1 Z200 1)⟩,⟨Z1005,(R (R Z5059 u26 26) u90 90),Z1005,Z1005⟩,⟨Z2104,(R Z5991 u68 68),Z2104,Z2104⟩,⟨(R u127 Z3063 127),(R Z6716 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4392 u26 26) u90 90),Z7631,(R u1 Z414 1)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R (R Z5233 u26 26) u90 90),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6104,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3254 127),(R Z6828 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,(R Z4750 u76 76),Z7756,Z689⟩,⟨Z1481,Z5414,Z1481,Z1481⟩,⟨(R Z2479 u44 44),Z6306,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3506,Z6945,Z3506,Z3506⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4887,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1815 u100 100),Z5689,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2744 113),(R Z6543 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3763,(R Z7121 u104 104),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32743 ok32743)
