import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s31895 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 103364025679892) (lf 57349)) (node (lf 4362346525) (lf 981897979403911246) (lf 4362346525) (lf 4362346525)) (node (lf 999912930287337614) (lf 9150422830154240180278) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584194665) (lf 122606955561002) (lf 7584194665) (lf 7584194665))) (node (node (lf 5033517067) (lf 3211625) (lf 1062939679261392932) (lf 5033517067)) (node (lf 1053944578863022218) (lf 963880281084444688) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1794139) (lf 963883583377424462) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 129755190755396) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 1008895936393117712) (lf 1062947375842525234) (lf 14161207443)) (node (lf 134153036398740) (lf 927825091357048856) (lf 134153036398740) (lf 134153036398740)) (node (lf 942147) (lf 105015306240008) (lf 942147) (lf 942147)) (node (lf 9445872513900345131228) (lf 103365233393672) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85232590957988797898440714) (lf 963865988708352046) (lf 1044946171204403274) (lf 85232590957988797898440714)) (node (lf 1728707) (lf 8043708243428550230044) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 1098983322371915796) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178765) (lf 6567806579146423091212) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3227975) (lf 747687701855387684) (lf 1597575)) (node (lf 303139) (lf 1135026965952036954) (lf 303139) (lf 303139)) (node (lf 12470404365078690807826) (lf 8265123229802647207990) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255332435) (lf 1044940128856637490) (lf 8255332435) (lf 8255332435))) (node (node (lf 9887652997285959254020) (lf 3539313) (lf 990883183661088806) (lf 9887652997285959254020)) (node (lf 11142328850567594819598) (lf 8855446040869469945872) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725987057693) (lf 1117015866312949856) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956283625) (lf 1044946171204460618) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537312403) (lf 981874339165716504) (lf 108856349327416) (lf 10537312403)) (node (lf 1107989974220161174) (lf 8265069170114444247064) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8929278100447367282850) (lf 122610311200776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105595) (lf 108856349229064) (lf 2105595) (lf 2105595))) (node (node (lf 10478164982626875817996) (lf 107214866481210) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 127008023109831) (lf 1008908577555300396) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 891817740586237988) (lf 16846266603) (lf 16846266603)) (node (lf 3244315) (lf 1044912086343680012) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630683653) (lf 3277139) (lf 7305712384087305895972) (lf 4630683653)) (node (lf 15369281669) (lf 7600743184681767469072) (lf 15369281669) (lf 15369281669)) (node (lf 14765670548) (lf 1117002671233892410) (lf 14765670548) (lf 14765670548)) (node (lf 1675407239156768882) (lf 127558314950712) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 9731956875) (lf 3441021) (lf 9003074048749571244070) (lf 9731956875)) (node (lf 32439284424723) (lf 9297861658262689251352) (lf 32439284424723) (lf 32439284424723)) (node (lf 15101304989) (lf 9150666037728258162766) (lf 15101304989) (lf 15101304989)) (node (lf 16980599027) (lf 1062970465587028060) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893319) (lf 109964250284060) (lf 1062970465587003448) (lf 10268893319)) (node (lf 103916399648923) (lf 9298239960631389061144) (lf 103916399648923) (lf 103916399648923)) (node (lf 15906676901) (lf 105015978065932) (lf 15906676901) (lf 15906676901)) (node (lf 8658067577) (lf 134148203773960) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117288054694580748428) (lf 117658683621440) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175328519692063694914) (lf 1080977167783411756) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788191944845590572) (lf 1062954526426628132) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3309861) (lf 8707854071681992327180) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3277149) (lf 1098968476816965668) (lf 13355901063)) (node (lf 1908901) (lf 1008885487811002384) (lf 1908901) (lf 1908901)) (node (lf 135804116164807) (lf 1080977167783411776) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549861) (lf 108858027065412) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805715085) (lf 138549404860483) (lf 990895283523780650) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 8264925054926368129048) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827023) (lf 9298276037806919712880) (lf 1827023) (lf 1827023)) (node (lf 14020102025499227619436) (lf 1062926485121237000) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 48932092846101) (lf 13423108140) (lf 129754989428824) (lf 48932092846101)) (node (lf 516155) (lf 8855256896282189807644) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 1004400583371014164) (lf 16577781927) (lf 16577781927)) (node (lf 1157563659344281824) (lf 6272631652368769122316) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1319055) (lf 113263121031246) (lf 1319055) (lf 1319055)) (node (lf 15906463885) (lf 9150404811357684154414) (lf 15906463885) (lf 15906463885)) (node (lf 7449731119) (lf 1004418176765280294) (lf 7449731119) (lf 7449731119)) (node (lf 3506479) (lf 8707610881700160389140) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 90119) (lf 3440961) (lf 1044938477575929876) (lf 90119)) (node (lf 6509830169) (lf 1117005968225271886) (lf 6509830169) (lf 6509830169)) (node (lf 7584096335) (lf 1008906378532094006) (lf 7584096335) (lf 7584096335)) (node (lf 16175194349) (lf 1044940128319766570) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624254603) (lf 3342697) (lf 8707908128071660404772) (lf 13624254603)) (node (lf 59926403964941) (lf 1117002668415320080) (lf 59926403964941) (lf 59926403964941)) (node (lf 104575551798932480008470554) (lf 1117005970708299854) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528440393833) (lf 134148203995204) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7748434236364146507923) (lf 734172511369134104) (lf 1062947375842623538) (lf 7748434236364146507923)) (node (lf 65424767508531) (lf 1080947480969347096) (lf 65424767508531) (lf 65424767508531)) (node (lf 1990885) (lf 12819333128) (lf 1990885) (lf 1990885)) (node (lf 9335178535360133824700) (lf 103365501861896) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698127515) (lf 1116988376039227438) (lf 1062977062656868440) (lf 14698127515)) (node (lf 1459221259480481796) (lf 8855446047466539712540) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638241481) (lf 860280998322323492) (lf 15638241481) (lf 15638241481)) (node (lf 3326221) (lf 765688908372852748) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3162443) (lf 6567806592340562624548) (lf 1335443)) (node (lf 1351843) (lf 1135030264486920288) (lf 1351843) (lf 1351843)) (node (lf 16309215443) (lf 9150593966940080570422) (lf 16309215443) (lf 16309215443)) (node (lf 16846332147) (lf 14966816824) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537279629) (lf 3252619) (lf 891816091453014054) (lf 10537279629)) (node (lf 16040452267) (lf 9298239956233342550032) (lf 16040452267) (lf 16040452267)) (node (lf 15101305051) (lf 1135043458961997944) (lf 15101305051) (lf 15101305051)) (node (lf 136905708437736) (lf 1044950569250971730) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10268876933) (lf 1116982327987077144) (lf 127550328700984) (lf 10268876933)) (node (lf 66524816023607) (lf 8043744270026546003992) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047258181) (lf 129749620613128) (lf 7047258181) (lf 7047258181)) (node (lf 2105535) (lf 127550328602632) (lf 2105535) (lf 2105535))) (node (node (lf 121506572230805) (lf 963872585778118714) (lf 121506572230805) (lf 121506572230805)) (node (lf 7896134315035445444742) (lf 123151745286188) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943787) (lf 1004413778584485924) (lf 16040943787) (lf 16040943787)) (node (lf 3490077) (lf 103363488972812) (lf 3490077) (lf 3490077)))) (node (node (node (lf 90169886736517) (lf 3178841) (lf 8117369123332002562084) (lf 90169886736517)) (node (lf 10846928735012479320070) (lf 9150269686876188377104) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16376365204) (lf 8855446063959214129210) (lf 16376365204) (lf 16376365204)) (node (lf 139104933028083) (lf 134155384815672) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222795) (lf 3359103) (lf 8707664936990316838954) (lf 11745222795)) (node (lf 11289920813158002606098) (lf 109961363685400) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2072797) (lf 8855419057754612645974) (lf 2072797) (lf 2072797)) (node (lf 16846315739) (lf 1062977070374420584) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 981891931620196380) (lf 1099008059235991608) (lf 14429642899)) (node (lf 102816351084699) (lf 85766202294300) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449944167) (lf 1004411577950584844) (lf 7449944167) (lf 7449944167)) (node (lf 8658034801) (lf 129749620555784) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117414157133615890572) (lf 123156241842240) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99740291233317385788735498) (lf 1117010363385823276) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177957) (lf 1099000915631702052) (lf 16175177957) (lf 16175177957)) (node (lf 3260711) (lf 6567779561946705330196) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13745036271621) (lf 3408225) (lf 1044938478649671716) (lf 13745036271621)) (node (lf 25841543503883) (lf 819734301314039824) (lf 25841543503883) (lf 25841543503883)) (node (lf 999917328870719638) (lf 1008923970718318656) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023543) (lf 122609103093828) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 783715955024183312) (lf 990885382684442666) (lf 1812111379)) (node (lf 12013838485) (lf 900819991233216536) (lf 12013838485) (lf 12013838485)) (node (lf 140752589668572) (lf 122609640030271) (lf 140752589668572) (lf 140752589668572)) (node (lf 14020102025498824900700) (lf 81368424022024) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 87971199107220) (lf 119857706909740) (lf 1099005865044639848) (lf 87971199107220)) (node (lf 1564855) (lf 1008892084880932892) (lf 1564855) (lf 1564855)) (node (lf 66528037642343) (lf 105013293121556) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227907) (lf 738667309266403340) (lf 3227907) (lf 3227907))) (node (node (lf 1269903) (lf 119860189937731) (lf 1269903) (lf 1269903)) (node (lf 15839346828) (lf 1135002771931004974) (lf 15839346828) (lf 15839346828)) (node (lf 16175194319) (lf 1044957720237375526) (lf 16175194319) (lf 16175194319)) (node (lf 3277107) (lf 765693305077186580) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1062930883168206868) (lf 1106053)) (node (lf 10805813401) (lf 1008923975214694486) (lf 10805813401) (lf 10805813401)) (node (lf 184725470445646) (lf 1008916279908368438) (lf 184725470445646) (lf 184725470445646)) (node (lf 17248952553) (lf 122607492333618) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624500363) (lf 3211631) (lf 765703199876530214) (lf 13624500363)) (node (lf 1351139264859291660) (lf 8265069165716397735952) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 8191345281055680184474) (lf 1080981571735781462) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528306077753) (lf 1004423676470984774) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182728842672787832836) (lf 878301993096364056) (lf 108864268189752) (lf 10182728842672787832836)) (node (lf 65424633159703) (lf 963880281621315608) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990887) (lf 14965833736) (lf 1990887) (lf 1990887)) (node (lf 1056863) (lf 97860293378056) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 107214598045750) (lf 9003074085033454960744) (lf 14698111115)) (node (lf 12027736550504854511682) (lf 837769590141796396) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016073) (lf 90164181794852) (lf 16712016073) (lf 16712016073)) (node (lf 3490065) (lf 9002776796880513089548) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3490127) (lf 765702102512386084) (lf 872488965)) (node (lf 1351717) (lf 1135043456478969976) (lf 1351717) (lf 1351717)) (node (lf 16309182611) (lf 9298276005921082507318) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 122609103093816) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973575) (lf 3449251) (lf 1062952877293404198) (lf 1140973575)) (node (lf 131403384971407) (lf 702645109048705048) (lf 131403384971407) (lf 131403384971407)) (node (lf 1810651) (lf 9150548944137946316878) (lf 1810651) (lf 1810651)) (node (lf 8389615731) (lf 122610311200856) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537312389) (lf 89620667007004) (lf 1062958370958917688) (lf 10537312389)) (node (lf 1531963) (lf 8265123213309972791320) (lf 1531963) (lf 1531963)) (node (lf 7315693605) (lf 134155384815624) (lf 7315693605) (lf 7315693605)) (node (lf 2056383) (lf 12617187336) (lf 2056383) (lf 2056383))) (node (node (lf 121506840682645) (lf 1116994973108994106) (lf 121506840682645) (lf 121506840682645)) (node (lf 15570903238) (lf 113263120072748) (lf 15570903238) (lf 15570903238)) (node (lf 9224444023324234301610) (lf 122606553071652) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440927) (lf 1098981672567603212) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3342681) (lf 90164517339172) (lf 2617319431)) (node (lf 11745419399) (lf 900805697044971536) (lf 11745419399) (lf 11745419399)) (node (lf 48934106587159) (lf 119860189937728) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549875) (lf 115461540249682) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892968591) (lf 3539327) (lf 93464394399786) (lf 13892968591)) (node (lf 16308953267) (lf 1008889885857513496) (lf 16308953267) (lf 16308953267)) (node (lf 1826911) (lf 9150666042126304673878) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 1099008066416705644) (lf 16846119099) (lf 16846119099))) (node (node (lf 7896026202252887867526) (lf 1116982328255512604) (lf 127555966140484) (lf 7896026202252887867526)) (node (lf 9224227824150619963546) (lf 981870486713892892) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986798631) (lf 1044912086343999500) (lf 7986798631) (lf 7986798631)) (node (lf 8657969217) (lf 6051198665889813790732) (lf 8657969217) (lf 8657969217))) (node (node (lf 778273) (lf 131948912074816) (lf 778273) (lf 778273)) (node (lf 15772377291) (lf 1117015860944044076) (lf 15772377291) (lf 15772377291)) (node (lf 1957999) (lf 860285396503117862) (lf 1957999) (lf 1957999)) (node (lf 3309867) (lf 738671708655091732) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188963496369373188) (lf 3514795) (lf 1044925280483311652) (lf 1188963496369373188)) (node (lf 90068884532266470469812234) (lf 9150404794865009737744) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 66526963769431) (lf 1117012562409111616) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 6376063044) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422773267) (lf 107212047908880) (lf 990885382684606506) (lf 3422773267)) (node (lf 16443220133) (lf 8264961083723387158552) (lf 16443220133) (lf 16443220133)) (node (lf 140752589668512) (lf 105013292728328) (lf 140752589668512) (lf 140752589668512)) (node (lf 139105067049149) (lf 801730896981164040) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10738671766) (lf 136350381572140) (lf 120952453791812) (lf 10738671766)) (node (lf 11806492703664705568800) (lf 927851484870721564) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1621361843598311524) (lf 1004413777510744084) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3318163) (lf 8560027917512914272268) (lf 3318163) (lf 3318163))) (node (node (lf 1564823) (lf 123158725681248) (lf 1564823) (lf 1564823)) (node (lf 1695823) (lf 1135017068938100782) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 1098969576328912934) (lf 16040911023) (lf 16040911023)) (node (lf 3424567) (lf 8560090972305744085012) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 8707908119275567382548) (lf 1597573)) (node (lf 15100813465) (lf 1008926174237950042) (lf 15100813465) (lf 15100813465)) (node (lf 1728595) (lf 8265069186607118663734) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 122607492431922) (lf 7852679251) (lf 7852679251))) (node (node (lf 24740957921293) (lf 3441009) (lf 9002812839971183280166) (lf 24740957921293)) (node (lf 61026049777679) (lf 8855401004873196158992) (lf 61026049777679) (lf 61026049777679)) (node (lf 1810525) (lf 1080983770759037018) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950943288) (lf 1099000917913403462) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1243008891726479364) (lf 109961363611672) (lf 120958896275512) (lf 1243008891726479364)) (node (lf 135801968418983) (lf 1117002668952191000) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925315) (lf 115455096930312) (lf 1925315) (lf 1925315)) (node (lf 974959) (lf 1062947375842476040) (lf 974959) (lf 974959))) (node (node (lf 51129237069845) (lf 1116992774085738550) (lf 51129237069845) (lf 51129237069845)) (node (lf 127007486189767) (lf 1080963973643681836) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742795) (lf 103365099642916) (lf 7315742795) (lf 7315742795)) (node (lf 3293461) (lf 103363488710668) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3260753) (lf 9002776810074652622884) (lf 1409392645)) (node (lf 1315106069256880132) (lf 6715299469142098378768) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14832787605) (lf 1116994970222854202) (lf 14832787605) (lf 14832787605)) (node (lf 9224480056519836713138) (lf 14965997624) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301723147) (lf 3219847) (lf 909818390100131878) (lf 5301723147)) (node (lf 16174669969) (lf 8043483061248158040088) (lf 16174669969) (lf 16174669969)) (node (lf 14832853149) (lf 9150566958536455831630) (lf 14832853149) (lf 14832853149)) (node (lf 8255332443) (lf 129757338239064) (lf 8255332443) (lf 8255332443))) (node (node (lf 3691192343) (lf 837759151358033948) (lf 127550328864824) (lf 3691192343)) (node (lf 11585104751532957909034) (lf 8855446045267516456984) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15906709733) (lf 1004392886252634124) (lf 15906709733) (lf 15906709733)) (node (lf 1958111) (lf 108856349327368) (lf 1958111) (lf 1958111))) (node (node (lf 121506572181645) (lf 13422321728) (lf 121506572181645) (lf 121506572181645)) (node (lf 15570903238) (lf 131954818023468) (lf 15570903238) (lf 15570903238)) (node (lf 68727060930605) (lf 1044940127917113380) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178789) (lf 1062926485121695756) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 90165859516452) (lf 4765048839)) (node (lf 127005875364007) (lf 9150287701274697891856) (lf 127005875364007) (lf 127005875364007)) (node (lf 103366625961301253300994070) (lf 138551887888448) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980582645) (lf 129755191410796) (lf 16980582645) (lf 16980582645))) (node (node (lf 1140957193) (lf 13423370275) (lf 1098971775351849002) (lf 1140957193)) (node (lf 102816619585683) (lf 6715398552731947221016) (lf 102816619585683) (lf 102816619585683)) (node (lf 778319) (lf 9298276025712291807322) (lf 778319) (lf 778319)) (node (lf 68727732019293) (lf 76969572139016) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 48929945346069) (lf 100066497314860) (lf 990902981313134666) (lf 48929945346069)) (node (lf 139100906021021) (lf 1134992876326191132) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257863) (lf 1004392886789505044) (lf 15638257863) (lf 15638257863)) (node (lf 17249050849) (lf 666609715228344332) (lf 17249050849) (lf 17249050849))) (node (node (lf 778255) (lf 138549404860480) (lf 778255) (lf 778255)) (node (lf 129206509461643) (lf 819750793988456494) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584210991) (lf 105015978278950) (lf 7584210991) (lf 7584210991)) (node (lf 3506477) (lf 9002749779680795328532) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2885787659) (lf 3260771) (lf 909817290588504100) (lf 2885787659)) (node (lf 129205167022219) (lf 1008885487811166224) (lf 129205167022219) (lf 129205167022219)) (node (lf 1549304248956297302) (lf 1135030259721961536) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16712130743) (lf 122610311200836) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 109964250185744) (lf 8707908131370195288106) (lf 10403094675)) (node (lf 134153036513444) (lf 837753097870065688) (lf 134153036513444) (lf 134153036513444)) (node (lf 827427) (lf 90166329114632) (lf 827427) (lf 827427)) (node (lf 139104664527069) (lf 90165859352584) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107144219) (lf 107214061174830) (lf 1099005860212703300) (lf 6107144219)) (node (lf 614467) (lf 1080973872201596956) (lf 614467) (lf 614467)) (node (lf 16175145191) (lf 1044940126843371540) (lf 16175145191) (lf 16175145191)) (node (lf 3211529) (lf 747674507715854348) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627507527822) (lf 131954818703472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644899552838074382) (lf 9150593962542034059310) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946281) (lf 122606955462698) (lf 62129856946281) (lf 62129856946281)) (node (lf 3391803) (lf 909808493555810324) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 891816090245054484) (lf 90117)) (node (lf 6509830173) (lf 1008919577168183374) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998050958) (lf 109963377115190) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8657969261) (lf 1004411579963850794) (lf 8657969261) (lf 8657969261))) (node (node (lf 9597722763) (lf 3228009) (lf 1098968476817227812) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 981894679593959440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133398278219) (lf 981897981886939214) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 129749620613188) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 1080953530431176720) (lf 1098976173398360114) (lf 12013756563)) (node (lf 1499191) (lf 963853888912883736) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 122607492284424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131196) (lf 91265370996744) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537361555) (lf 981880387217866798) (lf 1044956066809086040) (lf 10537361555)) (node (lf 178127595151426) (lf 8265069172313467502620) (lf 178127595151426) (lf 178127595151426)) (node (lf 16175145189) (lf 1099000914557960212) (lf 16175145189) (lf 16175145189)) (node (lf 3244301) (lf 765688906225369100) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3260743) (lf 846768000416923684) (lf 1204363)) (node (lf 319523) (lf 1080987066810892384) (lf 319523) (lf 319523)) (node (lf 12470512451469747699730) (lf 9150566945342316298294) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255332403) (lf 1044957721042681906) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731940491) (lf 3178869) (lf 1044926379994841126) (lf 9731940491)) (node (lf 91277957943849737030778894) (lf 9150593946049359642640) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1567320846489067610) (lf 1135030264822464608) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1153058410315284712) (lf 1044957722653294666) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537312403) (lf 981891931351760920) (lf 111055641018424) (lf 10537312403)) (node (lf 1107989974220062870) (lf 8855364980474223640600) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1876069) (lf 127556167467016) (lf 1876069) (lf 1876069)) (node (lf 2105591) (lf 111055640920072) (lf 2105591) (lf 2105591))) (node (node (lf 10478164980977407000588) (lf 109963646361658) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 118211393151111) (lf 13422297132) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 1004411579561197604) (lf 15906726091) (lf 15906726091)) (node (lf 3375389) (lf 1062926485121597452) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 7453286336677250744356) (lf 4630814725)) (node (lf 1368103) (lf 8043465042451602014224) (lf 1368103) (lf 1368103)) (node (lf 134155184259220) (lf 8265069188806141919290) (lf 134155184259220) (lf 134155184259220)) (node (lf 1675405039932162148) (lf 129757338239032) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 9731956871) (lf 3473789) (lf 801734195918815274) (lf 9731956871)) (node (lf 63225878437907) (lf 819738698689380376) (lf 63225878437907) (lf 63225878437907)) (node (lf 16980386013) (lf 9298239990318203011150) (lf 16980386013) (lf 16980386013)) (node (lf 16980599019) (lf 1099000919389798492) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282175639) (lf 927831143905607708) (lf 1098999263142838328) (lf 12282175639)) (node (lf 138001394393267) (lf 9298275989428408090648) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443547813) (lf 105012756250636) (lf 16443547813) (lf 16443547813)) (node (lf 8658067569) (lf 108857557303304) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414157133615939732) (lf 117660831105088) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12175256455500754599946) (lf 1117005965339246636) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 1062939679261450276) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326245) (lf 8707908114877520871436) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3293533) (lf 103365099421732) (lf 13356032135)) (node (lf 15570616484) (lf 1080943082922672144) (lf 15570616484) (lf 15570616484)) (node (lf 118211661586583) (lf 1117005965339246656) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 122608834625604) (lf 16980549861) (lf 16980549861))) (node (node (lf 87970662170764) (lf 734170311808974864) (lf 1044938479052324906) (lf 87970662170764)) (node (lf 12685041829) (lf 9150368770466037219352) (lf 12685041829) (lf 12685041829)) (node (lf 1843297) (lf 14965792776) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227619420) (lf 738671705165299720) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 48932092846089) (lf 13423370284) (lf 134153036005464) (lf 48932092846089)) (node (lf 516151) (lf 9150404801462079504412) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 122605479067668) (lf 15503777959) (lf 15503777959)) (node (lf 3162371) (lf 6567779557548658819084) (lf 3162371) (lf 3162371))) (node (node (lf 1564833) (lf 117661166649379) (lf 1564833) (lf 1564833)) (node (lf 15906611341) (lf 109962840244270) (lf 15906611341) (lf 15906611341)) (node (lf 110620845065368920025317422) (lf 122606687289382) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3522863) (lf 9002758786880050085908) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155655) (lf 3473729) (lf 1062952876085444628) (lf 155655)) (node (lf 4362346513) (lf 1135020366734786638) (lf 4362346513) (lf 4362346513)) (node (lf 6510206993) (lf 1080963973643763766) (lf 6510206993) (lf 6510206993)) (node (lf 16175194345) (lf 1062942977796333610) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476787339) (lf 3178861) (lf 9003056033251550101540) (lf 11476787339)) (node (lf 59926403915789) (lf 1135017066924834832) (lf 59926403915789) (lf 59926403915789)) (node (lf 104576584825608357357961242) (lf 1135020369217814606) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440295513) (lf 134155384815684) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1220629) (lf 89620398571544) (lf 1098976173398458418) (lf 1220629)) (node (lf 31339772698647) (lf 1116976278525181976) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876163) (lf 14966816776) (lf 1876163) (lf 1876163)) (node (lf 9445872510601273245884) (lf 93463052107784) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12550627475) (lf 1135002774548742190) (lf 8707908158857985982556) (lf 12550627475)) (node (lf 1459221259480481796) (lf 9150666010240467468316) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803273) (lf 1004396186398179364) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375377) (lf 8117333081340843999244) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3195211) (lf 765702100364902436) (lf 1597587)) (node (lf 1368227) (lf 1117024657037197347) (lf 1368227) (lf 1368227)) (node (lf 14430134419) (lf 9298167919530025418806) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 12818350136) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246853) (lf 3375481) (lf 103365233803302) (lf 10537246853)) (node (lf 11745419407) (lf 9298275985030361579536) (lf 11745419407) (lf 11745419407)) (node (lf 15101305051) (lf 8043744299713359953998) (lf 15101305051) (lf 15101305051)) (node (lf 140754200477928) (lf 1044957723190165586) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10268876933) (lf 1116999920173121560) (lf 129749620391992) (lf 10268876933)) (node (lf 66524279136281) (lf 8855401009271242670104) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047258149) (lf 129757338238984) (lf 7047258149) (lf 7047258149)) (node (lf 2056439) (lf 129749620293640) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186381) (lf 981886984287633466) (lf 103914386186381) (lf 103914386186381)) (node (lf 8486430125394151096454) (lf 131948912050220) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250187) (lf 945860936114782244) (lf 16846250187) (lf 16846250187)) (node (lf 3522845) (lf 990895281510514700) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3211609) (lf 8560090981101837107236) (lf 1105927)) (node (lf 10847144907794593103878) (lf 9297843639466133225488) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1761367) (lf 9150666026733141884986) (lf 1761367) (lf 1761367)) (node (lf 16712114419) (lf 12819333188) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892706443) (lf 3383707) (lf 103365501976618) (lf 13892706443)) (node (lf 11289920815357025861650) (lf 927825091356885016) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1810589) (lf 9150566962934502342742) (lf 1810589) (lf 1810589)) (node (lf 16846315707) (lf 1099005865245966440) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 1008895937198424092) (lf 111063291478084) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 109961632120860) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7986815079) (lf 76972190007308) (lf 7986815079) (lf 7986815079)) (node (lf 8658034785) (lf 1062970465587003400) (lf 8658034785) (lf 8658034785))) (node (node (lf 270363) (lf 123158389325888) (lf 270363) (lf 270363)) (node (lf 14698537163) (lf 1008926169741606956) (lf 14698537163) (lf 14698537163)) (node (lf 16980517101) (lf 860280998456541222) (lf 16980517101) (lf 16980517101)) (node (lf 3309863) (lf 738671706507608084) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9739988966106397196292) (lf 3440993) (lf 1062952877159186468) (lf 9739988966106397196292)) (node (lf 58827026571307) (lf 900819990696345616) (lf 58827026571307) (lf 58827026571307)) (node (lf 1108007568553951382) (lf 1080981565829988416) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147479) (lf 115461539381316) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422724115) (lf 819744752043212816) (lf 1044928579018194986) (lf 3422724115)) (node (lf 16443138213) (lf 7600878297068635340824) (lf 16443138213) (lf 16443138213)) (node (lf 123709958095008) (lf 127558314950719) (lf 123709958095008) (lf 123709958095008)) (node (lf 139105067245805) (lf 1062930883167813640) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 87971199107220) (lf 123156241842220) (lf 1099008064067895404) (lf 87971199107220)) (node (lf 1564847) (lf 1080949679992602652) (lf 1564847) (lf 1564847)) (node (lf 66528037642341) (lf 81370236354580) (lf 66528037642341) (lf 66528037642341)) (node (lf 3252619) (lf 7305649320498383061004) (lf 3252619) (lf 3252619))) (node (node (lf 1564827) (lf 119860190797914) (lf 1564827) (lf 1564827)) (node (lf 129757137682572) (lf 927851486078681134) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040943823) (lf 1062940778773078054) (lf 16040943823) (lf 16040943823)) (node (lf 3309875) (lf 8117333085738890510356) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1098959680724041748) (lf 1138821)) (node (lf 10805813393) (lf 1008923977362178134) (lf 10805813393) (lf 10805813393)) (node (lf 184724396556304) (lf 1080973873946427446) (lf 184724396556304) (lf 184724396556304)) (node (lf 1153054011731837160) (lf 122608164421682) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 846770199574429734) (lf 7453250302387237781643)) (node (lf 1351139264859242508) (lf 9150512881256066826256) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 9224371956933029675162) (lf 1117010368754810966) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528305946681) (lf 1044943978019749958) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182728842672787832836) (lf 837759151089598488) (lf 111063291478072) (lf 10182728842672787832836)) (node (lf 93696104730989123407855654) (lf 981894680130830360) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892547) (lf 122608834625544) (lf 1892547) (lf 1892547)) (node (lf 1007735) (lf 103366038798344) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 109964250497078) (lf 14698373275) (lf 14698373275)) (node (lf 12027736546106338197510) (lf 100059853537324) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9150666052579048063176) (lf 105014366765092) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178773) (lf 801717703244398604) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 8117333094534983532580) (lf 1409359877)) (node (lf 1315075282931302404) (lf 1135043453861691459) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 133605361377491) (lf 109963645550650) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 122609640030264) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154255887) (lf 3506553) (lf 1098981674312433702) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 900805697581842456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16980353243) (lf 9298122896727891165262) (lf 16980353243) (lf 16980353243)) (node (lf 8389615723) (lf 127550328922200) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286293) (lf 85766403620892) (lf 111056580591672) (lf 1286293)) (node (lf 67623924949035) (lf 8855419023669752184856) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564549) (lf 1004384090159480844) (lf 7852564549) (lf 7852564549)) (node (lf 2023663) (lf 127555966140424) (lf 2023663) (lf 2023663))) (node (node (lf 103914654638221) (lf 1135009371618508858) (lf 103914654638221) (lf 103914654638221)) (node (lf 1646790) (lf 117661166649388) (lf 1646790) (lf 1646790)) (node (lf 1941613) (lf 990896932388569124) (lf 1941613) (lf 1941613)) (node (lf 3473695) (lf 891789696731480076) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 891802890870915108) (lf 4764803079)) (node (lf 15503581351) (lf 7600761199080276983824) (lf 15503581351) (lf 15503581351)) (node (lf 48934106488855) (lf 123158724870208) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007283) (lf 122609640898642) (lf 2007283) (lf 2007283))) (node (node (lf 1187857) (lf 89619861889040) (lf 990885382684344362) (lf 1187857)) (node (lf 12550824083) (lf 1080947480969183256) (lf 12550824083) (lf 12550824083)) (node (lf 794719) (lf 8855446081551400173658) (lf 794719) (lf 794719)) (node (lf 9298289549712696230074) (lf 666609712007053320) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1253401) (lf 1134996726765027356) (lf 129754989428804) (lf 1253401)) (node (lf 9224227823600260169882) (lf 1008892084880769052) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 1044957718492545036) (lf 6912794663) (lf 6912794663)) (node (lf 8657838145) (lf 6272559594774731063308) (lf 8657838145) (lf 8657838145))) (node (node (lf 221207) (lf 131954482479168) (lf 221207) (lf 221207)) (node (lf 14698504331) (lf 1135030259721961516) (lf 14698504331) (lf 14698504331)) (node (lf 7584211051) (lf 1004400584578973734) (lf 7584211051) (lf 7584211051)) (node (lf 3375405) (lf 8117306064141126238228) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1188963496839159814) (lf 3539297) (lf 1062939679261229092) (lf 1188963496839159814)) (node (lf 102816082649227) (lf 8264979093723850162192) (lf 102816082649227) (lf 102816082649227)) (node (lf 53332287348761) (lf 1135026961187029056) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130803) (lf 14965997636) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570256915) (lf 109960826740752) (lf 1062942977796276266) (lf 5570256915)) (node (lf 16443220117) (lf 8855256894083166552088) (lf 16443220117) (lf 16443220117)) (node (lf 843877) (lf 81370235961352) (lf 843877) (lf 843877)) (node (lf 141304224719085) (lf 90163711868936) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10738671764) (lf 138549404860460) (lf 129749620555844) (lf 10738671764)) (node (lf 1441222253865320480) (lf 963880281889751068) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1621361844068098150) (lf 1004418175557320724) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3326211) (lf 8707601870102859120652) (lf 3326211) (lf 3326211))) (node (node (lf 1826967) (lf 131954818023459) (lf 1826967) (lf 1826967)) (node (lf 5302214727) (lf 9150512897748741242926) (lf 5302214727) (lf 5302214727)) (node (lf 16040714415) (lf 1099000915765919782) (lf 16040714415) (lf 16040714415)) (node (lf 3522871) (lf 8707664924895688933396) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 9003056024455457079316) (lf 1138823)) (node (lf 15100813457) (lf 1008926176385433690) (lf 15100813457) (lf 15100813457)) (node (lf 63228026216531) (lf 9150512902146787754038) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 1004411580500721714) (lf 7852679219) (lf 7852679219))) (node (node (lf 24740957888517) (lf 3457393) (lf 103365233541158) (lf 24740957888517)) (node (lf 11142112669538808283150) (lf 8265123208911926280208) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 68725987057755) (lf 1117012567778066522) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445950812216) (lf 111057050468426) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1243008891927830532) (lf 109964250251288) (lf 127555966140472) (lf 1243008891927830532)) (node (lf 135801968418967) (lf 1135017067461705752) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925283) (lf 122609640030216) (lf 1925283) (lf 1925283)) (node (lf 974943) (lf 1098976173398310920) (lf 974943) (lf 974943))) (node (node (lf 51129237020685) (lf 1116999922186387510) (lf 51129237020685) (lf 51129237020685)) (node (lf 113812943986823) (lf 1116992771199516716) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742763) (lf 105014366863396) (lf 7315742763) (lf 7315742763)) (node (lf 3326229) (lf 76970377805836) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 801730897383931940) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 6862873421732043227152) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16443400341) (lf 927851486883987514) (lf 16443400341) (lf 16443400341)) (node (lf 2007157) (lf 120952655151160) (lf 2007157) (lf 2007157))) (node (node (lf 3154239495) (lf 3375485) (lf 1044926379995103270) (lf 3154239495)) (node (lf 1974417) (lf 8264843990133075312664) (lf 1974417) (lf 1974417)) (node (lf 139103053766813) (lf 9298140911126400680014) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255332411) (lf 134155384815704) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838675991) (lf 89620667170844) (lf 129749620555832) (lf 5838675991)) (node (lf 11585104751532957909018) (lf 9150593950447406153752) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443580645) (lf 860278797688422412) (lf 16443580645) (lf 16443580645)) (node (lf 1958079) (lf 5906137096) (lf 1958079) (lf 1958079))) (node (node (lf 121508719730837) (lf 13423370304) (lf 121508719730837) (lf 121508719730837)) (node (lf 1900745) (lf 136352864600108) (lf 1900745) (lf 1900745)) (node (lf 68726792429613) (lf 1044925280483532836) (lf 68726792429613) (lf 68726792429613)) (node (lf 3195173) (lf 1098955282677530636) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 990882084149461028) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 79169132527632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 103367511432038939215151126) (lf 963883575726948416) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114405) (lf 129757338894444) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214731785) (lf 113260637044803) (lf 103365502074922) (lf 2214731785)) (node (lf 133603213631667) (lf 783709902341521432) (lf 133603213631667) (lf 133603213631667)) (node (lf 1843423) (lf 9150666047623862812768) (lf 1843423) (lf 1843423)) (node (lf 70926889558125) (lf 103363488350216) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31338296188949) (lf 102265520603180) (lf 1044946176841678922) (lf 31338296188949)) (node (lf 16980091037) (lf 6715398554930970476572) (lf 16980091037) (lf 16980091037)) (node (lf 16040911047) (lf 860278798225293332) (lf 16040911047) (lf 16040911047)) (node (lf 17249018097) (lf 666609716570521612) (lf 17249018097) (lf 17249018097))) (node (node (lf 86441664369572614215221262) (lf 138551552344128) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 8043600166933097791534) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960527) (lf 105014501081126) (lf 7449960527) (lf 7449960527)) (node (lf 3359023) (lf 747678905762365460) (lf 3359023) (lf 3359023)))) (node (node (node (lf 5033271307) (lf 3309923) (lf 945846087607533604) (lf 5033271307)) (node (lf 837765199679471754) (lf 1080943082922835984) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1549291054346977304) (lf 1117024657037197376) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16577880279) (lf 127556167467076) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 927831143100301328) (lf 9003074050948594499626) (lf 12013707411)) (node (lf 134153036513428) (lf 900822190256504856) (lf 134153036513428) (lf 134153036513428)) (node (lf 876647) (lf 122606552645640) (lf 876647) (lf 876647)) (node (lf 139104664527037) (lf 1044925280483049480) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3959644179) (lf 109962841055278) (lf 1099008059235991620) (lf 3959644179)) (node (lf 680003) (lf 1117002669220626460) (lf 680003) (lf 680003)) (node (lf 136904835915977) (lf 1044916484390510612) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260681) (lf 846767998806310924) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 136352865214584) (lf 1318945) (lf 1318945)) (node (lf 131405532717255) (lf 9150666020136072118318) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211053) (lf 105015978311722) (lf 7584211053) (lf 7584211053)) (node (lf 3440955) (lf 1044916484390191124) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 909830488754569236) (lf 155653)) (node (lf 2214797329) (lf 1008919579315667022) (lf 2214797329) (lf 2214797329)) (node (lf 1071978770998018190) (lf 927841584031465526) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323242088) (lf 1004418177033715754) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403029131) (lf 3260777) (lf 8560280132286187012132) (lf 10403029131)) (node (lf 24741897609229) (lf 1008916277358231568) (lf 24741897609229) (lf 24741897609229)) (node (lf 67626206978131) (lf 1008919579651211342) (lf 67626206978131) (lf 67626206978131)) (node (lf 9150697582724241866934) (lf 129757338239044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 1116982327450206224) (lf 990895284060651570) (lf 14161240211)) (node (lf 31339772796967) (lf 981868287690801176) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892581) (lf 12818251784) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345000124) (lf 1062940778772611080) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537361547) (lf 1008901984982138926) (lf 1062970465587003480) (lf 10537361547)) (node (lf 178125514752004) (lf 8855364982673246896156) (lf 178125514752004) (lf 178125514752004)) (node (lf 136904835899593) (lf 860278799299035172) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260685) (lf 846770197829599244) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3293511) (lf 747687704002871332) (lf 1335435)) (node (lf 352291) (lf 1117015863829921888) (lf 352291) (lf 352291)) (node (lf 12470512453668770955282) (lf 9298140897932261146678) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7718199347) (lf 1099000916571226162) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246859) (lf 3277173) (lf 1062940778772758566) (lf 10537246859)) (node (lf 11745452199) (lf 9298167898639304491024) (lf 11745452199) (lf 11745452199)) (node (lf 1567305453124927516) (lf 1117024662405972080) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1153058410315284712) (lf 1062960569982378058) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1220755) (lf 1008895936929988632) (lf 5906137144) (lf 1220755)) (node (lf 9076653868811560468630) (lf 9150512885654113337368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315726437) (lf 127550328922120) (lf 7315726437) (lf 7315726437)) (node (lf 2105583) (lf 5906038792) (lf 2105583) (lf 2105583))) (node (node (lf 10478164982626875768844) (lf 109964250529850) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 127007486173319) (lf 113254932676652) (lf 127007486173319) (lf 127007486173319)) (node (lf 15906726059) (lf 909832139095752740) (lf 15906726059) (lf 15906726059)) (node (lf 3391773) (lf 1098955282677432332) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 7748434241857140441124) (lf 10000375941)) (node (lf 30239724199943) (lf 8264825971336519286800) (lf 30239724199943) (lf 30239724199943)) (node (lf 16376283284) (lf 8855364999165921312826) (lf 16376283284) (lf 16376283284)) (node (lf 1675407238955417700) (lf 134153237332024) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 11745239183) (lf 3506557) (lf 846774597889441834) (lf 11745239183)) (node (lf 11289668611578869858322) (lf 837753097467297816) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15101304989) (lf 9298276019115222040654) (lf 15101304989) (lf 15101304989)) (node (lf 16980599003) (lf 1062977068226936936) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429659287) (lf 963859940924637212) (lf 1062977062656868408) (lf 14429659287)) (node (lf 103916399583387) (lf 783712100156801052) (lf 103916399583387) (lf 103916399583387)) (node (lf 1099008067021611172) (lf 76972189843468) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 8658067553) (lf 111056580591624) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615939724) (lf 119857706909760) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12175328513094792527882) (lf 1008923970718318636) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177963) (lf 1098983323445657636) (lf 16175177963) (lf 16175177963)) (node (lf 3162407) (lf 9003074034455920082956) (lf 3162407) (lf 3162407)))) (node (node (node (lf 891803995751956615) (lf 3318163) (lf 103365099585572) (lf 891803995751956615)) (node (lf 1400875) (lf 1116971880478507024) (lf 1400875) (lf 1400875)) (node (lf 135804116066455) (lf 1135020364117164096) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072821) (lf 111063492804676) (lf 2072821) (lf 2072821))) (node (node (lf 1204243) (lf 734172510832263184) (lf 1062952877561839658) (lf 1204243)) (node (lf 12685041813) (lf 6863008534118911098904) (lf 12685041813) (lf 12685041813)) (node (lf 6510321753) (lf 122606687084582) (lf 6510321753) (lf 6510321753)) (node (lf 14020102025499227553884) (lf 81367618715656) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 84628054252200188107210772) (lf 113260637044780) (lf 1062970470955843676) (lf 84628054252200188107210772)) (node (lf 516143) (lf 9297978754052024352796) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 105015978131476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 738667308461096972) (lf 3187075) (lf 3187075))) (node (node (lf 1826977) (lf 117661167542358) (lf 1826977) (lf 1826977)) (node (lf 15839494346) (lf 1080959575597252654) (lf 15839494346) (lf 15839494346)) (node (lf 16175194347) (lf 1004423674323501094) (lf 16175194347) (lf 16175194347)) (node (lf 3162419) (lf 765693304271880212) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 548871) (lf 3506497) (lf 81369766592532) (lf 548871)) (node (lf 6509830161) (lf 981902377450422358) (lf 6509830161) (lf 6509830161)) (node (lf 7583948817) (lf 1135007169977516086) (lf 7583948817) (lf 7583948817)) (node (lf 16175177961) (lf 1062972119015325738) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476885643) (lf 3244397) (lf 9003074047650059616292) (lf 11476885643)) (node (lf 1351104630041640972) (lf 7896134284241535614992) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 104576584825608357357895706) (lf 981902379933450326) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440295481) (lf 1004418178912763974) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15944596496403) (lf 783715955561054232) (lf 9003056040948131495986) (lf 15944596496403)) (node (lf 30239992635415) (lf 1134990677303099416) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876131) (lf 12818350088) (lf 1876131) (lf 1876131)) (node (lf 1056891) (lf 93464394285064) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 837769597188259894) (lf 9003056064037875679324) (lf 14698111123)) (node (lf 1630279) (lf 9298275991627431346204) (lf 1630279) (lf 1630279)) (node (lf 16712081641) (lf 860285396368900132) (lf 16712081641) (lf 16712081641)) (node (lf 3408145) (lf 8560054939110678544396) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 846770199440212004) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1117024659922944112) (lf 1400995) (lf 1400995)) (node (lf 16309248211) (lf 9150666024534118629430) (lf 16309248211) (lf 16309248211)) (node (lf 16443662515) (lf 14965833784) (lf 16443662515) (lf 16443662515))) (node (node (lf 702640716170477700) (lf 3408249) (lf 990895283255345190) (lf 702640716170477700)) (node (lf 16040452263) (lf 702645107706527768) (lf 16040452263) (lf 16040452263)) (node (lf 139103322218715) (lf 8265105228598277226574) (lf 139103322218715) (lf 139103322218715)) (node (lf 140754200461544) (lf 1098993770618060882) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1253525) (lf 1134996726496591896) (lf 134148203774008) (lf 1253525)) (node (lf 66524816023577) (lf 9150548914451132366872) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852630117) (lf 134153237331976) (lf 7852630117) (lf 7852630117)) (node (lf 2056431) (lf 134148203675656) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230797) (lf 1008908582051905594) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466154191170060422) (lf 136347495432236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250155) (lf 1004418176631062564) (lf 16846250155) (lf 16846250155)) (node (lf 3359007) (lf 1044938477039058956) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3227993) (lf 9002812838871671652388) (lf 1006706695)) (node (lf 10847144912192639614982) (lf 702640709660016656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48934106587207) (lf 113263120072768) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114419) (lf 12617244740) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745222791) (lf 3408255) (lf 93463052222506) (lf 11745222791)) (node (lf 12550856883) (lf 963853888912719896) (lf 12550856883) (lf 12550856883)) (node (lf 16980353181) (lf 9298140915524447191126) (lf 16980353181) (lf 16980353181)) (node (lf 16846250203) (lf 1099005860212703327) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 1008913529384468508) (lf 12617187396) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 927827290380140572) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274567) (lf 122604942458892) (lf 7047274567) (lf 7047274567)) (node (lf 8658034753) (lf 1062977062656868360) (lf 8658034753) (lf 8658034753))) (node (node (lf 270351) (lf 131948912050211) (lf 270351) (lf 270351)) (node (lf 15772278987) (lf 1080983764853276716) (lf 15772278987) (lf 15772278987)) (node (lf 16980484325) (lf 765703202493775910) (lf 16980484325) (lf 16980484325)) (node (lf 3326247) (lf 846766899831537684) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9739988966106397196292) (lf 3473761) (lf 1098981674178215972) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 8264961079325340647440) (lf 58827831877675) (lf 58827831877675)) (node (lf 1108007568553853078) (lf 1117010363385823296) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147447) (lf 122609640030276) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 837759150552727568) (lf 1062942977796112426) (lf 5570207763)) (node (lf 16443138197) (lf 7896026202248525037592) (lf 16443138197) (lf 16443138197)) (node (lf 1153045214564941984) (lf 76972189384712) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067245757) (lf 1098959680723648520) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 87971199107220) (lf 123158389325868) (lf 108857557303364) (lf 87971199107220)) (node (lf 1441187619047669792) (lf 1116978477548437532) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 13282196226605860044900) (lf 122605479165972) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3285391) (lf 738667310608580620) (lf 3285391) (lf 3285391))) (node (node (lf 1826971) (lf 123158725419104) (lf 1826971) (lf 1826971)) (node (lf 129757137682572) (lf 1080973873409556526) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040943791) (lf 1062972118746890278) (lf 16040943791) (lf 16040943791)) (node (lf 3326259) (lf 8560054943508725055508) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1062930883168370708) (lf 1204357)) (node (lf 15100813469) (lf 1117010366271782998) (lf 15100813469) (lf 15100813469)) (node (lf 184725470298128) (lf 1117002670965456950) (lf 184725470298128) (lf 184725470298128)) (node (lf 1990771) (lf 105015306387506) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 3375473) (lf 765703200681836582) (lf 1155085)) (node (lf 1433647) (lf 9298086833846011674640) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029609626) (lf 1135024767264325718) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926621024345) (lf 1044957722384859206) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1243008891927830546) (lf 89620398735384) (lf 115461338054712) (lf 1243008891927830546)) (node (lf 93696104730989123407855638) (lf 1008916277895102488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892515) (lf 111057050353672) (lf 1892515) (lf 1892515)) (node (lf 1007727) (lf 97861098684424) (lf 1007727) (lf 1007727))) (node (node (lf 8043618171440365453450) (lf 927841589735833654) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736550504384708614) (lf 109963377033260) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 122606552809508) (lf 1925227) (lf 1925227)) (node (lf 3195157) (lf 846774595876175884) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 8560054952304818077732) (lf 2483101701)) (node (lf 1315106069726666786) (lf 5756068777307456864272) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 8929206034056095482002) (lf 981886979388473402) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 12818513976) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301739535) (lf 3539321) (lf 1062940778772856870) (lf 5301739535)) (node (lf 1433745) (lf 7600761203478323494936) (lf 1433745) (lf 1433745)) (node (lf 14832853149) (lf 8265123242996786741326) (lf 14832853149) (lf 14832853149)) (node (lf 8389615707) (lf 127558314950744) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220741) (lf 783715955829489692) (lf 1062964968028782648) (lf 1220741)) (node (lf 67623924883483) (lf 9150566928849641881624) (lf 67623924883483) (lf 67623924883483)) (node (lf 7852564517) (lf 860277698176778252) (lf 7852564517) (lf 7852564517)) (node (lf 2023647) (lf 129754989428744) (lf 2023647) (lf 2023647))) (node (node (lf 121506840682637) (lf 13422297123) (lf 121506840682637) (lf 121506840682637)) (node (lf 15570903238) (lf 119860189937708) (lf 15570903238) (lf 15570903238)) (node (lf 68726792478765) (lf 990882084351082532) (lf 68726792478765) (lf 68726792478765)) (node (lf 3490079) (lf 76971720081420) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 909817289648832548) (lf 2617368583)) (node (lf 12282290311) (lf 8264843985735028801552) (lf 12282290311) (lf 12282290311)) (node (lf 65426915254295) (lf 131954818023488) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028069) (lf 122610311987292) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973581) (lf 89620667195420) (lf 1044928579018096682) (lf 1140973581)) (node (lf 16308986035) (lf 1116976278525018136) (lf 16308986035) (lf 16308986035)) (node (lf 778331) (lf 9150593986731289870426) (lf 778331) (lf 778331)) (node (lf 2072701) (lf 738667307118723080) (lf 2072701) (lf 2072701))) (node (node (lf 13745439023113) (lf 1135014318951071772) (lf 1044943977818423366) (lf 13745439023113)) (node (lf 12685107357) (lf 1080949679992438812) (lf 12685107357) (lf 12685107357)) (node (lf 16040927463) (lf 1062926485121916940) (lf 16040927463) (lf 16040927463)) (node (lf 17249050873) (lf 666609714423037964) (lf 17249050873) (lf 17249050873))) (node (node (lf 221199) (lf 136350381572160) (lf 221199) (lf 221199)) (node (lf 15772246155) (lf 1117024657037197356) (lf 15772246155) (lf 15772246155)) (node (lf 7584211047) (lf 105014500982822) (lf 7584211047) (lf 7584211047)) (node (lf 3391789) (lf 8560027921910960783380) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1188963496839159812) (lf 3162467) (lf 1098968476817063972) (lf 1188963496839159812)) (node (lf 129205167055019) (lf 109960826978320) (lf 129205167055019) (lf 129205167055019)) (node (lf 66526426882073) (lf 1080987063388209216) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 120959097602116) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 109962102702096) (lf 8560280135584721895466) (lf 5570453523)) (node (lf 16443023509) (lf 9150404799263056248856) (lf 16443023509) (lf 16443023509)) (node (lf 942181) (lf 122605478772744) (lf 942181) (lf 942181)) (node (lf 141304224653501) (lf 103365099159560) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269787) (lf 837765199141748782) (lf 134148203937860) (lf 1269787)) (node (lf 565315) (lf 981894680399265820) (lf 565315) (lf 565315)) (node (lf 1621361844068098148) (lf 122605479329812) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3350935) (lf 9002749775282748817420) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 131954818441328) (lf 1564815) (lf 1564815)) (node (lf 5302214671) (lf 8265105211006091182126) (lf 5302214671) (lf 5302214671)) (node (lf 8855513644349823500462) (lf 801734198536060970) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277113) (lf 103364025581588) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 6272640672762163413028) (lf 1204359)) (node (lf 1008894837687255184) (lf 1080983768276009050) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 63228026183699) (lf 9298086854736732602422) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986896979) (lf 1004418177570586674) (lf 7986896979) (lf 7986896979))) (node (node (lf 9887580933094851559428) (lf 3482023) (lf 91264028966950) (lf 9887580933094851559428)) (node (lf 11142328850567594852390) (lf 8855419019271705673744) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53332555816989) (lf 1135026966287581274) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955258445145505848) (lf 122609103208522) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10268876947) (lf 963859940656201752) (lf 129754989428792) (lf 10268876947)) (node (lf 855784546461073558) (lf 7896134288639582126104) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990851) (lf 6376062984) (lf 1990851) (lf 1990851)) (node (lf 909407) (lf 12616925192) (lf 909407) (lf 909407))) (node (node (lf 10477894764999764770828) (lf 1135007172595253302) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 127008023060679) (lf 1135007169977434156) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 90166329376804) (lf 7181262891) (lf 7181262891)) (node (lf 3424537) (lf 891789696731381772) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 846774597486788644) (lf 4630618117)) (node (lf 1351813) (lf 684626312492679184) (lf 1351813) (lf 1351813)) (node (lf 16443482261) (lf 1008916280176803898) (lf 16443482261) (lf 16443482261)) (node (lf 68727597867123) (lf 122610311200824) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301723143) (lf 3391869) (lf 1062940778773020710) (lf 5301723143)) (node (lf 16107552912) (lf 8855139800492854706200) (lf 16107552912) (lf 16107552912)) (node (lf 1843421) (lf 9150593980134220103758) (lf 1843421) (lf 1843421)) (node (lf 8255266875) (lf 1044956066809110620) (lf 8255266875) (lf 8255266875))) (node (node (lf 5838921751) (lf 107212853215260) (lf 134148203937848) (lf 5838921751)) (node (lf 11585104751532957843482) (lf 9298167903037351002136) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15638241445) (lf 1004393985764278284) (lf 15638241445) (lf 15638241445)) (node (lf 9445859000902036996286) (lf 127550328700936) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719730829) (lf 113260637044800) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663051) (lf 138551887888428) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 1044957720103157796) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227941) (lf 990868890010189836) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3178845) (lf 1044925280483213348) (lf 13355835527)) (node (lf 1368229) (lf 109960826814480) (lf 1368229) (lf 1368229)) (node (lf 103367511432038939215052822) (lf 981897974504865856) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114405) (lf 134155385405556) (lf 16712114405) (lf 16712114405))) (node (node (lf 10035172900632860393480) (lf 119857706909763) (lf 909830490230964266) (lf 10035172900632860393480)) (node (lf 133602945163411) (lf 900815593186639896) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827035) (lf 9298240000213807661152) (lf 1827035) (lf 1827035)) (node (lf 70926889492573) (lf 76970377445384) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 31337759285257) (lf 10939269164) (lf 1062960575351193674) (lf 31337759285257)) (node (lf 138551150198940) (lf 819740898383806492) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040911015) (lf 1004393986301149204) (lf 16040911015) (lf 16040911015)) (node (lf 17249018081) (lf 8707529812508821061644) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319067) (lf 113263120769102) (lf 1319067) (lf 1319067)) (node (lf 15906611403) (lf 8264961095818015064110) (lf 15906611403) (lf 15906611403)) (node (lf 7449960495) (lf 122606687125542) (lf 7449960495) (lf 7449960495)) (node (lf 3408175) (lf 846767999343181844) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2885804043) (lf 3342691) (lf 990882084149723172) (lf 2885804043)) (node (lf 1053944579064422562) (lf 1116971880478670864) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1549304248486510616) (lf 1135039055815114816) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16577880247) (lf 127550328922180) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 963859940119330832) (lf 103366038847538) (lf 14161191059)) (node (lf 134152365310100) (lf 9150422813661565763608) (lf 134152365310100) (lf 134152365310100)) (node (lf 942183) (lf 105014500835336) (lf 942183) (lf 942183)) (node (lf 139104664395965) (lf 1062939679260966920) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3959644171) (lf 109964250431534) (lf 1044943972181147718) (lf 3959644171)) (node (lf 1630403) (lf 1135017067730141212) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 1044957719029415956) (lf 16712016103) (lf 16712016103)) (node (lf 3293449) (lf 747674508521160716) (lf 3293449) (lf 3293449))) (node (node (lf 2214830105) (lf 138551888470140) (lf 2214830105) (lf 2214830105)) (node (lf 113813078204559) (lf 837769590544482358) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211049) (lf 105014769516586) (lf 7584211049) (lf 7584211049)) (node (lf 3473723) (lf 1062930883168108564) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 103364025843732) (lf 286725)) (node (lf 4362346521) (lf 1080977171206242382) (lf 4362346521) (lf 4362346521)) (node (lf 8781650092016033906830) (lf 981884780365217846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107241) (lf 122606955724842) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476770955) (lf 3309929) (lf 8707854084876131860516) (lf 11476770955)) (node (lf 59926403964965) (lf 1080973871396290576) (lf 59926403964965) (lf 59926403964965)) (node (lf 67626072694811) (lf 1080977173689270350) (lf 67626072694811) (lf 67626072694811)) (node (lf 2039929) (lf 134153237332036) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 1134996725959720976) (lf 1062952878098710578) (lf 14161436819)) (node (lf 31339772796951) (lf 1008889885857677336) (lf 31339772796951) (lf 31339772796951)) (node (lf 1925349) (lf 14965735432) (lf 1925349) (lf 1925349)) (node (lf 9445872513899808129212) (lf 93462246801416) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12550643867) (lf 1080959579020197934) (lf 1098999263142838360) (lf 12550643867)) (node (lf 1459221259480481796) (lf 8265105201110486532124) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712016101) (lf 1004393987374891044) (lf 16712016101) (lf 16712016101)) (node (lf 3293453) (lf 765688907030675468) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3342663) (lf 8707610890496253411364) (lf 1597579)) (node (lf 417827) (lf 1135030262339436640) (lf 417827) (lf 417827)) (node (lf 14698602707) (lf 8855446061760190873654) (lf 14698602707) (lf 14698602707)) (node (lf 16577896691) (lf 12819333176) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940485) (lf 3309941) (lf 103365233639462) (lf 9731940485)) (node (lf 11745452175) (lf 9150666003643397701648) (lf 11745452175) (lf 11745452175)) (node (lf 1567320846489067548) (lf 1135039060915486832) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 140754200477940) (lf 122609640079442) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10537345173) (lf 1008913529116033048) (lf 120952453627960) (lf 10537345173)) (node (lf 35737953558553) (lf 9298086838244058185752) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852597349) (lf 127558314950664) (lf 7852597349) (lf 7852597349)) (node (lf 2105567) (lf 120952453529608) (lf 2105567) (lf 2105567))) (node (node (lf 86322065875085) (lf 927843788759089210) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489772093634) (lf 119852807749676) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943819) (lf 909817291058266148) (lf 16040943819) (lf 16040943819)) (node (lf 3473693) (lf 103363488808972) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3539287) (lf 801730899531415588) (lf 11074117765)) (node (lf 56628540203047) (lf 8855121781696298680336) (lf 56628540203047) (lf 56628540203047)) (node (lf 134155184259220) (lf 9150566947541339553850) (lf 134155184259220) (lf 134155184259220)) (node (lf 1675407239156768868) (lf 134148203995192) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 13892722831) (lf 3539325) (lf 801734196724121642) (lf 13892722831)) (node (lf 11289920815357227327522) (lf 83567179038744) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 139103322218653) (lf 8265123247394833252438) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980598971) (lf 1062977062656868447) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 981874339434151964) (lf 1099005860212703288) (lf 12282159251)) (node (lf 138001394393259) (lf 819740897712635932) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892455) (lf 122604942295052) (lf 1892455) (lf 1892455)) (node (lf 8658067521) (lf 127550328864776) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414155484147122316) (lf 119859854393408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12175328519691862294538) (lf 1080981565829988396) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484331) (lf 1098968476817285156) (lf 16980484331) (lf 16980484331)) (node (lf 3211559) (lf 6272631656766815633428) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271623) (lf 3375457) (lf 990895283121127460) (lf 13745036271623)) (node (lf 32438747504683) (lf 6862972500923845558288) (lf 32438747504683) (lf 32438747504683)) (node (lf 1108007568553951430) (lf 981902372551442496) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007269) (lf 111057050353732) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 89619861700624) (lf 93464394498090) (lf 1543675923)) (node (lf 16443220147) (lf 819738699360550936) (lf 16443220147) (lf 16443220147)) (node (lf 106390194929471084095537184) (lf 12818571320) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 14020088513050675347548) (lf 103364025286664) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 84628054252200188107210760) (lf 117658683621420) (lf 1062977068025610344) (lf 84628054252200188107210760)) (node (lf 1564859) (lf 109961632284700) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 122608164175892) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 846766899294666764) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 119860190535770) (lf 1269911) (lf 1269911)) (node (lf 14765605004) (lf 1116988373153087534) (lf 14765605004) (lf 14765605004)) (node (lf 16175194343) (lf 1044940128051331110) (lf 16175194343) (lf 16175194343)) (node (lf 3195187) (lf 846770198366470164) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 1044916484390289428) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 981902379597906006) (lf 6510092321) (lf 6510092321)) (node (lf 7584096273) (lf 927851486615552054) (lf 7584096273) (lf 7584096273)) (node (lf 17248952557) (lf 1099000916034355242) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624369291) (lf 3342701) (lf 6567806593440074252326) (lf 13624369291)) (node (lf 1351139264859291684) (lf 8043708236831480463376) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 9224371956933029675210) (lf 1008923977697722454) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528306077785) (lf 122608834773062) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15944596496389) (lf 819744752580083736) (lf 12617023544) (lf 15944596496389)) (node (lf 65424633258023) (lf 927851484602286104) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925351) (lf 6375899144) (lf 1925351) (lf 1925351)) (node (lf 1056879) (lf 1062942977795899400) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 100066497396790) (lf 9003074078436385194076) (lf 12550627467)) (node (lf 47834057990151) (lf 109962840096812) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175145161) (lf 1004400584444756004) (lf 16175145161) (lf 16175145161)) (node (lf 3457297) (lf 8707628891700623392780) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3342667) (lf 765702101170208804) (lf 1089541)) (node (lf 1466531) (lf 1135039058432458864) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 9298239977124063477814) (lf 14698569875) (lf 14698569875)) (node (lf 16577880275) (lf 122608834625592) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 3424633) (lf 1044938478783889446) (lf 1171471)) (node (lf 96218744414351) (lf 6715317487938654404632) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709890977949) (lf 8855401038958056620110) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056315) (lf 120952655151192) (lf 2056315) (lf 2056315))) (node (node (lf 10537312389) (lf 85764860043292) (lf 108857557303352) (lf 10537312389)) (node (lf 1405189058262908952) (lf 9298122867041077215256) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 7315693637) (lf 134148203995144) (lf 7315693637) (lf 7315693637)) (node (lf 2056415) (lf 12617023496) (lf 2056415) (lf 2056415))) (node (node (lf 88521223348365) (lf 1080966176089964602) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 138546787123244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 105014367027236) (lf 15772246187) (lf 15772246187)) (node (lf 3408159) (lf 1062952875548573708) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543577607) (lf 3277145) (lf 103365099323428) (lf 1543577607)) (node (lf 12282355879) (lf 702640711002193936) (lf 12282355879) (lf 12282355879)) (node (lf 65426915254355) (lf 117661166649408) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980549875) (lf 14966816836) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706439) (lf 3506559) (lf 891806189405798442) (lf 13892706439)) (node (lf 12282388627) (lf 981868287690637336) (lf 12282388627) (lf 12282388627)) (node (lf 16980353181) (lf 8855446079352376918102) (lf 16980353181) (lf 16980353181)) (node (lf 16846250171) (lf 1099005867393450088) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 1080953531236483100) (lf 120958896275524) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 963856087935975452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274535) (lf 1044940126306500620) (lf 7047274535) (lf 7047274535)) (node (lf 8657969249) (lf 1099008059235991560) (lf 8657969249) (lf 8657969249))) (node (node (lf 516129) (lf 131952334995520) (lf 516129) (lf 516129)) (node (lf 13893197963) (lf 1080987063388209196) (lf 13893197963) (lf 13893197963)) (node (lf 1135039063399416036) (lf 1004396186532397094) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162411) (lf 738671707312914452) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188959098322862084) (lf 3490145) (lf 90165859614756) (lf 1188959098322862084)) (node (lf 90068884478223274941366282) (lf 8855256889685120040976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798001593970114710) (lf 1080983764853276736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 12818513988) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422740499) (lf 89619861864464) (lf 1098971775351947306) (lf 3422740499)) (node (lf 12684927125) (lf 8043600154838469885976) (lf 12684927125) (lf 12684927125)) (node (lf 1153045214564941984) (lf 122604941836296) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067180221) (lf 765702099425329160) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10268885140) (lf 131952334995500) (lf 1062958370958917700) (lf 10268885140)) (node (lf 1441222253865320504) (lf 1134992876326354972) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1621357445551800420) (lf 1004411578487455764) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293443) (lf 8117306059743079727116) (lf 3293443) (lf 3293443))) (node (node (lf 1237135) (lf 123158724870211) (lf 1237135) (lf 1237135)) (node (lf 15839494284) (lf 1117002670428586030) (lf 15839494284) (lf 15839494284)) (node (lf 16040911055) (lf 1098983323579875366) (lf 16040911055) (lf 16040911055)) (node (lf 3359031) (lf 8707628896098669903892) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 8707854076080038838292) (lf 1335429)) (node (lf 10805780625) (lf 1117010368419266646) (lf 10805780625) (lf 10805780625)) (node (lf 184725470445584) (lf 1135017069474971702) (lf 184725470445584) (lf 184725470445584)) (node (lf 8255348851) (lf 97862910771250) (lf 8255348851) (lf 8255348851))) (node (node (lf 24740152582149) (lf 3408241) (lf 8707628905994274553894) (lf 24740152582149)) (node (lf 61026049810471) (lf 8265105194513416765456) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224371956382669815962) (lf 1008926176720978010) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66527500640313) (lf 1062972120894373958) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1243006692703223812) (lf 107212584779800) (lf 12617187384) (lf 1243006692703223812)) (node (lf 93696104730989123407757334) (lf 1080973871933161496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990891) (lf 115461539381256) (lf 1990891) (lf 1990891)) (node (lf 1007711) (lf 97862440861704) (lf 1007711) (lf 1007711))) (node (node (lf 1286173) (lf 981884785264377910) (lf 1286173) (lf 1286173)) (node (lf 118211393167559) (lf 1008906378532012076) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449976939) (lf 105015978262564) (lf 7449976939) (lf 7449976939)) (node (lf 3277077) (lf 801717704049704972) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 8707628904894762926116) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 684626311150501904) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16443482323) (lf 1080966172667019322) (lf 16443482323) (lf 16443482323)) (node (lf 16309182643) (lf 6376063032) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154239499) (lf 3187075) (lf 891803991590617126) (lf 3154239499)) (node (lf 1974447) (lf 7895909108658213191704) (lf 1974447) (lf 1974447)) (node (lf 16980353243) (lf 8855419053356566134862) (lf 16980353243) (lf 16980353243)) (node (lf 8389615675) (lf 129749620613208) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 819744752848519196) (lf 120952453791800) (lf 1237015)) (node (lf 11584834533905444192282) (lf 9298140881439586730008) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6778560549) (lf 738667311078342668) (lf 6778560549) (lf 6778560549)) (node (lf 2023615) (lf 134153036005384) (lf 2023615) (lf 2023615))) (node (node (lf 103914386137229) (lf 13423108160) (lf 103914386137229) (lf 103914386137229)) (node (lf 15570903238) (lf 123158724870188) (lf 15570903238) (lf 15570903238)) (node (lf 62129722662957) (lf 1004423674189283364) (lf 62129722662957) (lf 62129722662957)) (node (lf 3522847) (lf 1044912086343778316) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 945846087204667428) (lf 4764917767)) (node (lf 15503646887) (lf 8855139796094808195088) (lf 15503646887) (lf 15503646887)) (node (lf 65426781003799) (lf 136352864600128) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980582645) (lf 127556168155240) (lf 16980582645) (lf 16980582645))) (node (node (lf 1140973577) (lf 95668450910254) (lf 1062942977796014122) (lf 1140973577)) (node (lf 16308920467) (lf 1134990677302935576) (lf 16308920467) (lf 16308920467)) (node (lf 778327) (lf 9150666044325327929434) (lf 778327) (lf 778327)) (node (lf 68727732084845) (lf 765688905285599240) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31337759301653) (lf 95668450738220) (lf 1062958376327938118) (lf 31337759301653)) (node (lf 16980091067) (lf 1116978477548273692) (lf 16980091067) (lf 16980091067)) (node (lf 16577798375) (lf 860277698713649172) (lf 16577798375) (lf 16577798375)) (node (lf 17249050865) (lf 846758103201513484) (lf 17249050865) (lf 17249050865))) (node (node (lf 778267) (lf 136352529055808) (lf 778267) (lf 778267)) (node (lf 129207314800843) (lf 1135039055815114796) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 122606687027238) (lf 7584211023) (lf 7584211023)) (node (lf 3457325) (lf 8707601874500905631764) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138699) (lf 3195235) (lf 891802892078989348) (lf 1138699)) (node (lf 129204361715851) (lf 927820693310537744) (lf 129204361715851) (lf 129204361715851)) (node (lf 66526963769369) (lf 1117015860944044096) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130775) (lf 120952655151172) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 109960827002896) (lf 8707854088174666743850) (lf 10134659219)) (node (lf 103366039732372) (lf 9297978751853001097240) (lf 103366039732372) (lf 103366039732372)) (node (lf 827459) (lf 105014366601224) (lf 827459) (lf 827459)) (node (lf 141304224522429) (lf 90164517175304) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3959660571) (lf 95668450885678) (lf 1062977062656868420) (lf 3959660571)) (node (lf 581699) (lf 1008916278163537948) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 1004423673115541524) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178761) (lf 6272640659568023879692) (lf 3178761) (lf 3178761))) (node (node (lf 1826959) (lf 131954818023491) (lf 1826959) (lf 1826959)) (node (lf 7449731143) (lf 9150548926545760272430) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 93464864161834) (lf 1974385) (lf 1974385)) (node (lf 3359035) (lf 81368424316948) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 6567788577942053109796) (lf 1335431)) (node (lf 1335331) (lf 1135026963804553306) (lf 1335331) (lf 1335331)) (node (lf 12470512453668972421186) (lf 8043744286519220420662) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986896947) (lf 1004423675128807474) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887652990688889487364) (lf 3506545) (lf 91265371144230) (lf 9887652990688889487364)) (node (lf 11142328850567594852366) (lf 9150566924451595370512) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 68725718605853) (lf 1080987069293920352) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775554793) (lf 1044946177043005514) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10268876947) (lf 963877532842246168) (lf 134153036005432) (lf 10268876947)) (node (lf 1107989974220161190) (lf 8043708241229526974488) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990819) (lf 14965997576) (lf 1990819) (lf 1990819)) (node (lf 115457138689183988937637950) (lf 4563861512) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478164982626875818004) (lf 102265520652346) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 118210990497927) (lf 102258876825644) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 122606552907812) (lf 16040960235) (lf 16040960235)) (node (lf 3490073) (lf 76971719983116) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3227987) (lf 801730898189238308) (lf 2483200005)) (node (lf 1876133) (lf 900803498021683216) (lf 1876133) (lf 1876133)) (node (lf 16376365266) (lf 1080973874214862906) (lf 16376365266) (lf 16376365266)) (node (lf 68727597867109) (lf 127556167467064) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301985295) (lf 3416479) (lf 8707854085975643488294) (lf 5301985295)) (node (lf 1466419) (lf 9150287705672744402968) (lf 1466419) (lf 1466419)) (node (lf 16980386013) (lf 9298167932724164952142) (lf 16980386013) (lf 16980386013)) (node (lf 8255135803) (lf 1044957723861254236) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893331) (lf 109962102800412) (lf 1044956066809086008) (lf 10268893331)) (node (lf 103916399648939) (lf 9150666008041444212760) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443613413) (lf 765688908842614796) (lf 16443613413) (lf 16443613413)) (node (lf 2105473) (lf 129749620391944) (lf 2105473) (lf 2105473))) (node (node (lf 6936696433977169445004) (lf 113262784528448) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 50033081278475) (lf 1008919572671741996) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429734148749317144620) (lf 1062939679261188132) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3260709) (lf 1062926485121859596) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3244381) (lf 1062939679261130788) (lf 11208417415)) (node (lf 1908903) (lf 927820693310373904) (lf 1908903) (lf 1908903)) (node (lf 103367511432038389123694614) (lf 1008919572671742016) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2040053) (lf 108864469516356) (lf 2040053) (lf 2040053))) (node (node (lf 9731956877) (lf 123156241842243) (lf 103365502238762) (lf 9731956877)) (node (lf 133603213598867) (lf 7895990173451506008088) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827031) (lf 9298276029010826690656) (lf 1827031) (lf 1827031)) (node (lf 68727329366109) (lf 76971719622664) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48929945329673) (lf 13086752812) (lf 127555966140504) (lf 48929945329673)) (node (lf 532543) (lf 8264961085922410414108) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 1004396185324437524) (lf 16577781959) (lf 16577781959)) (node (lf 17248952545) (lf 6125057699778824273932) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319063) (lf 113263120072771) (lf 1319063) (lf 1319063)) (node (lf 14832722061) (lf 8855256906177794457646) (lf 14832722061) (lf 14832722061)) (node (lf 7449927727) (lf 1004411579695415334) (lf 7449927727) (lf 7449927727)) (node (lf 3457327) (lf 8560036929110215540756) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2885902347) (lf 3178857) (lf 1044925280483475492) (lf 2885902347)) (node (lf 1053937981793255562) (lf 927851484065415184) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1549304248956297240) (lf 1135043453861691456) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16577781975) (lf 127558314950724) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 981874338628845584) (lf 1044932977064607794) (lf 12013723795)) (node (lf 1098981675118133396) (lf 109961363849240) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 942187) (lf 122606686879752) (lf 942187) (lf 942187)) (node (lf 139104127525053) (lf 91263223513096) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6107389979) (lf 927837191689322542) (lf 1062958370959065158) (lf 6107389979)) (node (lf 1663171) (lf 7896134290838605381660) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 1062972117538930708) (lf 15638257865) (lf 15638257865)) (node (lf 3326217) (lf 8707610877302113878028) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 963883580894396494) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998051014) (lf 8855274924974350483510) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926084186217) (lf 93464864260138) (lf 70926084186217) (lf 70926084186217)) (node (lf 3506491) (lf 1098959680723943444) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p31895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaca203c4e1080d09ee116827a84ff08b413f427d845a09f2247c4dd091d0f6e1bf83da8803138420043ff89c20ffa202c4e108090c7e1b4831e86470da4191432586d20c921a9c36706a50d361b3834c86970d9c1a5425b8456096a140c22d050110d61c08434875b0df41d6446f89be11ba236c4df08d911ae26f846a863b0da418e432186d20c82170c22f05c10a0e1168282875f0df41d743ab86fa0eaa1d3c37d074d0ea61be83a888cf137c233446989be11a2947c5e92345125e26e849689271374249449189ba124224ac4dd092913ae26d84ea89d3136c27444ef89b613ba93ec37d24f949461169250a3b7137c8ed51e586d24792918c2c9246204623cec8b10f394a360ff8099233a07540ce528b824e05aa3d7c7af03b54a26020838aa50f48fc1c5528581da0e22422c87110891fc645887f0a507190c1c5881b114d4a060758388a4ff1e64453527d80c6158c1d7527b819a0324016527989a61d4c27344ed897e13b293bc409178549d61008177033d1eae40887aaa4c7083c93152738d8e0d32938c5e70bca1482937c36902860c72435c86b115f22c4457526d854a09f2935c7e5102549a6391872b0e010e261ba8041022e48fc1c4526787021112932c4df0cfe0e74236526389a61d4c2739209233d49861bf85af0a41497e02291ca869f0d9c1a7525d85c200b4139818f06a1496e2b0855d0e790b2611382c8a4b31b1c1a752578a9a014c2b880710efb221c3bac8650ef9187e05982a08aa3154430f830f0a0609343ba887c86a30d9c1a8525586ce1b1c1a85253830e0712928c5af01220a02927c5290ae149362f885ed0a4111f6226847c84e3089403c827089e31d7c278476585121d92925c47508e632827adcf5b02c6057c7aa4f5b9f3e05747ad4a9f8a520e2252cca9f14b2127c5554781a36e1e02924c72b0e421aaa923c14508d50e1e01e8386a48b0774921c1e702d51d96297859b06ea089403c803d0ec9206e432881aa48307740f381708f3321943cc523f903a1e6e401879a839308543978721039148f628785110da548ee2ec836501660a7a91cc8bd117e225a1b9c74506be083c1b952378e8e0dc291ac375070f14bc1c352338a62166c1128079047609bc8db87b8a4631f943c9522fa41e1d5439e522d86fa138426f83aea457058c0af8ff6a453057c08b5227810209ba3f2c8b70fc9085e10b9225818e038a0b9c1730a6a14c48bd4173a0e614b483a416f82de077c0b95223820e10d218ac3630629488601b838700da487e3b88814a3270d7c8c9521d806e0e1a90dc37d00ba03441d742dd805a46a416e8320a433137c8d5802d030607e290bc8050fb7232c3ed521583c607d4071521390d21e9645f87a4a42305140b8520f8d861b04290520d8b4e17d2201c4e101a2100a905c6c9085a124a904c80d10df21c44375207808a03dc01652058d7e05fc19d520386ce1b3c2f2873ca3eb136c0e4c4c109d9071e0e381dd0391170628191f50b8147ae0758118847314ac11c51e38aa601641ca51e1846e223603787798f761dc645c87788a8722342a191390f821dc440d91250a7a0dd482c804323c122362a19139224a14f48f590588a873c9411f90590442220429182391e4a4494440854322660de429187c10ee2206c1c446ad8d8e1cf2354c6ad0e461aa2440c0372249150e2a1837522491dae3ab87008a87150c89247678f9e1ef22a1c543227a148c8f08815102e206c3b3876b0ee2220444687c123c644dc901854122761b7c30091c50b79480e29190592403088411c51e3a3c220543b388350962478c792850b0a0e0f6c1ee83df07e244ec7cf80d90c0210528f1cf250a4602247cf8031224a0dd41c488170ed61e0c79280891f3e024486891e300ee47f28ffc6df0b8147f601891fb81b2027a8fcc8170c021dac44685be87070dd41c151f78a0647d644588b710e947ce36f86448477088401d828b047547c62cc85be87170dd41c551ef870e17048f6c8170f9f22a444645438f9e150c82c912523d7010c1108523047147a640d877123cf1f0411b47cf8f821dc440d854320b24494021837523c11db63b688a50c891d9613887cf0eca204c1c551e58d06053c19051e385120a1489d854120b14786291838a905320a445b8812a3bf14cc020838aa3bb14d411d51db8d06053c23551d98406076c27387ad1196219a8ebc11923ab1efc3cbc8930f2d474e0ed8855117e1eba8e8c69f0d421cf28e7c79f10e222ca8e6c6c50925472e04380aca393136c27851c78c8613f42b851c589f615ba8e1c087054a09fa07bc0f901ee07e28dcc7e5116e228a3e2d1b90f89100e2f984028e1713842f984068e131c24390870aa383050c0b447cd89c2100a3bac7750f9946fe3e5882590ca20928dec8b71051207e3b2881e800f001c000854f049546ee40f91b9916e21fa8dbc8b70f9d21063b68840a36b15341c951b38ece22023f4c76d0fd120fe41688a9107d46c641488b711151f1e45c87c6a35f22dc3e251ad8a9e15c23c7c89d0f1d46ae0a4814d005946a60a581470059469e0a0813f0059469636281890925468e26e83cb080546863fb88cb1175467e1af8372a33b026406e519b83c207a40e24237844208da8ccc7290e42061c1a75197a236180488e519580b6017c0fc438586ea0e128c9c20f06e1) (ReplayFast.packedGroup 6 0x123c1f281e9085a171c9708400823f047c095802ca6f3109c235537780a209329bac5ad05014dce35a86e4a6b74d6c0cf5371828e0c729b7c183024607029b6c14f08d94dae0a2846ca3df139c91986e297e702d40598bf28283061c0e1413f8996079c0a0813f259204c48f753698ce20c529b3c3d3032212529b1c3cb26c54d963d4819ea6c71c843929361892a4d7e0f487cc988f1adc35a8c46a6bb4bb40d0535b8f521ffa9acc04501594d5e1b087f70ee60cec09b82bf06414d560f48494a6a746cc43a5351884e476a9a7c09f269b1e2440e534b8ae24d268d98814a68f084c9125345842a4c5a9a1c21509d54d0691984e6a67f086c275533d8f3a20241b8533b8b5e1f3299cc55f07594b3636292cca66f1d7c2745335879613ac27481dd0e421252999c80302f21ad40ed845109154cc62b383baa5e309fc13d85af25e14cbe8cf81a1265b1ea4406532b89920fba97cd2f9071506160c1818500591c1e391872b0e0d4ca63c4888ea64f19ec39e46318c621cf2992c5e1053d4c8e2b89321a3661eea98fc7b9263b186c3db531b8d9e0d42276c75909d94c660bb86b706794c5e3af84eea62b169413e53138ebe47d2988c74726194c3e2d983e4a61b467c372930b9122201a984c26706794c1e2c783ba898f1d642635305824e05ba981c18925994c0610980a9244904c605581310381130e3ac84c309d14bfe2c791e0a5fb1d6494e52fba4024be63e1881ca5ef0dc43cf8166a5eb46a4191488b8da2125a434c6b702ee0d8425087450406134c43388690fee1e94448833d0676067c0d086e50dc646d403c859b0c3603ac2df888b236e1f943db826f059219bc2ef8876a5e7050c19042df8d96062c16f8352a5e3064c24a52ef8f4a1eba976c7ab118d4bae0bf86bf06793e267c4828b21e54ba63278700a5cf05fc24642d985b20c72972c1e103de05aa971c14306454b861cc8520a5bf04ec0b352dd8e8e467a96dc18909294b662d983eea5af158c1d652d583d2038a969c179093e4b4635a848ca59f085426084eaa59b0f2c24a52cb8df61122964c211024e0702049c3cf01254b1e1e58402a52f22543ed87f7252e0a7a962c3cb2587064c3688494a5830e5c20292bf8e6611b295ec20125771d448cf52b98436472295bc5d1053d131e263929aa56b467c14992b38fae202a958c753233d4abe2e686610e014ab690981a0a5571d8c3c98116a55305e40d052a7818e4a3a952c17703414a8e3628494a5431c348cf48a1901e228294fc21b09dd4a7610d84eca5370854277479f8f3e203294cc1bd09dd4a5e0ea833ca52b13040e052938bc20a82948c841103149b635a848aa4bb07bc0b8523789ce1b94919c89110d148a644886e4a44f206c3d9522190ee219a90ec1db10f147fe29992828a0721f428151f384224a2a8f7c0a5005947ae31d8448a3c317a430951dd872e11b28ecc7452387128427351b58dc614b4372519d845e497216ec36905b92a7e26991d891a30dd48f7455184461542467c3752441233601a91e0919700cc91448c98a5a47ca45fc52d23fd22f60ff919c89db136c27648b9806e2a7a45bc22b24d9187e1b2861e91630d7c91b48a9851648ca452c375243922762ce922691370ddc8da4871807e477211cc2210471219602091ea90b308b48e142c5844e0b12119c22104650a7e1b2829e84df089413743c986f20f221c8c37707210e561bb8394862f0d8c18b424d84460932125c22304950926111824885430d94150429b86ca0a6a1e2c37907890c4e1b1831286730d8419c42a386ca0a8a14ec365053908d611082348597089c16542c7844e0b1a1b8c35f06e10dbe1af836e86db0d7c1b6481180820e12211c37b08450e4e1bb8392883f0dec20f442186f61082244c4d50911123626a848c8f5b20443d6480f9022203a400c81110011fce40887f28fc720443f141db90e2076a3d4c8710f5120c64388830900721c442c479190e21e423cfc8710f3d003e401800e8f87200c3e1478990061e223bfc8030efd1fb640187ec8edf21943b7486390ca218a3c3c8650f0d224e44e889a8fbf22743ef47d7913a1f5a421c8b11085224645f88bc90ab22fc42a47f9917e1fe23eac8bf0fa921de46588768ee7232c3b948539196214a3fbc8cb0fed1fbe46587ee90fb224c452486191262182427c893109d1fd644987f4830322a40c0485f9152217a41bc8a9106d20b6454882c8f0722a43c145e39172178a425c8b9109520d645c88348f6f22dc3db4763916e1d8a41ec8b710791c7e468871e90f7233438f4879919e1c7a43bc8c90e3d178e44885e28a0721e4281487590ee140a3dbc8750a051ed643e85028f6721ec28141db8f6a076a3d8c7b303b51eb63db81da8f431ec40ed47738f5a076a0c0c7a10301003e3b9800e8edf1dbc00747698ed2003a3b1c763001d0cde1b0833686770d8419d433d86c20cf2245c4d50915116e26b845a88bf135c22f445989ae116222ec4d708b90fe626c83f887870de41e143c786f20f1a1e0c379078110961bd842489cf134c2735279841e49e2939c36724e5473626e91cc89e3136c278524789be491a930c22d24c149661b39258a3271d4c8c952238c6e488a8efc37523bd08ee298823aa3eb08548fa520586c248128f1c37723c5482e26e920aa34b12ec8d242b386d6)) (q (ReplayFast.packedGroup 6 0x3a4e6b482e51c95397e68687bb23661f043ba81f50a9e0dac0288035288536861b3836b0b4a0a0a5d6c28b046d22fe2cd88be83eb36847498da103ea14ac11c87b90f821eec40f8775103646cc7628da103ea14ac5d6942b288a51cc72f54458a9a014ca22547f846a1d9e3b385bea8fb014c704547b8b7e511c44754798a9a51de300856ea3fb47f406c800900dd51d61b582bca8d701bc3be856ea873350c1428dfc9d8b0e2c6864e9f8d2e15c2749c03500863432704c3f3072507d6a1c8bad28563a4c6d0873106ce1cec0fa872903c607ac1b58d23006a51d4a3b8e091d8a0f8c1f08e7b09de12542038e9f076a51cc1f98beb1906313461d8c85103a083c3e192b1046d38266d09439175a51ac1438e08a8d750e469194771cf651cc40e87c328d63682a3ad4772872353ca3a8da128722eb41428e09a8ba3822a3bd4391b4208c4a2d5475a87236846918035046e50e43e0881b1cf651ce6d08035071551ae01a8236a8a71e1c8fe4da1a8a63684a358d9aa8e315342b7545384ba2eb26d0cbad04ba366ca1c8bad1b4209746dc4da18a522eb4a15838b102a46cc12e8da11b26514ca0b546f81da045aa36c16327dd51ae021803719ed51a6601832b18ad3ab6076836706d23744170862d1d59519e07580ed1b1a37446d54e6580f201ec6fe94411cc9519601b838b243e01baa31c037103a20543bf91b300e20cac92754618efe01c2a2fc32b065a2e4aa2ec36706d20dac6c2c27d1b0a09eaa2dd45b0a5614a46cd545b9cf614dc6dc5459806a3432a2bc36706d2515607d82e0a8a71a5c6d7545180a601c2a27c03f02ba4fb297dc04325f55136029815d00e1512e0ae8cf68507021c141544980f2027aa23c7c3046d511644d806f081a15baa21c06f0ade034c2fb82bca8830d9c1b5943f8b5e0244141543d806a08e29a9d3530ae150ee990856ea817190ca058238a873097c5d652e18b3a0f123f7c7ef25c150de23b8cc69bab149c6ea48419082208aa1ac52b264608e266ac47319a950ce29a92008ef31de403854318ef208daa17c4d9017e076a51cca39065228f28eac0eb23a9375630d8dd4a85b1dbc3e0542b86d20daca14c56300c6096a6edc03f02ba47526c2c50f0036096a5d6cddb175a3614a13c0430a6e4bee97d838aa84b14dc9ff532da65a067aa11c16300e10e462a68390a4ff02042ce83c69bdf1bfc6f3c1bd06b9376640d838a9bab1a3c3214bd997b20cac56d4dd186ce0da46e5c1070c6e0b823c1c2330f06027a6adcc7b0656302a67ec7e30e3d2eb61308bad1ab60bbc6ec4bad975a0bc46ec4bad8216379c5d68d3b1b9637540f883670e52078c39b836b1bde1a943488cfd02d205745718ad504ce2bf269dc36706d6507a5d6cdd503e21ca40f187371bb20bbc1788d5b1bde2eb41308de70d4a1a4467e816902ba2c2a5d6cbad04c2379a5d6cd3b1bb20bbc6ad803905e237bc1718dd11baa149c93f4b9b975a0c9c5cd542186ce0dac98a527f8c3603ac93f82c90fd61f943cc88a3022e0cb4321527f86520c9c3dec11724fe190a050c07901411e0e3c187bca83f021c13d51d5822e475411c541d80a60e52a0dc03f022e50668ea9200a82f1534927541580864f3aa09c62501ea108aa08c161022d503e11b940d8c86502e43e87bea813186c3215407825a05b29e9c47527a550161b086b710ed500e3f78804a8035004a018c85081a2a12a01c40f081229faa00ca87190e102c64f53ff808647a41c146318c6a18c29fec6b70dc94fee01f8232a7f31d7c94f53f78c9e198492653f58e4611b29f9c1e10f994fc6054821303894fbe01a853527db01c43bc9200a7d7014401b807127d3487c1c253e7871a159c1da53e58eaa4f8e32b86a6a3df1d148f753e18eba1a9a94dc0c1018600b2260c4c10eba4a6a9efc21909d94f760bb86b706754f6e3ae91c8a7b319c409e8316a7af099c98c53d5894206829e9c13b0cd6116a17fc63b05fd4f462048acaa79f14dc1c547f38fe621ca9e6d1a9005a0b3c1905207810e08b490353cb8cda0cac34c53c9994a102464453c788122de2956c20302f2127495684e6a78b0cac09c93c38cda0c5a8c8d3c3228a1a4c8c853c38d1e1a5c8a453c1962a4efe9258c8ea77b126c2508b50a777053c23753b989362b029dbc20902cd4ed60828c9308ee2c42082c47108e62c62080c105020207e255bc471156d4ece2138466a76304cc0df53af830e0d540df53ad895e13ba9d5c18706a14ea65448ca5081a32229d3c18907a212529d2c4cb01560fba9d1caab08163312945cb4309362cd209fc211027e4a2a22cc1e9071a0ff422c841909214dbe265813126de00b29d0c74f0b721ad424d86e4a73f093c159533b84be0eea553c27f0bd64cea549ca9319b62a9c2058cc095272a4c207840d19792a4e551840915254e762f980d108094e5e54493971949024e0658092a6d304f49b4539b84ce4baa9ccc0a5079e0f9a9cbc40f19414e562c98262a7270cf49c7919ea723083c958c2670d7e05fc958833d271f1fe4403538d810e4e2a9a5d34b07154e2e2d2827ea713485c14f5387841e4ac29c2c6bf25cd4e0e2e58612a703099c14887d30fae1f6c405829f0e1e467a9bfcca126fb2a242058c88a6f7061c92c523b841648ec3a887db25c320141b8412b89921b141e592cd255e) (ReplayFast.packedGroup 6 0x10f421b8d7d1d560104935c0ed017b2044935881c817302e405e8762924f136c26e8b31119e1c9c39a8eb50d46249a992d30b0dc13b26099928a822350640884aef89be1374a584ab585ea1c02493c4711669248e332870492433afc39787270e6a13747208ec90d4a4c94380870506b6249c4908b35093a2afa490cebf1c821c9c39a8ec90d4a4c9439787010e0a0d6c49381f309ba2ad44918921160a0ca49df8aee956b138424e8ab50b96102455e49278e5e07cc39384db0e6a249c4928b3b160e0ca457893bfa55e171c9dcc32106460b449c4c2570a414c9675f84db0e4e1cd476486a51d9e39049c493b9264a2cea9dcc4db09ba4a2c0f281ed09c2126c5938133038202a42058a4aa713137439387351d921a947678e41166a4c963498eb49d933afc26d84dd1d921994945d3b925162cc42508b36a517127424f8b3c9d93390475f81e503da3b2409981c29d9307cc39a84dd06b60b9c1908ec915de2c14194865f16693b2626d84dd1d922c1c57883290cbe2cea764c49b161a2bdc194865f25153a8e05f93249d2b07cc0f281709aa70974191484b90962052467c8cf0776136c27084df1502323c2058c80919f0aec4674d4d817e17849c448cf83ee137c0f284e1119e35346a98caf0816038c54c4d5383ee137c0f284e10812103c0718a8c9a9b07dc26d84df03ca13846568ccf081a038c54b48cf89b6137c46783bb191d233e26f84e11a9a3afc1f183df1d9239fc751852f1aa610242078c81119e0ed26a9c4df09c232bc20583f31d2a233e93e8d271bd201444674d4d89ca3ad26a4c75106dd34f698586e299df1a1c26d84df08ee4efa45ccd530a52353445c94b30716207440a91b30efe354c26f84e119de34f493e94af1a9134f66778d5309b6137c2708d3d0a9e01442b7807100de11dc23a840d195952ce01b8cee917322e46a954ab81fa10d245cc3752956221c40d88b919dd52c61c09222a95f20548d994ad903a1dfc409881f288952ae29484df09c2505c6a4927d235a34f2a54c7450dd1529e368819306a14c363a386b52619188e31186b705954b5e03192d6a94b0d5c92c53c7a78e2dc29dccab927722aeaa51c75b0d551ab63ab86aca9434d242b7549f8a523a7a96ac1dd25a952763ae929ea937086c9ed549980b2092aa4bc28b10e13c3e1428f0ea92b0f1c27f8424a3cf1e1c8f354938ab20eaa3c2c7970f095246396848ea91f1d6c351948d8e66184a8fbd1f72905522e3478478a9131b142475487854a4e2aa42c07b013d520e30085bea8fb153c028824aa8cf01eca3354738a9a014c1c954678b320f12a2dc54d28f9210621288411135515e2cd828904e1512e2a79376a77715342b8526b8f36045a918c68327753ab61dd83a69ca300ec01a8edc9c8b4a441c54da19b424802713c7c70f7536be6d7833ba84e0cea6f7c537008648026f3c3671bdd371614394249b5f0cec03581f51c2a350c6b48daf1b670c147154daf9cde392c01f80eb1b4a3a1c6d792010f821e6408b81611c5536be1b3853128b63a0437d94831b5702a41ae4da58a6a186c90082c91b431f943dc4d93a5ba1dcc4024d8d84024cba6abc0f51aad360629b8043046d355e31284249a6b0c1419748a782be01c2451c80f11690cee0358d9b0676364a41fc81b07051ed616587ed0f69185e3a6869b116a203c1b844f78e9a0dc202ac22300fa0154007433b9b1a07d4182833b09ea14bc2998dc11b8a0d9c6cb86fb06ba0bcc0cb8d5701d60104918433b9b1a0cec6ab81f5060a185c6e284f7107e36aa27bc61b03ea0c1407a84f68c2f07d4182843b1b5603d430b483f9b8a1ca40f183690e6e10e46d984ef1b5e1a9c34984e5185113de16487e5114613da30bc43b1b561894164926b070513de32186931b5d0cee6c680eb28960e22141c4fd05910466332835c80d701ac30b81191b8a0b9c6cb411980d6185c6cd84f71a6a0a0ca2b8d5700820d9c1b482e101ca37446d586191b02190c8ef881d0f36046408b81fd0676364a141cdd11b56186428b82831b12229c6e08da107c60f846d98da5010216742418425107e0f1a6d0d4671b41229e4538da19aae0b946cb48a79ba236ac30c8ead114e191436a83670dbe365c6f38db29a2f1c0c1f187048c2f0b8c713861705c60ba427b8dd11a2e392a6c0cead114d185e17582e909ee01aca398d811c8a185c6d08d2c9acb46bc1254d179aca394407682611cae345c1c44da182ba0e2268bc6910082057468b8cf78c324a0a27bc06b09ee149c2998e7b04c2366a27bc06b06ce0da4a39852919ee18b417082eb05da039427b8d5699ef37141308eca89ef010429784f703ea088c1758d351b82364c6d08d89290a1e4c1f08da501021d8c0288cf6a90b512c08b54739b360bac743406b80d614dc29a8e8705ce392a035d2fb00d53ab640d91de8c2f0394756433b8c76374415f836706d20cac1968bfd02ee111c24c81a10f461fdc19d93dd0c2e191272fc05128c901aea398e5f1cf6350c6b4948501a600fc0fa8e2b24021f043ba8d0d00a205740355485a9063a041b58d3b057a37f42fb82870b3651faa41c36b0c1a0af2a40c197015951ce17292fb1c952b66194832d15b10a0e1b3836b0505510e0288070a8571a4432152f9903a1f0c11c4e5f9cbe010c762d2f90471397e72f8239007e))) (q (q (ReplayFast.packedGroup 6 0x46cca22806f1b46014493e8d868a03106c39787270e6a137417782f51cba395438286a51c521a4452c426d812a1ce439781f703ca07b49df8d5f1ab235b41ba8529007a0e2c409881d0f1233d407180d92892359c98e82e304ba09ac13683530566299a050c0a11a5633dc9e48d5f083647e46b640a19a56223c67b841b01424f246c5859b051214946cf803d1c19028620d8d2b0a4a33dc9e4850108721f8c0508e011d7e39b411282890b360dec8fb40a1883633dc69585010eca02849e4843d0b7e383a2ffc16327d516fe292803d071620548d9868f0c0215d2050c41b1a56149401e8cf70a020e2c40b87cf103a1e2440991b706ea1f8c24c872709a21cd426e822500f20a242cd843d1d8a515c04f88d1014216fc3db86a306c20cc4623817703fe17e42ff854b033e22fe3d5871e8fc710e427f87e3117e1864312843d05d2389245fc525007a0e2c40b87cf2792381414494828ecb10e43b28ea70c3210f475d47e3887239b430c843d1d151d9673993c91c0e0dd429282250b360e1c40987b70a9e153474845c1a692493a280c41b279222fc2808e01007a149426f84e1071620548d9934b282e153c701927d1b9d140645f841b0a4a08942e0850109fa18546de87650fc639b23b2c4fd0a4a00f49a545c1917e106c292872f0e4e1cd43b287010d46170472092268b83166c14482250a4a3afc73c8e8b0dbe28cc2e047658b3608942928ddf1b7a1d949a947e3975a21fc2b847658b360a2403c852509a200f49de85490a96153c6be838b11a21d94409881d0dba1b641b091b70f121c7c13794490fc6187a6efc59b044a149426e84e10a22145c31583db003648b49a993bd0a9e15346ef53bd8a4a489a9a9ce6d1d7e0dec9a94ddf84ba377a913c3750b3608949138386a3f3166c144803d1d631494706d1f9071522fe9e4841b1c1a1a3c7038e731d620dd445f91ed070d383670682f51d75383620d86971c7a106c9e482f51c193b162cd82250a4a0dd41c58813102e1edc3e785690b7d38362928e8b1c1e00f41c582890b36207446887890142065c9de4d2b883634ac6f6c5291d0934ae695841b27fe20548d98ded0ae23ae434b8e42911f33dc20d8ec5111e38326f6c4df09c2153c2a68dec9c1b14ac9e48e0d007608dc3e0881b27ff0e2c7424bad8b361edc31286191c320bb4745488f99ee3b145d6841b0b364f24706852b290600ec295888ea77b136c26e849f277a2f2a5d6ccf71d8a4f2470693fe911f223c3e18baca7ff106c29593c927fe3802706c28b050a3832762c03b19ee5064142841b0a564f247628e00a83300ec20d852b287620741c59418a87700ec20d852b288d506626e8cf709c2168c1ed80770076106c29591e71d7e00ec295809f283250ec11b541989b61384206840f177d34ae0188d2aa81714a41c54ded9d2e49f46f64cf7a832188ca5c841b2976502c67b82f505d20e2c12e8813103220548d7887d236652d47248e251be634c4182944aa96b106ca5d91e90836493c321c4fd0c8533dea5a940b083652ec21c8dad087a37248f48cf6a96b502c20d94bb071620743e182390835502e20d94bb087239a4736837900f652d46cf843d1d1639cc30c868f281552d6736823105d2097470c94b51bba344411380f50fd601443b754bb8a5614a42938d9f05ea3a2aa5cc03d00623442a5bc5a5050152d67368d9f1c3203d4312825d1c5a0b241828ddca967153c2a694ab9b0e49f46d15209841e1d4c1b8920924f14c7617182f11ac2360c113931c883b1d8c20e87b6a93f15c43478d749d57014475554199ada106c6ba93bf0a5200f41c588152366527c6b153bf89be13842a7854d1aba49f46b751e9a3d21a443478e38a3d33aec34b8e489927136c26f84dd193632846498105093a049c5bd4ecf89f615c275fc4df09c2153c2a68eb59bba49f47314eab81b25192748c4df09c2378c93e8e8e9cff0edc64b4e418a5213f42a7854d1c4600f49414e2389be13846f9927d1d3136f626f84dd295535f626f84e10a9e15346abcde524fa3a42693c5a50b9d33ae2958cd5807608da5c3c4831aad216e1ba83870516216a435c52b0716216e01d852b23d1188e04a83e688373ad442d881d0f86106c43586231b7a39fc29b92008c470bd4311486ba83239fa42dce7f0c460e1440880431afa0bd46de441b9afa106c0af8d2690af01642a983928c4739fc75a8623008636f40208d7d1d9e14cc1c1881910fa390434986430c360ba4711480184121d2c273886b0d39188e7678623277e3ad2311cecf0c4618648ff462399aa3b3c299838b103221f440987e5103a106c67584df09a2137475583812446388c30d80551afa10e475a86431d7e3b3c30d841b08ea11dc26d84df0c8a127c0998b8680ab186c3cd853306ea219407586450c8607f40bc862305960b2424f848b0272215c42d87f110021eb49e280552631335620d872709b6137c39a84dd1d6a1a8ca1b8cd5199550de26d84df09ba11d4a1b441b9d2a106aa0cc0371a4d1db63b68818917f0a2445f53c989ba1384493c0910b5e0f6a490d3c91941106e20d8eb4919f006c056441b919e1c9c39a8e7f12423b3c49386a30a665064238892b0706206443e864309be137420d861b1d56488c711541992423b3c39a87270d46136c59d93bf8d263902490ce7f1242) (ReplayFast.packedGroup 6 0xe342b383b70ada14a4020838b103a1dfc3cd88130e4e136c26f873509ba13845888b13161e2c5448c838f0d2a1ae403680ed1d4e1aac082406d871e0ddc08980b90ec6080c0bc83bf08a601b468f445389a2114c2268ce923a6122235cc10b03ca07cc0b584db162a13845878041071620743bf84371a4201b6205806c8d2b042c26f84dd0932127422081130c56039421a456d95560e340f984db09be079426e85671ce615b40858d11076e05ac0af8b1116262c5422681051cda195c21b8b1b093639e230ec49b261915b67398aab071a159c447843b1cda113421e8e79076e136c26f84e5191d11f601f91d7240110860db925e87ef14fc2d28d12872b0e2c40a91b328f1015e6f18ddd1ac22aac05087270e6a159c2948d7100ae223c1ca8de1087210ec6f286a31abe324a1cac44d0716204c40f8cfe80af159c6b885291ac22aac67283770142136c26f84d109c20e2c409881d1032205440f883d0f3621f442791b31aee37946778d671bc21134211842113c6320464783950c3a1ae405c80570ada044c23e869502f2080c0ed83f710f1359e26f84dd0702488c21b8d6699df137c26e80ed01d63784a588dd28adb358455580a109b6137c270856719de15b46be8c810812323a6bec72709b61cd4226924b1bc210dc3514d778ace35c455585290716204c40f80a11aee33fe1ca805319fd35de24c8aab0a52042c6b084db09be13742268de10702488c6e9844901d60e2432f924a802b008c00a80ac9ae3010402183791b0d359e6e98dd51be535869f38aaa9abf37cc3478de29a8f00cca264aab955614a46954aab9a8e354c519856706f22aac0ae88b8955734ac2b38d471aa60de455583889aa7137c27094aa9a8f14ac97d8d2a9a730d643824d2b89be138475a4aab81da03ac6958a590c6e2aaa699c52b1bb6002ca274d2b89be137407280ed086a2962689c6fb0b9d33de0db935899bf00fc9004cc581da5042623c43508892aae26f84e115552eb6020838b10261f9407582c9278a0e225c6c7710f29299e01f81168f9f205c3e785bc8143159c5338379014213cc97d8ebe956b010c9414a678a9e153445c8e910d2e1cd42b387270d5607cc26f81e509ba1384085816102da24ac53380ed01d629649118aab9c3649f46e94a678a9a153c74888b902c213cc1c48ebe94b3137c2708de124fa3a32519c4df09c2344c93e8cfe9173137c2708e2f24fa375a3f3c0510ae21f1412540a189be1384a594003911e0de4050841b0876000c6d68d3907c210f46d48d9f1b6e14a41c18813107a2e1c3f38d8e904f021c13f47e785da223a3e3c5a510b11ece3bf88268007223c050841b0f8e1ecc6a38687087610f47368e7907c239a42418ebf0a5615c443f8889237a20f43e1920100060014a4a47c78f6622e4447841b0a5610ec75f8e6d1bba38b41768e190c4a03d418282c90fce1fa43e387bf049a00049004a2b806a01449f648b9911e10ec3d98e6d09c2137c93e87b3111e02846a38e2d1cc60f84734841b087a39e42418e7309be137434b844d19951ece3d9841a911f106c1bc8d591ada1ece29592fa8ecb1f0c900472f81120f6a1bcc41b06f21cbc3b293bf111e10dc6b98d6d0a520f8c6bf83df1ae216641bd82eb1ac2089c31287b31036229467a488f8eca1cbc1bc87390e4e0f8c6bf861314651d96397837907c6106c1bc872f111e1c9c39a88b905ea1a9451587651c863b4434885c1070528ae20d872f06f2223c45c87270e6a1a943b28a2a94671c9c39a86a5083647a41dd860119491d9639c87270c26106c26f84e10a8e153475683b10ec928ae3008383102a46cc8f4856c91731ce4393861307be106c44784390e6a3a1475f8e2d1cda39a4300837b0b3210f43528e8b0d22186451587b710fe15b2447c5251bd91d9674b8e991d1e18043478ca48e5f028445c8d4686f31cbc39383790eca2ad43b28379111e0bd41778e5d14661b7c1778e5a94670bbc72a488f8eca106c393873505ea1a944478ec31c7a1a4412e8e3d03e61cd41918de518620c141748e1e911f0bbc393873505ea1a9420d888f1c52106c26d81ed09c239743488cdf198a4fc42058aaa911f0bd426e888f19b228cc714488f85ea38a426d888f093a337c519c6911cb9223e0f9873516de2e341948d5316c91d966bb83791afe223c6c186df0e5e1c9c38080a11a66106c39a84e10eca28cc24e8a590152358c3528691274529666c1841b0e4e1cd46b186a50d222e32519cd8308361c9c39a84dd1ac61a943488cd88ecb360c20d872709b61cd46b186a50d22337a1bcc0a104da34cc1f08d710eca223c1bc82e31acd0de620d8d830a4e357c2ce822506f24efc6b0861b10ea46cca4f488f85e2359a3f1c0f50c4a1ed23b2c0470a821cbc0f685a5010e0a043f1834f05d61d923f1c5a5010e0a049c5835706aa173c15c91ca8ecb1694397872703ca07b40e18705239616fe15d85ce84db16fc20d826d006e0bd48f48d310a0314a41c18819102a21f48d991c684db106ca05881523660bd48f48529249e505c27e854f2506388a050c41b19ee4f2444780a104da52e42808cfb05de342a280c41b0a021e2440e940b1b3e16fe1778e4e8a03036404a81f703ca038c26e84e10b460f6c03b83dd0836137c04e8197297614046cf838b1026207440a881f0efe)) (q (ReplayFast.packedGroup 6 0x2c541968ca0a76b4ed49e042dd9afe0b72a4cd45f2931544e58381fd16d154462949464a3af18b48eb550f93f627c423889e4aa1b14e4a63550b8a5e5192a84c72d0e66147431c84310059536628994d8a9ff1cec39687390e4a53faa83c085010607e2a82c05d0755540e2d4827eaa0302340fc54ffa4b6096aa7ec2e306a553ee238813d153d53d616694a503ce0c82660ce0f1981475ea598444a30f1a448c348b3845a08bc4e2932f133d1af6258848e8d7746849fe44338866123a34dc01b0755140e26991d7123d0a8e3368365017e383c3f088b310f20a8c768869b0d761af412385270a0551260c994f4953f12740bc8a9e9c9f1284a248e4ea9f316a413e54f7908a2032a7ac4b1241553ce2048b0ea9e310a423754ef808e472a68bc72d0e4a345aa76c6510c7153ae48b832b13213ab675683b0a9d3258c4b08520a9cf04b40b754e584020dc2a71c26506a53a361a68e8d069d53860c7827ea6db1cb439294e08f434db43d054e18b96537e2648700a9af535c19254dd885211aaa6dc5cb0e0147360f391cca9b314642fa54d783ce0d4aa6ac42d0796123aa69c59f0b9d53460c38355059a0d3aa67c4cb038d1da63328768a99b08ac117831ea9971cb439294c989921c129add3dd02ee4d6aa63c5550b25525e1cb94969acf17bc6b354c585aa0d3aa61d45f0a412e761938b9ca98319349f051cfa39e0592a5ec24f297952fe39687330852194c31c54bd85a20c7aa5dc7250e66193435254b9885211ac233814d075552d65d183271729517e1c0837d08cd2e6ea2f8b9aa96708bc1c086370a4152ae2c886aa92db25ac4b68520a9530b4419053698ce204f4396873310861fc49b4549f8c6e1112a4cd1ab08d94da622d936908320afc31c52478852491aa4bc42908cd13c610c84f0a92b12dc24a5483811609fa976c6b502f21b8c976819ea5ef04ec97b547f8ff21eba19cc6b706714b6e3308768897712ec96d5479867e09f2a3bc66d2809515e16691e4a89b053c192534183fa1d042508477268252a252fc40f0812297aa24d21309cd1ece3d9806ea88f2244a54543b8e4a1ccc352524fa49e4eb2a17c1dd09254b7e96f8c9ea8570cb41938c2c9ae3084c6b8541989424822a09c4bd09d150460f38324862b04e418a445d8cd61172281c5030c89502e17e82d306b94ffe23b8c56a7db19b4195869ca7ab0e5c2fa53bf8cce15129dec14f06454eb62a99498a74f077c8e44bc5978a2f229d1c2011161215642a8806a3cf00ec8f39448a71705e49ae9372834b0cfc17e41a38346072c0d248bf89a622fc727536d8fe20c52668ccdb167e11cc668535389960fb29a5c33f06b94d1662a8c13064e2c5a97bc20725ed4a0e0429282a66b12dc380532f83260d4a98ed21f00e91f162a7947d0f8a15ba3f7c74d040e1fba981cc61081631d2971c20723f30dc4451869c8ed31cb439291f8830306043b452df88ee329296ec4b1084e10fa966c477179d487633681392439233e00888cea55f2b442388acc978b11dc23a8bc497932b545e8847317914a0e0d580aca49f1f2c41291e2a49711d496f522797760cb45d147ef8fde4f12911c3291585197639287330cba161c35247819bbe1e04a24522180663bda90bc345050148460de84488efb1df403751f9897e1c028fbc05328c9475e35f9220a3ab04b418051c7849e0c8a8d2c24f25c53b46336869c9783102c5e04ec5a43e2292761c81b1bc13afe10981be9d77186c8ff40078a9e15bc43f8887235e206c003838a9d6b186c07582ca9d3352841c54e9781d61a52455c8ab0d353a36046827e8fc70dec3f14e858a524d2a734c53128fd0b7628e82dc91a314bc4684e5b8a4e50aa6bec20b1af9395629294769ca300fc8ea4e4f84064f526c3c5551b0d247e101891e990312746404d138a7e344a720c52925111ab61b386ac9c3f0884a4b4e1d807a0e2a70dc52528f1383e1b2942e8263132c0984e0d89924aba6efc2891bbd35fe0a58d7e9c0f010c7284e05897a13aa701c2152759380625c93a69be7080496e4ded896e4b326f4c2192421379625c9302870f0dd41c3489d844a2272438c22110e1378e26e91a480af015c6f44de18a5222926efc0791bbb166c1374ddb8a660e2a6ebc3cf019610026eac68326d9373e2aa85570e7912d625a8dce862b19b418a4dd3895e4d126e7c4271b4536a664b8a830816320a6d1c1890925362e03083a89b0f167c29c85209b0701740fc4d7f84aa0c8a6bec36d242e187a6bbc213018607e26b8c4e1018e07e20b2c20702c9247e24e84e6923b247448f8520944b080410582071469285650a84731449359e2f585209ac312ac99a4d5f8e5a1f3267fc2030ea64cba677c087050133a6392872d0e0133963aa86a29927197c3544c8182f224624f1c203033d246610181a08d730ca41938b3a8a031a4428046958c360b222b6c4db09ba325c5ba84a11939108e41e8422872b1134a09406d80860e2a001caab071a159c2b6806d06f2223c001843b07621cd42b387270d5614a434a8db11d72010c1ca46958e721c9c26d84e10ace184c34a869712411a5639c87270ace184c26f8e331c8611343008c9088a710245d8438f81da03ac70e437789be13740b5c62b086901b603681051a3e057471c410582c2057c683406d821607940f9816b1556) (q (ReplayFast.packedGroup 6 0x537a634c23f0cc61512600d537180130de5cd8ac6985b05dc6c64c13845208f40164c05865630125b1cb9b24462b52557caaf16c5301e103832d12213006a8e951297f73ebc872828520d52abe1968aae97cb099c7514af1841e081c58a46b98d7230041968af095f3489c564492b840e080455947398e7224aa4f1c179093a278a573c0532a21274629591e6939b12744f349238e5a1ccca7649118ea20dc23a7cc6908ea2c1a39cc911065a53aa2facc130812303a2aecc27064e2ce2281c267053904aea73812a886708ac114826282571cb4392812b06b6133c491412b8b9a0ad415d8cd10b3e1ccca78812a8547314c62a8409189904ae2e692fd056a0aec668855d0b3e1ce42aa85f517ca16445fd812b05462c2c48a8471292e2c0a151c47708e62754a4b8c6c8257167c2e685550bea27342b385b30e5a17440958adb16162c2448a8ac715622b9c57c83650e9619b46c3817704ce140c302865113a22c1458184b7086504ae39285d109920a8c3a786051132227c457886f185a247c60393ed13aa04ac6384c07931e04ac60342a3854631ea616cb6d27da2d724e6c35724b227341178d6697f7159c2d985d118ea31dc58389c918121d246c3832b0c0a22643f888af062a3b4415f8475297e31a25f2c7250e6644f24e8c5d1113222549b487db0fee0a741828336939b0d5c16a92588e73173415a82bb0b3e1ce44e889cd04c608f41148cd10cca532c1da82ef0ab6111c2fa852108620fec1cd802d01460f9a151c72d0e4a356c1518922939b53fc03183b48e7330b42ae8c570b9a4bf415a82bb19a215742cf89cd15fe2e8c6018be30656132439c827d1866099c86849d18dfe552a4e6cb8b15fd0a8e3a5820909a60d5c36a872d0ba22f9460589cf13a227345d58b6b186e0d94336813902ee099c28182a318de4b8c6304b8b88ee314a2aec55d06b602a426791c295e70cb4194890e8abb539c2ae4a2d912618122aec5cd056a0aec668929d0b3e16cc39285d10e6654dc579855d29e233042b385550b2217d4a9f880d1016224c9ea8cdb171628b46c38bfb292e333a5fdc75310de247c5fd944919ad4f563a8860499830eec2ae47398e761cb439c872506ae1c1492c82d505d608bc290925b04c5312e0af8ff4985b1c9439986590d492fee59f8a2d185a2fec6258cd7027205dc0958cc08abb0aec3928733227a1ccc2cf82b5057633442e694f10aba2bcc94e87250d5654fc9da88072a8e1f5433294cb2a822eea971d4d51acd157615d87250e66157489ed3e32a192ffe1e5840088670f2c2194bdf8ea2181445092ba8abb1ccc2cf82b5057633442e694f115e64a7439687250992199438286a52a7e20344378ca10ea624845bd80c7123e2f7c2ae826304520bbc6b38443085a326a2aed5250aba4b5a5efc4010796326a579d29d2a6e173415a82bb19a2167c2d985d10e661a1c3a6913d29e22bcc8cf880b11260eec2b38605199e4f541d94af3a27a1d3494e95370b9a0aec15a85b30ba255241ab86ff233e201440587f7112654242b38a490c0a2d845cc8bdf15e62ffc19692e302ee099c389833caa130aec2cf8d13056a33441da855b0bea0e6c1fd94ff07ce098c05180a704520b8ca848520aa971be4a6555498cca532a89ec74d253a54dc8cf86870576543494e85cd056a33442cf872d0e4a1ccc40387d5227a4ed4a9d93890cca1324aa387052a83167c2d9873304c608a411882e3052652fc04a85212a86156c236513d8576173415a8cd10b3e1ccc89e94f1a99a4ee40ef81ef01c6538605180a723514ee6a6693b8a71353340a793bd29524e2289ec2bb056a53c4a7086872a1a44e42cf80d31e4a5504689913d0a4e5524a329124aa93012c02894ff213d550624c9540a3cf0a148f35547aa4a1572a70c32d06522ba292cd27329c24962a78c687057654342cf84c92a82344c89b918723051576115855d29fe17d403194f0aa8b0a1483e554383be07bc07155418e5a1c94491553faa6e4e1c95d8cdaaa7b125421a553b976e11dc564529d8e4a4a72a9cc37d076554dea8e820704022aea083c107088954d635a8179093e122a5b1cb63064e2afa614c20704022afa600c6b918512bf624f937293372bf41938c009257266c49554cf96860c9c61853d58ab64f52a61d24729854ba62058c4ca5b7016412651c38266071a61ac133299d29f63a0847723851aee35d9318897f12fc96d92e924e1293e10381fd149d0c5e09b831694e31ad461a4a698ca60be2524c66d065247e251cca4914720cb41958a68949329f4524832714e154ce25e83e4aa630e8c0325431a86201c2623c4b1188d525e39994971acd2fde2398bf697eb11dc23a8bf481fb03f421f552f87360192a79c1df06454ba6396872525d1027e3c3809e955f2ac41948aae95cb2be41948ae4922353ac19489109337275c193899aa9b353cc58a4cd186fa5362667ccd1199e54bc59c4ccf88ee11d4667552f88e22caaa96c55b075d53661bf94d92a57031c20051f98e9a47e2a94c0c300c9549e2a9917ca8572bcc1948b089ab750ac6ad52e38e9a4b8aa92c05f29fd548e0298051216d5486215846aaa3f3154652832d162d5476107820304122ac2a8dcd7f279954666ea93b4aa2f156c1d35515803e006c008825523520192a78c73308de53c41c08d66a783) (ReplayFast.packedGroup 6 0x20e44278e7d1ce2214626b84d3291511ee0ec80d91a1d0f060ec8d0f03b234bc73b83c11cfa14e4741853d1b3a00d491187c110c6560a23cc39707650f060ec8d2f1cee148c26c84d509ae134c23d8e830a823674738868f08f22124428884d109e46f43e1883710be221420984a50782351404c8cea8783136426a83e11cce3b3c1e0447b89b2134c300841110722184ac141d99a5e11ec0ec4501ab0a13642698601082111ee291841f0a0238da20fc4d709a61a3c1c1884b08f101ee26c84d500f50766697841f0a7214f44388813103a11ec8de87c303b234a467c8e890086535468a8d1907be10e46768e1f19e5076624c8815106a204c8de91af09b2134c0ec8e8908260364a138d3707be369a44bc61b058d0766283871d09b213540ec87111b76371c6f880d91aaa3a9430283c307822254004808109f61f6c705829f10b2092c6f548718a4622946948cf9008648d223dc81910c211ecac194271b6911eea138dba883f148c38e84d909aa075c0e8871109a6349420f8ebd114a561c409881d1032205406c91bd0f86218441a8d512b0612942088dbb1d8e181444f88970f521f541f0819d1d4221c41e180810521107e2918037083e3aa426b84d3087235ec1c58819109e11ec7594dbb9b863b1c2a08dba883f0e2c948841e9d4b3b046aa83df1d49370e29c853d1b85561e26c84d30826561640b8382883f186426a84d7083d560e26a84d32b05535626a84d70c32535491a55838dbe128aa6ad291083d208e42788229d9b020c04487cc9d13136426a8599078111ee0af847a8723136426b839080f701ec1e14d2f9a5e3a22723c75f23c1220e41b88829b8f13642698e469a5f34bca138dc69c8f505440b84129be3136426994d49a5f34bc1308ecd1c8e3784074825d1be1560629b8e5eaaff153ca25832b0ae1189631282c8a8c71a5c2ba47a1806201ba074c54f00a2204ca3191af26ed039e07480e701d61e82a1fd4f9287e1f32abec3690cf21cf2abbc0632aed4fce9f984eaaaf70864275557986b61c228cad19504b555de2b183aaaaeb19fc2365573870210ac93d5375868e4dd2a07c535281d18ce319862f0e7955c633d873d0c6611baa6ad415102e10428d0d1a106794a4e20b8817906e205a314c6290c4e1cf271cc1ff0132068271ac6c929a921062c586128f3f0484097927a8d3b02fc94946219c7238d40fc44858ea6083c1b88809115e19ac34e813b0f3e0cb43358753041e134c1af84090bfa48241b88809100a1e74421887702ca11749e98621090a03b402988408f3f0cb43cf556f8a72164aab6c6750ce61482ab5c5a519dd55a633584750d391a8e33b86a2aaaf0e5c8ee93b783de10123cfd3b70f3e464a22ec13b08ea11722c2c2bd01a217ccaab84028af715ec2c2920eaacf1d543804075865a464a039c075000201caab2c75d09d1558e09780ab038d55862d183daaabf157c39e555d9b9e164a5f5c5d70bb22faaaadc75d09dd556611582b2aaaf4944159416b889205ac22043a980ba0ea2aaac20b233d33f626c83650bc233f41505553a0220a1c7f44111807e04429cac22b0a2a14341149394aa970dfc28c850b0b9e0f924b1d54b07fd25864b089630059554635b81ccaa9f141428785ceaa9b0e9caa5c3ad00ba1f32aa4c1ff01324e2aaa3c5a10b9d550639687210c2554362648708a727199438445818cae33922bbc5810aee483a0e6c2670ea21764a86829f039a07549c9550d8fba1f6c3fc8805067a072c95d54df8af2160c90740038006106a08dc21927b5045608d8005022950b61108051285a08caa6ec53729bd3ebe2d98fae949f081452754bd8cf65372a54c6072a194ef633e94a8a6f719f4a5e431586560c52999c0371bb512ee36284baa48f19ec92352af8d064ef2700c6cd1c0147b61ac937a883b0dec20e508989aa4cca3dac2270f6940be17b86fb05f92f2664f8c99093a2de25e2cbc9178a4aba7e1c28b205528563a584e68b7b16f48f683828f0700ec3c14925924a285449449259f86249423a8a109f8711dc238891c97f754fc5fd4f879f0e0a2c144902e9f0f3e1c1438f689e1f42247878fc2aa7f3bbc7b382871f093bbe1458eeeaa6f10244fa5525a4a20f9a7dfc1e709253e267c48fbeaa1354247d15225843648923a7c74f18ed54761669272aa27417414390d4aa1340ac1448f6488a72ee42298bb6a1e743ac1439070a1af14ac029888c9f47417c7d1828521ad3bbe144902c9daf3bbc76b4f899f1240c41448f6c9ddf0a241458eee9f7f43cc7df828521015366a6c8b168fa30204970409f813e1f42a78cfa920ca0a1486f54ed8a66422aa75c0371d75537e29785292111532e29585310a6e45daa24c03723fd4f8e852828721214da630d8644878f204c8de83c6a56320a41e250f9962a2b2457f8afb15ba4ac45894ed79dae0a1c76a4aeb86522baa787c28521f13b867708f0f1df94c76028888c9f130a1c7c452f980a24b8e298888ca41b3f440ae9058911b00d4446920087f70fec906529da01a05748925189914a00dc98e517fa2e645fc8c48ae71e91330602091fe825704ac660478380f20a143c15227807e3ba2911c531240144f617b86fd05f93ebe29781729da33cd48b3906b22a600dc97c8de099af3c1c1438ef299a34334143905099831cb43928c718cca))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c3888a0d092e32f49e588ad112213445098665026a32fc22084990dc513465028a030d92124c24c84b30dc632fa24bc42709a219dc9bc8ce703ce47442d3849696ff12dc9b34b2987760ff2509c1911a39283e26c84d307ae0ecc6424a0d864e317a44fccb10dc1222e21384908fdb01ec3f683fc90e34d7437143fd87ae13642698c8487af0ff41eb84b126c52146196871b8e364c9427b4667897a55ea1fec3d709aa135c26983fd198e075c64b43fd89aa135c3338c8d0cce01ec1fe87ed8a760eea1fec4d709aa283450783d707fa1c9470284bd1956222c9f9466780f6199c3f6471b80f618ec38d81d10e2218045bf47ed87ae075c26a89e70e46517c1fe8725097a4fcc27583cd03c21fb4290446f897a4cfa1fec3d708de1d643ae83fd00f618b4391863b0e2e13540e8871109ae21446668c67199621c4abd8499113e0ca49798c1e913f1b8c98584f690e3135c26a8ccb18ce333403d863b0e3607443888b2910e20eec2b38699116a203c458487189ae1354646485187ae11bc03d862b0e462e02237c3fd00f618ac1eb87250e46135426b84d3198e323c23743fd80f618ac1eb87250e420f2c1ff83fd0f9911be237840487af0f5c258885087af21441eb941300f613542698437191e227a428c3d7282613542698851191e0f5c03d88710c56227a438d41307ae214426a84d3142621c450c8a1b1ace10140f783cd1a29284e03d84d509a614ec73f4871a826134c26a88511432286c1eb807b1426343c43883ff0c56359a687d41310a2135426983d7191f0e5c64b4a1380f614fc1f2485187ae0f2c213885094230f2c9b043d79a1e504c26984d71422284c26a8cc700f6323c71a83cb07ca14fc6b3935f07ad323e26a84d309ae331c1e584d509a6135c663885f0732323a1ebc6c90a420f5c24a4d0fa826135c26984d50962331a594c4d509ae319c1968b2899f30f2c1f24cb1918e203c8cf4b7f86e220a645186988abb157463a47ed8bde0e8420241d986fe14fc414407b8fda076467c807b03b21fb439184a926f2077c27541d78e4a1c8caab407b83b21fb426c84d700f6075c3ae8d6119611c7625484ea83af076467c87ec80f707643f6807b1a5e1c7426c81d703a21c4426b8d0f18b612a4261957b09d24d0c6598b1d0ebe2dfc1968caf06e220345ef87a90dbe067c08584489a1f07646b087ec99f312a427441d98fda343c67c83b30702346467c87ed03b2135c269839707322844364842d1ace14841eb87cd03d212c424a4d1d831a00b268cc7ed09a6136426b92dd1959343e258843e99f313642698cf919091af61e886bc99f31fb467c84271a1d3456aba85209a1f135c2698c8e99f31fb41e587ed09622142641c1e703de357c24b43fd83d20ff424b489f88d2119c0f7873308091fb626984d51906286426c8cb509ae331c50d889f03b233e43f69497276e11a267ccc8309aa134c64b4cf38e4a1a9a664c75d2825320e44f84bd087d2e0623581df1c09227e26a84d7113e2e0464184c31999320e44f84d709aa2e04633807b1a5e1c740e894130ebe332464186df17bd320e26b8b8109aa34bc44f94130eba332c25e8eaf0d2638ea5c0cc83113e0ecc1cb84d909aa2e042618cba970313646418d2f00f6227c1d9839709aa381410c8b1f259e2e0462e871d03ae074425e94130eba1d7c2248cb9196e042c19684f717be203436f93649957136426a84d703be07849328cab19db0e642f784049907227c0ec8ceb097a13a427587230e4a077c1c084d909aa135c6468c8313ce10a423687cd0742222a675c1e11c09227e26a84d3192e134c26a8a1909b232d426b8cc7070207643f69497080a07bcaba91dd0e6619ec1ff888b879a1482438c3ff08021ccc237c1ef08dd217e1ff84010e5a4d52428c48f09221cb49af484d8ab211ba424c19311151b2636486cd0a4120e62f487cc90471d5ca6d45018a663872251c0c70809107ea6385930787156420243c18aae19ec290407b80f634bc1e0868f0c02149c428884f110a15d21e0cd2f00f639c4293850080f734bc03d85271d06107c75b4391808e02b203dcd2f0a4e136426a84d300f60f8c1f08449008a0e447388e9b1d5e0e0cac388131032034c8de88610786129403b94808723149c26c84d3083e21447338e77109221348de883710be20e420983c11bfe034c438407b9a5e149c251807b10460e42251cd2f0a4e128c7388d4b2b0e036468e44a387ba168c697852703b2136426a84d3083e214473b884d106e217c20884a30bee1b542e743918a4e135426983e7096212f403d841f0722325c3f68e6080f739c46a5807b1d3521c60cb91ca90c7136426b84d319625594656482390462142414c5a30a4101ee01e807b10520e2a41dc6090e7920e626c84d5010216741e447ed89b2135426b84d3198e0e5c65a447b8eb6184a1e0c4d509a612920ecc3c103b211ec3f683dd1ccd1fb62a08d9d0a461fb403d83e31a891fb641787c307c6351429ec03b240111ee1e081d91a5e141c29184d909a63a0c23d88390f7220cc209841101a6180473e853d1b3a0f7c7338e89105e1fb472681bd046a0a1c6ff8cef24be0cc419f8d6b1d6a385a41cd1bd1d120f7c733447b83b235140ec8e8309b2134c23d841310761f0c41c853d0476367241cc1d91a5e134c26c847b0826) (ReplayFast.packedGroup 6 0x357a22ac457089e275c3a08d9b039e25e41b2837f0702134c10184a108aa139c433886f10f250146af4457839e25e41be837f0ba217841ff89be88ab11c423b89c31ad2245a227c955039e25e41b289191396134c3a28203094236744e1894d138e05e435a8457211226ec2c589bf0bc221e4227845523a6122a2c5c37d06fe54ac1d888f10b16103c4e9445782f236744e1820309a6073c4bc836509ce2a7c433813d10a62644245867908ae21dc16385d913a525560e7897906fa0dfc05980bf057223c24a6c3810962286a48cc4bd144123161be837f1aa10ae6a9589be839f36f46da89db039e0ae44e98407137e142c28c837d06fe257c1ae85cf0b72455c1f9915c839f36f46da89db0572274c3a18407137e175c26c893d0a1614641bf83811092271c0bc86b5093e257c2e785b926e6231445d87a907d2025448c938b1396073c0fe8877122e366c08d89d685730ae46b54949929225344aa4dbd9b7636f44e58407137e370e2e5840913a536f697e8d6a9b770dfc6dbc4c907c936d66b582b91ad636d428c850b0b9e0dfc05493529b6b35ac1bf80a9099e0f9a6d9c37d070211a26d3c37f0702269442489ea9b4316e49fe4a29870204cc220494d929a28a2510c3811437197c21f494d893a28824a4c949093e128450d4949929a126c4a44d9d8cee517a6cdc37d070219b433589912462270a6b5c2b71ad535ee16682f89ad723c420389bf081a274a6b4c37d0702051423444078be6101a6afc9a10d6a21244e3440786fa0dfc06884069aaf079c0ef81c29aab4594870828720cd35462f483fe9a974c4caa5470b81a21c2a3f9c2cd0589060e0c1812103850c561048a7d0fe60c520d2c1a50601205e40b84149a8b12dc1ed408f811e0f6a458c4a11162511c403459f8b3e168439e4bc18e4218e2531ca6317822f3a6a1c6772a4134ee39987250d550f6606583d89a6f532ca6e90730a4a41c2697c6490caa1482694d07f0d22420a692d2cd15a534862d6834e9a3b186c1654d198a52153c74c4d15a0ba1a3c83043d987b21f32687c40b164520e606388389a1b19dc2354ce7a4fa0eca666d2390c091c7630d871c99974a1c08a4cc78d0651322e0c5c11bc132f61cb84a2970345245c08fa499771b3c1a94cb982c65142659c051284532be04885af04fd32b628885090b2532ae24f938a991f09ec065943e991b137c9934c678c620b8262ec177066d1ef630c80ed0f7910be0c6842f0921316e6ad8b3e986f0d8c09c87ac983f079c1a74bdd8e8e05e424f8d8c97b71f543ee4bbf8e9653ea5cfc6cb29892e46028951097030a2486c4b63899e55e25adc27b01165402594c6790d552c7e103933c8c4b03d43124b1d8a5608d2562c57d0b0e1482561c03d071602769a6809c941b0f9cab083ee912f145428685928fd32d8c61b47c98a6e14ac89447318a5253b2394c50f0a0e164a34ac22d2ab10b1e2c694a2858b19e419042c3859e0c72111c74d0276473cab441e39f0e43b483982851f71001616380050446366c398872903c607ac1b4836b0586392c6a18daf036e34ec1628dfd050e099c7408b5b141a379c73a849509de2f6c24e8bdc858f0b1c6868e2b03e2078c1b48e6f02e2058c56142c7858e38546d981f4858f3a4c1b483671b9639ac1bd82231b3601ac01d8e6503ea03b4a168d0c800b00141b382c5173e07c40f18e2b064e501c56242c583ea0b0c0358db31c290016111836706d22e44161806b1b5e001470a42c38446366c04a828b287250847404005800a392c1118d9b05e63a1ca2c8da4800b392c16180051c290b0e1b383691b960b9473580ed1ad100161118d9b000a03ac6b482f31d0e14d46d08896844707d41118e1504c239ec6868e2b0a9e0144182824d0f921fa416182c5058e03ac30d8d6905ea3a1a161c1f504c239ec2a782231c2a38ac1828d0d00a209343e487e90586392c17886951d0d0b0e0fa82611cf6088c70a8e2b058603ac6b482f51d0e1a44293871c844738ac0fa836706d2372c03582e91cd639946b4837b01da00e4686822300a2057495547678a621d9c11d4a138a9e15ba507d1af049128361f08d42915b081c1058a448e3b153c182857110fe46bc3f2824d00160b22388cd21115a106c73c8de1102a46cc40e877f102646bc40f85290e2236dc1bc80330e3a51140388aab2afe38f2502c117171a01c2456c71104c236da3c2c785022d218e2068bbe90a336f421f47ed81b2479a3c4d34f11491c7626f84e100a2014c6ab471b914a20743c491fa8e2f4ac4a0a4711a84e39e232dc5390c1a173a325c04300823f22268c4a1040647ba257c6e10e2a181224bc189042a12bc0e143fd8cb6192c29043d786d617c439e41d18ab20e9a03dc3fd092e12f426c83d709aa0ff462e807b0c761c5c0e887112af613a458f875d0ebe1d6465c8cb710a232ea24bc3fd0e3a125c10c842707fa12b41eb807b0c761c5c26c81d10e22135c62d8cb3163a12a427488630ebe0cb438d8cae895b1d6425684e8892f1c740ee84a909261c8427443fd87ae01ec26c84d709a632b43f68a0f07fa0e7c1ce8b2909b213542698cb5140a280c36484d7195a13445908653092d13462138a0514061344249843d02dd13460c8811f2489125e26984d91406281429084d7195a135465a842723b630642b386c90c76)) (q (ReplayFast.packedGroup 6 0x1b544f84cd7845a08ac84990e519ae17dc15e80d325f23c2266bc22d21ca14c41159093130e25ec2c790e3000e436a65ec0a9098e23a42078984983f02546164a2982660bda510c49f107d286e2b38262942f1d0c2dc86e093fb1d0c6d049fb897a110a4ddc193137527e697e89850eae261c204936312fd27c64c58665045e08a417c49eb845e08b41ab92728f0325d449a80d313d6262c6f9880d100a1ea43fb927500721e024f5c09512ea24d497e8985270e498c40287f713e227e44c385cb13d6255a4fcc40912fe25ec10b890d08e626040958cbc93d725d449a8177045227ac14284c9210d27ae11690f713d60cf24f8c177045208b44ab828905160cf481989eb8d7e12dc4c1478184021adc98c931105121e0204fc201233e20143fb880d0f5205dc06992fd13161adc98c89e51b1a4c4493a82891bbe01e401c809e93cb086c24c84ea93c317b415946e9842a4a52373c6e90e1a1b9a4edc2670bb24a5c30249d783fa4f7425087ff26b621bc0b084e693a737643e5434f869e0d2c2d68826939b15bc1c187cf89f61f3a4e5cca316ee127c64b49c78e8e34f41b749c3939a27b2468c03711a126fe101820103fe29e24ddc22f045a1b441a949a5840207fc47749a189421b924c9c1d723c1264682c913b050e43424beccd71e5525e676b8ee092ab1cb438249498eb60af249ec591192524763ae94aa92370d7c0bc8d92923319e419144e78e8a139a43ac0b325de38e222bc03708ad1ce635986b110e9147639587048a33072c8d04513840e2442285d0f120fa0a1c8c244078e8a49e4919937287031324223437f8eb24a7a1bec74b123d0ae6121869c82830d540a041cf897a0f9a00cc01906fa0dfc1c082b9039e48c4a2f84691b3a35a4391872b03be13bc247843f0882246433282f312921ce488c41cf839e0e0415c812d0881073e15c891b039e1464289850b0a3a24741bf8381087e11045108a1705ea0bcc176832d221e444c87e9119209e101c88a491b8572288448d84752a7227ea48dd5391235246651482b992322554a9c82b9127a11cc48d495f8b1a098a15cc4bd123254e415c950e92330df41c0846903be517c39191c9076635a46ce891912352556a9c89e4929b11fc42583849283164435442b987020ae249ec4bd06fa0ecc4f8491993e211dc4fd48f98f4a201c9c342b98cbe0ae2478d32d2aa923661af9089101a37ca462d06121b20a147d24867840205e40cf483f8d6a1d1c37148258dfe196a3d6d38f27b9162e04c8d8c883b0a2c8324407808614dc7228b86879319e418f42c7aa56248215cc12d0889003e007882f07910166a12900c805700d4298947a804f1d14727402187e21f4200cc2c7284e0b1c203830300b20dfc00c913320f2098412e9181122e42e200cc0270056008400c953912c20c0c02c85190702107415c825d10ce154c4d282810b160ba4220458b86fe0e0418f831d0e461cac39981df03de123c27782b313d6073c4f8939112f9154e166831f063a1cac60f42b9aa72009c28c838120f641f415c848305020cc46d3441d86fa0dfc20e907711f2420402983f32a16278420188c50f59107601b826104ba548c2a987cb083a42ec47890b68aa7209440d88a51bc213cc704917c883b512ca93937680b30df47a194271df2098412e8f471e0614a42a68059049a20fc3e54407858e54e44c984071e4a1074a138ef8883b097478183051e2e0ba41759266880f54e4163899311b21474015837d06fe0e0401b84071232097ca91942720f241ec83b902520b2154c182904705c20cc46d3848320fa23e4840852f0b322294409881f0b16107247cc37d20ee0dfc83c83e31eda0fcc06c89e12a5623e248cd5391326101c163803706fa509c83f907711e314a4a578de0880f0b1c1be826104ba548c2039539004e00ac010801912c200dc1c294e7103a246c3bf806f01a623c417a81330d52250405689fb01320cac7cf48f1870211041f180d91eb5219e1c082f105de1112203c86706fa0974a918261058e101c478491781d23782478c37d2a1645fa203d53913f21eb4203840d13c1219e01380192a720984163837d0bee0aec0e78867015a4c1448d8327227244bc43cc5291bc24d24a38486786fe0fa2163d125039e54e4433906f058e246c0b782ef2299219ea9c8867058f0c9c1968993058e27ea433cf3b06fa45b4029953912364fbc0b7917505e64532163c0270056008400c89610a16146433c93e5058e27f42e789f90b7245ca424c1b701591eb606982bc8b170efc42b44579d8a01c222ac72b0e421a9a227c48324fd0f1e2a992da85730dfc1c0907b20de41e483e8ef92062120c01b8385010216741e341cf889e272c0e782b913b60dfc22a89bf1b8636da22ac37d06fe54aa227c2b913b64bf40e7c1cf057a0ae44ed85cb1b750ae615c89d308aa272c227893d06fe23144df840b11e202a426583e6857311544e5845706fa0dfc20482b888af103c4784455889e24f436a84c51a95113e2c581cf12f20d9422789d71b361d0422b845513961eb4424887b0ff24f5c4af484989aa13644e38d61137d1eb63d681fb08aa38144e547ad8b160e041bf89a11092271c0bc844f13ae1d046cd81cf12f20d9422b84d50e3e11544e589550f5a219c4e1813b0cce245a433c1371b65162e1bf83810d6e) (ReplayFast.packedGroup 6 0x1d0c2dc86e5220e287445d430f845e08b41a58187012a24ec3f189bb138a127c4f2898f03ba05d41a687210d5e001c1b2822b07c613bc88290e1215a272418782970e8a22fa2dfc95b0452143428d822d0b7e2fea3f1c22f000e256c66b826704d608a417c865f045208bc17c82f7136610ec4f2899d13b2001c10f822b14620ca487e904f2136445488782470a6e1f8a66bc9d9045e08ac1169093218a432c182899d079249bc518832d125933364c683c9136122ce35786b50d6e22ca65ed3872aaa240260fc8050fb620341b280b30416187c18881da945f1d1caaa8df311c928a619383291251256e117822912ba25cc3a38a29126208046f9880d100e1ea444882f705f2042c31d8a2112d226ec4ad86b702ee49d4370819d093216cc04a83ee945308bc1148a28943b0c3c43b42ff845e08a40d186e702160bfa416c82d0fa126162ec8984940f26cc24d89aa93f3135c3358876930b1d0c4c249f18ebe504a1e4c22f04560f224f2c22f045608b41a6834b0e5650424c5d09320460a1c8584989800e08ac116826721252616666937292f724e404c88ec8d5b08bc1158cc70a3e143428d851524de0f244924007800e1ab415a897b130a102c15b8902930f08bc1158137061a0c744ac4985813e0adc50346ad8d5a001c15b8a23056a25ea420c75b108102c69fe930d0161260e012851b07d235141f749818e8e55524bfc757270525ee3568007013e25ec4bac975120125ee3568007013e25de207840d140525d620488fa92af273c3a98a2f135e25bc286851b0b9e08a4116835d129e2fec2508c1e926b04cc0e048a1a7aa22846a4490d921a253c5178bdd143924363a8890d12a6287c0bc8d8c921b16e44988bdd12d123e6114822d12f11bf610589108d5b504c116822b000e1c9467582b28d2b07848e445b781322f72199c1ef056502c647f89bb11d9027e06885f30d29001e04f8935066602c44bb80070b6e26149318499093a260c1f383ef0796172c4bf8409130d16de2618332800f0ccc00384c31309001e003890d066611dc23989891302085e33b93e4800f001c19980b127be26144c382bd0812085c4bf4007866625dc278898509ca4e1c4068803000e132419985cb0eae02c41f5871124d21c0467483bd0d5a1abc362897525ce260a003c3330b9602c400386fd07dd027e199897b0b6e261c05882bd268e027a2dbc333099e02c42e583ee8667262c47c8983137625d435b8333097225dc3a385b7233e201c44880b10266112431d92d90dc123e6199898b11f2126c967898491f3262c4bb87470b6e467c40688030666001c98685b311f20d544ba48f993161ad419980b125ce0ef49a948e989961e060998448866724d44c5800706ba26ec4c1895712ee1d1c0bc849f0b1623a42db930d0b72352a058c5b7000e1e04058833311af26ec1ae40b1802e00943c080ad12ee4bf44c288f9002e00943c080ad25fa261449a80b1012a32044c186c5096e19944fc87008f031e0446b897b898e261246bc0a911d21e04058840b12fe235c207898691af1d5c2f486130b1e25ea3c0c0a911d2001c0de80b10b6e0ccc3c08985081633e44bf4781a62635844c3840d12fd16de4bb820f0402261496789348667262c4c18977012a255c19985b9130e16dc5ee89348b6f260c4bb8747000e06dc0de80a9262623a44c295550936201c44891eb107d0cce4bb8747012a32ac49a80a9261a126c4c29313057902c604a800712ee16cc058898b0e8e0ccc49a835d040226ec6558982866725dc058898b0e8e143428d85cf07c20f8c2d9800701524c4c47489852aaa202440388431122102c4bf85e90f9a0ffc0f7897b072e26041aa897527fa126c272898308b247cc09d890c8163172c4c380b1197a24d2058c9770b96261c00386f50dde0f841f18095004a005c0cb92bd015a203494f87a9130a32044c1949503d204ac3e6809f881225fa003c025002e0ccc49a8007012a02b404f89f0800f25dc19989350402001c4ab85b7057a23a42fb860d0132172c4c58df3101a1e4405845b78f0226142db89f08f8b0a14865478192ee0ccc49a8201000e16cc286851b13ca4bf44c585cf261a4fe425589828b6f25dc9c3880711221d4c1998935000e16cc117822d013e12844d087810d5e0d32199c0070a1a146c19985bf0666131c4c282bb0666261c204930112fd15461428f08816308a41158f671ef63eb42a7852b0ade1f1443f80dd235e02c41254333857a001c30683bb12f5001e114822b19ae41ac8118333057a17dc4bd858f20d21494003906286670ccc114822d12ae02a45fd4333845a08a466b902d20d6166c117903d0456408c6cc895717f602544bb835f11ae009428d8017126a02b477a8051013e262c92c92fd12ea261419987531abe4e1c4c388050b6e17ec2a888769abf08b44ab822917f6005c0128d3d857602b204fc9770e8e2f744c189bb12ea30b404f84a11309335e116895704522fec01280171abe02b46af895711d234f44c38cd7050e25dc1179313130a1d4c9c388071122102c4bf85e912f6163c30987210eae46646f2898b12ea260c24d93fc9abf34f46a5c2bb130d34f64ab8cd7045a08a45fd85f7057a02a42fb82bd12ee1d444ab8287012a24d410092bd100e224469e898b1956260c4dd89750d6e027c4d089849a7b))) (q (q (ReplayFast.packedGroup 6 0xb2290c0190a4127f698586e6924b147c286851b0a2a24924f6c3cb08b127964ee953713d9273e117822b24dd26be143828b1eed268639191c893333d7c144901c932f127467f47b581d6186c3da498da12e0a147bf4989845208b4a84497b83ce1cac1a9496fa7c640824adc4cb07dd255e01e83849293001c4db89ed2722279a3f7c5090fdd009e101802686e3082c1b849378d8a4cd216ec51f05b91b7633d86dc921b1b14a4a47318a6e1cc2456c20f11590b0e0a382c291bf0d5ca8e48d5896238d21ecc5eb07b1231e00c8295000e49ea02ac4d500a922fe1b1921c9073311c22447ef8a22475a3f1c49f25d90b7633e82dc8dbb1444a5c46bb83fa29f22dfc0cf2a5d16ee33994c08a330c9c3f7448d8eae172c8f0850d0a36147c28a858f29d111f615d896e88b3031c3e642ff8b960a5e267939284d72bcc514899884d3267c0bb893a848b186ca0741cb800e0a5415e400f845208bc007866505f103c62e582bc801f001c1178229004a087c116801712b61f8c14b8269039609ac056953f08fa0c3c17f845909021d1c517826713121adc4028807218a40b47c287db0fee224401d8ea327ae0cf437088d512860754078817d1b4a0f2c14f824521ba1774007447d8a1a146c4ad822d0452005c01281cb04d602b45fd85cf0c1e504a135c46f039609a414b87e312b6001c22c8267057609aa22cc939094226b217fc93b09422722135c1cb052e1f8c4ad850d0a3608b42e790e50b72255c51141cb8a1a146c0e585cf0576001c4ad826b04ce08b4286851b0396173c989826905fe11641168229000e256c1358267205a146c0e5865b21c614ac28685cf262616cc11790c50fc61adc4c482690932087c3a38cbd100a201c3fb87d511224e6c19e82910dc203c40be8095007636948cd9201048a4a3c3dc88dd0ec511664ad800704d6099c286851b0396173c98985b30fc609a424c834b0e8e32f440387d5052202548e1434b939223bc20589bc8397001c14a822d12b608a45fd80a904d6099c15e931304d2072c17fc34b1391072e003895b04d6099c116829504522fec05490e5057a4c4c3f182690dba16d404a822f218a1adc4c48cbd101a20143c887db0fee3a8c9cd833d03aa072c078817d05fe0d2e27290de85ff08b4114902d043e286446f8901140603741e5803500a2003c86e426b852e267c3f182690932143428d826b0b9e4c4c4d68373140e20240c4884327e223b417f919b251e102c4d342ff893208bc11583e10816124424a84e5134e109c395872d251e0ffc4d481ef08b20c9409e898c84d7256c003829704d2126414a8229045a2fec05488ed057a4c4c4d68a07081633e44d34269852e1f8c4ad8007052a08a411682ff0696267c13485b30b7254fc4d79313015226b447692630816269c4d1858f132647844d4894908e226c2134c00712b61234134826b052e0d2c4cf82ff0fc608a4286851b08fa419c8b282850b9e3eac98983e1015226b48a7915911da102c38b447d898a11f2246c2970696267c17f87e30a1a146c11690e121ca173c989847d897226b44d5820f26190d2e17f895b000e08a4286851b045a099c4c4902d21c20d2c87285cf0bee436c32d853721c6153ca509414869708b4114800712b6099c816822f218a065c3f1953f0b7606e47f380eb08f90bfe14b87e312b6001c1148025045a005c17f893b1272099c35b81cd129e0d2c69e953e86971adc3a393fd0a324c4217fc34b052e1f8c4ad800705fe267c133817727ae1ffc3fe87f70f521f7c45d8e3913fa23bc4e792a70b7d0bfe1a587e312b6001c1148df3100a201c3ed87f70faa4f5c24682ff050e12c483342ff92b6001c3f18df3100a201c3fb93d7112220343d48201052e1aec4bd82fe8d771f8c9888715052e08a4286851b0576173c4d78bdf0ace3b42246c34b052e256c003850d0a3608b48708ea3134e123487282910b9e4a9c4bd448d852e1f8c4ad8229004a08b400b85b92a7e26bc05683df10710d2e4ad87e3052e0d2c003893b128e24e435a8267273605fc0e687ff0ffa1fdc4a788030fbe20142468ea3145e0ef441c894286970a5c3f1895b000e08a4116834b138a26ac3a382670d7630b4145902c86970a5c3f1895b000e1ad40bc834b133e099c9eb87ff0ffa1fdc3d488030fbe22ec71c848d13fa23bc1de89cf107216fe75189bc869705e43f1895b045208b43a38201117e363214bc7e312b608bc114822d13760d2c4f28187052e16fc4cb89370402127c5ee88bf9dde4c322dfc8bf045e08b41a687210696061c4dd87e30b7e126494f830f9342128418745bf845e08b41a581870b7e025445f82970fc61d1c0ba834d0d5e26ec6c688c705762432463c74726221b941078207118e252c484880f02360dbc19489508b7f16fc45fc95b052e1f8c3a3822f045a0d2c0ee834d0e421abc0c389bb0452009400b80ad145e54fc40388910dca126427788bf1343251c24d894a917f1b944d0830f893e286214bc22f045a0d2c0ba818713ca26ec3f1895b000e0d94012822b002e27144c7893b09aa127c14b88ef015a269404c88751ef60c347ca4297845e08b41a5818712761f8c4dd89c5093e13544f2898f069a1abc4ad8229045616fc187898b0fc6256c116829721ca16e415d89ce852f001c3f1895b06ca08bc14b82bb139e) (ReplayFast.packedGroup 6 0x67c0858902827b23bc0e9813d12024c4c6b088e517ba23fa09ec8f511ce001c4778373100e1f54406886f03a6003c2c78c93120a539c47186bb08ee239493183550996126c47688ff04ce0f2c9878290812f1b540e9800f03961a5404b813d06ba26ec187413d801e0d542f493070932007c28a813d069511463e681e903c224d20c4c427075904f61e581890922109c1d683fe812f072c34a81d3027a025c4dd84b907963794357845b08a2257222dc22f0452082c3a3919f2622201c2d9889107d61b8c26c88fa88a3001c114822d133e099c819942721d1025e2f480070166003c1b2809712ba177c45989c9138a0d54269899f02fe4c243ff886f1006076c273938524da0ef422889b707fe0e5c4e04097801e116c4b488dd14320d5493189ab13ce025c0eb875b260a249222dc20b0e8e003c8cf8807112220143fb880d0bd2001c05983650a3e143428d822b0a2a1354986883f0b660d541a5858f1082116c9cd817f240a25b44b881db130e498c349868f2145116e4d689b124c611c44c989a8869700a400f8025002e25844a489a2827b1a540e985e90daa003c1ae834b137604f449d894b128e4c3493185b3127e163c420899312a211c44a2413d801e1b541ae89bb045e08b409e870d0d5e22cc35a835312d205d42c5413d801e1b541ae89bb0696001c1b2845b013201ec3ee89c9138a1d1495681791b7a1ab44e188750b66263c2c7813d132627023eec09913760d2c117822d0e8e4c445ee858b0b6605d41a989e70e424bfa22dc00f0daa0d744dd834b000e02cc28f8029003e1434012851b0a2a005c4ae896912da4c4493185b311b2258422d89668d2b17dc0e983f1004a005c9898d61015a1a544ae893112d2082c3a3919f17ba127c35a880d100e4c44401889125a646d43ee46958ebe358498985e911b624ec4e28179093e38e43d1885325a60ef434a87cc91b7003c36a835d045e08a4116820b0e8e467c40688070f52224446d8947013223e42c581a30216240c0ba86af06a5240e37188fb8c760bf247cc75f11f1236e105875f11b64c3447cc49909d1236e2d991e10b1e23e406c8bdd127d21263b787c124451f76a3391b123e1177e10692cf1391177633b86a68b6f0a2484644d9801e009400b8848896b12f422444ad88ea4bda22dc58f13250d2e10681ff12950c9610892c9024e490a188c49f1b6d074e0e58007062202cc0078025002e074c4f5835b015a0c944a189bd134e25940ff8099270216cc4c143258eae0c44205845b095a0c94a09834a864b0c44205820b064912b63ab94131359116e3ab941312d50c96003832504ce1c3475187dd0ff24c249cd8177128e12b44a541d38622003c26c835503a6282c4ec89b312e6102c1058325144e1cfc8fa41d3800e0c4405985b7137a269c4b286b71302099c404880510861f6c3fb829f26124e6c38c81d31402374c50184b90bba1c843ad8da31412106425a89ff08e2116a2eec31113ba25944de88db012f001c13380b3130220143ed829f0bba177c2e887f70672201c44887d50d6e1d1c105821f0b1e184c2d99381051e1b8404b8535263e50ca2dbd3130622102c1a5896b135a082c3a3832489b30c4426c8943081627c44a544d986221364505840b13e2289a26cc31109b2102c2db89bb11f6203451789f1069523ee0ff87a911f625744e28099093e4aa247dc91b01322f744f88a188b6f0d7400744d98622003c1ae89bb12ca250c50589bd0b6e2802188c95911de136448388fb0622240c4ba820f262624024bac8e711de1d1c007832506aa23b24acc8ef09b2241c47d800f000e23944d288e706ba26ec51788ff100a127c5ee89772619136647d83111206009428d8757098624042e584c907ca0f6c4dd893711da195c482874b0696083c4738325800e099c6a6919e862325d419288fb0622130c4834311800e17643a1822f045a4b3ca098e0511ca1c840ee831106a623b2192c0070bb201ec20684c314161d0c4de9555100a130c505832519922822192c22f045608b4a098e050e461c840ee81df064a0d4c4ca9477134d0c460bb8007017e1364117822b134a23bc8cf880d100a383c3ed9405026e0a843348311064a23aa48dc00f06ba26ec00380b306ca143428d8969126225cc4b2895d09aa1ad40bc81ff1be617843a3891b100a04dc43b8669183e36644ac49778fb60a24751497592ee25d26e1c5390b9d360e0308d829b7b127caa44dbb819e00b2259c42726f212cc8e64db782f249b442a93a28003000400581168ef3010c3bc8dee884b03b421249c3927e26dc4e18d8c9b6b12a427781df26f115d605180e28ae715d42798572914f00cc453455b8ab6557a6d9d1bf2759369e12f82b29a5f10c43168108803300646974ac580322b121fec01907f91b2600c86c8878300641e04185803206126d2c01929bd15ee00c857a8aef00642bb4da1803255b23cfc0190f3d367600c92f49b370064a704d9980324ee26c9c0192711304e00c8c12897f006425f4d87803254526b5c0192a35359e00c8d669ad300646c34d5f80324fda6a5c0192535351600c93cc827f006409f411f8032047a69ec01926dd33ae00c920699af00649264c47803249c2616c01923392bce00c922e94fb006490c4a298032483a511c0192351287600c91a6940f00648d5402d8032)) (q (ReplayFast.packedGroup 6 0x2bbc0b6841b043e38b470885292501087e085838f05922bbc019816d0836087c3bd877f0f2e207414d84b981d6045a10fc03300e2351c10f42c982da0b2471982691cd90e3e0858419093211021a5c34b008200dc67a434b9ada00cc688430f94ce0b9c1c7430d94ce03b472941719b5a51bc6ac416d82e20d2c2b6816d09b2012c269830d0876098418785df0c4a010ca0a88130fca12e468d8d030b6a28ca25cd423097118967398d1102c600d403845df8eee1dfc3f2881d282a34ac70c8e6d0b6b0c14312430d869605c41868261061f36c46cf8d530bfe33ea186c16d09b2012c0b88231061a0c3c739946d1a21134e24c84df09ba134a2b6c34b02e2126426f84dd02d6039400e84d91cc635bc26a8e8e89b3137c270833689ab058405ec04101790e360b0838882e305c41a5c38d02db0ecc0b6417182e2126426f84dd06963844269d4b105da10fa1a5ce2d1c5e0d2c68384d31c6200dc1c28813107a05c45c38e330876392418782611b29134e9e483e11bf2390c1308dc51b2905c624c84df09ba13840b5801d02e238bc19bc559075d05c67168d63102220743bf804103da07dc0f981e50c420414a288d0682db134c0b684d50e6a0cdc9f28170866f136c26e8337024e2c4c58a849b163505c60f984db09be07940b893b489ab1cd439384db09be054c26a416d8e6a1c9c26f84db09a607940f9816d09ab12349da44d384c212e622d8db0891b197c353445ba84e39ca141c1f703e607940f6828288a3010466544438afe14821a5c49909ba13842ac922d0036283219bc4db09ba272c2b6849d09362df2187c53325f50c366e494271d150c1e29a93688583186430d82c11b590b2624c844285832bbc6c7429b9a06378470c42838c42347c0ae8d7484d3106c48b8002849b14cc55a4247a8fe4c2210fc0511555074e42884488397149c2958dc882fb2bbc70c417b8992195c9344155a1263dec1429022827b183c41d40f59f8a0a1487d40f18b8a172429040ef89ba04ac32c87550d8a1c0439e80dd8b8e17346d040bb8196033c08f40b782ba1ef2058c5330dbe1db491a409b8bb22f7a04bc00f000e025c06e890713d60d6c47788ed11ca239c100817701361ffc40692a12611026e00380b1016e02ec06e800f012e241c1ad88e513d623b40bb88e704ce23bc1008025002e02b4469822f0452087c115822d0f52211407780f101360b0407a88eb198e273c1e488fd11c64f4c48240f181ba025c48388e7000e27ac4768267052a08bc114822d20520af414585cb2191026e10f80dd012e241c00788e706b623941168229045e234c0128017015a23bc100800713d623b41338177016202ec05b80ef01361dbc3f587cb0ec61ee4115813d02aa480427a82c901e23e8c182909681e3037404b8907000e0a54078415581ba025c48388e7000e27ac4768267052a08a411680f1206d04f6114822b045a16cc145901d13120c14141824c81df3d847c0819d021600fc075902f0ec63e3c3dc9222816303740078097120e0d6c47289eb11da05dc473830f000e099c477820106ca08bc115822d01de23ac09e908f1bea02c209ec00706ca08ac116813d060e076a09ec22b045a37341828df681df03740078097120e0d6c47289eb11da05dc473830f11de08040038365045e08ac663831d11fa04dc26b81da81bb001c05981d3001e009400b80dd13d60d6c056817b01de24c449c8267027a555440287db0fee0a7c9cd8715128e4c240ba8dec827b003c1ad87510e9a253c4a8858d0cb21aa2077c0dd01de001c0e98295091a0af2077c00f01ba27ac1ad8025002e02b40bd813d03a603bc0be880d02aa05d40bc8ded135505f6aaa938706da1d344d689b1199a046c193891282ab026400380b306ca1ea43c8819d117a042c03d81db02aa05bc48940ef8132003c06e89eb06b6009400b80ad02f604f400380b306ca08bc114822d04ce05dc9c08f611f0234fc18785310f521e440ed819d117a03bc0aa941a82f704f400380b306ca08bc115822d12ba09a449d899f0132099c1878d3f1f023ddc0ed830d026e0c744c7413d841607fc49d40dd812e037410589d881bb025c0038295001e03744d989bb06aa0af450f895302f225cc04c84d513b2001c0598365027a22f40bd880d0f52076c0ce8c8102aa289c278892c82f708a411595550e9a257c518413d943e254c4b9809913b21e343c787a510163204aaa8a270e9a332451840dd812e25cc00380b303a6099c09e817702fa05fc0bd8953143e27640e580dd0f161e3c3ed880b053e1c3caaa40dd93b2001c13388e10166087c2f48dd3144e4e1c40288070fb61f5414d824727020374146803500a22122123c0950796091a09ec00704ce02cc187807b000e0d94117822b03b604dc09e831d133904f6115822d027a0c1e183830d21210c3e00382670fc21ffc14f8715261104f60038365045e08ac1168337211e1ffc058c1db0616430a04bc097039623bc0e985e90daa003c473813d012a0c3c05888ff13760f2c1ae824789721142058c00f0e8e32f44038891101a1ea4480820f11a6001c1178229045608b435a9391093623b40589263236a1b8c1aa85b505160a2435688e5203a40a447589e3048e1ed2187c8ef0e8e074c1178229262635844728a2f11fe080440688070d6a127c0bc87a91122) (q (ReplayFast.packedGroup 6 0xc2a3c9c5291d311e3e028854f28d51e365f18add065a2fba3c5d4a30d5214fc6d0478581f600b23b7c0e101be072a3adc1790d6a21c239ec1e903de0422380ca290e011ab63568a5c8e6b4d2c17e4727a6d6156a38dc12b03ed09ae13589d5122a0cac4c747118d92123a387cd5b2856316a371cc63064e306a35ec9190646155c2c946ad9762102c5db46958a6a337a319c5a528f1186630c940c8c63028c016417187fa05c2314cc4d081a3152312c12d05f51886535840b181d177e9748a748b831b2424a45b5926e065201cc0390f0a5212248cf6520b6066c7e543d387a612422cfd0331ede0a24843456d850e414a2adcbbb176611c45db45038942126c5ba44f9831e062c01644e1a36615ca26fc4652671137627584e903be4fd226dcd4b01c504a62ec8502823b047409488c689b349842d283e889ab109c35e44d399ae134646382b289730a94657405f80be016c0e544858812291222fc0370e35116e80591571e6a351c3bf881d1c82454a226c52723590d261a481ca884b219491f8dda88471644a49441b811a072a1ebc6b709a10efe33b86aa87270e4c1cac39502c6057c7e543959de605847714393a41a3be2001c0031b050e3e001855a827b000c09e43898006167a1bdc00316b50de60018c6686ef000c1eb4373800655c21a5c0032ab90c3e0019506861b000c319430b800618a2164c00323290b06001957c8537000c6bb426d8006373a126c0030c61087e0018cea8203000c08041f98006496a0fbc00315e507ce00191d083db000c90140f7800603da0f2c0030e79072e00181f882e3368435341058006360c1d5406d800608ac37586f30b8e496c2904057995e4b0a02ac32d0909000e0368d1100da347c08280030e22015c698869302e210e402a405780ae010c03681051a3e000c38884371a364f3c40e879b198a072a0b8c06d1a62346c30c81ec80db05c4082806d00ae058ca138e8b00ae509c29a93ef1456014c695417188b6015a072c00b022101b602b94271ce6000c3888437020a015c01a806d284e39b40728d6d0ef61e5c66240e5996632e4695405780ae000c38880e51ab210f402b8cfb1b6204146e482c10d2651246cf40e580ae33ec6d880030e22042c072843715de07946e440e580ae33ec0828db102c6367c019810b1b5a05c407692850bfe1e4c27a80e5084507b602b8cfb1a22010c126405580ae33ec31d8d1100864f3c40c887d10261f9440e8ce319ea111420c821f0c3602dc1268055286d07966c78d591b3e057c05b416d806a50d208bcc4f08e62bfa082c0571b2a509c716405782da07b40fb805703e607941368e330c42341c019810501da045c3ca877128a2229c02888b884db09b402b8e4900061c440fb81f303ca07b421c8aef1ac638443108e2d020a02de299928080af0984136841b23d20de413687350e4e1a9420d8e9503e6015c0ae8033016e397417183211c4a2bd40758305022e2aac3ca87711a8d02de74a826d0e6a1c9c35284db06f2015c0ae8b0b1676137c59680330836000c38881f30a4e02dc92b8aab04860c8c57a830b0ce2117c423880f06e613245a140578536097402b429b883609b469883790506340c1718d0a8507186c1828e972372396a136c0030e2210dc21e826d1a0e33d46888d1b0536347a136c0030e2210f41a5843703ee07cc0f281ed04da38cc71686211ac60414935426d80061c4421e834b086e09b46b98e6d1d4e0a0c6598d4714b10a0e3bf881d102109b60018711087a0d2c13682c900a217fc6ba828301da2812164c0030e2210f41a5826d09be138418682c905361ddc3bf8d5d103e207493e838b1ade13cc226941c861b0dec00187111aea0a0c74880ed0712014c08b84f909ea13cc29787931d72207c41e876307ba0e4c21283bf1d390b260018711087a09b426f84e10536357493e8cb91add0a6e07684d484db000c388843d1ada39cc66287930f2a20f43b88cb31a560e541758e1884d32e7c290424d9a2247fc698421f89be137468194b11a35074e01a93cf243e05f20e5c43d19e905f601a944282db09841bc40e59b5a11346a940a18d2e3a12036c003087a1c42001c06d014205b4001824304da098a050c16d083647a4036826d093202846ca8e491c5a074c30a824c814301b40b6841b23d209b40e580a10932074c30a857102da01b4136841b0396221c442881b10fa0e0c72d8e8a80db01b40b6888f01ca058414140e582da106c24c8e2d0a52112407292fb1b2903961788e2880db05b4072888f00da136c26e8665025a3b22072c16d00da106c10f852b19be506c3e080e50f320ddc187830c80db05b420d821f0a561264036810b1ca2111c97d817c80db05b4447816d0836087c03687350e4e1a9429584db09ba4bec7458691025a04cc55f8b35093a2cea036c16d0836087c2958e2d1c92010c036881d0f8650ca10fc21f1a22087c0b6826900820de467d4269843e33ec0b6826d093211240b68379083614a41c5881d0f360bac25c82f11c25087e0b6821f06f20a6c6cf803704d10a6e0b6841b0536028401a852b04d20b2402880710efe222474f845a859334ac001805327de3a2a134c16d08360a6c05082691bc217049f5881d0d220b2214dc16d083638b46f0803727d6207414d88b88593388c14dc77f28a1087e085838f0592) (ReplayFast.packedGroup 6 0xe221b9d2bf06e523663aa88d89a7f1d54382494386d2250a01dcd81007608ca69ed49f107134c61fe897493070c044c182fc807700ec01f8f589a5719643844d25a5860d7268fc7330e5a18e46b34d1b995e0fa2688d3c716ed342e2c0954e9a0f14242e74d03881e10346214b8583b20f9a52bcb8514ae102c5c44cfd9ace1012164c74d059133ee33e8cbc99eb112422284a9086933ce4a98ceb82562392256cd2517a901b62e6806c85930cb425642af855e0b2226fc2bb09bd10960208424932b17cc6d34575818215d2111c32d04451fbe3418d928d97145c3f7434d8d960d32366c7491329135610191d887a71b3426a419183220f4a16cc14705b103c667580f0829305246a14ceb8576025a0fcc24303f123c60ff88f08f1300dc3c440e786c6039a458c20311611d9e1458766844711d4111405588ea0152671d4cd1a8933363298cca92e30aec04b897099970bf46e5844487b70fa41ed8cc589620fba47fc8ff04560c7265ed4cd1b3930ae6548b1b065a3162470c32d06522bda35cc6b911c12cf659e8327185532e600c86a6991b040c0e5434d85aa0d3263bd485265247c2633c00f1a95311e28b85ad138607924d1ca0708d525c662389a292bb4ffc57f490b921625c4196895c97870cb45e14c63a24a509482c4c5b95a22f441968ba89237246c0f243178cda0c5a625c2fd06ae0b8260fc55b0e4e1cac48d4c1ba0ca50948a64c15859a4962604c0a912b52fe6090812f0059038e10980a901c52f8677a94251e5d25a63a6836e8bcf1cac4b445e58bca179c1fe4bbfa6da25fa5c5cab506452e1e172831c89f3061427c4b5baa762eea0fcc1f503f12cee5de8ba316962f745da49cb9396140c5be849d19392cd610d80e295e73e9c831828521b5027601e809d12ad2bbea108ae0869f0b341a74aeda2223c7482790d722351f167cc87c5209d2b866cb8d41050a37ea4bbc0bf19f91d163a29236853702a410992152a864b54071829b12ed23f605492d511f92ad66cd954286e70dccaba8520955746e4a04467f8cfe1592234c14908d10e7633f839c94cf43c4aa28fbc94b343347cd828520a128ce14290e6946341a414390e2929706dc4a54a2fa196413c143911c931b26348134a278e46523250fc50f075d28661ae82cd06a528369498e1c94170a1c1458f8c94133bd41438f08940b06ac1a0835c92970b944a544f989f20d72501d3e900dd28065038a23138527fe1cf802c900311dc40045bd8a5e1b7c2de49eb80a6014485449e7a2563e6c14490cc93bb0a2c7bc49d99db23bcc1458f2a93ab0a2c89549c99ee20a2481a49c5a23a0a24865469b85c61b421a4c369029e0d248f243479f460d1c1448fc2868f3d941438f82820b0d1c34d8367071e1a6c1a281049387155c342469b84fa09ec287869a938326ec58c8ae906522bfa4dec63505f126eea348327065a30524d9cb07171631da4d8cb1b15fe2acc5ee8b12935b0c3c67b49ab8b461f3247fc67d064123ee47f88fa935353f41ae46d38b421b4a4d3c08d242d2696011827a934716c42904469885611a24cfc53912c926765708bf517f126563a5874119b9264e29985371f5e4232481c3530d96240a4c7c30b061a11124c4c5392ade553c37a86ef0695261e13a835c93070b341ae4977818234f24bac73319e525ce3418d6a92db1b2c3678ac4924b1564aba41ed86ce07940f6892492d71cdc0f8846c92d316c41e04967824a00b24b0c72b12c1239e473837a92cb0e242e743478b5a0d1a4b0c5b10cf9257e96f8b1692b3372c22346d18da24cba4a9c5cd0b8e19f2286c51b0a1a173a4a8d1cb010e0d5413d494fa852479496b4347868e09f24a5c35306b925261e787cc928b000c1d648fd84260702378c6f111f90b26a2e81e12906143c16441118a5604424a1c67d03c924fe3958343064124ee095835c92730dac0f28683120124d633c858085831d541604931821200b2496c5a1124b1b2c290491b991a19fc29044078936101a489c87118fd0e761ce856491c330244708c76816b0d8c05a8bbe920f082451e41018c7204042148150920b0b7c1a989038d9e1482480c36b071e486a422c8451dd605847a448ff9eb63b4c0b08ede91fb1bdc0f248fb9eb63b6247cc1bd239519f6340867d0a4123d63368aec91df145c17045ab8b560792476c3fd05f923ae0f28353049a1a12473c3450395045e08b8c5291cb1bbc37a81e491c718d436948e186562c1a08ec1e103de04740b44841908220f60b1883c89bf04aca69406180c2137a46ec3890b9e04ac42348bd917a23748b4869322bd2376348869722c5236e5f0832715c5116e22d911c91b3368435248d381322d9a45ed11f22361a3c88b48b98d1e435238ec6910a4e1c72459c8452275223e7f4815d21992046408872b0b012216363881090eb02140564871981a0cac58648658a82349a428d429222121268fb9110908f1ed42e7484582c6057480a48419dce0584798483d82ba401a41dcf1d1896445a18cc24303ea093418c83890a41116e22d9166902f090c0fa81cb14460b22408c6590fd71d543814269801e08fc13447dd8a5e205c45241c383d207840e141b58e561c8435241ad836a06b40e5477782be204490f807289e71ddc2798d648f7b15343c944e1a6661a3c27088148f6b36840fb47958de6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1636044953280bb27c402e858d1925234e4698a7494cb1f346ba80cf0759296e56b8b9d175d28265568327168d279e62c8b1b064e305a44fc747113d26f659e8c789287250c56849bb99162a2c2058ca292872ea41938b96926f52d4564483996a629342058b4c8f9f282479a460b829a182a2c6c58d00b9139e10684e68c6b26f4705460b819e54c226ccdb310ad051e9e08c52820b2a241968a3e80bb4c1c02e84d9020a150430786090576025c2e289c1255e19f44a1831f064618d417482eb028e20e22c1caaf16ba2ac41958b6c820b4c1c26c858313822be415b805d04c2041451383e9063e32bc17189e68b07017413084d9260e270402382bb144e32f44dd85e91d99136602e8261020a17dc26c4579926e249a02ec2630f9e4c1c082860d00ba0adc57c8d1b1f11017630587cf260e0aec2c185791382017404b89bb07fe10140f78323079a19f24ddc3a727824df44b8c32d199628fa1d3c5df18a501769578097074e0eb4766801100ba33ea3e7c7cf04c523e6a8991448f9f041433dcdc7224919861cd83d91825191e52d8a65065a28da308cfa721b60a248a944e19e6a245c85841238246069c001802c89b344e4792909f224a00dc68c446987161f3c3c9439583fe29121bcc03700863bca1b6ccd1225509e6893942720b507b68279427221d04160f681050576025c30685c50f1507b6082860d077607b4082860d077625742d982bb056e098c5ad837905de09e437f92ca84f308c4456836d100e1f541478293276a0e5413c82f10892111424c8427261a325c23b8c9a872b28fc56e809904ce2acc1aa8afa86f3041430682630bee0de427082f510750de678e910f27d6426a13ccca908ee328a082c10504f20de464981eda76a257495781ec84f304146fb810504c609e417a85f705de138213cc10506f22d6c15b954104c60aec11e839504f20bc422488e908d24a0c47c89a888d30fa46578646872b19945df4379820a0eea13ccf1d221e426c41d93ea820b16342c793b512ba4abc08281ed93762ba41948b18820b16342c78b5b276a04141bc85790b06098430882bb012e04cc13c86110c160aec04b836703da37fc395867b12e213641a343798b1a163c9da810508d20aec4ae88ad16b615e42c182610c22182c15b83950cf60de43328c4b06010e5615b82bb012e07b49d98e1086f3025c395873707820de4709866107a60e541aa83ef012a26c21bcc2f706f226cc04a866107a60e541f289b1195e4eaa082c58d0b1e2d6c9da8ccd057615e42c7858304c2184430582b7012e04cc10e810503da09e613c835d1b4a31c213cc9b324be28ba082c125026a184415d80970e561cdc33d8465078225c41a389b3020a0dec13c83a3874600b24b8c1330c160aec6ec8970999b0aec2c6858f12ba22b45ad93b50af2160c13086110c160adc04b8d9d03da33342908e1387a638461ca90f89b3b025c1e0846108821114332866187a6132c1ca89b1147e026455943959b3a509c1ca44e1a23e446c88784e11e39193e32786610a41382e17c9455060107463298429088901761d681d100ba38261e687cc9bff14841e0830d08cd37f68879425209d2b2e2068aca818b031459a4dfbaaee0e9a6fcd425221d37de69d847a9beb078492e4df1873e01926f7c4552acd09de13b82b290d321a426a4901a4fa24044f04ded95a24f445694631814e18c26f5d1b31bcf18042b94ddf84da14826e3c261284e41626c5c67d06450e9e95783a71b16157c19147cba8fa3b0c3e54db79c4e51f245cc5f311712e0618f80610639279e7d491610512437a4e2d06522c20a1c86f48b981a20aca323c9c513ce2e0417782e31b9a36dc6e386471d760a2445c4dd9887a367e6cf93589997102c5874971857618344b8830105f20494099813505c2497c43a835092e325c417e8dd90b620cfc6654dd987be11224b8c2bb026604d467b91cb07aa25c2552c2751549374e33e831e8b6f3dd42db90389b9f14a429791449b9b00dc0208ee49b9314ec34f86a10cb225926e3d10121860a247c94dc58b722d0a6dbcfa11f4a3b647cd8f930d1e53aa4e2c9c51f3136c658b85b9163536b60f482b29b4f03fc1704647a3223cac89586472291368e05380489b3f02241f24647a892186c88046418c8e13d43204d9da4563c7a5c6cb8d0229259e2588a1090db02f440e800b28c11d1609a8966841316e4104874b09421aec9a0874510da1a4438a8a2c9b2b021c6c9c2a92a05363e1e68d839ace1162640c099190135de062948293673e64827828b223925764ae89b29aeb359c1ff4d078a2e341a6aecc5918a6126c628441da2c210747d44cbf9aba2c1a554ccd705652a9646389e0952b2aa454a8aa5081a32fa54ac409081e2a526b9c0ff185935be25e83ee9adb17cca964d658e8232aa581cb0308e22c2a6b1c399079a14826aeca3d08162c026adc40324f9343e242840f1a1d24160c5890499bb06cc0d581ca9987197c474436986d203fc9b849618e662582554caa919ba102c6614c8d81fe00b21ebcbd7095a0f5a07fc0ff191935661e881949aa749841f24b298eba2ca26a6c53f07121bac2e742378a564c8c11b4d47895652722d5cb011612102458345a78b4e16aa6a2cd6709451bb637681b48cab19540fb410781f6041a242ca47090a29026a1c3690cf2) (ReplayFast.packedGroup 6 0x27c45aa4055a9ce2ab402a8725282520e62068b4c80ab2d4c02a8b55057617a441c4e7596aa01565a58409169a2d2473a8b5700aa11e45a74e75927a2d2a739d307169526564ca83ba9ce3539c95c8bc493ab41444ea8f9a9c5b4dd47164e6f859a0a02412c51b104a003a736c3e9195e0d1a5e0c2bb29ce12b45e0877c9cd73d4c7ae82871ea11eb63d68df299731d5406e85c719711576a7382bb0ab9235e29a8537225917d6a7382bb29b20a8c19385f529ce0aeca6c83271821213646b800e8783225c39485392ade0f0442643618e8e1b92123c3610166091a733c5390f6a55ba6dac4a9084e36d4277872b285d399601a94309cc7097402e4e61951202645bd4a53a852294c12d4e5d9772297472dc40f176d394e0ee8494931f263c67a4b8d80662e32385c3a10e15154676d85511de90fb692883ec974b2e942048baa9ca3003c14d4ce593d651925e0c47724ed16b63918bc0835316b413f412184260714090812f03511fae0078ce5036a03743f54e4f8e62392472794272046014477a4e4f9c925194a138ef49c9339248314e4d810e2a9a725d54f1a4e24b2633c39f18cd3926853931d1e5d39165bd8c5719362f746544e3798aa2de464c8bdd194d37b671b918a8f1f18043c7405780ae1b4228ccbbb172a2e8c28c8ac896e72dec5b9847515651706486954f0b81319e50395288efb539c15d8dec8c5f11842af862f0d0915c63be8570835306ec63381a89c871c4c34c4d21a90634841bd4e41871e0eb24c9c0511e39209e15d8729056a209a0b9c99302e538f632c85cd1a7d345e1f08d170f9938ee15a8dc690571dc44154e39a1a6416c14391409c6f421414390f48cbb52ec32e8d66925b003c4964e359e023cdc78e871d1e2538a64bc918903c5389617389029a7f003c5148d3e9ba33cfc1438f0a9a9b3c3444e8f449a07388c693417b82f64f9250fc27b04fa006c50f4c49a5ae0acc45c95168edb14cc3b64c478e561c846a64b078d2e461a505d2d704c523be19f88ef28f1272629a88cc920f3c3c4e48a0b1e1d129e0cd84a6915b22b44834a79915a2c1c1028a78872b07f41ca4c2d850e3e42583c8ad120e2c1a60fc28721b523d633588f4934708fc9df442b804610ac4d14c158a520e0a590c3971ae929de53b9303081e2c82483c20d120d2cf62648448944b28945584aeb95d62c020fcc1f904b52afe6818c48956f06144984a5f95762adc55f4995866e0eca39ec2b30e7a13423c5c60d0f1524161cc8cfc8dc7297c371470b8e6e530a02dc70b00b517be0148904836317bc0d843bf8eba0efa13bc0c904ed0abe0f482ae8b5303444ca42b18b520ac23c2c22f0f0927d604b82bb13e911f623e8096939b307c5ad410183de040246ec2bb11b923ae1b388ea920314a44e645e78e66179a40bc5a9188d1c9e3938b5a8eb7127c3ad45d38456205a18cc22f063103be25b80ee88c70d5c60a41518ba617543db40fb9c3e0be4180890101f610fc47481351ba218dc71283e7119e0af4463815103be087427487230e42471c6164151a4be2cf40a884630765054609a887502a238a4396939e9c4b18dc04b85a3077636ee29c8442980b17cc5f3ca571291190643e864094c74b0c3629367296d240670f890094c322f45494901897a0f7415e8403012e0eec1d9857f0992097c29c8d070ec2196caa394d31a4e240471289e11b76382a199c2d10cfa0c8c66b833294bf0cb460248db91b62f9a52bc39b15bd218e5318a5f10c629820a8c8cf024a054459e4a5592aa534a33fca5714aa103c52b867f14a9134e16a84d29c671ae451c840f0e1d38c68e381ef273d38be12784d09c5b364c0f24e2b8b46370a714c3e1002a54f2713c4c5038d38968f28319255d388e2d292592629119623281ca9c3f09841dd4e198486098a70bc24f057938567cd94271ec90ac615894829c27093c957444d8d22113239bc7230e6d384612a814b0b7d24b649683509bff050c6ccc67d1b3137de8a191370d1e44fa6ecc25f255d095e2bf825704c5371e1da942904c536ee0f4931a9a7b486c93e82b2999b1f3420085ef075931e65bb8b7308e62aca625cc7917ef359c3e64b7194a22de42068b7080b70ffc200805b29fd0c4620c831097eb1c8c9d34ae3aaee100c6664107820e34f2398cc4b0e6241d4293907095bf31e42024949805a31e44a44a7794ee29ea07ec43f01fa10d20d7c79b0229048e0d78122933b26745fa8adf15c52fd64ce8bf517ed29de53b8a789b671bac379834a81fb03f42244b8d971a01c2622c40f0816311256fc47108ee2b7a6d2c1e127b5356e6ad83b480b301647e84d9d806e01047714ccda5ae476ca1441bf83d207840df4a778812103c53b4ccb994e328c2048c8a98bf334c65a840d15352c862068c5e890b1214590840d167131e60658dba94a7016c20249558e4a255228ec7230a3919fe2048a5283630e8433f41a9836206a40e54c4b8e6214d4295917897fb53dc22e4bbf8e462efa269c2d309a52efe395873312350f1e8df83c6929b13944a64a5594ae29542068b828e6f1cac399873712352ebe5bb840b16e12e7602080371dcd1c0e514870296db0d7417286d0817702ec972441b8116106a5a3c11d05650cee19d800480bb539c02e4b3d861e4d62574c32b17f90d061a0831c955f0eb44a2801b0329)) (q (ReplayFast.packedGroup 6 0x13403e8762817319b41b1813901d6089c02083750ff61ffc3fc87f1115e076c43d8bad27da02e42a485f90b2e0a642f14abf988a2afa61bcc37116a4fb260fc20109ed2f6e0328c128edb1db46ed4b49983e418a45bc8b7187d27267518bdb05210a862ec82a0858338f4695406980d20b02386c70d1c85264e78e904f1326272488f4a79879230ea532c0251691298e29c83ba83d707a40f549cf806e32ca4d6c9cf1bfd22b600f89ac843f0cec10f41a983524bc21caca7909c622b2101c203072909de2f6827680db0aec03641f1a9ce3002080c1f10201295e1b58d72866708bc19944698a4a11a24b5cd6714c9134e11784d282470114091420988ee08221b9c96b06e526b60088a56896f12dc5314857867626b2381c00f0e0516ae2d58cbe878f0f1c42b4c3d9eca50947cd4c3b8cf235aa4d3c6b51505110e2c48442916f30ec2048c3c8a871d243a18ca884ff07f40ff8201147901b623785a500da034c2a1827f0a0a14e42a08e4f290e0a9445b801b1af6096a13fc5a51a4e0ad426f8caf08b209fc264808d121a249a2a1c5a51aee269c03694e7056a09fc98a8caf28f2006ca5288651b86349caa783bb04c61aa412d91e5199a4ed42a18d0392420a8c19694d88f2b55aca92406d87ee14fc2d2822d00da196ca1086eb0de609b4290862d056a388a036cdb10a7e349ca10879500da0fdc15a826305d6340a6d8c53f09bd367e4098c149acb1734514891a9a3f37ec6ea402b8c0200aa58acb15147e103c58b4ca199421d2c3a68c52994332843a98c569a2b314c2078c5497432ea45e987ad1741070e1438fec837f070c1f181be99b3132c0e14cd38a7e173a663c40d19a532369248d3b0b611e26294878896a3404c6468eed04c2097480d8b511fc5323680994271fb1008601095768f13519400487889893058c73247678a5618048e2876696a3245c7ff4927924e021c1f34a6183d207840e046dd9cc2391218cd1e506324aba1d4d2d711720ea46244625a8ae4b5c18f45bb82660bbc17a82e90c4a08fc9ac808901060054022887514c212f421f85bb098621d4a7784bd13e2323412e82bd09ae22e490586dd16a1323607d83e496a327c425e80fd1a0e0f922ddc45527c216ec24a86770869298617a8a6104c21aa2530ce6314c204cc17782f5047e233c00a8097008a323452a894916a1323653081331b3d301e93e831e96a304cc17782f505d218949ac808914c20f9407d940094c304cc17782f505d208fc9ac843907c60224a77809716a2301c12e805d04c22982603cd1f1d991cee39d8b36977f052c18e41b983721c225acc59b00ee09ba5a8c97508aa1aa42d88da10c722b1219dc09500d600145df8b5906760984a3a80d303ea2d446038d2d122e3b2a603c1f50a66301c680871d1a45301e72f81f496a32d440fa4bbf83ea090c02e4b5985ea0cea5abc07f28e90cee04a833a933f38640fa473b99b20cac61244f589fa13d474f41d78a7e075c6d946078e761c943998607133d2d56a7382bb1b622b22158c3ff056210025a9c2a504c507ae0f381eb11cd119623281e49327264c84d43fb87f60eea5a8ce3f17223412534c7c51bf90fee13083fb0dea003c2e3853909920ecc21f85591b7652cc534451f876610fc23080fc87f70ecc28f809507f6171c29c84c90ab22cf421f8a290a4204ac382830d05de0cea28fc3fb0b8e14e42649215076610fc2ac852102560c321fdc25f0a3e132428a8007001e0a545a883e7242a132415d83b3087e0fec47285910c5d2d46007822904be147c2648095076610fc0958591067618bc472451f89922d44117851f198e2d4c0f3954307c2243407e4b53845e0c725a8c5c70a722ad46c54b4fa1620a2c7bd4b4d8c0241724edd12b0c0244a24e8c22f288202446464895a0a22744866468d80f616e43a485d90d6e225434689da96970b9418f48bb949a09cc16687330e5a535a44ac6b70e92501444a88bb0c0a1a4437045aba9ce0aec2d54b498a42335c13b4b4598b231446b28b66955b4b5c9ce8a5288cf2efc2334aa9a97a156a526c023002609cc2684641a3be190440c48838a6a00d49004415910610524ffc0d92b0124ce499904d284e442a3c7c0d90f1d21b6019886d070924ce8818f1b04c2443412e9099122e442a228c15f08a124be3ab8612923b003c3aa857d0b0e1c0a447d499085710ac4ff48398e9a1a622b6d0cf0ada44c232ac253056518a612882bc8b87425414390b48b1f0af4289c2ab04c5135e11482bd04ba2aa2243cd150d2e1a4c8454335911e3c2a097c12f0091075e3ab853b0dd6170c30387951bbd060612181f5045619520b3d2b3051d03ce3148a7480ab0154a738aac80ff097c02e405580aa2d4c7398e7480d31b043618ac51269019e10384750cd60cb430b4055969611bc52680550b1e16440338b5680ab015410280690ebe4cdc30984c3093212a45a485b316b24c345a84069923a019e2898b55168a075c5a78933125e2d2419687490cd611d42ec80b3040a0d9409d84d7180e48ec404880d100a1e7442181db10ee059c9e9807f090e03cc19a806700d20602289c1d7169e2d245a58839123a1d3415b8b550a2628264048843115e11749f39568923b33245ab483996962d240a9832d14122d5c33c891c83af2d345a5941308de075c41c8a4c969b) (ReplayFast.packedGroup 6 0xf4438842a7a2e2509483e429780fe0d2a0e3c3d507d507165d78a50827b0d6c14b40e3854e09ea047c6f90df607148cd86eb011e04f407182bd0dd61bcc04781e50df6003c6af41c58dd61bcc04781e5027a1bec00780a91abe0af2047c08f0df21bec575919b0b96189c399800f0a7e1bac32b84c70b8e254c2fc87371386101425d408f8df21bec57581c70c4e1ccc00786eb042607142e385f90946023c1f34aeb81520f842e586270e661bec007853f0dd6195c26385c712a617e439b83ff138612ee1d89400838f1bec37c84bb1bc610ec1f081c695c3128c4e64ad1852a001c66b474f855253e203dc74f160611cc23b8c6c809b01ec026424780f6091a073c07b01cd2abe03d940494fb01ec9ab47af80f61eba3d8c07b0f61076e03d81da8ee701ec3b9471f80f61c7a43dc07b10f521de03d88768cc719443318d6694e31b1c69c41b9836e06e2356c6ad0576114a394c1b7001e048a0f9cd690a7655bc0f985208bf314fc37985c7071e14822d0cdb50e46168228dcd130a36006439445a18e4217e20f9c5a103e5293e39b93b2944b1d742ee4a158d6e29c2509c0dd0b0115862b08d0a94233c7ca128ef293ff55043b549cda73a0af23d9c3f30f651d6e0ff875a933f1064a9a4997879635423d9d47300a61eca4c7cb4f1ebd20a63a68829183d075e37d800f03ad262615682bc851339ac144828b1f8d195632a82bc8a5b14c429646558be21952296c52d20c1261671882bc92cb17a45084005800a35924a2c0051b4d246e0028d7088cb001423241d7800a075a20dc0050835119e002846691f7001471648e7800a399a090c005024123960028e4091bb00144c748cb800a348245fc00519e521ae0028aae835b00140d64867800a372207fc00501fd216e0028964908f00146234825800a337238dc0050e35169e00285a6902f001447247ff800a33aa3dac005102d1e0e002891a8edf00144734767800a2732378c0050de11d8e00289448e7b00144c4470d800a1ed2371c005108d017e002805e8db7001446e46ab800a1dba077c00501dd000e0028002871f00141c7413d800a04f21bdc00506f50d2e002834a861f0014187430d800a0c32185c005061509b6002826c849b001412641f7800a07da350c00514f907ce00281f281ef001407b41e5800a07920e5c00503951a7e0bc89968bf34de42138fbe8247001409145e38bda34c22cbc0cb17f11656355858702e1122e15f86d087af08648e043898cee4de2158c3ad0a2a00b2138cd6317ed006600285390d421a7c2be8389003225920aad42923b649f201dc00504c2132c1f182b1097a12c421e86f90c1a05bc12f85b30a76159c21b84990c76349c2e7954729a616540f9815500aa122c1c988fb007650943dc8335236e01e4138878304de0f5c5e78bcb130a2f4a1ebc40f07ad122e5688ad3081e28da0aac04902aa0b9c39e82bc82ab53c40aa855101d229a40b0848a8563001441292d5097a01b437c860d07ba14ec21e954f2a8e534c12f81f308b2121c15894f10f8a05542a8816309174fac57944879c4a0d72158c0551c960bdc15f8c1b17822e8211dd39d195e0ac20e9c767264208ea074d0011dce00dc1b0900b246a074c7e68261201209747ee80e91fe9074e1b0900b0a5e074c8048de1102a46cc803836120163fd4300946283a73fd441e825f03a63f721bac375090e0eea1bacee729ce0aec1b0900b090e40243008375162d121e77380d306c2402c12f8fdd00a209849718fcc86c33b9c8008487201214a47fa848b06c220f48c4448b84ba3fd448b8fdc86330c64a144487a002097c1308fdd1f9a14dc773805108ae0dd641e8ff486c33f341ba83611fb90dd6773837501b23d5a1bacfcd282a159c40a91b3102646f429b8b9d0f8e3f9c1ba879328e2151c801806307c240143e883f107760eaa1bacfe707c240141b3c40d0fa10d867738de1173a204c8de91af1a3251f4ac08295081a03647ab83e1271a40143e88fe681db3ec4836828b22d500e624f86b502f2080440688070f52200c448886703424b44245836101da16e401c43418e1a1b8219ec9ed0796524219dc1e706810a0e2438d2920b1059658f816484ff180450941f58dc62bac59240b78a6228aa035c27f149e2892002c33d000a348c36d800506ce34141778cf103ea0bc41718d2d05063402002c6db1cc60014a3a8095242900161b386db1cc651d419e800500d60dd46a78e211c7e0cec1788d791d96057405b437581a60dd21b3c33d06ce165ca108d090bc600140fa89ff0bf203643c48db88db70cf44cf45f9812a2b822cbc005067a398ca3a80d30b2d15c602880370a52153c2b845979a12395c1bacb9103e90d9e2cb83671cc651d468480d303ea2e44002436786ce178c04a85f906ea37022fcc28b1b2d0d9e1b385e39b5e0cec6a04367800a00f42cb836710d637021b5c5291c390d9e2cb800506ce0dac2f185950b3609f442d8d888bc7001401e8eb10b2f0cf472b442580a2034ca85437584622bbc72c433d867a48545ab433d812a0cec1308dae85331d44a7242278d224eea05ccb4922a50136296861b00661db48ef8cc10db61b5c409881d102a1e6c026407d88e22852026c425016e07f43f28eb502ee3a5c30d80eb044e01041ba88cb01720cf42cd87b7009a30dc2a488be809b))) (q (q (ReplayFast.packedGroup 6 0x130c5eb874106222f1ca738ad308ea04ec033832d0c760cac0b2437d8e8e539c56981fd233e201c448880d10061ea40bc849f144254d40cf863b0832042c4fd427184e233f2195c10b09690c4618894e715a50c461958311177211e44314311862211f414d432ba59e0c4602a81fd06562f5c5d5831117320c9c1ff8bcf06fa10021ffc4a107fd0df66f9880d10062f7424f930d25a602541ff85b3077a0fac5e7431186562f5c02a8bab1be62034401814f06222f541c4837c86230cac5eb8055175637cc406886f0d760cb45e785a123b60c445e644018b422f321bed1db133e2f32195c2170656130c5e7432b97aa01541958b9906fa21cc407807517550df623b837d26a22f32195c32b08ee00aa1ffd20909c60ec4a7384ac876324f45dc40cb8196168c1d840cb87fe17ac06583b19b860ec2065c3ff0a121ccc20080cb03de07840f491dd165e1bfc5a8885707cd2d4637f92a3088e52c48174b2f8dfe0d6c1c883e68a13025c2848d69076114262848d0709922952566cb2b165e16e45664ad58a82216a4ffcb3f1b8a2b524acc8690d223d340ae901890d32d440ae8f4e90ab37cc42a92d28ed712c467c4703894221a404c92a482330d4c08c470185ce25622cfc703037a1c022bbc6570ed615dc4ff42598b3e0964143828b1f152f4e28b89c30b4d2f061e783e896632cc41938c20966f30941938b3696c3426c88d8f1d0a4a44724c8c68f0055222e6bf8ce290cf3c7488990cb223620b4888451b8c1a146a28ac14d1be1089e29382268a0b141444543d58c1a219a0fbc013132104f628a81f681c71d445b0408b8116038a047c08f0279010e02183d483d707740f548ad803a22b24b1c2ef05e22d42080c1df020100162e38004920b1bec1fd40118022319a47ec4e31781232e46581ca8c4b0b34312412182423afa445c5111209027e04f8c0490470b3418e442f86ba0d0c17e4189812e50041e5885f067a14141f3842f0e5a379424788cf031110be1e591a312c607a4445433d879623546b389670d92553c1f240ef81de126415d882307964d8c46a89ed067a217c217872d0bd6109c96b88e50022007c62583e51b8615041314823857612642718ccb0942344409988fc81df1b1424c86651046138c5e994e7025627b4a6c82a309ca03bc5ecc32d00552f4e362809728024d8c46a89671c1a359a077c12b13da2794077892097972d3482f43eb897a0faa5dfc5b906812ebe43784d510061ea40fe89e302f24b4c0ac83f503b512ce33b84b2975b02641484af382be0d9a572c979068e057414449cf9db63bd41458f349323008c04384d0923b1994099835b05f5221e2d28e8d04f922068cf92bb16c109667e0828521ed07de282850f04b2374a0f2c6790b0e07da018cae51c0e3bdc0188f6881bb1d5406e81e490e3509c78f46a38d7212ee0fa84090e1d06063aa92d709760604351483f8cb2247440847ed8e8e32c441f46198c321a523d9d333103a1dfc4e7429f8f621f7c14f478f865a21c233dc6eb15e518ce29c8592858315f4160402b80563c920e9c11b280100ae015867b227100ae319913b26621e3c84f825d20b2074c7cf87b3226600ac8688087054a445c13d833f129e44bca2d91bb1c351ece25c899118c518ce2b383bb11023e7c06c80310ace1e3c84f825d20b214ac3f690d109722d4c89987b3222e44bc319894e8fdb1fb47cf48818ace1e3c84f825d20b214ac1dd9125006a1f1c8688de11026207440a881f237a1dfc8d99445225e55dc1f887d107c244ca3c7c78f175e44ec4438881175a449468c8de1081a204c8d791bd28fa1f4414a938d21a12eb6028806f0efe20745d6488780a2221a3c7d13300a21e3c1f088879f3e00c406c806f0efe20741b591248f1f153c443913a8a4b00c4292878e975f153c443ce55110e206c5d6cde1224922ae43b88aa890b343c2424ba180863672020c041007e48822d0c4a90b412e1628785070b2509b691e826c96c31d343a38ce085130a247358fd7050a3fba0e0cbf903812d5e7299316969f1c842774b4984ba2f6a596c8470de60c2c2fc4b25aa9e341c5c24b1f87762c0e23784bd0c1a130c29c85cf1a4e13ac0f0899b857a097c4f04155a4fa11840aa459380fe164a4a9c99b12a52bd67f58fd3050e405a577c07f05792bae05180870106195247acdfb1b0d19c647a8af50ce22cb24d7c9af13190d9e1b38ff68a6f0a2c46643679dca2bac7fd852915de0d9c7aa80d916490d9e5758ffb0a522c0c7fe8ee5114a204c8de91af15de14dc58f83e1164a3f941b38ff8964b097472f8fda963f3b949c687c7052a51f47ed4b038a6e18047fd8aeb84c22baa29bcaeb1dca09847fd80371a3209747ed445f80f214dc142845e95e71bcc0f24aefa84e3f2a575cfcb284e3fda416d45b07e620b44104ae9877655da015c59d050e00aa442c35711092b9601e803700863b52466c0d90a62335446687c10012514a56cc25d063928b68f283af0abe301a4cdcae5065a2ba24a9c99b1871236e0bf82469183304c89e489984aa2efa3c0c4cd0cca1e0217fc35b05fd1be646d8ad917b10d3e9d78355069d12be2dc931086831d0c25788af06821a644618719145912be3a18899118212ba246c7250e661232313d4e705762d8455e832716d512ee395867711c90f5601a92268697) (ReplayFast.packedGroup 6 0x64621d819083372acc58b8b1315fe2c6c100819b0a861f8a0cdc9b116262bfc58d819b0fd9064623384bd0322027c6eb8441124e0984179803b145e37f2233c4db08ce00aa2c6c6c516fd119ea73809f004a197c29d83b3170a4ed401d8467086e17ea26dcdd7013f008c009865f0a7615642c9803b09b62f0404f80a315dd136e32f807f04c200ec00d94e70c76159c19b8dd90b1a0ad423786a30056136c39788fc89b7009401180130e72028c26d81fb0e9e1a6c7368bd08e9f39b45cb474b8cda20a239ccba90e5f028c736458d8cbe01fc00d83371bb200eca73863b0ace0f54015858d1526121453b839508ee13dc336872e8b1b16346b7472f984e30642068a6c8e07008c00982bd09a207dc04883e886d3155c15e89c1027a39bc718408b80b2022ca73865f18b61fa4116807f0a760da46578aef0e221c0c6c1954327791c4603a8409174a2f0c3be4369a9ce197c62d807f00ea0ad41b4408b8e2210f43888059045a01fc32f94e70a761fa412f808b1ba60c7c17b913d0e464ae48fa89870579022ea73865f0fd20164166874f01164944a0987231afe1f344ca8af88e23197ca7387e904be040e27484eb0e4653ca02cc07f0cbe539c29d805902060ad43f4937b15a24e7c4c281e11341040e03f82bd04be016432f94e70fd2242c0818e710e462e2a081c0d304be4ae4391831f05ce040a02cd4e70cbe01fc03a8059056a316c1b4c40f0c8d016602c94e70cbe01fc15e87e91216038412f80df06d2197c29d80a3014e366c0548cfb1ad60b7435588231ab21422381c07f0cbe539c3f480df121614ec20f82711b364ef202cc07f0cbe539c29d80590b52097c15e9543018e1fa448586bd0a3f4ef4138405980fe539c32f8bc510c6197ca73954304be01fc351831d05da1df428f80588dff25e47c48163068d1b5e2f587cc8d87146c579802a8d8303443e646a793d602dc3bc91528d3719b427b467b8ca6354a27bc839114613da326c66b1051188628b850f24c20f7c5fd45fba76a293c1f2872f07dd179e12f85be8bb7218c24287cf107a28ba2cbc1e903c22d3c249404180823f3a2bbc43b05ed146e13084cd90e23bca0d6c825035a1c22256c9750d4e115406e9268833f1e7442188af00cf12b4925805300cd043e35a8747040e05e424f885517ba10d4087819e80cf1d1c1af956908ba019c335852728e2153431e887f2366207c3db87391136176c38f448392ba120c23b847d261a325a241cb1b261a2c4a21ac8552a6a120c98640cf819e165c530442b95fe1eb457d43d98a9e3a121e9cb6716fa4c345ba433d8c423042128c189139507ce36186c1158a06d20c0c4c70cae1d540f99401099e29c415e85850be64e74129825104be06020f9c097099a172c2bb41d78bf61b5c38f406f8d360d7201dc07f003200442bf80970076075c1f081f300de334c6838607067a04ccab180a519b2380422087cd07a610d400e899487a70ecc230842a867b0064008857f03ae01bc58f859100fe539c6838cd307c2025404b803b0b6614ec31d801507b210ec19e816b1642146a19ec8cf012e0cf41e9899487b30064008857f03ae01bc58f859100fe539c29d8cd307c2025404b803b0b6618ec388844126b20f6428d406f812e01ba28dca95090a2a4c33f8741040632ac9a08c5e83e7006403f86fb19a614ec17988470076110458f80110c0e01fc693859107661d844cd82bd10b624e431741d7803201fc01d8011012e1994592401980fe00640eb954f0c6619340f941d78a36003a00cc07f03ae1bec00780188a3f00ac0ae8393284e3cea284c5e712c2270a283c1ff09aa484c38144e78936139a087c10f236a31da256c20717fa13da23ecca308ee2f6462c44798a0e145c2d18d7487f72c746c093fb201d0f5651c870f081a07d21b0c41d19de27121a5c5b7051630b208cc8411075004600883ba8137509c779406f8b8e193a031c46f0ec10046008866500c6004426489050a39018e008812b0cf60fea008c2bb0a72164404d846f00c60b9caa7806f0146029c0548d070a1a01b4243876109f2216c44c825f0022270a04dc06f163e0aec29c85910152018c1f18e2b1a0e0d743b092c30a3e216a037c06300de2504031806f25aa181c15d85391b860aecaa3850d2a9e01b414d846f06ba28643b08cbb11d6216c172844508c20eca037d2d5057614e4aa3850d00da0b9c14d811880c70aec715806300de00ec1f3406f8a7201b415d954f00c64b5449695430242341c2b394e701a616cc58f8941056a097c1308c011c16376404d40638ace0f8c05480a7014601bc130830105f21e1499f82bb29ce034c2d9894107660ad4031839f1802026e0818ccf00f6026c4ce4103a156453483295811e6101be13082bb07aa0f8c99f80a3014e341c2868dc31c5614e412f876110b628043558103005a00444e1831d059a0aec28680a3014e00b402580a907c6553c03680d3032a12041a5843b06c20104037942720ca1ddc77a406f9e5e452c86d806f105649fa081c12502060bda200c01b296e0ea21ffc5590c650ec62ab863286fb32941968c548657132428e4311a9ce0aec4af4165940e1aaa03acbab02ca2f3c195874b29ce2b4c1888bc7065a01d45048bb886570ec45ea416589862f5c0b28bd50982559402a8bab09560df45e641659756)) (q (ReplayFast.packedGroup 6 0x3e7218cc5630c12183c15b8318861b319460e8327164d0b1e1638f20850b3b6478382851de50c2e19393d8858f0fcc79140f193820a5a039cef100e6412c82380f1126640ec12f901f0f6640fa078c0730006412a039d03f266201cc07886fb207903c603986d5207624cc348864101e23f22039d331207601cc4998691207e0b1c1ee83e31ec60dac40a91b3089a407c091830c858f01cc81f893306164122078c9330a4e40ec34880f10ace0e0c40a91b3089a407c185904907ba10e425e8ae30d520b1c9cb430ba076149c1c18819109e1a441859046861b505c820430b89ca11fc0b18ef080e703c481d853f00e63d8c1f083e31a4e40fc821904920520c2c227904508763f2432590470d2e05844a6430ba37a367a039c0731f9210f4311853f01e2168c2e740739de240ec06c815d00e61dfc40e8de1207d03c61868f630c1e182481d903f0a520dac40a91b30bee15cc2b786910a8e24cc18580f0861b183c30485f707c20f8c81f90432092305440991bd1de2017401b87c70f2640a42a3844f01e20c3482243698bee11eca4789f50bc90b8611485411b4216042e742d38a6a186214ccb5f064e2aea14bd3b5005509ce13988fa84db0e1c4528ed880d30f24034420184ca0a420cdd4e70336250a0fdc35524a506cea7382bb268a16e44f341ab85fa06944d288ee8337539c2ae85b913790646a7387e8830b05cc0018d3682db2ca433c800327c105964c689af133105062ab8555102e553a091d5770806253a08cc09501b225e2071d2470e16359c70440b7864e2d9204fc52b0c8605b203dc0970cc62cb44e640638eaa12b202cc5a50f16349a01dc5af13c100ce2158b1a8007199400180590cbe0b9c12f94e7006600ec116826b299a0c744bd835c8077018c32f805900660464a73807f04be194c221803b00060d7407181dd03d20cec4cd807b1c0a1d8203dd2b917a61b5c35140638cbe14ec02c811900fe097c3298443007615fc001926106ba09d415e8d8300c61ed4411814b132900ee32f805905ce00cc08c800304c2027c03f825f29ce4abc13582f30ca6110c1ae803b0d9e0d146c9827502460af407080df076638143b084648077197ca73807f04be4abc135865308860bcc13080e303d214544cd8da309f100ce02c803b00060d741a281190ace18eca73865f00fe097c01992af0056146c179836702be02dc13082e7013e194c091844304ea0af46d181648077159c31d94e70cbe000c03f825f00664abc015851b00b20bcc1b3815f016e046401d82610282079c329818526f201ea0c2c1dd1c0a079c0f492c10a76197c12f92af007614240c2862f0765061603f802b0a360d9c0af94e708820f7c96a84848283159c31d94e70cbe000c12f8033255e00ac28d805905e60d9c0af80b701c60462091c049140e223c1d9839f08c224c2071c53b0afe121a05bc909122a24a43a5890e80f700ac1b3815f0c7607740f381e91c0a4b0428a8c01251601ec21b846b0cd216ac24284f71b4624a427c407ba142450405b905a8067146c015800300b2098432f82e700fe097ca73863b0ace0bcc1b3815f00662cfc55e8b2b0c9a2c22019c63b0056057c03d803301c607ec03584eb2392034c21b873f0e4601cc18f877b0ee219c43cb87bb02461a6445a880f02820d044b48b0c8283488ca379056824730a458540e381c6048c45081411615048e0918ac70b722c320a0c8a106822c32071c7190e2a038c27b8ac7177e2c32071cb43161627fc44f407b980201ec6678a5f01c60a6440388910246228438c871510521b845a1412393fe2b3433584f68233016403f865f05e614ec44b825f05ce2e146e994e70c76159c4e086c3162e2c6458d8bbf1591000e02c865f0a760b9c03f825f29ce000c44b8b850b26531c6e985570ab24b3c1aa876115c209b49d9808ba76a1a8c0154003a59e00ec02c807f0cbe0ecc12f808b012e04640de81b7035606cc2208003028218ac3b08585088626541f284610b4d046601d895a811700ec604405980b2022c054808b00b2027c03f865f0a760464091841f02663362091c00f07660e6c091800f0156132c66c8185005a355c69782708233022c967807f2802022c01d92cf00b20984007809f00fe539c29d857f0766048c265867b0bb5022e0c8825f00760464130865f29ce022c0cd87e8811704640c8825f007609846ec808b033727143e7898b0bfe02e20c8c059023206442bf83b304be027c6c9853b00fe003c32f94e70ca61484930819b056a1164a0f855308de1a8a0cdcd9304c24d6400a88cf15de0bdc13a86c105c2376419b419180b2027c6c9807f0cbe539c29d8b850b26209c1b4411984c207b202cc05902320bac0f64059807614ec32f811905d60bb4316800f013e01fc0248d6f07de0fa4662876100b22e142c994c7052e0f6c471855905a62b7a02cc03b001e197ca73853b0afe110c930862100b225cc3f4411980760fbc21e826105ed027e04f83b30cbe046412f819129ce2704081c4bd0205046603f865f013e008c01280130a76531c56f803b04be2e14130819129ce066c9da86a31ba60b9c1768f310232419435390aa83370644a73809f0cbe37544e04191813e0ecc23392cf0986027ca73807f0cbe14ec31d85670b26155c0c886c315662bfc58c819b040213dc9d9866b1621) (q (ReplayFast.packedGroup 6 0xdac0098b8500ca02340a3824f050200cc9cf813103de2e1a046c24f0286469408e88230e660a049cf4065852a053c04694e7028d004e1b5937b049e0a540a7800700ca098c11f823d135a2b4467d8013028d01961b5824f04ee17b428782c31c260a540038263047a304c51188c700ca00ecaa6403386d60a5404681fb1c26093c5c2826100060a0417c83a90666148c29c803284330e6c51f413182620dac12782c3052a023410c8c1305c6226210cc36b049e098a098c36b0006093c161937b1c2633d2046c36b000e07ec9bd8e13049e006c00987330e4a1cb46b68ad1238e0c7c291823f03ce077c13182a9295200cc172876914324a64374403395f20dac181898b01721f3c01b89eb13a60922009c36b049e0ad413b80cf0026077c8e38131047e098c1d8870280270dac12781fb1176004c1618e2f24a207dc13b80c900364dec709841b043200cc130823f14ca15946668dfa80670dac18f8033011a098c001830105421ba44c142a18eb21bc42774033857e023417482e504c64ec457c80cf09da370c1b089cf16e6058c0194219863619f411f82630a760bf417c813309da0d720fdc24f0586050c8d282190e6607ec009841b1c5d07ee8d28733049e050c411926f07ae2d1c1748281170a098a0a7c14f027b0dac12784e3019e0ad4a73813d03921614a0041c986aa154a09ec4e306d60ad410e8e13049e07241668553067604f418f87630e66033c02b8ae1074d072627180cf00ae16141d3414f820a2f8a067d4e7029e01fc06782bb06d6041462b8a7515fe313c10284750276072465081470816313415b85e90f1a5504513892f06ca02cc57c8c5903f62d9c6f294d118a2285446d8c3283f70aec53a89b5137217dc2838a9f1866314431289968393053c6278aff02760aec53a820500fe033c1b582b71c8e55043c68c4d0bc2398c0e48e0f0fc2386430f41c9a6262d9c0ba817902ee314461984ab059a0d4c6578b56829f04141b58d1f029e033c03f8e47028e17a41b5945718662bfc8f282cf255e095415f85f713ea25fc4a48c5913ae4e945b3414f86d6053c03f80cf057637a4650810518ae29d462985df0bd224bc62c91f316ce07240fd8c51255a1a4c3ad41fb9bea4a3a0e4c2bb070d055e706896a820b539c02bc15706d6051c0e482cd05720cb402b8105162a102c067807f05422c3a02bc2b906d60724a2b832d162219ac166889903f61e340ab8af105762c5ca6c8af9018e015c6668b1b079a118a15cc36b03920b3444c815728ae4ed40fd814705720aec652892115f2031c6668caf0796237c64d8ca90b72101a15cc2cd272e4dfc067807f054317a45138625276e0c820e4c1fb0f1a055c0a3836b03920cb462082a1272e4dfc067807f0bd2550457c939112ce326a150c2bb12420a8464d939117750a860638bff13da1ccc392872d025635fc4728de5195247945bd82bf0f5907260fd815715e22c6457d82a105760724a6c8b1b025627b487c42a183f6055c0a38af1020a2c5420580cf00fe2c3caa0837321f107ee0ab8147056a041420782b72a3d055e1af836b0986199c0ab832d0e9a2c6c0fd8a3f05722bec35b8981100a1fdc1508add1c260d3c58882bf0cd600cc9028339155e2acc58982650ba2380c3918e3085431f6c1b580b306a22c5c2ec82a110ee090c33592af16210d461cf8b0f17ca2be215cc66702ae0cb426181fb147e2c6c1b59457059a2c44335834f0f1a0ae457c434f849e0c745fa831e8573260440287db04160cb402b8b17019e01fc1cf8a27161e0ae418f4057852a16e42ec805683f70cb458d836b0576086c15a8b170f1a17640e48afb28ae0b345888b550cd6015c495818702660d3a02bc74d065a0d7c8cf8bdf100a201c348887711221b9c35a849900ae2c4a0e4c32d05762c5c15a878d2aa22be20abc667098632a40ab8a8906d60ad43c682bb194a1d1c58c820703922dec8cf880d100a200c0fd8c41059a2be42dc8435193612ac02b41fb8fee4f5c5dd41c9856a1e3415d8ca5043602a426281fb15f2554462041578cce2c6406984c319521d1c103836b233e20143fb83512752358464d86b502ae47d40e487230e4a534462092eb02fe099453e8e3101661e320abcc9b19521d1c103919f100a0d7c5bd8e4502f2127c06a88f102ae1dca1a8c7f70fb6034c654836b019e01fc15b875f26260e7caa086130f1a2dec57c8bf3256e4f5c36e82651882064c50c8350873f033c03f8e4687372c5c2068b0e870f234c5d14383819e47842ef43738bd2259a1b5d4e713810a9e29f805d0df60fdcaa784868263093c6c5405d8c1a033c02e83b8819f033c15d89f1026200ac04b85c50f164dfca7383a712e2051a067c1310b9627c4304805d1aa2101411d83cb07c20f7415d8097019e272c7318a67054d04c62e482bb012e27c42e2878b0c1e182402e8131080a07bc05d8373276904c6a73813107c2172c15d89f11376025c2e2878b26fe0174304860f0b921d9c30685f70b664ed4a8c82b71cc6293c4e08395195e36a4241849b06d62a12098c9f10576025c2e2878b26fe017430785c90b9616cca7393b5149e0dcc1ca848303ce077c0f7814d0932272c09886a1014a0f9a0ffc1ff04162d9a18cc9a715150176983831925ae017218cc05d0b920c621b5c031050a296406c8fa10f7a) (ReplayFast.packedGroup 6 0x16e480c8ff30e3a09747f041a1857607f40ce87a70f4a1f5c4038df303422e4c60585b9052506860fe819d0f4e1f5c3d188530f561e94a7382bb06c604e43d781a10e1e31bca1d92d3077a0fd422c8c6083431d0c0d0829319562e9a0d0c74306c6075c30083091fe1066ea7382bb0462296c12e80b703fa06743d387a50fae201c149815b18fa30343008ff1060a3f7a0adc327257630ba013c027021a02de05b8b6e821b539c3c7816102ba04340d9815b064e2cdc618869f2936066a0adc2bb18fa31fc639860329364ab40cd402782c2057415d823102b606840868027053225640d94299a9ce0aec0cd82990b72526c3874299a9362e6a0d9cf191e9a3d3c68e85271555068602a8b6b16ba16e478c830504ba3c120adc16102b60c9c19687470342015431385b9256906863a3919f101a1ea4a738bdd0342009c24c8b312ab6308a0d5d4e7057606ac5848b41157a2f7459941aba9ce06a40d58b0d15821d446c68499267e4a2a0d5d4e70e8616e414987d71186202c0d58ab115fa2c120d5c5b90e86539c8cf92bd18022ae49b984992ab622642c141a980aa2b3c5638bdd15ad03760d98936809b0984002804d011709740d5912b1f363c7c84e852522510136171800501a60974026912b228a42945c88f2a809b0bbc1b382b505760bc404a804d0c020eec05180a91c6e01bc25881a8809b3ca487f9147009a44a2030c21f2255001600282f10531001603082bb0a820014aa3806d07c64b544d4406184520a6a002c5410452022c264837f0dea1bbc2a0801129ce08a417184df0ffe128c22c8061071e168c386800511fe03c2045c4c906fe1bd4377801129ce0aec2e384df117e1e0c06e808a85330bbc224410985322da2060cc9300a74b5411494e70576014c0c8870f056a08fc37c836b002211bc35180c704e2145c0608b9f12a609f413380810c024392060d4e706d60aec351823f04ba550c2df801105de0b8c0608bc118250306a73836b05761a8c063822904e24b54aa184310211014e0098053166a030c060827f84ba0b0c609405380a6550c114827f056a097411e8323063a4abc41182c30e660b8c00883b717ce287c308427faa8608a4a7382bb18b6097411f8d990e220b0c2f586610945014e02983bb002609b617886a88357373c10f826d102a46cc0d58f2904fe3bfa0d5cdcf043e09b440a91b30576034c01b950b1cbe462400490a31ef22b0c3008a0d0fba11a42b984e308ee0fc4a0c83bb0545014e12e81ab0022014a10fc0d31e56397c852405381a6014c10f8529053e245c8c4829d02ba1a441ba82f521650a7e79a8f011db600f601e81cc853b14a448b88a5216237ac40a41ab84ba550ca7382bb00a614a414e8013035624649a2860109c106ae0098229057615040d582e10a2e168c6c1949b0be90a7678e8f991d56426a12ac2b51a35087e7cc825d16c1082655a831c83f707646c141cd8c0234620d5cab51231069e16180a90146029c55a8cbd03960c7441187230b6a2812040c18b010245420c7c303141d062e12e8f3322a2446c029818b1f5a16ec074815d10d9062e857805101b21e843bf881d12ad053e00584568103509c8344053a2a2014c79990af00a200dc0698a0280a73ccc0c5915b031e069c8a8805322ce01b4871859d01021c5c0a741a787e20fccabb9154831f062c008916700a63cca0c5d15104ba12e48348f3321c6117ca128fad14620f848b3414f84ba41a2029c0d322a2542c0299155001214bc4528813237a456c2cc83c507e22ba20a3c05d2256398c668414382660c0417e83550e0104c602e8e63068d04a60d58300823b15e41f440bf854a3612046c05d0b9d00ce24c83a712ca3572009d4e7000e0dac3c68af901f2176408e808d18561e04009810506062bfc5b381fd1866099c0bb8033057e31743fd87fd10861f7c14e8ea304860f1c957845d189d00ce13391e51132313c09d8033189a02fc0598a750256128c96b83ad0abe0c7a05fc365053d00ce1b280bf17ca1f7c3d84013811a30ac019800706d60b3446f94a506ae53d444c888703ce063c0c5870700262302046c0f9000e2be408e87490f1a17641b2803306d61a342dc810515fe30cca2b82cd29a2313c5b3866b0412314c0468c510d6a127c914887a811b064c3688caf09561252019c00706d61cac357872d29ce1e340199457059a1b1c3128321063e30ac0f78243011a04760828c5681f3033ca8f408d8e820414627866b12ee101462640338f1a0d9457c86af019e0dac019808d06fa0cb42ec87491866099c3468c2b0d8a314497587fd0ff21f7c43d81290cd6090c9578c4e811b315c6528bef039a3102019caff162e073457d401386d6004c1748ad88027033c1b58013272a00cc02bc0450d56038406f8085034e03e44b9888b005a1ccc34082551b0e23d44f6882310d500ce01994e700262be404692d5019e4e541b58135026604946a58b35028e04749da94f100ae2d9c62b8aff18aa082445f8c58823b04d44b980931a3d023602b86ff15fd00ce009800706d601b4657803307d1019612f93be8067037c0708e4d11ea087a009c007019e0af2003c013170a0dac1278295029e01940468147000e00cc08e81310e662d2a003c36b049e004c5c28065011a0a540a78147000e0b342a988990e8a04c208ec295029e))))) (q (q (q (ReplayFast.packedGroup 6 0x314c18a94e715fd00be15b8e630166398c01980af019e01fc2fb8263129e039c0779051005e4482077d4271de621e482940e7a0ba509c894402f80ba0aec2fb852b28e222243e18239287a00bc8e5897c816702bc067805d1cd900ce06282bb00fe017498980ef056e398caa08033016630d45d18355191e132c12c40b3818a316407782bb14ea03549898ba3056e2f8c059807f00ba55046f28c510d6a00cc5138e630bd2065c0578c57019e17dc4fa8ecd015635ac60181330996043c1aa895118662bd46f6817f048e099c0738139022240ca087c4cb1aaa336455340ef85764c4c1d340d5841a07fc9678c52818b0aec3ab807f09860e0c62940af80fe01741b4406784420894147406580060efa031c063150e315406280af193e03bc03280d503020af409e9193100a1fdc2058c8701a2019c61f835901f2023c68b406780ce326490282bf123903e61ac808f0e1101960318a87015e327c62a875300ce3264032806301de060407c8c55020a00aa07cc0c5015e4b7c1928b1681df02bc64f8c55041e03140338c99194e126c07792d9261903be0578c9f00ce3264653849b00c631544fa80951c6e02940559263280204fc58b847325be3244503867702920e8c23640d580c62a1c0578c9f18aa1d4c0338c9900cb2de45e481790b1601d2031cc55018a02bc64f806713ea539c58b80d51792019465392630622195c03140d593ea0a6a062c4c9194e539c58b8c5509960192057c0af18aa4b3c0328667162d02be2618ca680cf019c06280af194d03162618066815f199c05780670b4232446648ca50e822c5c10289f313ee315407c95551012203c0cf406793ea02bc0698067280102be5438c55018a329c97e80ae818b2a1ca738b1713ea0a6c03240af98aa02bc64f80ef24c502bea738b17193e0c4423984b31921019e06984b111aa0f2c9b1818910be5224362838f084e055a032c2070e8e1b548cf880d0f5221bc5bc80671c6e019464f86bb09aa1284652847303463244085865f084e1112032c0670daa38dc1038747233e202445788430f3a203c4f989f70b4212a4648956500c9019e1038747233e20344018b79012a019c0578c9925a610d41de85b307d502be0338095040e1d1c8cf80d5190e02bc54380d9018a332465240c58592168464840af8956120427188050fb6203441888091086034c59a80c51a8e105c057859717da329441984190bc23a8c34e881f237a4f4c93f91e307f1019e04a82070e8e467c4038891101a21bc5bc8c9f0d76135465284731922043c0338c9907120354aa19400821f081c3a3919f101a21bc5bc84d508e6324435d8ca5012a0d7c04c8a8701aa550c6438389175e326206ac2070e8e467c406880310de2de4087809501aa02645439543244a327c35d84d5194a11cc64883891a1a267c64c410f840e1d1c36a919f101a1ea45bc8e371ac2327c25092a509624b1461f40d587e2081c3a3919f101a200c5bc80d5193e10446b08833193246f49699467086903561038747233e201c448880d10de2de435d84d5194a11cc648867700ce32641e59379084e320a033c86f09aa200c3d4820706be05e44f1810f02b203540ed4065994a0df4033404daa864b54026806504c601b400882bb0a72000c35e84df024214e46568b851c1649542e741218a72003c2be86e3125a145c70540b78006098a032c04d2a86539c069806504c6000c05b8121018e098c007899302b624dc48c801282b716442c4851f0fd1048613182bb01a6114c2c889930187539c15d871118b502de13194e701a6489459a80c3030a02dc19b8423255e1fa46fe40b797c23394724406584aa2fea026c25f07760ad405b804d00ca253cabb82cd191e004c53440b784be324a032c2b52851013612f83b9009a0194069800f04be02dc08685f515d9043632e84a2809b0194026954325aa048400793bd1a8a043412f815b016f034c05b415b8576344416289350fe60a8c15f8ccb0f5a22da086c25f0771019602692d52a86003c10d80c504be01946cc815b077204320adc8cb059a0dea086d5430576034c5768013058a1d7433c8d430d4a2fec176808108b6180403a40658436097c96a805f018a2cd415d80d304b60abc1dc8aed00ca0dac2b08bfa80cb526c0c8404d809a034c0328539192602de0098aec809b16241da4027a0423aac828400585de0bc459e82f1000a013413086a900a500161718005066236aa002c0a904c20bc404a804d29ce0aec118835d004e079c0d08005016e043403789a903521abc0da85830e1e1d0c2dc82930fae230c40586e51be6127c582410da9ce098406f82f1012a01341188d9502b60434354858282b7539c0d481911a8e27b43be410d84ca0254a7382bb051a1f5c4058df3161216e415a8adb1c9a272458040b7a9ce0aec5868a5b16822b0457b92bd0652201c5a187d5036a538c1464005804e06840f380df012a0134a7382bb0462064c52d80b7056a07f400282651c9a0a3418687d30fae1f6c4058ea302b62fa2002c04d016e539c177826105e20254002806f135204340da819b02f21cea0d0c2291569064e177826105e201340028193108a16e43548b9a8327539c15d86a90e1d009e1ae82ef04c2038402382f1012a0134002823104521aac0ba819309f206ac44c802712c6066c0d080550c4e) (ReplayFast.packedGroup 6 0x1be40298e4d00f209c411f8dc680a7014c0264079a1ca0d34133895280db015c00c807900da027400789a301150276007801901161624009406d80ae003c036858701172ad49de8d8f1b3101b6343801900ae01e41f8808100da017c300825d1da101e6007801100e62ad400986790cba0b146bf8459059e0f3c1f08c13009901ce15d8e2b0c0e1162030c057018e003c1dd8589156a09c428b825f1b15017e06984150ae5015e02f8061056a003c12f82610006154c161804d05f20c04a0f82d1156a2e2c05186ab00ae0654008858908860f444b0406180320184036825d009a029c0518a7880db19e40078b8a80c30ad40078013156a0044030855317164abc1618263076e287c029823f12c2028c3558d591b31018615a800f04ba013405380a31ad605541db405f803211bca7382bb0bea1a8c2c883bb0be900861e68ac50a42098c1d28c12803301e400c807300c2017c03680110b6600848288f1f219a235c01a82b507c2448c04583f10fa21d94417408b857611bc03182a32aee2fac50d88a0804301e400c805f00e60184036801101a60de4a138ef3205641841f08ddb0a6641544098e5f237a0084810407980e6017c00885b308de0aec03180790ace0f84a9582a311420ad45f540798576017c008846f00c601cc04a85b329ce0ad404583e12a56114c15194d917d6081c4888bdf100e1f54a1382911e3e448441691228033017c03983e3012a018400885b308de539c15d863b003210cc13182b500c601e404e83e10df654ac054835d0546332c6008d1125861d4465588b1192d027602f8011003210cc0308263056a01e404587c901a6443c424807e8117018406990511de64174573905280f314fc0089577129e158c31681fa80e74b54aa1805f002211bc15d80731236279414d4073a9ce11bc60082b500c2017c03680110b660aec069806300e630f45d18a11171e17645ef8789112901ce02f806d00c229a452c942700c23d9402f806d14b201cc14282b525aa550c15d80d306ae1434aa782a720c214cca3280270096096c49f8a1880e70184018805f00da034c1ae86d50df61324a1390611eca40ac03c809d0eda124430d82e500e50186069800504ba098484d8081221e2e4403f405f80be098402f80d300c244ac8288f1f04be4be484e406180be097c0c2821f099a1094a13902080bf0aec030805f00ea2f2ca1289da80bf022c03080e300be0db41dd80ea81ff10cc2b180a7014600b42e982dd01fe13e45168c6904e103ae15d8063284e2f2a02fc0df01c20ad4131843303d621643b7805f0a1e2ad412d40e381be038415a8a2f232e3934a0f80b3056a098c6e3834919cd018603080cf877602ca030c0eb04ba033c8958dcf00c1033e300810f2251022e067808b01c5043e21290a281c70ad473680cf057601d40718bcb284a44aa067c26104be000c0b98061019e27544ec842513ba408207ac57501df368c01640eb9e52180479540e9800a034c0c5807f216215c48a940e3857601d45a686011f42233479440cf942230f44668026818b078c0b28e5f12f101960328a24817729ac2068c0e816700bc031407f80fe3c4c05d80811e3a02cc07480eb1e5e14a41c68f30816702cc77a826100fe02cc77a808104ba0bd471a407f81663bd41748f2f173a02ec04080c51e5e02cc77a83d900fd031605d808101663bd478e869105d63cda05dc0b304c23bd2059d4271e5d02be34b93ba80ff0974780405b8b6e0d2c07a4055814a08741874033947e11d4540402f9cc600bc02d805500ba0adc05780cf026226cc1aa827d04f6132c0e3402f80b6015403f805d2a820adc05780cf005e02041318f1d145e413ca1e8caf283e1ee488994d1103e516c428402f816600cc02a805b00fe017415b8355283e06f404a80af005e033c3a3836f100e1f542fb829304c638e482e86df20c20b9c4a780ef20a102ce02d82b706aa507c05780cf00aa509c0a3405ba9ce27c4057802f019e00cc3a3805506de20243f8807f00ba0adc36a82bb0bee0a5c131844b048602cc1a38a2f12fa0254467835d28ae50a412d856d0a8e5074410883701760fc402d841107be0f2c2818278817707149bf833d17ba19b4189848b1b5102ce03f8263015e00bc06789f129ce0a5c15d821d00661d1c1b788090fe20adc36a8caf03da090c1ae8345067e515c09182af0476072c9bf83170679015601780330e8e02bc06782bb14ba2eec1b8880d10de02cc56480bb00aa1aec4f88bb6817700bc15d8a5d0e8e02bc067807f00ba0dc4406886f2a824c4c52e8bb716b61ab42738de5176902ce03f82b701664b3c09382110d5a4b948e082630bd250a420240b3805e0aec52e80330e8e02bc067807f00ba0dc4406886f144e17dc4fa805509e22edc35684d50e4e156c05d93bf01c500ce01980b300ba01fc49785f713ea12fa059c03300ba0adc03f8e47015e00bc06782bb15162fc464585e11c3235f2019c02f00fe017415d803301662a2c5de8ca316fa02644dd869f2a8217a44b38c9c81671d5c03f805d2a8231c2019c2ff015e00bc067807f1952328c0199193024e084440491c102d21fc41318c17026e090c9e14033995211f458d402f974600bc15f82bb006601fc02e80c5015e033c15b8e630166233caa08b6718b2315c13181ed06ba0b3460181f90ebe)) (q (ReplayFast.packedGroup 6 0x15608080548477042419681a6844b0494a0541438996050a065c0cb0476334a10ec05d0b9e534c4d540bb9a2a025a021c05d0c921bac10e8224802317c400840419742010c0204005800a02ea079c00501e5004600885e280ab001402a4033800a00ca135c0050631099e002865484b7001458a41d3800a074a12cc011054d0866002821880b3004402c407b800a01ea12ac011156d09460028250848f00149cb423b802211e211cc0050db907ce00881f2830300140c0422f8022167a116c011164908ae00283d48197001406541e5802207920e0c011038108a6002899a844b00144e64221800a108210fc0051311087600885f8843700445094217800a3972109c01104e101ae002806a84230044221420d800a385a104c00516e1080e00285ba83ff00444b641fd800a163a08fc011023d07ee00888d883f3001431441eb800a135a0ecc0111971075e00888e6839700442e041c7800a0e520e2c005040506f60088bf8836b001453b41b38022374a07dc00501f506ae0028e32835300444a441a7800a12120d1c0110e6d06860088744802b001400a419f800a234a0cdc0050c8d0656008864e832700444814191800a233a0c5c00515290626002867e830b00443c1417f802213e20bac00519ed05c6002839082d30014a774165802219f20adc01102e1056600886e282af001443a415580220ff20a4c005137d051e0028862827f0044562413d80221b22098c01103b104ae0089572825300442bd412780223682091c0110f3d04860028584822f00446b44111800a5002087c00526b1043600293a88213001454940ff800a497a07bc011145103d60088a2281df004450e40ad800a02b2075c005057903a6002821c81c7001452340e1800a23da06fc00511e500b6008802c81bb001451b40d3800a29ca063c0051475031600885208187001454640c1800a2a42054c005151d029e0028a4081470014525409d800a2a8a04bc00514e9024e0028a8a8117001451f4085800a297203cc005150501ce0028a7e80db00145424069800a2a5a030c0051531017e0028aa080af001453d4053800a2a22026c005148900a60028a34804b00145284023800a29ba010c0051479007e0028a9c8033001454d4017800a290a008c005012d003e4fe8d48800b539c15d8019001e001400f8021002e08b41158025045e10cc9ca826b000632f418e82fd00221c8c39581e72a8631c44a54021803e003c002801908de539c15d80d300421a8c00987e9018e004401182b5178238ec0c28aa704be0312011c01f00320084009800f000a38ec15a80190576007ca73846f00421a8c009858900ae031c2829301001e3934011893b05aa0b7c481863103ce179a011c0190576007ca73846f00421a8c009858900ae029c063800f000a2f9c00182d701c203dc17e4021803e00640098023009a077401480210e6611641f084a30116031c05382b5001e2f9c708858901fe0b0a011c029003211bc00f80230022037c0108683001e00140708ce704c6000c0d34029a5aa00a4026c0210e661cac39182b5001e4c0422c8caf143222fc6384029856a007c0078005003211bc06980c3004600440c283e9005232bc714402988de006400f80230022030c0108683056a003c0028ce707d2082465782e515c9008ea7382bb1a05008655a800f1afe0c8416782cd0c620084109835d12761ffc37883ee804335fc55a8321059e003c172800501e9007e49e804d001e001400c846f29ce17d49808c01004208b41178433136e000c17e810b003e177410b848d08aa1cfc1ae884d08b20d4c8cf83bd02ea079c96a880d1a1a02543d48803083201a40d18489128d007e0108433000611bc014801f004a005c02680190bea0ac44ba84a28043013423780190bea003c00280210e6619dc339867508b22ab41e68ac504c5008615a800f009a11bc00c85f500a60b941799301018e001403c85870afa1c6c039835d12da008c02f8b6d120605d496a8085012a18c412f80210c16145c31c84390b2a1cfc0348061167501a623789ca80c3539c0308d8d022e142a030d4e7021231e49318b6680bf32bc72683e88047008c55385ee80a74c04026800f000a014c15a80790b0e15f438d80032815014e15a805300364c04026800f000a01e42c3857d0e360d74010851705aa23b2010cd6714a60082029c04d001e001431892d5056a01e400180530252024a029c00f000a03ba010cd450042360a026c3c905360f2455a800f0fe60d7449d8068801f39440078061001e013400c812b00d2004a007c04d0032003c02980130cb21faa02bc0c704e1014e008804d001e006423794e70576204409586a300a611641ef9392801f003c00c846f29ce0aec02b80110b22162435180c704e21944a864057801e004c32c883f0eaa161c2be832b0db5013600c805700da013402f809d0b2201cc05194e701b9028e03f80d320d6097c858958122a5027602f804d00da015c00782b500f3098ca14810c80bf0134343806d00ae0fc400c82610102017c15a80810c021a1c007865d0182128c22c83e1285203a2026c06d00ae006404e82610032004c00780c70b1209c415a94e7009a004c00887e9018e01fc06986f91c9a01e41a6895304be099c4c592f92059027600980110576539c38787e9018e003c0408601056a) (q (ReplayFast.packedGroup 6 0x7402b80190775010e015868f0506509c896401980ae007c02e8043003616cc001853912824b74693825f29ce016401581890316051c0d38109038a1b3423b805f012a32ac65a8cc70031017e70a88c5050a296431f8027a84e009a02cc0570006006c4a08dd929ce1ae400d80570006250402e94e71bb212ea02bc28d00ba01641ee805680b3007c02e954f1a0e010c02c8e2b02620f2c64989cb04e101661f3805d07c2015e20180ea8087007c00d805d00860d540c394571c9614fc2a081428087017407584cb003e0174683801b0f2a01642a081eb00ae384c11e81e10086060a02cc05911d24cec05b40598f2a0164155801b00be14fc2a08e130285017e00f805d052d016600f805d00b21ccc392860715aa098a02cc01b255e0acc0f481e1019a032409181c1037e02ac021c123019203340f7812b0e02095200fc05d00861cb400d86c70b8e17343f781a301d6007c377863504c203dc129839d00bd010e2e3801b0b9a068c02e80eb003e010c37a818d00861bd42e3801b0b9a068c02e80eb003e1fbc02c8125026a04b409988c701d2018421480c500d20984037892480c30164099812d01d201740758125026a231c02186f50eaa171c00d85cd0346007c3f780610a2201a413083c100df0be40a68a5680d30174075825300be006a030c7250b8e006c2e681a300ba03ac00f80c503ae16b4174811100ba098c0fc872503510166021805d0dea171c00d85cd034603ac00f830104c2097417d805900bf06c408840598b9a171ca5983808087171c00d85cd03460174075801f09920614382805d01d61734568801b00860b94a5f404383a2006a00fc6f30dd60ddc0ca401d872e032a00dc05d01d6006c00f805d10ca00741d4827a803f007402e811100364e7420192d70b46196c131401d927a006c02e8761003e0074683954f000614fc5688d2710b61a1412782c3273e015c289401f80ba007c96b827a803f006c02e87611a0e553c150886515aa015c1618684803b0074673805d0036553c683876100b2007c3698043296e017c161868515aa382c0a1835c80bf0174aa78d0700ae098c29c865b0c0e216c1148b4709a21a140f480fb143202ac097405780ba150411e88c703d5010e00e805d0036553c683813d14c9007e00e805d0036341c011801f149a045c131402380ba553c4328541047a134c2e785ef1549007e02e801b2a9e341c3b0801f0d0a04f442d401f8036072441189830296068200ec05d0036341c0688a630425006e00d86ef0dea007c02e835701d603442f9801d080a1004472401d80ba4cec090401b803e132402e8299004601ec4aa801b01f605bc45687cd079e047a00dc01f05320174011807b0992255428e85c7080a4b5c1ff8263047a010c28883ad003600746bf80eb09a252dc134924101e1010e00f84c900ba01ec02c80fc80470a642e685c70992010c0fd8d3f12aa0f0a00fd4e70992171c2e6801f0046017433280fb0221008e32c82c103f5007e02e835b0046086c0f8805700ea06d402c805d016a467c406886f0f52017c03780690212007c0308471123d01be02e818880d332042058cb680bf01742d98b8900be026408892b519ce08c4131405780ba06d41ad80230436015c1ab805906be1d4495d880d100a1ea43fb806f00fa175c20680d3013a006403486bf13f101f61ad83570b662e0c62180c1196a05dc04c9205033a4ad415f810b046240ba037d2bb101a21bc02c805d08120624084840f018602a424e807c80af01740a340238df60d6c2e685c700ba0a340378149004601d40ac94e71789008e1ad85670292171c37d85cd051a01bc02e80eb028203149bd826106ae132402c81cb00ae02d48cf880d0f52062408481d90046017c03084711491076602e8abf013205dc0ce810b0e020bf205ac74d0ea6336a02bcc6f18f6015c6308c7518d6302c05a8b6a83970d6c2b38149051a01740a080eb06ae13242d981b507661e545ef85d11a79052602e8149031105662e386fb0b9a0a34037805d01d60504062937b04be159c1ab84c90b6606d4084879517be1c642e885d723f22d1c0fa413d8a723ab202cc059027a05640c6c05d29ce250407d41598546016209ec059096204f41d9805d02b2298caa3415994c60174aa794d30b9e168c70083e726c206441d7413d80b2017436286f5027a03ac96383b9071e3ab209ec05d01d6171c2c683570502097c02c82110df612c409e842d0d8a124c4918dac827b12c41728637088d01be2c881fa80b312c4037805d00b2050439e81d904fa196a02cc06f0a72000c258805d14aa06342be8159027a34fc02c85a326aa08a20c6c05d07fe09ec075406f80ba072c0c6806f03cd09f62d18e011a4901be02e88650a8201bc70085ce831b0174075818d00ba079a0e5c05d0396079e13181fd25ae087c13e41cb8962072c02e80eb031b06341e58110831b163448684b703ce07a40c683a91691072e02e8d072a9e0ac4432854103d6173c0f485a303950ac602e80eb04c62d4c10694a71c16211c098848f1b9615da157c40f01250aa63a48604854f36944f042a380060eea150c63304c50a7e02e8d06853b132431b843e84e309c4123429b9f6a28cc837429980ba03440754297843a0442146c05d022109f6202811084f74e7408842719bee2c1c8c686932305) (ReplayFast.packedGroup 6 0x15202cc25d05fa03ac15282530292097c00f804f09860d7421782d508920f8c2d885450189013e075801f08064cec088401f84ba007c00c84c307c20f7402c813a803f017425c801f009e554c7e7404f803e02b412f804f22ee3cfc6999072809f12e405190f2803f097c69b805d008212e41c5804f011602ac00f408b80ba20743e1825f1a6e01049008fd6809f022c12f8d3700ba01041c5881d0f3602b41ef8095284e02d477e90871b7e05748c484570526036c06b800b009e1f64089819903b502d612f8d37015a02aca13805d00820e2c40e879b1df605740008456815b022c12f8d3700ba01041ef84b900d20db471c8385102a46cc41a88f9295a15b457483f1015a3644815905f1796166c72a8de7120210442de85490a961d0436c84e5115502b625c942706d902ae12f80a38c02033a045c4b900ba0d1c5728979051205bc00b802104be046448386011a663dca02ec05d079e04bc0d0405d825e12e499d808b00ba022402281bd015901760a1834706d601740c281828117006426183e107ba0164021406b80320136261813a80730f2c088402fa84e3744a138a2b0b8500a6034836d27d625ba010c04d004203ec01480f100ea00e407c81870032132c1f2802f01aa126c35a81252732256c07580e7273a271c39491ea809b00840c3812500ea00a4078803901f203ac0168cc3024500e607d801701321a7c0734029804203ec075801708164b1c08b4021804235842d08e05042a02cc00d899503223312010c07501e2008496780f88043130c06a801701322f7407340178072028c261804d0032008404580ab005201ac00b817919fe029e04a932a8073038c01080ab00d6005c01480391be5022e0358017015600a424e849f009a130c051406b81c602d46b080a70bae02ac06e84c3027200840358bdf2662022a05ac0190ed60492055c0e30f02028c05586af0d6a1adc00b80c71bca0d5405384090266125c02640ab804203743c080a301d6038c967804d038e102425780a709364b1c00b409d8d12285a047c203036e0be203ed081284a45ca037c0eb273a4b5c08f404792262384a67402f813a131c023802e80bf133c0379250808f011c02f895a808f03ac2f988ad00fa162404780eb01a2017c05a854503be0974023811f117227448f6407d81d617cc0a58399011e01f41dd80cd24c21b2c07585f302960e6402f822f0e46034405a80f7011222b405580f501de040410940cd8b5203aa052c1dd04b1021e0758087014a05341ae819306860b5456880cc83134a2440e9189013206ba09dc01b008504e605185b901c504de04685b9016504ae0c4812a811b062c651808d0cce2c6a049c29501d5023604681530316328c615816d13cd02360c58ca3259e2df404980b318b21bf440687a9100a00ac1028bbd0132103464580eb026e04e40ea808d031904e61af877302f2100c1e58c9c826f04dc09c813b182e325434191c6831b06745be418b855e02ca031c601016500be017806280bb00bc02e4083805e020a060c02f0181030e01780c2817700bc05d4189805e08ea016c02f005903ce01780f2830f00bc12d4185805e074a0c1c02f043105de017825082e300bc1234169805e08aa03ac02f00e905660178880829b00bc575414b805e2b820a4c02f043d051e0178216828700bc1064141805e082209ec02f03f904be01781f8825700bc0da4129805e06aa092c02f034d048e017870e824300bc0a3411f805e0482088c02f02210436017810c821300bc08440eb805e03aa08dc02f0ec1038e01780e2822f00bc59140fd805e2e2207dc02f167103e60178abc81e300bc59940e7805e2c2206ac02f1681034e07b80cd8b62031201fc03f0d2e50d2065c00100e100ee32b803a805f4c1c017408d82be01a2031c0030776044202ec06301e6001619380048087006458186a90032032c96780cd0b4602342a0805d1ac2004c35480e7008608e202ec0cb019a168c04685410d52017400980e700860432066c1cf0031032e14f806100320f841f184eb09d24d0c0ee81e10e421c940c884950f9a0eac26e80fc813700641f183e100c214fc00d956509d64d0c0f08191043a0eac0098866810701d45d8840d010901a678f803d807a3cac03484bd003101a601e8f2b0032509c7798b1f007a3cac04d808300ba150403480eb053e018404681eb04ba0a542d195051dfe3c8416384d88137020c01e8f2b0136150402e80eb01a20872041c0cb1e5a3c9c01e8f2b0032138c36a80831db2140440c887d10c2129c1b3807f05de3bcc18382e51e21020e01e8f2b0032131c36a80cb1e5a14cc02e809b040615040b48dcd02e2020c1c5881910fa07ac30a86448197026c178807e807b133406582610079032e12e84cc807b3bfc7948f1f04c600f41018dcd039900f678f8ed91e5200f477f40918d1e4ccc425847e8077006c064956702521bb2016ce110be60344127939f080633b4090803b01220b6401680cb0b1209045a940cb818a0b6c0d940c98cae1d540f994c8818707f413340c196a603aa05ac05f035902a610580d4813b017c5b1407d80be06e203dc05d1a4d01be02f80f880d30174432406180ba553a02fc4c70031016602e822c80af15f40f2401f83863f5200ec11b0031006e58f8019803209841dd80568033007c00d805d00ae)))) (q (q (ReplayFast.packedGroup 6 0x130c1e592cf033e2d12003c031002a004434380070166001437e88070faa003404684c3022222e40128200801b02cc0088687000e00c437e8807112202a400a8295003a0014006800f004642f430b80331b6e3d22007c0b3001a17f400885690ad600c420780150d0e001c37e88070faa019c407840d06be1d24345868f0e3e003c35886b50d6600e43db885d007a32149638c96807b126400284e909d61c940f082b304ca2eb4252403993de277c6b089e8801b005405980110d0e001c01886fd100e1f54033880b11260a5400e800505520d042ea863d0c7e00cc3dc91af02a2003412590a48067004431f803101661a1c00386fd100e1f5440687910f5200540548749000a00cc01c826511720444967814080730a4429e828e8067026495a92010d2a00d49464031802a004434380070166025c07080df006201b4261808d12d2202c449802b00660aa41a085d70c7a18fc0a88833082500ce4b4880f098602341af80b30e921a2c2fe868f0e3e003c135849909d213acabd872303be4de40194031800a02cc00a809700221a1c0039193081201cc45c8265100e22443ea8291258e009403c93a10119005609b8015004b00740534015826e132409b84c3022200c409b84c300221a1c00380051172100c9ce92c700be005403680790d3e009200ac0b3026e130c02f81f1122220343d485af003a103c64b8b7702f20674085932b002a05ac59e83a1032900c609b84c30175008e389809c803f00748318fa70516454a008c011098604dc059801f004600c40298c570152056420688071912041403480d90faa0804066403180621d74032800304c2130c2608225091a2372018c5870afa1d74001826101d6130c00284c1044a04d40ad8aa506b9008e00f800304c200442618137003a0014835911d00fe42c48b5805128da458200fc0050022130c09b801d003e01fc04090b1007214a48a9401f800a098c11880b30022130c0468743026e007c011805318ae02a406c92b4804700141368262803f001413184c3026e00740348f4d05e2008a008c1710022060400f80eb052a04dc0cb801d000a00c4001813305fa0c041aa803d008601a48528367229201441698695226a1ee40c78dca808700440cb8171030204dc00f8031000604cc00e803d01d60a5400280431e9e43044348051145613cc0be40438022065c0b88181026e007c099801d007a14d40218eeb19be1f043cc88450229010e29a80eb052a007400288830f7246bc0218fe102ba0394a2740438166014498e8a2b04920c9c2078c52807b00740028efd204e417c7eb805102ba2e32018c01102e2060400f803e802305c4008801f003a05ea008c171003a0044064813720d6509c8a94011807e05c4018801105ca00740bd858701d6000c1ae81ff0222033413a8127027e10e431c401181d6000c00280110e6a00f2008c00305fa03ac00e8755110a00440b78057049a03a44a280d1022100fe0028262807b22e4088403981d60a542a787e6806305c40028263003a000c6f78137006205dc8b24031816602343a18137003a00140f8835d0062272c1e990871e9642fc8c780510a6a22342078dbd192d00c601c92c28047159c3548012803f04440468137046202cc00280eb01a217cc45c8265003e02ec20791a3041e187403c401f816602343a1813718a601b40b39554803b007c00c84c3003a4b3c1ae401d80360064261801d0d0e03ac003829500c218cc002910f0102426c3e5803c803f03ac00d80190986018400e86870c6600140118262803b00642618061000a03ac00e806b0a7e055403d82a6803b03ac00d80190986018414f806b0262100c0864005809e130c002863b02760164002825d009e138c02a897904be241c7c486ff0122078a002c055000a007c1f44005800a0134001801f01d6100c00d957704ba015400e8f651ee23da47b5854d1eda00c4050401d8006016412e8055284e29647db8fb30a9a3e9c1798f59007e0a6a002c25d00aa001400e805900b60bcc5fd401d80b20014024825d00aa007c02182f30aa203ac20187c5000e00740c1816329e1010e024804f0986010a026c04d009d01260278059163e097402a82a300b5001612e805500b200140b7808a800b006c02c825d00aa0014035805a800b0124173805904ba013c02a801f01d6050c713840302de02cc0cf8a69000a060a024c25d05fa000c17b80550092016404a804f09860154097817f0dd2096204ac25d1a6e0154144897915ca06240f1408b95ca046400b405d8f321dd40654059854a03aa02ad33b00aa0164045800304ba030402e408b80320f8c27593430149017602a800304ba007c02e8c8d0186055202ec05900aa0bcc02e801306cd017612e8055000634dc009897d06da00ac0af814f0179016612e80eb054a015402e87cf000634dc05c805902a6115c517801f0286462400488a5102646f41dd836b0166032409b840d22ba4b84872405d80060064261809a80b303ac152825d003e28bc3e78059080604940b189c480b3130c07582a504ba28bc02a80030286007c201816900ca356c09b8ed080ab097402a80eb054a097c0a186a900d628bc1dd836a80ab01540db921080ab0164035804502ae097c0ba80eb054a094c12e8143025e052400f8545010e034c07b829d0992130c0359269025a) (ReplayFast.packedGroup 6 0x90c0a18ba315922e545dd82071222500c9e24013802600ee01d8261192500ee003803d098601940248bbd0076000c5818047897a011a01dc00700ea030469d813d04c600ec1218ba3010a2b245ca804f1765012601e800702da24da023c029003a1b7c13c402780d200bc0138e14800300045e5404395a203aa020ca6501d500fe70980ea80774e7c075403984ee03aa01bc8c701d500d69bd80ea80670004829402f80024142016c00120e500a6000905e8047000481340218002408200ec00120c1005e0008efc80230004840400d80024232005c123001a1fa2004c03701621b7c27f88d08003000400483e1003a00640758403163e020a000c009000201a400b82310016509c79d83bb000616442c482f905fa023c7a08221008a1a4c26180cd0211002e00080110016008403f82310022098c000806905e605bc0164021846234dc01f82350f7246dc1318017129e0a94156829525ae158c004800100d20be417e8545011e1aa40248045003e022426180d3028a2aa46a640118012005c118800305f20bf411080cd008d002e0008069046234dc01f8235284e1eec79e8f3b1e7246cc05740098012381c0008069002e08c400194271e2a3b747a080231e761a4c12240098462098c00080691926539c00f40018002002458180188013000400c800907c203ac2018b1f008d002611882630002006426180170036002429f800b2aee253c155821c8017000401a801d04661eec8d987c10f0e1dd43dc881f00150026000801b0462098c1218019003a1aa40048a0b028637a428c400ba84e00d48fe8fb71f6614aca2240098002007401a82330f7646cc3e087870eea509c8fe803a8003000401a80170462002412f8003002100260008035002e08c41318d37000a48043dc87bf0f7646dc3f287f523660084a13807d225644248bb8c490066058c27a8009001608dc19782cb09f60c0c1989429017e0a541378042804300d41188d3724021eec8d987c10eea1ee440f8001284e45dca22916e802305cc90087bf0fea509c8959109216a45cc014917a8003509c01a92230f7e1fd400080170462004412f800305f203ac14a802105160a1c01782210071008600b803524461ee4a13823105f21efc3fa91b70a6e00bc110817516b200e2008c23104c603ac14a8b5300824cec1188263000a509c01a92230f7246dc000802105e6004402480771bba436a024c729021d0046a138063002100861188263000a509c01a92230f7646cc3548013004244a2020c23104c600141db804880773eec7cd8fb7044e3eca01cc01721de425487390c700524332017c0171f763df47cd8f971f6a00a634981631a690006118801705fa00a40009427000645da000c0350462005c17e80b7000a08cc3e08775005200bc038881b0f3237840009010805f01344594029805200bc118801705fa08c401a80b7000a08cc02e87c0805f01340ae802a805314c401a8231002e0bf405b800504661f0440d88a5005208c400b82fd016e097c807402d9926007a014c0350462005c17e80b7000a08cc3dd91b30043180472a84fb1cd1007e0028038802f00a40018021002e08c4180801d0266509c01d801e8043005c014800304624754010802d0fd2005c6fc402d804200a400b82310b2224dc6fe40218052005c001823123aa00a46ec82d104be03ac00b800304620c040858567004200b400d82570b1205cc5328231060201fc11881a1183637f40258c48805b2eec5d18ac904462eca010c0750b2205b4010402981d608c400b802905da47541188263000a509439882350f7e21f4127802d00d244b48948991013d00b649b89410fd100a6075823104c6093c1298b53052a005c180862d02de08c4131800500524cec5644029a84a0fec3dc91b700520cd4016889d0262448a016d42500ea276c014c65f1735008672d8084802f0b941738041002e509c029401782de08c400d8173005a005c002802f034a00a200bc01715960082016d33b00590106118805502e6010490087c1103650540b78053000e2b22029c05300d23cec0b08ee8805b00b40754055896a0062029d22b253900ce8b9869722ed00b608f81a5117100a60838445255e372a008d17700663eda007c1970132001c008802d005200640028263016e16242c880eb00ae046c007835d04e609d40b28e1529ce04a2014c0050032098c05b85910b1200ec022816f002a1cd41b680cd02de509c1c9800513061cd40b48028808b01140ba81570112021a01dc173000a0c0407f898b0f9e28bc4e280b900a2058c22b401181d6004402a8053000e006402c805b007600fc007835707d9003e066800e80b70014131805501d6001402d88b908060d5c928405b80a60164003859100aa1bdc00780190239003e00c800f02110166029801900b21324674405980a6065c0758b3d000a07dc087405781da1074002898f139e26cc3d98fa680ab014c00c950c80a70a8c003404f864e0c2ca0186fc809b058c5794049a73a020a023c0070105010e8769425206d00f60a38007800e03aa01cc1430fd100ce45490ea806301d462d840f033500b600880ea804b05942b24015802a03aa011c01d1dee0a2c79f4015800e04ac0168128802309841dd8006801f016c1a386931f1100362dc8046800f001c01880a9002a004407980bb0806)) (q (ReplayFast.packedGroup 3 0x387c00a80690032024c0148001000a098c05b80210056159c00e852d00a200bc1bc933328ca204c40e8819001e46bc3bf887d08a20924125807106ce13f433794490eda232440085b9026603f2000c0150026001c049800104be00840158bc50896493c01983970241000603a8019002a0002006c0230022005c01687b30019005600980150062004e49e8007800e00ec0098261004a1fa40348ac9177600ac02682f505de22f2012c01304ba00fc0128dfb17020b340374025847a09741618037047e00d402182611b0e09fc01c80250081004e01e84c30076001c0098bbd0092000c5c2865b008d0126003807504c6) (q (ReplayFast.packedGroup 2 0xde49998051102646bc12584fd008e1db2005c009000a001c000801b0986004c008826100060034081800a8013001c000801b098600442c482610006097c0b9800f00d200ac0178029003a07b401093330012014440e82790efe229c1b381bb008a009a008c3bb000d003e0008013003e040c3f44001800e) (ReplayFast.packedGroup 0 0xa738093000e000400d8009000a002c034801104c2000c0178021003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31895 : (runProg 6 (evenMask 217) (s31895,get4 s31895 0) p31895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h36 h40 h68 h84 h86 h88 h90 h92 h96 h98 h102 h104 h106 h108
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31895 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R (R Z7118 u30 30) u98 98),(R u1 Z3 1)⟩,⟨(R u15 Z761 15),Z4630,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2025 u104 104),Z5596,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u40 Z2871 40),(R Z6312 u98 98),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3794,(R Z7285 u108 108),(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),(R Z4862 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2295,(R Z5762 u36 36),Z2295,Z2295⟩,⟨(R u127 Z3062 127),(R Z6562 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4034,(R Z7576 u92 92),(R u65 Z447 65)⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z5004 u96 96),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u49 Z2521 49),(R Z5978 u68 68),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3224,(R (R Z6768 u30 30) u68 68),Z3224,Z3224⟩⟩,⟨⟨Z643,Z4346,(R Z7809 u108 108),Z643⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5167,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,Z6166,Z2684,Z2684⟩,⟨Z3372,Z6933,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7176 u92 92),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4708,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2105 u42 42),Z5643,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2929 49),Z6438,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3832,(R Z7339 u92 92),(R Z272 u38 38)⟩,⟨(R Z1154 u24 24),Z4898,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2364,(R Z5784 u36 36),Z2364,Z2364⟩,⟨Z3108,Z6619,Z3108,Z3108⟩⟩,⟨⟨(R u90 Z491 90),Z4102,(R (R Z7643 u92 92) u98 98),(R u90 Z491 90)⟩,⟨(R Z1390 u92 92),Z5032,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2540 113),(R Z6016 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3248 127),(R (R Z6820 u68 68) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4472 u96 96),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1808,(R Z5359 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2731 113),Z6198,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3445,(R Z6979 u92 92),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,Z7218,(R u1 Z44 1)⟩,⟨(R u84 Z906 84),Z4743,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z5670 u36 36),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6484 u92 92),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z328 79),Z3876,Z7397,(R u79 Z328 79)⟩,⟨Z1247,Z4920,Z1247,Z1247⟩,⟨(R u106 Z2387 106),Z5835,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3151 127),Z6695,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4152 u36 36),(R Z7683 u92 92),(R u79 Z543 79)⟩,⟨Z1479,Z5055,Z1479,Z1479⟩,⟨(R u113 Z2574 113),(R Z6058 u30 30),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3265 63),(R (R Z6847 u68 68) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z719,(R Z4530 u96 96),Z719,Z719⟩,⟨(R Z1892 u38 38),(R Z5394 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2778 u38 38),Z6226,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3495,Z7032,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R Z7237 u92 92),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4795 u86 86),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2229,(R Z5729 u96 96),Z2229,Z2229⟩,⟨(R u106 Z3008 106),(R Z6535 u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u88 Z393 88),Z3971,(R Z7440 u30 30),(R u88 Z393 88)⟩,⟨Z1287,Z4962,Z1287,Z1287⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5872,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3199 u30 30),(R Z6729 u68 68),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z581,(R (R Z4274 u36 36) u86 86),(R (R Z7725 u30 30) u108 108),Z581⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5124,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z6120,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R Z3316 u96 96),Z6902,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4560 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1960 102),Z5441,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2826 63),Z6272,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3542,Z7066,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3616,(R Z7125 u30 30),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),Z4642,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 Z2038 40),(R Z5604 u96 96),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u88 Z2889 88),Z6338,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z227 65),Z3800,Z7290,(R u65 Z227 65)⟩,⟨Z1086,(R Z4866 u36 36),Z1086,Z1086⟩,⟨Z2317,(R Z5766 u36 36),Z2317,Z2317⟩,⟨Z3073,(R Z6567 u98 98),Z3073,Z3073⟩⟩,⟨⟨Z455,Z4050,(R Z7595 u98 98),Z455⟩,⟨Z1345,(R Z5009 u96 96),Z1345,Z1345⟩,⟨(R u113 Z2527 113),(R (R Z5986 u30 30) u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3228,(R (R Z6782 u30 30) u68 68),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z648 79),Z4362,(R Z7846 u108 108),(R u79 Z648 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5187,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u84 Z2689 84),Z6174,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3380,(R Z6941 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,Z7189,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4720,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u106 Z2112 106),Z5648,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2943 113),(R (R Z6452 u30 30) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3854,(R Z7344 u30 30),(R u102 Z288 102)⟩,⟨(R u88 Z1159 88),Z4902,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2375 106),(R Z5788 u36 36),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R (R Z3121 u92 92) u108 108),Z6663,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u90 Z499 90),Z4114,(R (R Z7649 u92 92) u98 98),(R u90 Z499 90)⟩,⟨Z1401,Z5042,Z1401,Z1401⟩,⟨(R u49 Z2544 49),(R Z6023 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3252 127),(R (R Z6826 u68 68) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z704,Z4490,Z704,Z704⟩,⟨Z1813,(R (R Z5369 u86 86) u96 96),Z1813,Z1813⟩,⟨(R u113 Z2739 113),Z6204,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3456,(R (R Z6987 u30 30) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3725,Z7223,(R (R Z87 u68 68) u98 98)⟩,⟨(R Z938 u20 20),Z4749,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z5702,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z2992,(R Z6492 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z340 79),Z3880,Z7421,(R u79 Z340 79)⟩,⟨(R Z1259 u26 26),(R (R Z4942 u36 36) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5854,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3162 127),Z6704,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4172,(R Z7687 u92 92),(R u79 Z551 79)⟩,⟨Z1490,(R (R Z5077 u86 86) u96 96),Z1490,Z1490⟩,⟨(R u49 Z2595 49),Z6068,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3269 63),(R (R Z6876 u68 68) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z723,(R Z4538 u96 96),Z723,Z723⟩,⟨Z1897,(R Z5406 u86 86),Z1897,Z1897⟩,⟨(R u102 Z2791 102),Z6232,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3503,Z7040,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z152,Z3759,(R Z7245 u30 30),Z152⟩,⟨Z1026,(R Z4827 u96 96),Z1026,Z1026⟩,⟨(R Z2237 u108 108),(R Z5739 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3018,(R Z6540 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z411 1),Z3990,(R Z7449 u98 98),(R u1 Z411 1)⟩,⟨(R u90 Z1322 90),(R Z4981 u36 36),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2501 u104 104) u108 108),Z5930,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R Z3203 u30 30),(R (R Z6738 u68 68) u98 98),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4294 u86 86),(R Z7731 u30 30),(R (R Z612 u68 68) u92 92)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5144 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2652,(R Z6130 u98 98),Z2652,Z2652⟩,⟨Z3321,(R Z6907 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z748 79),(R Z4571 u36 36),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R Z5463 u96 96),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u127 Z2840 127),Z6284,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3559,(R Z7072 u98 98),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7135 u98 98),(R u65 Z19 65)⟩,⟨(R u79 Z785 79),Z4678,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5613 u36 36),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u88 Z2903 88),(R Z6404 u92 92),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z239 65),Z3820,(R Z7295 u92 92),(R u65 Z239 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4879,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2343,(R Z5776 u36 36),Z2343,Z2343⟩,⟨Z3086,Z6588,Z3086,Z3086⟩⟩,⟨⟨(R Z480 u26 26),Z4072,(R (R Z7634 u30 30) u92 92),(R Z480 u26 26)⟩,⟨Z1361,(R Z5015 u36 36),Z1361,Z1361⟩,⟨(R u113 Z2531 113),(R (R Z5992 u68 68) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3235 63),(R (R Z6806 u68 68) u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4428 u96 96),Z7852,(R u79 Z659 79)⟩,⟨(R Z1786 u36 36),(R Z5340 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u84 Z2693 84),(R Z6185 u92 92),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3397,Z6945,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R Z7197 u108 108),(R u1 Z36 1)⟩,⟨Z864,Z4730,Z864,Z864⟩,⟨(R u106 Z2119 106),Z5652,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u113 Z2953 113),(R Z6464 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3861,(R Z7351 u30 30),(R u15 Z305 15)⟩,⟨Z1171,(R Z4910 u96 96),Z1171,Z1171⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5826,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3125 63),(R Z6676 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4126 u86 86),(R Z7658 u92 92),(R u106 Z503 106)⟩,⟨Z1447,Z5047,Z1447,Z1447⟩,⟨(R u49 Z2548 49),(R Z6028 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3256 127),(R (R (R Z6834 u30 30) u68 68) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z710,Z4506,Z710,Z710⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z5374 u36 36) u86 86),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2750,(R Z6216 u108 108),Z2750,Z2750⟩,⟨Z3463,(R Z6991 u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3732,(R (R Z7228 u92 92) u98 98),(R u1 Z91 1)⟩,⟨(R u84 Z949 84),(R Z4758 u36 36),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2193,(R (R Z5712 u36 36) u96 96),Z2193,Z2193⟩,⟨(R u90 Z2998 90),(R Z6510 u30 30),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z346 79),Z3886,(R (R Z7429 u92 92) u108 108),(R u79 Z346 79)⟩,⟨(R u90 Z1265 90),(R Z4948 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2401,Z5860,Z2401,Z2401⟩,⟨(R u127 Z3166 127),Z6712,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z562,Z4182,(R (R Z7694 u30 30) u98 98),Z562⟩,⟨Z1497,(R Z5083 u86 86),Z1497,Z1497⟩,⟨(R u49 Z2609 49),Z6091,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3273 63),Z6884,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4543 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1905 102),(R Z5413 u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2806,Z6242,Z2806,Z2806⟩,⟨Z3524,(R Z7048 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3763,(R Z7254 u98 98),(R (R Z165 u20 20) u36 36)⟩,⟨Z1048,Z4836,Z1048,Z1048⟩,⟨Z2248,(R Z5745 u96 96),Z2248,Z2248⟩,⟨(R u63 Z3037 63),(R (R Z6551 u98 98) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4008 u96 96),(R Z7479 u108 108),(R u1 Z423 1)⟩,⟨(R u90 Z1332 90),Z4987,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5958 u68 68),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3213,(R Z6751 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),(R Z4306 u86 86),(R (R Z7759 u98 98) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R Z1629 u30 30),(R Z5149 u36 36),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6140,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3326,Z6914,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z752 79),(R Z4576 u36 36),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1977,(R Z5472 u36 36),Z1977,Z1977⟩,⟨(R u127 Z2850 127),Z6291,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3575,Z7104,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7170,(R u65 Z23 65)⟩,⟨(R u79 Z791 79),Z4694,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2083,Z5628,Z2083,Z2083⟩,⟨(R u49 Z2920 49),(R Z6412 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z261,Z3828,Z7331,Z261⟩,⟨Z1148,Z4891,Z1148,Z1148⟩,⟨Z2348,(R Z5780 u36 36),Z2348,Z2348⟩,⟨Z3093,Z6600,Z3093,Z3093⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4081 u36 36),(R (R Z7639 u30 30) u92 92),(R (R Z484 u26 26) u42 42)⟩,⟨Z1382,(R Z5019 u36 36),Z1382,Z1382⟩,⟨(R u113 Z2535 113),(R Z6007 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3241 63),(R Z6816 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z678,Z4462,Z678,Z678⟩,⟨Z1797,(R Z5349 u86 86),Z1797,Z1797⟩,⟨(R u49 Z2706 49),(R Z6191 u30 30),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3418,(R (R Z6971 u30 30) u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3692,Z7201,(R u1 Z40 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4738,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u106 Z2169 106),(R Z5661 u96 96),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2961,(R (R Z6476 u92 92) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z315 15),Z3868,(R Z7372 u108 108),(R u15 Z315 15)⟩,⟨(R u88 Z1218 88),Z4916,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u102 Z2383 102),Z5830,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3136 63),(R Z6684 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4142,(R (R Z7679 u92 92) u108 108),(R u15 Z518 15)⟩,⟨(R Z1469 u30 30),Z5051,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2568 113),Z6036,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3260 127),(R (R Z6839 u68 68) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z715,(R (R Z4515 u36 36) u96 96),Z715,Z715⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R Z5379 u36 36) u86 86),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2768,Z6222,Z2768,Z2768⟩,⟨Z3488,(R Z6999 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R (R Z7233 u92 92) u108 108),(R u1 Z104 1)⟩,⟨Z961,Z4766,Z961,Z961⟩,⟨Z2211,(R (R Z5716 u36 36) u96 96),Z2211,Z2211⟩,⟨(R u90 Z3004 90),(R Z6526 u30 30),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u40 Z366 40),(R Z3934 u36 36),(R Z7433 u92 92),(R u40 Z366 40)⟩,⟨Z1273,Z4953,Z1273,Z1273⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5868,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3185,(R (R Z6719 u68 68) u92 92),Z3185,Z3185⟩⟩,⟨⟨Z569,(R Z4262 u86 86),(R Z7708 u30 30),Z569⟩,⟨Z1536,(R Z5087 u86 86),Z1536,Z1536⟩,⟨(R u113 Z2623 113),Z6104,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3293 127),(R Z6891 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4550 u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1913,(R Z5432 u96 96),Z1913,Z1913⟩,⟨(R u63 Z2815 63),(R Z6250 u30 30),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3533,Z7052,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3771,(R Z7267 u108 108),(R u1 Z200 1)⟩,⟨Z1069,(R Z4855 u96 96),Z1069,Z1069⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5749 u96 96),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3051 127),(R Z6556 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4012 u36 36),Z7486,(R u65 Z437 65)⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z4991 u96 96),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u49 Z2513 49),(R Z5963 u68 68),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3220,(R (R Z6759 u68 68) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z622 15),(R Z4328 u96 96),(R Z7767 u98 98),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5154 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2680 84),Z6158,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3352,(R Z6920 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z757 79),(R Z4580 u36 36),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2003,Z5504,Z2003,Z2003⟩,⟨Z2860,(R Z6304 u92 92),Z2860,Z2860⟩,⟨Z3591,(R Z7110 u92 92),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7119 u30 30),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),Z4634,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2027 u104 104),(R (R Z5598 u36 36) u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u40 Z2873 40),Z6316,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u65 Z221 65),Z3795,(R Z7286 u108 108),(R u65 Z221 65)⟩,⟨Z1075,(R Z4863 u36 36),Z1075,Z1075⟩,⟨Z2300,(R Z5763 u36 36),Z2300,Z2300⟩,⟨(R u127 Z3063 127),(R Z6563 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4038,(R Z7577 u92 92),(R u65 Z449 65)⟩,⟨Z1341,(R Z5006 u96 96),Z1341,Z1341⟩,⟨(R u49 Z2524 49),(R Z5980 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3225,(R (R Z6774 u68 68) u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z645 79),Z4350,(R Z7843 u108 108),(R u79 Z645 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5168,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u84 Z2686 84),Z6168,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3375,(R Z6934 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R Z7177 u30 30),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4710,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2107 u42 42),Z5645,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2930 49),Z6440,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3842,(R Z7340 u92 92),(R u102 Z277 102)⟩,⟨Z1155,Z4899,Z1155,Z1155⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5785 u36 36),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3118 u108 108),Z6620,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u106 Z492 106),Z4104,(R (R Z7644 u92 92) u98 98),(R u106 Z492 106)⟩,⟨(R Z1392 u92 92),Z5033,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2541,(R Z6018 u68 68),Z2541,Z2541⟩,⟨(R u127 Z3249 127),(R (R Z6821 u68 68) u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4474 u36 36),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1809,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1809,Z1809⟩,⟨(R u113 Z2732 113),Z6200,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3451,(R Z6980 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,Z7219,(R u1 Z45 1)⟩,⟨Z917,Z4746,Z917,Z917⟩,⟨(R (R u106 Z2185 106) u108 108),Z5683,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6488 u92 92),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z331 79),Z3877,(R Z7411 u92 92),(R u79 Z331 79)⟩,⟨Z1254,(R Z4939 u86 86),Z1254,Z1254⟩,⟨(R u102 Z2388 102),Z5836,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3152 127),Z6700,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4158,(R Z7684 u92 92),(R u79 Z544 79)⟩,⟨Z1480,Z5056,Z1480,Z1480⟩,⟨(R u113 Z2576 113),(R Z6062 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3266 63),(R (R Z6851 u68 68) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z720,(R Z4532 u96 96),Z720,Z720⟩,⟨(R Z1893 u38 38),(R Z5395 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,Z6227,Z2781,Z2781⟩,⟨Z3496,Z7034,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3747,(R (R Z7238 u30 30) u98 98),(R u65 Z130 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u92 92),(R Z4796 u86 86),(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R u84 (R Z1020 u68 68) 84) u92 92)⟩,⟨Z2230,(R Z5730 u96 96),Z2230,Z2230⟩,⟨(R u90 Z3009 90),(R Z6536 u98 98),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3974,(R Z7441 u30 30),(R (R Z401 u68 68) u104 104)⟩,⟨(R u90 Z1319 90),Z4964,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2454,(R Z5874 u68 68),Z2454,Z2454⟩,⟨(R Z3200 u30 30),(R Z6731 u68 68),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z585,(R (R Z4276 u36 36) u86 86),(R (R Z7726 u30 30) u108 108),Z585⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5125,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6124 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3317,Z6904,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z745 79),(R Z4565 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1970 102),(R (R Z5454 u36 36) u96 96),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2829,(R Z6276 u108 108),Z2829,Z2829⟩,⟨Z3543,Z7067,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3617,(R Z7126 u30 30),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z4646,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z2039 40),(R Z5605 u96 96),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u88 Z2892 88),Z6343,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z232 65),Z3810,Z7291,(R u65 Z232 65)⟩,⟨Z1095,(R Z4867 u36 36),Z1095,Z1095⟩,⟨Z2318,(R Z5767 u36 36),Z2318,Z2318⟩,⟨Z3079,(R Z6568 u98 98),Z3079,Z3079⟩⟩,⟨⟨Z459,(R Z4058 u86 86),(R Z7596 u98 98),Z459⟩,⟨Z1349,(R Z5010 u96 96),Z1349,Z1349⟩,⟨(R u113 Z2528 113),(R (R Z5988 u30 30) u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3229,(R (R Z6783 u68 68) u98 98),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z656 79),Z4366,Z7849,(R u79 Z656 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5190,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2690,Z6176,Z2690,Z2690⟩,⟨Z3392,Z6942,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R Z7190 u92 92),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4721,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2113 106),Z5649,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2946 113),(R (R Z6454 u92 92) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3858,(R (R Z7348 u30 30) u108 108),(R u102 Z291 102)⟩,⟨(R u88 Z1161 88),Z4903,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u102 Z2376 102),Z5823,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R (R Z3122 u92 92) u108 108),Z6664,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u106 Z500 106),Z4116,(R (R Z7650 u92 92) u98 98),(R u106 Z500 106)⟩,⟨Z1404,Z5044,Z1404,Z1404⟩,⟨(R u49 Z2545 49),(R Z6024 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3253 127),(R (R Z6827 u68 68) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z705,Z4494,Z705,Z705⟩,⟨Z1814,(R (R Z5370 u86 86) u96 96),Z1814,Z1814⟩,⟨(R u113 Z2743 113),Z6210,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3458,(R Z6988 u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3726,Z7224,Z88⟩,⟨(R Z940 u20 20),Z4750,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2189,Z5705,Z2189,Z2189⟩,⟨(R u106 Z2994 106),(R (R Z6494 u30 30) u98 98),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,(R (R Z7423 u30 30) u92 92),(R u79 Z341 79)⟩,⟨(R Z1260 u26 26),(R Z4944 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5855,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3163 127),Z6706,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4174,(R (R Z7689 u30 30) u98 98),(R u79 Z555 79)⟩,⟨Z1494,(R (R Z5078 u36 36) u86 86),Z1494,Z1494⟩,⟨(R u49 Z2596 49),(R Z6083 u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3270 63),(R Z6879 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4540 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1899 102),(R Z5408 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2793 102),Z6234,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3505,(R Z7041 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3760,(R Z7246 u30 30),(R Z162 u20 20)⟩,⟨Z1027,(R Z4828 u36 36),Z1027,Z1027⟩,⟨(R Z2238 u108 108),(R Z5740 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3024 63),(R Z6546 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3998,(R Z7450 u98 98),(R u1 Z414 1)⟩,⟨(R u90 Z1323 90),Z4983,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R Z2502 u104 104) u108 108),Z5942,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3208,(R Z6746 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4298 u86 86),(R Z7732 u30 30),(R (R Z613 u68 68) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5145 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2658,(R Z6131 u98 98),Z2658,Z2658⟩,⟨Z3322,Z6908,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z749 79),(R Z4572 u36 36),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5465 u36 36),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2846 127),Z6287,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3560,Z7078,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7136 u98 98),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),Z4680,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z5614 u36 36),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R Z2906 u104 104),(R Z6408 u30 30),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z244,Z3823,(R Z7296 u30 30),Z244⟩,⟨(R (R Z1102 u24 24) u30 30),Z4881,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2344,(R Z5777 u36 36),Z2344,Z2344⟩,⟨Z3087,Z6590,Z3087,Z3087⟩⟩,⟨⟨(R Z481 u42 42),Z4074,(R (R Z7635 u30 30) u92 92),(R Z481 u42 42)⟩,⟨Z1363,(R Z5016 u36 36),Z1363,Z1363⟩,⟨(R u113 Z2532 113),(R Z5996 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3237 63),(R (R Z6807 u30 30) u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4432 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1788 u36 36),(R (R Z5341 u86 86) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2694,(R Z6186 u92 92),Z2694,Z2694⟩,⟨Z3412,(R Z6959 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,Z7198,(R u1 Z37 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z4731,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2121,(R (R Z5653 u36 36) u96 96),Z2121,Z2121⟩,⟨(R u113 Z2955 113),(R Z6472 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3863,(R Z7352 u30 30),(R u15 Z308 15)⟩,⟨Z1181,(R Z4911 u36 36),Z1181,Z1181⟩,⟨(R u106 Z2380 106),Z5827,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3126 63),(R Z6679 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z4127 u86 86),(R (R Z7662 u92 92) u108 108),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1465,Z5048,Z1465,Z1465⟩,⟨(R u49 Z2549 49),Z6032,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3257 127),(R (R Z6836 u30 30) u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z711,Z4510,Z711,Z711⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R Z5376 u36 36) u86 86),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2753,Z6218,Z2753,Z2753⟩,⟨Z3464,(R Z6992 u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R Z7229 u92 92),(R u1 Z92 1)⟩,⟨(R u84 Z950 84),Z4760,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2198,(R (R Z5713 u36 36) u96 96),Z2198,Z2198⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z6512 u30 30),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨Z353,Z3895,(R Z7430 u92 92),Z353⟩,⟨(R u90 Z1267 90),(R Z4949 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5863,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3175,(R Z6713 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z565,Z4186,(R (R Z7695 u30 30) u98 98),Z565⟩,⟨Z1499,(R Z5084 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2610 49),Z6092,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3274 63),Z6886,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4544 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1906 102),(R Z5414 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2808 63),Z6244,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3527,Z7049,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3764,(R Z7255 u98 98),(R (R Z166 u20 20) u36 36)⟩,⟨Z1063,Z4845,Z1063,Z1063⟩,⟨Z2249,(R Z5746 u96 96),Z2249,Z2249⟩,⟨(R u127 Z3045 127),(R (R Z6552 u98 98) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4009 u36 36),(R Z7481 u108 108),(R u1 Z424 1)⟩,⟨(R u90 Z1333 90),Z4988,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u49 Z2509 49),(R Z5959 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3214,(R (R Z6752 u68 68) u92 92),Z3214,Z3214⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),(R Z4310 u86 86),(R (R Z7761 u98 98) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5151 u36 36),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6148,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3327,Z6915,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z753 79),(R Z4577 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1978 40),Z5486,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2852 127),Z6292,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3579,Z7105,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,Z7171,(R u65 Z24 65)⟩,⟨(R u79 Z793 79),Z4696,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2095,Z5630,Z2095,Z2095⟩,⟨(R u49 Z2921 49),Z6416,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z264,Z3829,(R (R Z7332 u30 30) u92 92),Z264⟩,⟨(R Z1150 u24 24),Z4894,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2351,(R Z5781 u36 36),Z2351,Z2351⟩,⟨Z3094,(R Z6611 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4084 u36 36),(R (R Z7640 u30 30) u92 92),(R (R Z485 u26 26) u42 42)⟩,⟨Z1383,(R Z5020 u36 36),Z1383,Z1383⟩,⟨(R u113 Z2536 113),(R Z6008 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3242 63),(R Z6817 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z689,Z4464,Z689,Z689⟩,⟨Z1798,(R Z5350 u86 86),Z1798,Z1798⟩,⟨(R u49 Z2707 49),(R Z6194 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3420,(R (R Z6972 u92 92) u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R Z7215 u92 92),(R u1 Z41 1)⟩,⟨(R Z889 u26 26),Z4739,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u106 Z2172 106),(R Z5664 u36 36),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2965,(R Z6479 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z317 15),Z3873,(R Z7389 u108 108),(R u15 Z317 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4917,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2384,Z5831,Z2384,Z2384⟩,⟨(R u63 Z3137 63),(R Z6688 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4146 u96 96),(R (R Z7680 u92 92) u108 108),(R u15 Z519 15)⟩,⟨(R Z1470 u30 30),Z5052,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2569 113),Z6038,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z6843 u68 68) u98 98) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z716,(R (R Z4516 u36 36) u96 96),Z716,Z716⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R Z5380 u36 36) u86 86),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2771,Z6223,Z2771,Z2771⟩,⟨Z3489,(R Z7000 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R Z7234 u92 92),(R u65 Z126 65)⟩,⟨Z969,(R (R Z4788 u86 86) u96 96),Z969,Z969⟩,⟨Z2212,(R Z5726 u96 96),Z2212,Z2212⟩,⟨(R u106 Z3005 106),(R Z6528 u30 30),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u40 Z371 40),Z3943,(R (R Z7434 u30 30) u98 98),(R u40 Z371 40)⟩,⟨Z1274,(R Z4955 u96 96),Z1274,Z1274⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5869,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3188,(R (R Z6720 u30 30) u68 68),Z3188,Z3188⟩⟩,⟨⟨Z577,(R Z4266 u86 86),(R Z7709 u30 30),Z577⟩,⟨(R u90 Z1545 90),Z5089,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2632 113),Z6106,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3295 127),(R Z6896 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4552 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,Z5438,Z1923,Z1923⟩,⟨(R u63 Z2820 63),(R Z6254 u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3536,(R Z7056 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3773,(R Z7278 u108 108),(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),(R Z4856 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5750 u96 96),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3056 127),(R Z6558 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4018,Z7488,(R u65 Z440 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z4992 u36 36),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u49 Z2514 49),(R Z5964 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3221,(R Z6761 u68 68),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z630 15),(R Z4330 u36 36),(R Z7768 u98 98),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5155 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2681,Z6159,Z2681,Z2681⟩,⟨Z3355,(R Z6921 u30 30),Z3355,Z3355⟩⟩,⟨⟨Z758,(R Z4584 u36 36),Z758,Z758⟩,⟨Z2015,Z5506,Z2015,Z2015⟩,⟨(R u40 Z2862 40),(R Z6306 u30 30),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3593,(R Z7115 u92 92),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z7120 u30 30),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),Z4636,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2028 u104 104),(R Z5600 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2881 u24 24),Z6328,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),Z3797,Z7287,(R u65 Z225 65)⟩,⟨Z1082,(R Z4864 u36 36),Z1082,Z1082⟩,⟨Z2301,(R Z5764 u36 36),Z2301,Z2301⟩,⟨Z3068,(R Z6564 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),Z4042,(R Z7584 u30 30),(R u65 Z450 65)⟩,⟨Z1343,(R Z5007 u96 96),Z1343,Z1343⟩,⟨(R u113 Z2525 113),(R (R Z5982 u68 68) u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3226,(R Z6777 u68 68),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z646 79),Z4354,(R Z7844 u108 108),(R u79 Z646 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5169,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2687,Z6170,Z2687,Z2687⟩,⟨Z3376,(R Z6935 u30 30),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7183 u108 108),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4714,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2108 u42 42),Z5646,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2932 49),Z6448,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3847,(R Z7341 u92 92),(R u102 Z282 102)⟩,⟨(R u88 Z1156 88),Z4900,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5786 u36 36),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3119 u92 92),Z6623,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4106,(R (R (R Z7647 u92 92) u98 98) u108 108),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1393,Z5034,Z1393,Z1393⟩,⟨(R u49 Z2542 49),(R Z6019 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3250 127),(R (R (R Z6824 u68 68) u92 92) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4476 u36 36),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1810,(R (R Z5365 u86 86) u96 96),Z1810,Z1810⟩,⟨(R u113 Z2733 113),Z6202,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3452,(R Z6981 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,Z7221,(R u65 Z66 65)⟩,⟨Z934,Z4747,Z934,Z934⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z5684,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6490 u92 92),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z334 79),Z3878,(R Z7412 u30 30),(R u79 Z334 79)⟩,⟨(R Z1256 u26 26),(R Z4940 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u102 Z2389 102),Z5837,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3153 127),Z6702,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4166,(R Z7685 u92 92),(R u79 Z545 79)⟩,⟨Z1481,(R Z5073 u86 86),Z1481,Z1481⟩,⟨(R Z2593 u98 98),(R Z6063 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R u63 Z3267 63),(R (R Z6858 u68 68) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z721,(R Z4534 u96 96),Z721,Z721⟩,⟨(R Z1894 u38 38),(R Z5404 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2782 102),Z6230,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3498,Z7036,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3756,(R (R Z7243 u30 30) u108 108),(R Z139 u68 68)⟩,⟨Z1023,(R Z4797 u86 86),Z1023,Z1023⟩,⟨Z2235,(R Z5731 u96 96),Z2235,Z2235⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z6538 u98 98),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨Z406,Z3978,(R Z7442 u30 30),Z406⟩,⟨(R u90 Z1320 90),Z4979,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u40 Z2465 40),Z5890,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R Z3201 u30 30),(R (R Z6736 u68 68) u92 92),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z588,(R Z4282 u86 86),(R Z7728 u30 30),Z588⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5126,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,(R Z6126 u30 30),Z2645,Z2645⟩,⟨Z3318,(R Z6905 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z746 79),(R Z4568 u36 36),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z5461 u96 96),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u127 Z2834 127),Z6280,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3553,(R Z7070 u92 92),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3618,(R (R Z7132 u98 98) u108 108),(R u1 Z11 1)⟩,⟨(R u15 Z767 15),Z4674,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 Z2040 40),(R Z5607 u96 96),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u88 Z2898 88),Z6344,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z237 65),Z3813,Z7292,(R u65 Z237 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z4877,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2319,(R Z5774 u36 36),Z2319,Z2319⟩,⟨Z3080,Z6580,Z3080,Z3080⟩⟩,⟨⟨Z460,Z4062,Z7631,Z460⟩,⟨Z1355,(R Z5011 u96 96),Z1355,Z1355⟩,⟨(R u113 Z2529 113),(R (R Z5990 u68 68) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3232 63),(R (R Z6788 u68 68) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4422,Z7850,(R u79 Z657 79)⟩,⟨Z1765,Z5192,Z1765,Z1765⟩,⟨(R u84 Z2691 84),Z6182,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3393,Z6943,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R Z7191 u30 30),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4722,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2115 106),Z5650,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2947 113),(R (R Z6456 u92 92) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3859,(R Z7349 u30 30),(R Z294 u86 86)⟩,⟨(R u88 Z1162 88),(R Z4905 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2377,Z5824,Z2377,Z2377⟩,⟨(R (R Z3123 u92 92) u108 108),Z6670,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z4118,(R (R Z7651 u92 92) u98 98),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1413,Z5045,Z1413,Z1413⟩,⟨(R u49 Z2546 49),(R Z6026 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3254 127),(R (R Z6828 u68 68) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z706,Z4498,Z706,Z706⟩,⟨Z1815,(R (R Z5371 u86 86) u96 96),Z1815,Z1815⟩,⟨(R u113 Z2744 113),Z6212,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3460,(R Z6989 u30 30),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3727,Z7226,(R u1 Z89 1)⟩,⟨(R Z941 u20 20),(R Z4752 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2191,(R (R Z5709 u36 36) u96 96),Z2191,Z2191⟩,⟨(R u90 Z2995 90),(R (R Z6495 u30 30) u98 98),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z343 79),Z3882,(R (R Z7424 u92 92) u98 98),(R u79 Z343 79)⟩,⟨(R u90 Z1262 90),(R Z4946 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u106 Z2393 106),Z5856,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3164 127),Z6707,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4176,(R (R (R Z7692 u30 30) u98 98) u108 108),(R u79 Z556 79)⟩,⟨Z1495,(R Z5080 u86 86),Z1495,Z1495⟩,⟨(R u49 Z2597 49),(R Z6084 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3271 63),(R Z6881 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4541 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1900 102),(R Z5409 u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2796 102),Z6235,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3506,(R Z7042 u30 30),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3761,(R Z7247 u30 30),(R Z163 u36 36)⟩,⟨Z1032,Z4834,Z1032,Z1032⟩,⟨(R Z2240 u108 108),(R Z5741 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3025 63),(R Z6548 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4002,(R Z7451 u98 98),(R u1 Z415 1)⟩,⟨(R u90 Z1324 90),Z4985,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2503 u108 108),(R Z5955 u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3210,(R Z6747 u68 68),Z3210,Z3210⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4300 u86 86),(R (R Z7736 u98 98) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5146 u96 96),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2668 u36 36),(R Z6132 u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3324,(R Z6912 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z750 79),(R Z4574 u36 36),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5470 u36 36),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u127 Z2847 127),Z6288,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3561,Z7079,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7165 u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),Z4686,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5615 u36 36),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z2912,(R Z6410 u98 98),Z2912,Z2912⟩⟩,⟨⟨Z247,Z3826,(R Z7297 u98 98),Z247⟩,⟨Z1129,Z4882,Z1129,Z1129⟩,⟨Z2345,(R Z5778 u36 36),Z2345,Z2345⟩,⟨Z3088,Z6592,Z3088,Z3088⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4078 u96 96),(R (R Z7637 u30 30) u92 92),(R (R Z482 u26 26) u42 42)⟩,⟨Z1364,(R Z5017 u36 36),Z1364,Z1364⟩,⟨(R u113 Z2533 113),(R Z5999 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3238 63),(R (R Z6808 u68 68) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z669,Z4438,Z669,Z669⟩,⟨(R Z1789 u36 36),(R (R Z5342 u36 36) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,(R Z6188 u92 92),Z2700,Z2700⟩,⟨Z3413,(R Z6960 u30 30),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,Z7199,(R u1 Z38 1)⟩,⟨(R (R Z886 u20 20) u26 26),Z4733,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2135,(R Z5658 u96 96),Z2135,Z2135⟩,⟨(R u113 Z2956 113),(R (R Z6474 u92 92) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3864,(R Z7360 u98 98),(R u15 Z309 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4913,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u106 Z2381 106),Z5828,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3127 63),(R Z6680 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4130,(R Z7676 u92 92),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1467,Z5049,Z1467,Z1467⟩,⟨(R u49 Z2550 49),Z6034,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3258 127),(R (R Z6837 u30 30) u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z712,(R (R Z4513 u36 36) u96 96),Z712,Z712⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R Z5377 u36 36) u86 86),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2762,Z6219,Z2762,Z2762⟩,⟨Z3465,(R (R Z6996 u98 98) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R Z7230 u92 92),(R u1 Z100 1)⟩,⟨(R u84 Z951 84),Z4764,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2199,(R (R Z5714 u36 36) u96 96),Z2199,Z2199⟩,⟨Z3002,(R Z6520 u30 30),Z3002,Z3002⟩⟩,⟨⟨(R u40 Z357 40),Z3903,(R Z7431 u92 92),(R u40 Z357 40)⟩,⟨(R u90 Z1268 90),(R Z4950 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5864,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3177,(R Z6714 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z567,Z4188,(R Z7702 u30 30),Z567⟩,⟨(R u90 Z1532 90),(R Z5085 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2621 113),Z6095,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3291 127),(R Z6889 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4546 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1907 102),(R Z5415 u86 86),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2811 63),(R Z6246 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3528,Z7050,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3765,(R Z7256 u98 98),(R (R Z167 u20 20) u36 36)⟩,⟨Z1064,(R (R Z4849 u36 36) u96 96),Z1064,Z1064⟩,⟨Z2252,(R Z5747 u96 96),Z2252,Z2252⟩,⟨(R u127 Z3049 127),(R Z6554 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4010 u36 36),Z7483,(R u1 Z426 1)⟩,⟨(R u90 Z1334 90),Z4989,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2511 49),(R Z5960 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3218,(R (R Z6753 u30 30) u68 68),Z3218,Z3218⟩⟩,⟨⟨Z618,Z4322,(R (R Z7762 u98 98) u108 108),Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5152 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6152 u108 108),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3328,Z6916,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z754 79),(R Z4578 u36 36),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1981 40),Z5495,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2855,Z6299,Z2855,Z2855⟩,⟨Z3585,(R (R Z7107 u30 30) u92 92),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,Z7173,(R u65 Z25 65)⟩,⟨(R Z810 u96 96),Z4698,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z2102,Z5631,Z2102,Z2102⟩,⟨(R u49 Z2926 49),Z6428,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3830,(R (R Z7333 u92 92) u98 98),(R Z269 u38 38)⟩,⟨(R Z1151 u24 24),Z4895,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2352,(R Z5782 u36 36),Z2352,Z2352⟩,⟨Z3096,(R Z6612 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u90 Z488 90),Z4098,(R (R Z7641 u30 30) u92 92),(R u90 Z488 90)⟩,⟨(R Z1388 u92 92),Z5030,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2537 113),(R (R Z6011 u68 68) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3244 63),(R (R (R Z6818 u30 30) u68 68) u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4466,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1799,(R Z5351 u86 86),Z1799,Z1799⟩,⟨(R u49 Z2719 49),(R Z6195 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3434,(R Z6973 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,(R Z7216 u30 30),(R u1 Z42 1)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z4740 u96 96),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u106 Z2181 106),(R Z5668 u36 36),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2966,(R Z6480 u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z318 15),Z3874,(R Z7390 u108 108),(R u15 Z318 15)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4918,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5833,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3139 63),Z6691,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4148 u96 96),(R (R Z7681 u92 92) u108 108),(R u15 Z531 15)⟩,⟨(R Z1471 u30 30),Z5053,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2571 113),Z6040,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3263 127),(R (R Z6845 u68 68) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z717,(R Z4522 u96 96),Z717,Z717⟩,⟨Z1871,(R (R Z5381 u36 36) u86 86),Z1871,Z1871⟩,⟨(R Z2774 u38 38),Z6224,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3491,(R Z7027 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R Z7235 u92 92),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z4789 u36 36) u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2214,(R Z5727 u96 96),Z2214,Z2214⟩,⟨(R u90 Z3006 90),(R Z6532 u30 30),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z374 u24 24),Z3955,(R Z7436 u30 30),(R Z374 u24 24)⟩,⟨Z1277,(R Z4956 u36 36),Z1277,Z1277⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5870,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3191,(R (R Z6721 u68 68) u98 98),Z3191,Z3191⟩⟩,⟨⟨Z579,(R (R Z4270 u86 86) u96 96),(R Z7710 u30 30),Z579⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5116 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2633 113),Z6108,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3296 127),Z6899,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4558 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1958 102),Z5439,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2821 63),(R Z6256 u98 98),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3538,(R Z7057 u30 30),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3774,(R Z7283 u108 108),(R u1 Z206 1)⟩,⟨(R Z1071 u86 86),(R Z4857 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5751 u96 96),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3057 127),(R Z6559 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4026,(R (R Z7567 u30 30) u92 92),(R u65 Z441 65)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5000,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u49 Z2515 49),(R Z5966 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3222,(R Z6762 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z632 15),(R Z4332 u36 36),(R Z7788 u108 108),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5156 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2682 84),Z6160,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3357,(R Z6922 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z759 15),(R Z4588 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2016,(R Z5587 u96 96),Z2016,Z2016⟩,⟨(R u40 Z2865 40),(R Z6310 u98 98),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3594,(R Z7116 u92 92),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R (R Z7123 u30 30) u108 108),(R u1 Z6 1)⟩,⟨(R u15 Z764 15),Z4638,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2029,(R Z5603 u96 96),Z2029,Z2029⟩,⟨Z2886,(R Z6332 u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z226 65),Z3799,Z7288,(R u65 Z226 65)⟩,⟨Z1083,(R Z4865 u36 36),Z1083,Z1083⟩,⟨Z2314,(R Z5765 u36 36),Z2314,Z2314⟩,⟨Z3071,(R Z6566 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),Z4046,(R Z7586 u30 30),(R u65 Z452 65)⟩,⟨Z1344,(R Z5008 u96 96),Z1344,Z1344⟩,⟨(R u113 Z2526 113),(R (R Z5984 u68 68) u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3227,(R (R Z6781 u68 68) u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z647 79),Z4358,(R Z7845 u108 108),(R u79 Z647 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5179,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u84 Z2688 84),Z6172,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3378,(R Z6936 u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7186,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4718,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2110 106),Z5647,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2940 113),(R (R Z6450 u30 30) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3848,(R (R Z7343 u30 30) u98 98),(R u102 Z286 102)⟩,⟨(R u88 Z1158 88),Z4901,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5787 u36 36),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z6656 u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u106 Z498 106),Z4108,(R (R Z7648 u92 92) u98 98),(R u106 Z498 106)⟩,⟨Z1400,Z5035,Z1400,Z1400⟩,⟨(R u49 Z2543 49),(R Z6020 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3251 127),(R (R Z6825 u68 68) u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z702,Z4482,Z702,Z702⟩,⟨Z1812,(R (R Z5368 u86 86) u96 96),Z1812,Z1812⟩,⟨(R u113 Z2738 113),Z6203,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3455,(R (R Z6982 u30 30) u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3724,(R Z7222 u108 108),(R u65 Z67 65)⟩,⟨Z935,Z4748,Z935,Z935⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5700,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6491 u92 92),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z335 79),Z3879,(R Z7413 u98 98),(R u79 Z335 79)⟩,⟨(R Z1257 u26 26),(R (R Z4941 u86 86) u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2390,Z5853,Z2390,Z2390⟩,⟨(R u127 Z3154 127),Z6703,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4170,(R Z7686 u92 92),(R u79 Z550 79)⟩,⟨Z1482,(R Z5075 u86 86),Z1482,Z1482⟩,⟨Z2594,(R Z6064 u98 98),Z2594,Z2594⟩,⟨(R u63 Z3268 63),(R (R Z6875 u68 68) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z722,(R Z4536 u96 96),Z722,Z722⟩,⟨(R Z1896 u38 38),(R Z5405 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2787 102),Z6231,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3500,Z7038,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z146,Z3758,(R Z7244 u30 30),Z146⟩,⟨Z1025,Z4801,Z1025,Z1025⟩,⟨(R Z2236 u108 108),(R Z5738 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z6539 u98 98),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3986 u86 86),(R (R Z7448 u98 98) u108 108),(R u1 Z408 1)⟩,⟨(R u90 Z1321 90),(R Z4980 u96 96),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2477,(R Z5907 u92 92),Z2477,Z2477⟩,⟨(R Z3202 u30 30),(R (R Z6737 u30 30) u68 68),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z590,(R Z4290 u86 86),(R Z7730 u30 30),Z590⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5138 u36 36) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2647,(R Z6128 u30 30),Z2647,Z2647⟩,⟨Z3320,(R Z6906 u30 30),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),(R Z4570 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R Z5462 u96 96),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u127 Z2837 127),Z6282,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3555,(R Z7071 u30 30),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7134 u98 98),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),Z4676,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 Z2050 40),(R Z5609 u36 36),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u88 Z2900 88),Z6348,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z238 65),Z3817,Z7294,(R u65 Z238 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4878,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2342,(R Z5775 u36 36),Z2342,Z2342⟩,⟨Z3085,(R Z6584 u108 108),Z3085,Z3085⟩⟩,⟨⟨Z470,Z4070,(R (R (R Z7633 u30 30) u92 92) u98 98),Z470⟩,⟨Z1356,(R Z5013 u36 36),Z1356,Z1356⟩,⟨(R u113 Z2530 113),(R (R Z5991 u68 68) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3234 63),(R Z6791 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4426 u96 96),Z7851,(R u79 Z658 79)⟩,⟨Z1783,(R (R Z5317 u36 36) u86 86),Z1783,Z1783⟩,⟨(R u84 Z2692 84),Z6184,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3395,Z6944,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R Z7192 u98 98),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),Z4726,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2116 106),Z5651,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2952 113),(R Z6460 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,Z3860,(R Z7350 u30 30),Z300⟩,⟨Z1167,Z4908,Z1167,Z1167⟩,⟨Z2378,Z5825,Z2378,Z2378⟩,⟨Z3124,(R Z6675 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u90 Z502 90),(R Z4125 u86 86),(R (R Z7655 u92 92) u108 108),(R u90 Z502 90)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5046,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2547 49),(R Z6027 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z6829 u30 30) u68 68) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z708,Z4502,Z708,Z708⟩,⟨Z1817,(R (R Z5372 u86 86) u96 96),Z1817,Z1817⟩,⟨(R u113 Z2745 113),(R Z6214 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3462,(R Z6990 u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3729,(R (R Z7227 u30 30) u92 92),(R u1 Z90 1)⟩,⟨(R u84 Z948 84),(R Z4757 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2192,(R (R Z5711 u36 36) u96 96),Z2192,Z2192⟩,⟨(R u106 Z2997 106),(R (R Z6496 u30 30) u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z344 79),Z3885,(R Z7425 u92 92),(R u79 Z344 79)⟩,⟨(R u90 Z1264 90),(R Z4947 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u102 Z2394 102),Z5857,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3165 127),Z6708,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4178,(R (R Z7693 u30 30) u98 98),(R u79 Z557 79)⟩,⟨Z1496,(R Z5082 u86 86),Z1496,Z1496⟩,⟨(R u49 Z2598 49),Z6090,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3272 63),(R Z6883 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4542 u96 96),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u102 Z1901 102),(R Z5412 u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2801 u86 86),Z6236,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3517,(R Z7043 u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3762,(R (R Z7252 u98 98) u108 108),(R (R Z164 u20 20) u36 36)⟩,⟨Z1046,Z4835,Z1046,Z1046⟩,⟨Z2241,(R Z5744 u96 96),Z2241,Z2241⟩,⟨(R u63 Z3036 63),(R (R Z6550 u98 98) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4006 u96 96),(R Z7452 u98 98),(R u1 Z420 1)⟩,⟨(R u90 Z1331 90),Z4986,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2504 u104 104),(R Z5956 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3212,(R Z6749 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),(R Z4302 u86 86),(R Z7739 u98 98),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5147 u96 96),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6136,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3325,Z6913,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z751 79),(R Z4575 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R Z5471 u36 36),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u127 Z2849 127),Z6290,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3572,Z7080,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,Z7168,(R u65 Z22 65)⟩,⟨(R u79 Z789 79),Z4688,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R Z5616 u36 36),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u49 Z2917 49),(R Z6411 u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z259,Z3827,Z7305,Z259⟩,⟨Z1142,Z4890,Z1142,Z1142⟩,⟨Z2347,(R Z5779 u36 36),Z2347,Z2347⟩,⟨Z3091,Z6596,Z3091,Z3091⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4080 u96 96),(R (R (R Z7638 u30 30) u92 92) u108 108),(R (R Z483 u26 26) u42 42)⟩,⟨Z1366,(R Z5018 u36 36),Z1366,Z1366⟩,⟨(R u113 Z2534 113),(R Z6006 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3239 63),(R (R Z6813 u68 68) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z671,Z4450,Z671,Z671⟩,⟨Z1796,(R Z5348 u86 86),Z1796,Z1796⟩,⟨(R u49 Z2701 49),(R Z6190 u30 30),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3417,(R Z6961 u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,Z7200,(R u1 Z39 1)⟩,⟨(R Z887 u20 20),(R Z4735 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z2168 106),(R Z5660 u96 96),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2958 113),(R (R Z6475 u92 92) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3866,(R Z7365 u108 108),(R u15 Z314 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4915,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u102 Z2382 102),Z5829,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3128 63),(R Z6683 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,Z4138,(R (R Z7678 u92 92) u108 108),Z512⟩,⟨(R Z1468 u30 30),Z5050,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2551 49),Z6035,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3259 127),(R (R Z6838 u30 30) u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z714,(R (R Z4514 u36 36) u96 96),Z714,Z714⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R Z5378 u36 36) u86 86),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2766,Z6220,Z2766,Z2766⟩,⟨Z3467,(R Z6998 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,(R Z7232 u92 92),(R u1 Z103 1)⟩,⟨(R u84 Z952 84),Z4765,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2205,(R (R Z5715 u36 36) u96 96),Z2205,Z2205⟩,⟨(R u106 Z3003 106),(R Z6522 u30 30),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u40 Z360 40),Z3915,(R Z7432 u92 92),(R u40 Z360 40)⟩,⟨(R u90 Z1271 90),(R Z4951 u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5866,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3182,(R Z6716 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z568,(R Z4254 u86 86),(R Z7703 u30 30),Z568⟩,⟨(R u90 Z1533 90),(R Z5086 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2622 113),Z6102,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3292 127),(R Z6890 u30 30),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4548 u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1911,(R Z5416 u86 86),Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R Z6248 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3531,Z7051,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z194,Z3767,(R Z7260 u108 108),Z194⟩,⟨Z1065,(R Z4851 u96 96),Z1065,Z1065⟩,⟨Z2261,(R Z5748 u96 96),Z2261,Z2261⟩,⟨(R u127 Z3050 127),(R Z6555 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4011 u36 36),Z7484,(R u65 Z434 65)⟩,⟨(R (R u90 Z1335 90) u92 92),Z4990,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u49 Z2512 49),(R Z5962 u68 68),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3219,(R (R Z6754 u68 68) u98 98),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z621 15),(R Z4326 u96 96),(R Z7766 u98 98),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5153 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,Z6156,Z2678,Z2678⟩,⟨Z3351,Z6917,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z755 79),(R Z4579 u36 36),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1983 40),Z5497,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2859,(R Z6303 u92 92),Z2859,Z2859⟩,⟨Z3589,(R (R Z7108 u92 92) u98 98),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,Z7175,(R u65 Z26 65)⟩,⟨Z811,Z4706,Z811,Z811⟩,⟨(R Z2104 u42 42),Z5638,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2927 49),Z6436,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3831,(R (R Z7338 u92 92) u108 108),(R Z270 u38 38)⟩,⟨(R Z1153 u24 24),Z4896,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2358,(R Z5783 u36 36),Z2358,Z2358⟩,⟨Z3099,Z6618,Z3099,Z3099⟩⟩,⟨⟨(R u106 Z489 106),Z4100,(R (R Z7642 u30 30) u92 92),(R u106 Z489 106)⟩,⟨(R Z1389 u92 92),Z5031,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2538 113),(R (R Z6012 u68 68) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3247 63),(R (R (R Z6819 u68 68) u92 92) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4470 u96 96),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1800,(R (R Z5352 u86 86) u96 96),Z1800,Z1800⟩,⟨(R u113 Z2727 113),(R Z6196 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3437,(R (R Z6977 u92 92) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3701,(R Z7217 u98 98),(R u1 Z43 1)⟩,⟨(R u90 (R u84 Z905 84) 90),(R Z4741 u36 36),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z5669 u36 36),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z2976,(R Z6482 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z320 15),Z3875,Z7393,(R u15 Z320 15)⟩,⟨Z1235,Z4919,Z1235,Z1235⟩,⟨(R u106 Z2386 106),Z5834,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3140 63),Z6692,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4150 u36 36),(R Z7682 u92 92),(R u79 Z539 79)⟩,⟨Z1478,Z5054,Z1478,Z1478⟩,⟨(R u113 Z2572 113),Z6043,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3264,(R (R Z6846 u68 68) u98 98),Z3264,Z3264⟩⟩,⟨⟨Z718,(R Z4524 u96 96),Z718,Z718⟩,⟨Z1886,(R Z5393 u86 86),Z1886,Z1886⟩,⟨(R Z2776 u38 38),Z6225,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3493,(R Z7029 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3745,(R Z7236 u92 92),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4791 u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2215,(R Z5728 u96 96),Z2215,Z2215⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z6534 u98 98),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u88 Z382 88),Z3959,(R (R Z7439 u30 30) u108 108),(R u88 Z382 88)⟩,⟨Z1280,Z4960,Z1280,Z1280⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5871,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3194,(R (R Z6726 u68 68) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z580,(R (R Z4272 u86 86) u96 96),(R (R Z7724 u30 30) u108 108),Z580⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5123,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z6112,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3298 127),Z6901,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4559 u36 36),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1959 102),Z5440,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2824 63),Z6260,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3540,Z7065,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3793,(R Z7284 u108 108),(R u1 Z211 1)⟩,⟨(R Z1072 u86 86),(R Z4860 u36 36),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5752 u96 96),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3061 127),(R Z6560 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4030,(R Z7575 u92 92),(R u65 Z446 65)⟩,⟨(R u90 Z1339 90),(R (R Z5002 u36 36) u96 96),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u49 Z2518 49),(R Z5968 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3223,(R (R Z6767 u68 68) u92 92),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z634 15),Z4338,(R Z7789 u108 108),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5166,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2683 84),Z6164,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3359,Z6930,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z760 15),Z4626,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2024 u104 104),Z5595,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2870,(R Z6311 u98 98),Z2870,Z2870⟩,⟨Z3595,(R Z7117 u92 92),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31895 ok31895)
