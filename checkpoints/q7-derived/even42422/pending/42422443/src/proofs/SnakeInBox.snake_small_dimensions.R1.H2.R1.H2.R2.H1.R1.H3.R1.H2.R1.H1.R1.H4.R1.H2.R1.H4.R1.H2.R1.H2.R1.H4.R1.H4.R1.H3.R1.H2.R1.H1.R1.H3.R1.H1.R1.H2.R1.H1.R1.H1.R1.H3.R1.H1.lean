import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s18752 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 11543085080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 891817740988891178) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361361107) (lf 828755797172748330) (lf 133605361361107) (lf 133605361361107)) (lf 16577650871)) (node (node (lf 13624500363) (lf 136350985551916) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 1004423676739420234) (lf 133603213631667) (lf 133603213631667)) (node (lf 8389402717) (lf 990902975944425546) (lf 8389402717) (lf 8389402717)) (lf 2023647)) (node (node (lf 13745439023113) (lf 123159932829786) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399648939) (lf 93461307228172) (lf 103916399648939) (lf 103916399648939)) (lf 6778560549) (lf 3359035)) (node (node (lf 10805813393) (lf 134155384815628) (lf 10805813393) (lf 10805813393)) (node (lf 7047028805) (lf 8117414150532183326740) (lf 7047028805) (lf 7047028805)) (lf 16040911055) (lf 11678277678))) (node (node (node (lf 1409392645) (lf 981901273039798296) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416811) (lf 1004403883919212594) (lf 59926672416811) (lf 59926672416811)) (node (lf 51132995510293) (lf 103361341259824) (lf 51132995510293) (lf 51132995510293)) (lf 141303956283577)) (node (node (lf 13892968591) (lf 12214255668) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412501) (lf 828737101985054728) (lf 64324987412501) (lf 64324987412501)) (lf 1135030266232520916) (lf 17249018097)) (node (node (lf 12550627467) (lf 105012487356424) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 127550328537100) (lf 68723570860085) (lf 68723570860085)) (lf 15503777959) (lf 3424599)) (node (node (lf 1368103) (lf 1099000914557960212) (lf 1368103) (lf 1368103)) (node (lf 6241738821) (lf 1098959680724369428) (lf 6241738821) (lf 6241738821)) (lf 7852679251) (lf 16107462768))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (node (lf 12617883818) (lf 1044940129259290680) (lf 12617883818) (lf 12617883818)) (node (lf 12618104422856248573974) (lf 7305739413381651562546) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16846315707)) (node (node (lf 5570453523) (lf 131948912115764) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 6789149491433807593480) (lf 101717107957911) (lf 101717107957911)) (lf 15101304993) (lf 3326229)) (node (node (lf 121508719763613) (lf 1004411577682149384) (lf 121508719763613) (lf 121508719763613)) (node (lf 516155) (lf 134148204101644) (lf 516155) (lf 516155)) (lf 136904835915945) (lf 3285391)) (node (node (lf 1384489) (lf 122609640030244) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 846774590507466788) (lf 1695823) (lf 1695823)) (lf 68727597867093) (lf 94567664025616))) (node (node (node (lf 79791760605869320014209028) (lf 1080956277062434856) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26941189365777) (lf 12818677828) (lf 26941189365777) (lf 26941189365777)) (node (lf 51133398278219) (lf 909828287046959160) (lf 51133398278219) (lf 51133398278219)) (lf 1153060609606975676)) (node (node (lf 83418980840616371454885892) (lf 14362001480) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279136297) (lf 8560117987306438590472) (lf 66524279136297) (lf 66524279136297)) (lf 1892515) (lf 3260709)) (node (node (lf 1826977) (lf 122607492284428) (lf 1826977) (lf 1826977)) (node (lf 56630687899719) (lf 81368424251412) (lf 56630687899719) (lf 56630687899719)) (lf 16846250187) (lf 3539325)) (node (node (lf 31339370061833) (lf 1004411579695415334) (lf 31339370061833) (lf 31339370061833)) (node (lf 7583948817) (lf 127550328700964) (lf 7583948817) (lf 7583948817)) (lf 139104664461525) (lf 123154966773776)))) (node (node (node (node (lf 1335429) (lf 426008) (lf 1335429) (lf 1335429)) (node (lf 102815948431499) (lf 105015306240048) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206034056162730178) (lf 1044928579286925354) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 13872528070710259515448)) (node (node (lf 80999653353768227677749252) (lf 8265069181109560524844) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1089971177395601554) (lf 122609640243282) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 6241820701) (lf 1827007)) (node (node (lf 10330428900450345598996) (lf 136355548954736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 102816351084699) (lf 4563697676) (lf 102816351084699) (lf 102816351084699)) (lf 7986815079) (lf 3547567)) (node (node (lf 303139) (lf 1004393986301149204) (lf 303139) (lf 303139)) (node (lf 6107553867) (lf 945837291111743508) (lf 6107553867) (lf 6107553867)) (lf 1974385) (lf 1597492))) (node (node (node (lf 4630683653) (lf 92369446043676) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723179) (lf 891817741525762098) (lf 59927477723179) (lf 59927477723179)) (node (lf 14832804051) (lf 115454224400432) (lf 14832804051) (lf 14832804051)) (lf 17249018089)) (node (node (lf 26939175837705) (lf 12482723892) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638464533) (lf 7453151213295266594824) (lf 31339638464533) (lf 31339638464533)) (lf 1135030266232471708) (lf 3162371)) (node (node (lf 51129237020685) (lf 105012487553032) (lf 51129237020685) (lf 51129237020685)) (node (lf 33538661785629) (lf 1044936275599491084) (lf 33538661785629) (lf 33538661785629)) (lf 66527500754985) (lf 3408225)) (node (node (lf 100617059377319) (lf 122606955348004) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241738765) (lf 1044926379994693668) (lf 6241738765) (lf 6241738765)) (lf 16846332147) (lf 113260637044808))) (node (node (node (lf 11208417415) (lf 8264916056523206393896) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 1004411581171810364) (lf 1433647) (lf 1433647)) (node (lf 14430036119) (lf 1098976173398458418) (lf 14430036119) (lf 14430036119)) (lf 2072701)) (node (node (lf 14161207443) (lf 1080987063388209204) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 747672312182259720) (lf 100617327796375) (lf 100617327796375)) (lf 942183) (lf 3375389)) (node (node (lf 990895282853224602) (lf 990896930509520904) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564855) (lf 828743699055018004) (lf 1564855) (lf 1564855)) (lf 136905372803241) (lf 3342709)) (node (node (lf 57727112241189) (lf 14966161444) (lf 57727112241189) (lf 57727112241189)) (node (lf 999912930287337614) (lf 846777889042399268) (lf 999912930287337614) (lf 999912930287337614)) (lf 112434676557187077582389332) (lf 8855211853688846254096))) (node (node (node (lf 79174032212100) (lf 95669054717996) (lf 79174032212100) (lf 79174032212100)) (node (lf 62125695688721) (lf 134155384815684) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510733373595) (lf 891816085010546748) (lf 121510733373595) (lf 121510733373595)) (lf 1056887)) (node (node (lf 116558702747794) (lf 16643981384) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524279119897) (lf 7305757404690416893960) (lf 66524279119897) (lf 66524279119897)) (lf 1990819) (lf 3211559)) (node (node (lf 1826971) (lf 12818350092) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 6789203541226405904404) (lf 118211393151111) (lf 118211393151111)) (lf 7584194667) (lf 3506559)) (node (node (lf 89464347826474012186542088) (lf 990896932522786854) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 925793) (lf 990907372917112868) (lf 925793) (lf 925793)) (lf 1117027414004498644) (lf 927820693310603280)))) (node (node (node (node (lf 1597575) (lf 589848) (lf 1597575) (lf 1597575)) (node (lf 8633913991695816810658) (lf 12818350128) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1744981) (lf 101159633616944) (lf 1744981) (lf 1744981)) (lf 136905775554793)) (node (node (lf 9731956875) (lf 100067235512366) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579237) (lf 122610311331932) (lf 31339638579237) (lf 31339638579237)) (lf 123709890977949) (lf 8658067569)) (node (node (lf 1946378259) (lf 1135020364117164104) (lf 1946378259) (lf 1946378259)) (node (lf 7010609527555859234970) (lf 91266713174028) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16040927463) (lf 3293509)) (node (node (lf 1368227) (lf 105013293121556) (lf 1368227) (lf 1368227)) (node (lf 1053962173398212802) (lf 1098959680724041748) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7584194609) (lf 1335368))) (node (node (node (lf 1105927) (lf 10469408796) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 122607492759602) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510330785941) (lf 990902974870536240) (lf 121510330785941) (lf 121510330785941)) (lf 8389615723)) (node (node (lf 87970662170760) (lf 14227767348) (lf 87970662170760) (lf 87970662170760)) (node (lf 64325524299813) (lf 801715503818375176) (lf 64325524299813) (lf 64325524299813)) (lf 778327) (lf 3211529)) (node (node (lf 85837127663781805736280084) (lf 860280996443275272) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399599773) (lf 120952453627916) (lf 103916399599773) (lf 103916399599773)) (lf 66527500509225) (lf 3162467)) (node (node (lf 127005875314855) (lf 122607894986788) (lf 127005875314855) (lf 127005875314855)) (node (lf 565261) (lf 93465736462372) (lf 565261) (lf 565261)) (lf 16577880243) (lf 774698303697911824))) (node (node (node (lf 1122313) (lf 100066832859176) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 111063492804676) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950551) (lf 891813885987291192) (lf 16711950551) (lf 16711950551)) (lf 139105067245789)) (node (node (lf 7748434236364146507923) (lf 131953610063926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 828737101985349640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1892581) (lf 3522845)) (node (node (lf 270359) (lf 1099000913752653832) (lf 270359) (lf 270359)) (node (lf 680003) (lf 990873288056274964) (lf 680003) (lf 680003)) (lf 1117024664621465768) (lf 3449251)) (node (node (lf 31338833174537) (lf 122606686961702) (lf 31338833174537) (lf 31338833174537)) (node (lf 794703) (lf 1098979471933243428) (lf 794703) (lf 794703)) (lf 112434676543674628493180980) (lf 1008885487811067920))) (node (node (node (lf 1138699) (lf 954857684640104492) (lf 1138699) (lf 1138699)) (node (lf 62125695639569) (lf 1004418178912763974) (lf 62125695639569) (lf 62125695639569)) (node (lf 9224371956382669815962) (lf 111057922768964) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105591)) (node (node (lf 3691192343) (lf 123159127523406) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475176) (lf 81367081844748) (lf 136351858475176) (lf 136351858475176)) (lf 7852597349) (lf 3162411)) (node (node (lf 1826959) (lf 122608834625548) (lf 1826959) (lf 1826959)) (node (lf 1035945575395639430) (lf 9002812830075578630164) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 110016824881924623630630956) (lf 89619861930000)) (node (node (lf 128105521160329) (lf 122606687453222) (lf 128105521160329) (lf 128105521160329)) (node (lf 6510157841) (lf 828753594659766310) (lf 6510157841) (lf 6510157841)) (lf 8121147447) (lf 8855364976076177129488)))) (node (node (node (node (lf 1597587) (lf 16107044888) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 111063492804656) (lf 1417261) (lf 1417261)) (node (lf 64327135158341) (lf 103358656905264) (lf 64327135158341) (lf 64327135158341)) (lf 136905775456441)) (node (node (lf 11745222795) (lf 123156980039726) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834773) (lf 134155384815724) (lf 33538661834773) (lf 33538661834773)) (lf 139103322218709) (lf 8657969249)) (node (node (lf 10537361547) (lf 9150666047623862812768) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 103358119936012) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040911047) (lf 3490121)) (node (node (lf 88255274414894044227608610) (lf 1004413777510744084) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8634058124478159274122) (lf 8560280123490093989908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17181843694) (lf 14631067738))) (node (node (node (lf 4764803079) (lf 116558702215196) (lf 4764803079) (lf 4764803079)) (node (lf 33538124849165) (lf 122607895085112) (lf 33538124849165) (lf 33538124849165)) (node (lf 134705007206549) (lf 120953527566384) (lf 134705007206549) (lf 134705007206549)) (lf 16980599019)) (node (node (lf 10738606216) (lf 16643981364) (lf 10738606216) (lf 10738606216)) (node (lf 93694038668630720082395158) (lf 1044909887320260616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1827031) (lf 3293453)) (node (node (lf 103914386186389) (lf 1004403881100640264) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916332482716) (lf 111057922768908) (lf 103916332482716) (lf 103916332482716)) (lf 108807751456828358694338600) (lf 3178857)) (node (node (lf 8486322024707362447522) (lf 108864469516324) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315628101) (lf 127550328537124) (lf 7315628101) (lf 7315628101)) (lf 9224480056519836713138) (lf 92368640737296))) (node (node (node (lf 40134926082057) (lf 131952670539816) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176664260774) (lf 120959097602116) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136354475983060) (lf 1044936275599589432) (lf 136354475983060) (lf 136354475983060)) (lf 141304224719037)) (node (node (lf 46732801155093) (lf 123157785346106) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813353) (lf 1044909887320358920) (lf 31339772813353) (lf 31339772813353)) (lf 1876131) (lf 3522847)) (node (node (lf 1319067) (lf 122606686879756) (lf 1319067) (lf 1319067)) (node (lf 5704851525) (lf 9002776801278559600660) (lf 5704851525) (lf 5704851525)) (lf 7315742763) (lf 3375485)) (node (node (lf 57727649128485) (lf 1004403883113906214) (lf 57727649128485) (lf 57727649128485)) (node (lf 7583948873) (lf 1098981670956531748) (lf 7583948873) (lf 7583948873)) (lf 139104664576213) (lf 113259361976336))) (node (node (node (lf 11476787339) (lf 113261241024556) (lf 11476787339) (lf 11476787339)) (node (lf 63225878470707) (lf 108864469827654) (lf 63225878470707) (lf 63225878470707)) (node (lf 8389369947) (lf 120953527566404) (lf 8389369947) (lf 8389369947)) (lf 2056439)) (node (node (lf 12282159239) (lf 123159530176596) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 990873288056143884) (lf 1531963) (lf 1531963)) (lf 7315693637) (lf 3326259)) (node (node (lf 2214830097) (lf 127558314950668) (lf 2214830097) (lf 2214830097)) (node (lf 40136939708425) (lf 8560117993903508357140) (lf 40136939708425) (lf 40136939708425)) (lf 16175194319) (lf 10940022812)) (node (node (lf 1044936279962468488) (lf 122606955397162) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438002440724053245970) (lf 1044926379994939430) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16712130743) (lf 10469212184))))) (node (node (node (node (node (lf 1106053) (lf 94562832187416) (lf 1106053) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 1004411579963850794) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133604958691475) (lf 846770195682263082) (lf 133604958691475) (lf 133604958691475)) (lf 9150697582724241866934)) (node (node (lf 24740152582155) (lf 138550008840236) (lf 24740152582155) (lf 24740152582155)) (node (lf 133603213598867) (lf 111063493083210) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510321693) (lf 9003002015344788996178) (lf 6510321693) (lf 6510321693)) (lf 2023615)) (node (node (lf 18143619751945) (lf 131956428636256) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001394393267) (lf 3221520396) (lf 138001394393267) (lf 138001394393267)) (lf 16443580645) (lf 3391803)) (node (node (lf 15100813469) (lf 105013292859412) (lf 15100813469) (lf 15100813469)) (node (lf 4899512329) (lf 846758101054357524) (lf 4899512329) (lf 4899512329)) (lf 16040911023) (lf 426019))) (node (node (node (lf 2483134469) (lf 1008922871206674456) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898341) (lf 1004406082942500914) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045589) (lf 1098981670956531760) (lf 64327672045589) (lf 64327672045589)) (lf 16712114409)) (node (node (lf 1187857) (lf 100060390408244) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 74774038544392) (lf 33538930286629) (lf 33538930286629)) (lf 1008927827197329564) (lf 17249018081)) (node (node (lf 14698373275) (lf 122604673400840) (lf 14698373275) (lf 14698373275)) (node (lf 33539064438813) (lf 7248150540) (lf 33539064438813) (lf 33539064438813)) (lf 9076870068535266164902) (lf 3539287)) (node (node (lf 30239724216359) (lf 105014500835364) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315480645) (lf 91262686642212) (lf 7315480645) (lf 7315480645)) (lf 7852679219) (lf 16107724912))) (node (node (node (lf 13355786375) (lf 8855392004271011168284) (lf 13355786375) (lf 13355786375)) (node (lf 12617883818) (lf 105015709368376) (lf 12617883818) (lf 12617883818)) (node (lf 14430134471) (lf 8117396152626348228658) (lf 14430134471) (lf 14430134471)) (lf 16846250203)) (node (node (lf 12013707411) (lf 981897974504865844) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 747672309497905160) (lf 135802102669491) (lf 135802102669491)) (lf 1153045214564941984) (lf 3408153)) (node (node (lf 121508719730837) (lf 909832137216704520) (lf 121508719730837) (lf 121508719730837)) (node (lf 516151) (lf 765693303332306964) (lf 516151) (lf 516151)) (lf 136905372803301) (lf 3178869)) (node (node (lf 26940786663461) (lf 122610311200804) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405532717255) (lf 97861098684452) (lf 131405532717255) (lf 131405532717255)) (lf 68727597867061) (lf 774698305577123856))) (node (node (node (lf 92918464454791) (lf 8265069178910537269288) (lf 92918464454791) (lf 92918464454791)) (node (lf 62125695688749) (lf 7248535620) (lf 62125695688749) (lf 62125695688749)) (node (lf 51133398278171) (lf 9002956965054864048184) (lf 51133398278171) (lf 51133398278171)) (lf 1153060609606779068)) (node (node (lf 117108525670547) (lf 14630469704) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279136281) (lf 828737105475076104) (lf 66524279136281) (lf 66524279136281)) (lf 1990891) (lf 3309861)) (node (node (lf 1269911) (lf 105015708942348) (lf 1269911) (lf 1269911)) (node (lf 47833655336967) (lf 945837291111579668) (lf 47833655336967) (lf 47833655336967)) (lf 16846250155) (lf 3359103)) (node (node (lf 57728186064937) (lf 1004413778718703654) (lf 57728186064937) (lf 57728186064937)) (node (lf 794697) (lf 7248314404) (lf 794697) (lf 794697)) (lf 9298276040563618513108) (lf 131951059927056)))) (node (node (node (node (lf 1138823) (lf 131948911951896) (lf 1138823) (lf 1138823)) (node (lf 102816082649227) (lf 122607492284464) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043744303020015894674) (lf 846774590507466800) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13872496543863466164280)) (node (node (lf 5301723147) (lf 8855364991469339918380) (lf 5301723147) (lf 5301723147)) (node (lf 1089973376418857106) (lf 1098993770618060882) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 8389369885) (lf 9445859000902036996286)) (node (node (lf 10330428896601853558792) (lf 138554572243056) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260109995) (lf 108856349065228) (lf 138001260109995) (lf 138001260109995)) (lf 7047274567) (lf 3178821)) (node (node (lf 319523) (lf 1004400583371014164) (lf 319523) (lf 319523)) (node (lf 7181295691) (lf 990873288056537108) (lf 7181295691) (lf 7181295691)) (lf 7584211049) (lf 12215148598))) (node (node (node (lf 4630814725) (lf 774704901304713244) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 1004411580500721714) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443416787) (lf 120952453627952) (lf 16443416787) (lf 16443416787)) (lf 17249018041)) (node (node (lf 3288473613) (lf 102259413696564) (lf 3288473613) (lf 3288473613)) (node (lf 64325255864357) (lf 666607518889443336) (lf 64325255864357) (lf 64325255864357)) (lf 1826911) (lf 3187075)) (node (node (lf 51131384569877) (lf 122604673597448) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810925) (lf 101162317971468) (lf 68723570810925) (lf 68723570810925)) (lf 57731273269289) (lf 3440993)) (node (node (lf 96218610196615) (lf 12818186276) (lf 96218610196615) (lf 96218610196615)) (node (lf 7315480589) (lf 91266713174052) (lf 7315480589) (lf 7315480589)) (lf 16443662547) (lf 123156241842248))) (node (node (node (lf 13355901063) (lf 8855211866882985787432) (lf 13355901063) (lf 13355901063)) (node (lf 26941189349415) (lf 1099000917242314812) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798001593970114710) (lf 9003056040948131495986) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672658288700)) (node (node (lf 12013756563) (lf 1135030259721961524) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 765686708007419912) (lf 135801968418983) (lf 135801968418983)) (lf 843843) (lf 3391773)) (node (node (lf 990895282651873428) (lf 105012488142856) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564847) (lf 846758097832935444) (lf 1564847) (lf 1564847)) (lf 1117024664621465828) (lf 3252619)) (node (node (lf 31339370061863) (lf 134153237332004) (lf 31339370061863) (lf 31339370061863)) (node (lf 1071978770998050958) (lf 101159633616932) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 112434676557187077582389300) (lf 95667175669776))) (node (node (node (lf 92368171745412) (lf 11543150636) (lf 92368171745412) (lf 92368171745412)) (node (lf 26941055115281) (lf 909835989198389318) (lf 26941055115281) (lf 26941055115281)) (node (lf 138003407855819) (lf 1044938474891575356) (lf 138003407855819) (lf 138003407855819)) (lf 1007735)) (node (node (lf 116558232961156) (lf 16912449608) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279021593) (lf 945830694041976840) (lf 66524279021593) (lf 66524279021593)) (lf 8929278100447367282850) (lf 3227943)) (node (node (lf 1237135) (lf 6375899148) (lf 1237135) (lf 1237135)) (node (lf 1035945575865442498) (lf 6936777493816350752788) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8389501035) (lf 774708755769425936)) (node (node (lf 101716168335497) (lf 1004423674323501094) (lf 101716168335497) (lf 101716168335497)) (node (lf 794641) (lf 127550597431332) (lf 794641) (lf 794641)) (lf 1135041812513980628) (lf 1008885487811231760)))) (node (node (node (node (lf 1204363) (lf 13825064984) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 14965833776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995625029) (lf 1044936275599491120) (lf 51132995625029) (lf 51132995625029)) (lf 16712130805)) (node (node (lf 9731956871) (lf 11677532206) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579221) (lf 127556167499880) (lf 31339638579221) (lf 31339638579221)) (lf 139103053766869) (lf 8658067553)) (node (node (lf 3959660571) (lf 1080987063388209224) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 93461709930508) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16577798375) (lf 3342661)) (node (node (lf 1400995) (lf 122605479165972) (lf 1400995) (lf 1400995)) (node (lf 981897982089117834) (lf 909808495837659156) (lf 981897982089117834) (lf 981897982089117834)) (lf 7584161841) (lf 1597512))) (node (node (node (lf 1006706695) (lf 1080949679992504348) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350157) (lf 1099000916571226162) (lf 33538393350157) (lf 33538393350157)) (node (lf 16443482325) (lf 111057922768944) (lf 16443482325) (lf 16443482325)) (lf 8389615707)) (node (node (lf 9731948680) (lf 14362001460) (lf 9731948680) (lf 9731948680)) (node (lf 64325524299797) (lf 828737101985251336) (lf 64325524299797) (lf 64325524299797)) (lf 778319) (lf 3293449)) (node (node (lf 85837127663781805736280076) (lf 122604673695752) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021037) (lf 7248314380) (lf 139100906021037) (lf 139100906021037)) (lf 108807751488355205487820872) (lf 3195235)) (node (node (lf 100617059360903) (lf 122608163455012) (lf 100617059360903) (lf 100617059360903)) (node (lf 893021) (lf 97859890708516) (lf 893021) (lf 893021)) (lf 16846315731) (lf 9663873040))) (node (node (node (lf 22541666230281) (lf 11274879016) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384971407) (lf 122609103093828) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711950549) (lf 909828284765208632) (lf 16711950549) (lf 16711950549)) (lf 139105067245757)) (node (node (lf 1220629) (lf 136351656640566) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 74771354484744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925349) (lf 3359007)) (node (node (lf 221207) (lf 122605478772748) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 1044916484390027284) (lf 1630403) (lf 1630403)) (lf 1117024664621449384) (lf 3506553)) (node (node (lf 57727112241161) (lf 860285396503117862) (lf 57727112241161) (lf 57727112241161)) (node (lf 925775) (lf 103358656905252) (lf 925775) (lf 925775)) (lf 112434676557187076642734132) (lf 1080943082922737680))) (node (node (node (lf 2885787659) (lf 1008900880973856812) (lf 2885787659) (lf 2885787659)) (node (lf 11216124826914795094032) (lf 990900782491205702) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810525) (lf 990907372917112900) (lf 1810525) (lf 1810525)) (lf 2105583)) (node (node (lf 5838675991) (lf 131955220676686) (lf 5838675991) (lf 5838675991)) (node (lf 16644513974) (lf 846758097832804364) (lf 16644513974) (lf 16644513974)) (lf 7047258181) (lf 3359023)) (node (node (lf 8191210140627507527822) (lf 111063492804620) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 6936804515414115024916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1957999) (lf 927831143100301328)) (node (node (lf 101166412513416) (lf 1098983323579875366) (lf 101166412513416) (lf 101166412513416)) (node (lf 7583899665) (lf 91264028901414) (lf 7583899665) (lf 7583899665)) (lf 16712130803) (lf 9298113855443775946768)))) (node (node (node (node (lf 7158066364012550996100) (lf 16643981336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 122609640030256) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 909830483788398640) (lf 46734814781461) (lf 46734814781461)) (lf 16712130745)) (node (node (lf 13892706443) (lf 131953073193006) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299827) (lf 74769206706184) (lf 64325524299827) (lf 64325524299827)) (lf 123709890928797) (lf 17249050873)) (node (node (lf 12550643867) (lf 14965792804) (lf 12550643867) (lf 12550643867)) (node (lf 1548349) (lf 4563795980) (lf 1548349) (lf 1548349)) (lf 16040911015) (lf 3162451)) (node (node (lf 88255274378863047984037892) (lf 1004418175557320724) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614469) (lf 9003001981259928535060) (lf 614469) (lf 614469)) (lf 140753663541480) (lf 14631329882))) (node (node (node (lf 4765048839) (lf 123155772080156) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723173) (lf 891817741928415288) (lf 59927477723173) (lf 59927477723173)) (node (lf 1098999269653364884) (lf 1098999263142838320) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980599003)) (node (node (lf 1204243) (lf 16912449588) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 74774038741000) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827023) (lf 3178773)) (node (node (lf 121506572230805) (lf 105012487815176) (lf 121506572230805) (lf 121506572230805)) (node (lf 138551150198956) (lf 1098989367538040844) (lf 138551150198956) (lf 138551150198956)) (lf 108807751488355205353373736) (lf 3211625)) (node (node (lf 8486285992611741450374) (lf 122608834625572) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241689613) (lf 7248150564) (lf 6241689613) (lf 6241689613)) (lf 2007157) (lf 7600815242275805528080))) (node (node (node (lf 79790579942186610048679940) (lf 136350717116456) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1071961176664260750) (lf 122610311200836) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16644751572) (lf 101162318069816) (lf 16644751572) (lf 16644751572)) (lf 141304224522429)) (node (node (lf 46732801187861) (lf 131953878499386) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813337) (lf 1098953083654111240) (lf 31339772813337) (lf 31339772813337)) (lf 1925351) (lf 3178789)) (node (node (lf 1319063) (lf 12818186252) (lf 1319063) (lf 1319063)) (node (lf 97926681115941660810297348) (lf 801722100888240148) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7181262891) (lf 3391869)) (node (node (lf 31338833158153) (lf 860290894061338662) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302198289) (lf 108856349327396) (lf 5302198289) (lf 5302198289)) (lf 139104933028069) (lf 116557896908816))) (node (node (node (lf 13624270987) (lf 116559775957036) (lf 13624270987) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 122608834936902) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241869853) (lf 1098999263142838340) (lf 6241869853) (lf 6241869853)) (lf 2056431)) (node (node (lf 14429642887) (lf 131955623329876) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 81371108376588) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 7315693605) (lf 3424565)) (node (node (lf 6509830173) (lf 12818677772) (lf 6509830173) (lf 6509830173)) (node (lf 7047028807) (lf 828743702544842772) (lf 7047028807) (lf 7047028807)) (lf 16175194287) (lf 11275624488)) (node (node (lf 1044936279962468488) (lf 860288695306485802) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438020455122562727954) (lf 828755793683021866) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577880279) (lf 774711497837576216))))) (node (node (node (node (node (lf 1138821) (lf 954857684640038936) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 105014769844266) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605361377491) (lf 93465736675370) (lf 133605361377491) (lf 133605361377491)) (lf 2039929)) (node (node (lf 1946296333) (lf 1080958476085690412) (lf 1946296333) (lf 1946296333)) (node (lf 837769598262853778) (lf 1044950575089516626) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725987057693) (lf 9003056058540317540434) (lf 68725987057693) (lf 68725987057693)) (lf 1958111)) (node (node (lf 31337759285257) (lf 136354475212896) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399583387) (lf 101158828146700) (lf 103916399583387) (lf 103916399583387)) (lf 16376463589) (lf 3506491)) (node (node (lf 15100813457) (lf 122605478903828) (lf 15100813457) (lf 15100813457)) (node (lf 57729259970569) (lf 9002857866071852417044) (lf 57729259970569) (lf 57729259970569)) (lf 16040714415) (lf 1335348))) (node (node (node (lf 4630618117) (lf 1117015860944044056) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 105015306387506) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135043605) (lf 108856349327408) (lf 64327135043605) (lf 64327135043605)) (lf 136905641238713)) (node (node (lf 26939175854093) (lf 954863182198259764) (lf 26939175854093) (lf 26939175854093)) (node (lf 33538930286613) (lf 1098953083653816328) (lf 33538930286613) (lf 33538930286613)) (lf 9298167940976811344028) (lf 17248952545)) (node (node (lf 1286173) (lf 860268901815189512) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 101159633616908) (lf 68723570860077) (lf 68723570860077)) (lf 1908841) (lf 3318163)) (node (node (lf 56628540203047) (lf 122606686879780) (lf 56628540203047) (lf 56628540203047)) (node (lf 5033730061) (lf 828753594659684388) (lf 5033730061) (lf 5033730061)) (lf 7718199347) (lf 16644595832))) (node (node (node (lf 11208351879) (lf 94569274638376) (lf 11208351879) (lf 11208351879)) (node (lf 1417386) (lf 122607895412792) (lf 1417386) (lf 1417386)) (node (lf 14430134423) (lf 9002839868166017318962) (lf 14430134423) (lf 14430134423)) (lf 16846250171)) (node (node (lf 14161191059) (lf 1080977167783411764) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 7305658325498614562824) (lf 101717107859607) (lf 101717107859607)) (lf 843877) (lf 3424537)) (node (node (lf 846764701413228692) (lf 945860934235734024) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 516143) (lf 81367081975828) (lf 516143) (lf 516143)) (lf 132506789388457) (lf 3277173)) (node (node (lf 31338833174565) (lf 127556167467044) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813078204559) (lf 1044932977064558628) (lf 113813078204559) (lf 113813078204559)) (lf 66528305913909) (lf 7600833256674315042832))) (node (node (node (lf 92918464454789) (lf 8855364989270316662824) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941189333009) (lf 14966161476) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510733439179) (lf 990893080339775544) (lf 121510733439179) (lf 121510733439179)) (lf 1139548161054572732)) (node (node (lf 85771907383428) (lf 15033172040) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339638497305) (lf 9002839845076273135624) (lf 31339638497305) (lf 31339638497305)) (lf 1925315) (lf 3326245)) (node (node (lf 1269903) (lf 122607894986764) (lf 1269903) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 990873288056373268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15772246187) (lf 3383707)) (node (node (lf 57727649128457) (lf 945860936248999974) (lf 57727649128457) (lf 57727649128457)) (node (lf 925769) (lf 134148203773988) (lf 925769) (lf 925769)) (lf 1135043461982863588) (lf 136349106503696)))) (node (node (node (node (lf 1204359) (lf 12214255640) (lf 1204359) (lf 1204359)) (node (lf 129205167055019) (lf 105015708942384) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206032956583854226) (lf 1098976173398310960) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 13872528070710259417144)) (node (node (lf 5301723143) (lf 8855446056262632734764) (lf 5301723143) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 1099000918718709842) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 123709890978005) (lf 2105473)) (node (node (lf 10330428900450345598984) (lf 138555109113976) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260109979) (lf 127550328438796) (lf 138001260109979) (lf 138001260109979)) (lf 7047274535) (lf 3195205)) (node (node (lf 352291) (lf 1004403881905946644) (lf 352291) (lf 352291)) (node (lf 58829979607051) (lf 1044916484390289428) (lf 58829979607051) (lf 58829979607051)) (lf 7584194665) (lf 12483584058))) (node (node (node (lf 10000343173) (lf 94568469331996) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350181) (lf 1044940128856637490) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916693) (lf 7248314416) (lf 14295916693) (lf 14295916693)) (lf 16712016057)) (node (node (lf 3288473609) (lf 589876) (lf 3288473609) (lf 3288473609)) (node (lf 64325255864341) (lf 747672307484622856) (lf 64325255864341) (lf 64325255864341)) (lf 794719) (lf 3219847)) (node (node (lf 51131384569869) (lf 860278797419986952) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 103361341259788) (lf 68723570810909) (lf 68723570810909)) (lf 66528037642313) (lf 3490145)) (node (node (lf 127005338443943) (lf 122607492284452) (lf 127005338443943) (lf 127005338443943)) (node (lf 761925) (lf 93461709930532) (lf 761925) (lf 761925)) (lf 16443662515) (lf 131952334995528))) (node (node (node (lf 13356032135) (lf 95668786282536) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943849737030778894) (lf 108864469516356) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101255893) (lf 1098976173398786098) (lf 15101255893) (lf 15101255893)) (lf 114852675792889672121417788)) (node (node (lf 14161240211) (lf 12214403126) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 765686710691774472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 843811) (lf 3440925)) (node (node (lf 990895282853224596) (lf 122604674187272) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 565315) (lf 81368424153108) (lf 565315) (lf 565315)) (lf 1080992019110461608) (lf 3375481)) (node (node (lf 26940786663433) (lf 134155384815652) (lf 26940786663433) (lf 26940786663433)) (node (lf 1071978770998018190) (lf 1044936275599491108) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 112434676557187077582258228) (lf 819734300642934800))) (node (node (node (lf 92368641532038) (lf 94562832252972) (lf 92368641532038) (lf 92368641532038)) (node (lf 62125695672361) (lf 1004413780866187334) (lf 62125695672361) (lf 62125695672361)) (node (lf 9224371956933029675162) (lf 1098987168514752580) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 115457138689183988937637950)) (node (node (lf 954848892909928580) (lf 116562057658446) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136901614297257) (lf 1098953083654275080) (lf 136901614297257) (lf 136901614297257)) (lf 1876069) (lf 3424553)) (node (node (lf 1826967) (lf 14965833740) (lf 1826967) (lf 1826967)) (node (lf 963883583311200390) (lf 801722102096216084) (lf 963883583311200390) (lf 963883583311200390)) (lf 8389533805) (lf 10939924496)) (node (node (lf 128105521160359) (lf 1044940128051331110) (lf 128105521160359) (lf 128105521160359)) (node (lf 925713) (lf 1099005860212703268) (lf 925713) (lf 925713)) (lf 1135043461982748884) (lf 1080943082922901520)))) (node (node (node (node (lf 1335435) (lf 14227767320) (lf 1335435) (lf 1335435)) (node (lf 8633913990596238000266) (lf 108864469516336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045651) (lf 101162317971504) (lf 64327672045651) (lf 64327672045651)) (lf 136905775554745)) (node (node (lf 11745239183) (lf 113261375242286) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864371) (lf 127558314983528) (lf 64325255864371) (lf 64325255864371)) (lf 121510733455517) (lf 8658034801)) (node (node (lf 6107144219) (lf 1117015860944044104) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 93465736462348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15638257863) (lf 3162439)) (node (node (lf 1466531) (lf 891817739512496148) (lf 1466531) (lf 1466531)) (node (lf 1053955576127045770) (lf 8117513229723985657876) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 140753663541480) (lf 13825761358))) (node (node (node (lf 1543577607) (lf 10469572636) (lf 1543577607) (lf 1543577607)) (node (lf 59927477755949) (lf 1004406083345154104) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832803989) (lf 990907372917112880) (lf 14832803989) (lf 14832803989)) (lf 8389615675)) (node (node (lf 10738606222) (lf 15033172020) (lf 10738606222) (lf 10738606222)) (node (lf 64324987297813) (lf 74771354386440) (lf 64324987297813) (lf 64324987297813)) (lf 1843423) (lf 3326217)) (node (node (lf 85837127663780156267462668) (lf 860285394489851912) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139100906021021) (lf 108858899480588) (lf 139100906021021) (lf 139100906021021)) (lf 108807751488355205487820840) (lf 3309923)) (node (node (lf 127005875364007) (lf 12818350116) (lf 127005875364007) (lf 127005875364007)) (node (lf 761869) (lf 101158828245028) (lf 761869) (lf 761869)) (lf 16846315699) (lf 85771570872336))) (node (node (node (lf 40133852274697) (lf 113260972589096) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403384938639) (lf 115461539381316) (lf 131403384938639) (lf 131403384938639)) (node (lf 136354475983060) (lf 945857082321043512) (lf 136354475983060) (lf 136354475983060)) (lf 139105067049149)) (node (node (lf 29139004497941) (lf 9150666024534118629430) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 891787497708060680) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1990885) (lf 3440927)) (node (node (lf 188431) (lf 12818087948) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 1098959680723779604) (lf 1663171) (lf 1663171)) (lf 1925227) (lf 3187075)) (node (node (lf 31339370061861) (lf 1004400584578973734) (lf 31339370061861) (lf 31339370061861)) (node (lf 647185) (lf 1044938474622779428) (lf 647185) (lf 647185)) (lf 139104933028083) (lf 100065222246416))) (node (node (node (lf 5033271307) (lf 100067101294636) (lf 5033271307) (lf 5033271307)) (node (lf 11216124826914660876304) (lf 1004423676470984774) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6510321755) (lf 1044950569250865220) (lf 6510321755) (lf 6510321755)) (lf 2105567)) (node (node (lf 12282159251) (lf 136353267253326) (lf 12282159251) (lf 12282159251)) (node (lf 136351858475176) (lf 81368424022028) (lf 136351858475176) (lf 136351858475176)) (lf 7047258149) (lf 3244337)) (node (node (lf 1318945) (lf 122609640030220) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 828743699860488212) (lf 4899528773) (lf 4899528773)) (lf 16175194347) (lf 1335320)) (node (node (lf 127555698237606) (lf 1099000915765919782) (lf 127555698237606) (lf 127555698237606)) (node (lf 7584096273) (lf 1044926379994775590) (lf 7584096273) (lf 7584096273)) (lf 16712130791) (lf 8855446040869469945872)))) (node (node (node (node (lf 2483101701) (lf 16912449560) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350187) (lf 12818677808) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327135158293) (lf 990895278289027120) (lf 64327135158293) (lf 64327135158293)) (lf 141303956283625)) (node (node (lf 11745222791) (lf 136351119769646) (lf 11745222791) (lf 11745222791)) (node (lf 29140480991253) (lf 74770012012552) (lf 29140480991253) (lf 29140480991253)) (lf 139103322218653) (lf 17249050865)) (node (node (lf 14698127515) (lf 122606687084582) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504365) (lf 111055640854540) (lf 33539064504365) (lf 33539064504365)) (lf 16577781959) (lf 3391829)) (node (node (lf 88255274414891845003001860) (lf 122605479493652) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 893003) (lf 1044916484659019796) (lf 893003) (lf 893003)) (lf 17181843688) (lf 15033720928))) (node (node (node (lf 9597689991) (lf 131951865233436) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 1004411580903374904) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 127550597431344) (lf 1761367) (lf 1761367)) (lf 16980598971)) (node (node (lf 3422724115) (lf 113254932742196) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 1098953083654012936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 12987084341976450695200) (lf 3277077)) (node (node (lf 121508719730843) (lf 122604673859592) (lf 121508719730843) (lf 121508719730843)) (node (lf 138551150198940) (lf 120953527566348) (lf 138551150198940) (lf 138551150198940)) (lf 136905372803303) (lf 3342697)) (node (node (lf 8486322021408760414342) (lf 122609103093796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315431437) (lf 134148203610148) (lf 7315431437) (lf 7315431437)) (lf 66528306159701) (lf 8264898028930557345808))) (node (node (node (lf 79791760605864921497911300) (lf 138549740404776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1071961176664227982) (lf 127556167467076) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16644833494) (lf 1098979471933341752) (lf 16644833494) (lf 16644833494)) (lf 139104664395965)) (node (node (lf 83418980732527781374738436) (lf 13825065032) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279136309) (lf 9002812823478508863496) (lf 66524279136309) (lf 66524279136309)) (lf 1990887) (lf 3195173)) (node (node (lf 1319055) (lf 14965669900) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 828743699055116308) (lf 1630279) (lf 1630279)) (lf 16040943819) (lf 3416479)) (node (node (lf 57728185999397) (lf 105014501081126) (lf 57728185999397) (lf 57728185999397)) (node (lf 7584096335) (lf 115454224400420) (lf 7584096335) (lf 7584096335)) (lf 139104933028053) (lf 117657408552976))) (node (node (node (lf 11476885643) (lf 123156845821996) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319405306755432466) (lf 1098987173548294214) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725718605853) (lf 1099005860212703300) (lf 68725718605853) (lf 68725718605853)) (lf 2056383)) (node (node (lf 14429905047) (lf 138552693194836) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 1098959680723648524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7852564549) (lf 3359031)) (node (node (lf 2214797329) (lf 7248535564) (lf 2214797329) (lf 2214797329)) (node (lf 4899528713) (lf 9002839851673342902292) (lf 4899528713) (lf 4899528713)) (lf 16040943823) (lf 11544059948)) (node (node (lf 127555698237576) (lf 105014769516586) (lf 127555698237576) (lf 127555698237576)) (node (lf 120410953392339) (lf 846770192460939306) (lf 120410953392339) (lf 120410953392339)) (lf 16577880247) (lf 11274616856))))) (node (node (node (node (node (lf 1204357) (lf 11677319192) (lf 1204357) (lf 1204357)) (node (lf 129204361732267) (lf 122606955888682) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605092909203) (lf 891806191956049962) (lf 133605092909203) (lf 133605092909203)) (lf 66528306077753)) (node (node (lf 3020136461) (lf 1116987273641525292) (lf 3020136461) (lf 3020136461)) (node (lf 1089973376620322978) (lf 115461539594322) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 8389369941) (lf 1958079)) (node (node (lf 84626873552489231146975240) (lf 138553498501216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001394393259) (lf 103358119837708) (lf 138001394393259) (lf 138001394393259)) (lf 1892455) (lf 3350935)) (node (node (lf 123156108116112) (lf 860278798225293332) (lf 123156108116112) (lf 123156108116112)) (node (lf 12101532526851584983048) (lf 909808493555908628) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 8855513644349823500462) (lf 548916))) (node (node (node (lf 2483200005) (lf 1117024657037197336) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 122607492431922) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262509764628) (lf 111055641018416) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16712114361)) (node (node (lf 26939175854089) (lf 1080963973643681844) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325524332597) (lf 666607516205088776) (lf 64325524332597) (lf 64325524332597)) (lf 1135030266232520860) (lf 1157563659344281824)) (node (node (lf 33537050976269) (lf 1004384089891045384) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 909828284765110284) (lf 68723570860061) (lf 68723570860061)) (lf 66527500755017) (lf 3375457)) (node (node (lf 88859811084653856798556166) (lf 105014769303588) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315628107) (lf 91264028819492) (lf 7315628107) (lf 7315628107)) (lf 16577896691) (lf 16912769148))) (node (node (node (lf 13355835527) (lf 774711499716657192) (lf 13355835527) (lf 13355835527)) (node (lf 1540269) (lf 1099000916973879352) (lf 1540269) (lf 1540269)) (node (lf 16577650887) (lf 9002857882564526833714) (lf 16577650887) (lf 16577650887)) (lf 16846119099)) (node (node (lf 12013723795) (lf 1080980466318344244) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 8560036922513145774088) (lf 135802102669479) (lf 135802102669479)) (lf 942181) (lf 3490073)) (node (node (lf 990879889489084564) (lf 1004418174752014344) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564859) (lf 801722100888141844) (lf 1564859) (lf 1564859)) (lf 136904835899561) (lf 3309941)) (node (node (lf 22542605918217) (lf 12818677796) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998051014) (lf 1098976173398310948) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 68727329169461) (lf 8264916043329066860560))) (node (node (node (lf 756683911430455428) (lf 8855446054063609479208) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695688745) (lf 134153237332036) (lf 62125695688745) (lf 62125695688745)) (node (lf 138003542139083) (lf 1044936275868319800) (lf 138003542139083) (lf 138003542139083)) (lf 1153060609204125884)) (node (node (lf 954848892909928580) (lf 16107044936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279119913) (lf 846751501300236296) (lf 66524279119913) (lf 66524279119913)) (lf 1990851) (lf 3162407)) (node (node (lf 1564827) (lf 122608163454988) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 1098959680723877908) (lf 127008023109831) (lf 127008023109831)) (lf 1126030764498567338) (lf 3408255)) (node (node (lf 57728185999369) (lf 1004418176765280294) (lf 57728185999369) (lf 57728185999369)) (node (lf 598033) (lf 108858899480612) (lf 598033) (lf 598033)) (lf 1135043461982863572) (lf 138548129792016)))) (node (node (node (node (lf 1335431) (lf 1080963973643681816) (lf 1335431) (lf 1335431)) (node (lf 6862972516324592599178) (lf 122607894986800) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206034056095482002) (lf 846777889042399280) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 13872528070710125199416)) (node (node (lf 5301985295) (lf 11677368366) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286643) (lf 120959097733212) (lf 33538930286643) (lf 33538930286643)) (lf 139103322218715) (lf 8658067577)) (node (node (lf 10330428900450345582600) (lf 1008919572671742024) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138001260044443) (lf 7248052236) (lf 138001260044443) (lf 138001260044443)) (lf 6912794663) (lf 3260741)) (node (node (lf 417827) (lf 1004406080929234964) (lf 417827) (lf 417827)) (node (lf 129206509461643) (lf 81371108769812) (lf 129206509461643) (lf 129206509461643)) (lf 62129722695729) (lf 13087752250))) (node (node (node (lf 9933226117) (lf 7822194192156302082076) (lf 9933226117) (lf 9933226117)) (node (lf 26941055082509) (lf 105015306715186) (lf 26941055082509) (lf 26941055082509)) (node (lf 134705007206611) (lf 134148203774000) (lf 134705007206611) (lf 134705007206611)) (lf 9445854497302812360888)) (node (node (lf 87970662170760) (lf 13825065012) (lf 87970662170760) (lf 87970662170760)) (node (lf 33538661720085) (lf 74770012209160) (lf 33538661720085) (lf 33538661720085)) (lf 778331) (lf 3178761)) (node (node (lf 85835946946058649289785356) (lf 1004393985495842824) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570745373) (lf 111055641018380) (lf 68723570745373) (lf 68723570745373)) (lf 62129453998121) (lf 3514795)) (node (node (lf 100616656707719) (lf 105015708942372) (lf 100616656707719) (lf 100616656707719)) (node (lf 892997) (lf 846770192460890148) (lf 892997) (lf 892997)) (lf 16577880275) (lf 1080987066810892384))) (node (node (node (lf 7305658333200028598407) (lf 11274715176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 122608834625604) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711868629) (lf 9002857885863061717048) (lf 16711868629) (lf 16711868629)) (lf 114852675792886373586534460)) (node (node (lf 14161436819) (lf 123157516910646) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 801715503818473480) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 106994141370981130044981282) (lf 3490077)) (node (node (lf 270363) (lf 1098983321566609416) (lf 270363) (lf 270363)) (node (lf 581699) (lf 945837291111481364) (lf 581699) (lf 581699)) (lf 1117020816129425576) (lf 3424633)) (node (node (lf 57727649128487) (lf 1004396186532397094) (lf 57727649128487) (lf 57727649128487)) (node (lf 647241) (lf 101162317971492) (lf 647241) (lf 647241)) (lf 112434528969722038816768052) (lf 9664102416))) (node (node (node (lf 92368641532036) (lf 927836086473228332) (lf 92368641532036) (lf 92368641532036)) (node (lf 62125695672337) (lf 945864786217418822) (lf 62125695672337) (lf 62125695672337)) (node (lf 9224371956933029609626) (lf 990902974870536260) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105595)) (node (node (lf 116558702747780) (lf 119860592590926) (lf 116558702747780) (lf 116558702747780)) (node (lf 12416630952) (lf 9002902895471056437256) (lf 12416630952) (lf 12416630952)) (lf 7315726437) (lf 3506473)) (node (node (lf 1564815) (lf 108864469516300) (lf 1564815) (lf 1564815)) (node (lf 1035941177349128326) (lf 8560090972305744085012) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8389500973) (lf 13087408144)) (node (node (lf 128104447402121) (lf 1044957720237375526) (lf 128104447402121) (lf 128104447402121)) (node (lf 7584096329) (lf 134148204101668) (lf 7584096329) (lf 7584096329)) (lf 8121147479) (lf 8265069165716397735952)))) (node (node (node (node (lf 1335443) (lf 15033171992) (lf 1335443) (lf 1335443)) (node (lf 8633913991695749628042) (lf 122608834625584) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995624981) (lf 1098979471933243440) (lf 51132995624981) (lf 51132995624981)) (lf 16712130793)) (node (node (lf 13892722831) (lf 116559910174766) (lf 13892722831) (lf 13892722831)) (node (lf 33538661834789) (lf 134153237332076) (lf 33538661834789) (lf 33538661834789)) (lf 139103053766813) (lf 8658034785)) (node (node (lf 10537361555) (lf 1117024657037197384) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 101158828245004) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15638257831) (lf 3211591)) (node (node (lf 29140078370853) (lf 1004411578487455764) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053962173196812426) (lf 9002956945263654748180) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16175186152) (lf 13826023502))) (node (node (node (lf 2617319431) (lf 113260167282716) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 105015709040696) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443416725) (lf 1098993765584617520) (lf 16443416725) (lf 16443416725)) (lf 16980599027)) (node (node (lf 87970662170760) (lf 16107044916) (lf 87970662170760) (lf 87970662170760)) (node (lf 93091568025198314593222676) (lf 891787497707962376) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1827035) (lf 3178765)) (node (node (lf 85837127663781805736230924) (lf 860288693024784392) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100905906333) (lf 990902974870536204) (lf 139100905906333) (lf 139100905906333)) (lf 108807456308923179341512744) (lf 3342691)) (node (node (lf 6715398561535624495238) (lf 14965833764) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 892941) (lf 103358119936036) (lf 892941) (lf 892941)) (lf 16309182643) (lf 6346436645261274316816))) (node (node (node (lf 40134926016521) (lf 123156577386536) (lf 40134926016521) (lf 40134926016521)) (node (lf 855780147877691534) (lf 122609640030276) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15034138836) (lf 990893079265837112) (lf 15034138836) (lf 15034138836)) (lf 141304224719069)) (node (node (lf 46731190542357) (lf 12482838586) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 990866690986606600) (lf 1515577) (lf 1515577)) (lf 1876163) (lf 3490079)) (node (node (lf 86441664369572614215221262) (lf 14965571596) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 6936741465019331723284) (lf 1728707) (lf 1728707)) (lf 7315742795) (lf 3219847)) (node (node (lf 26940786647049) (lf 860288695038050342) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510207049) (lf 103361341259812) (lf 6510207049) (lf 6510207049)) (lf 136905641320661) (lf 9664266256))) (node (node (node (lf 2885804043) (lf 11543314476) (lf 2885804043) (lf 2885804043)) (node (lf 32439284441139) (lf 1044943978019749958) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555816989) (lf 1098993765584617540) (lf 53332555816989) (lf 53332555816989)) (lf 2105535)) (node (node (lf 14429642899) (lf 138552290541646) (lf 14429642899) (lf 14429642899)) (node (lf 16644513960) (lf 909808493555515404) (lf 16644513960) (lf 16644513960)) (lf 7852630117) (lf 3162419)) (node (node (lf 2214830105) (lf 122610311200780) (lf 2214830105) (lf 2214830105)) (node (lf 57729259987013) (lf 7748461254658811691028) (lf 57729259987013) (lf 57729259987013)) (lf 16175194343) (lf 1597464)) (node (node (lf 127554691580040) (lf 105014769352746) (lf 127554691580040) (lf 127554691580040)) (node (lf 1728595) (lf 8560118003799113007142) (lf 1728595) (lf 1728595)) (lf 16712130775) (lf 774704900767711256)))) (node (node (node (node (lf 4630585349) (lf 954876376337989656) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 134155384815664) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327672045637) (lf 1044938474622779440) (lf 64327672045637) (lf 64327672045637)) (lf 17249018101)) (node (node (lf 13892706439) (lf 138550143057966) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412517) (lf 801715503818178568) (lf 64324987412517) (lf 64324987412517)) (lf 139103053717661) (lf 17249050849)) (node (node (lf 12550627475) (lf 122608834625599) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504349) (lf 120952453464076) (lf 33539064504349) (lf 33539064504349)) (lf 16577781927) (lf 3490133)) (node (node (lf 88255274414894044026257412) (lf 1098983322371915796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614413) (lf 9003056024455457079316) (lf 614413) (lf 614413)) (lf 1990771) (lf 15033983072))) (node (node (node (lf 10134560903) (lf 136349911810076) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723149) (lf 1004418177973239864) (lf 59927477723149) (lf 59927477723149)) (node (lf 65426781003847) (lf 6936804531906789441586) (lf 65426781003847) (lf 65426781003847)) (lf 16846315739)) (node (node (lf 5570207763) (lf 123151745351732) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 747672308155727880) (lf 101717107957927) (lf 101717107957927)) (lf 17248821469) (lf 3293461)) (node (node (lf 103914654638229) (lf 891817738707189768) (lf 103914654638229) (lf 103914654638229)) (node (lf 138551150084252) (lf 127550597431308) (lf 138551150084252) (lf 138551150084252)) (lf 132506789404841) (lf 3244397)) (node (node (lf 8486322024707295297670) (lf 115461539381284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315628045) (lf 828760191729549348) (lf 7315628045) (lf 7315628045)) (lf 68727597867109) (lf 8855193839290336739344))) (node (node (node (lf 79791760605869319544422404) (lf 1008898681950765096) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941189365801) (lf 127558314950724) (lf 26941189365801) (lf 26941189365801)) (node (lf 16644833492) (lf 9002902921859335503928) (lf 16644833492) (lf 16644833492)) (lf 1153060609606975708)) (node (node (lf 83418980840614172431630340) (lf 14227767368) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772715033) (lf 828737102790721544) (lf 31339772715033) (lf 31339772715033)) (lf 1892547) (lf 3227941)) (node (node (lf 1564833) (lf 105015306240012) (lf 1564833) (lf 1564833)) (node (lf 47834058006599) (lf 846758097833033748) (lf 47834058006599) (lf 47834058006599)) (lf 16040943787) (lf 3506557)) (node (node (lf 57727112224777) (lf 122606687125542) (lf 57727112224777) (lf 57727112224777)) (node (lf 6510206993) (lf 120952453627940) (lf 6510206993) (lf 6510206993)) (lf 136905641205973) (lf 119856431841296))) (node (node (node (lf 13624369291) (lf 131952938975276) (lf 13624369291) (lf 13624369291)) (node (lf 102816619585683) (lf 1099000917913403462) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555767837) (lf 134148204101700) (lf 53332555767837) (lf 53332555767837)) (lf 2023663)) (node (node (lf 963870385950048390) (lf 123159664394326) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550600218) (lf 91262015537164) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7852564517) (lf 3408183)) (node (node (lf 6509830169) (lf 14966161420) (lf 6509830169) (lf 6509830169)) (node (lf 57729259986953) (lf 846758098370002964) (lf 57729259986953) (lf 57729259986953)) (lf 16040943791) (lf 1080958479508570156)) (node (node (lf 1400875) (lf 122606955561002) (lf 1400875) (lf 1400875)) (node (lf 118211795902611) (lf 93465736511530) (lf 118211795902611) (lf 118211795902611)) (lf 16577781975) (lf 94561490010136))))))
set_option maxRecDepth 524288 in
private def p18752 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ae237dc7510df51c863a887208e6f1d743ad471d8eba1c72381c75d0e051cc63b2873089631d9425847018eca1c0237ec7650df91cd63a087448deb1d2c37a46d98eaa1b62000c75500011c6e3aa871a8cdb1d9c33647338ed219b2398c7630cd9133e39984ce8db31cc426746d78e6e133a36ac735099d055e36b81568da71b640ab46a98daa055a258c6d302ad0006354800085fb0d0417e42ff86820bfa220c4b108810fee1a883fa99eb12b425e4bdd868e2f72678c67b19e133be0c88cee999b064c67a4b51868e2d42665c521199533261aa8cc8994b16dc66644fb89f63292651c195194532fe25b8cbe95470d2c551425986960962107c193041d084e0c982128423064c108439986aa0e621c9c35507250e461aa8390991b065464643c989760f221e3c4bb078d0f3625d83cc859f0d2416742d386920b4a16ac34905a90c661a3831886270d1c1894311868e0c420dec191037906e60c881b8837f06440df421583260852142c19505090a260ca8288881f0d5c207440b86ae102a0dbc191036d0dc61a98370889712e422542cd86920b32168c34905a10a360ca828c850f0654143428b832a0a2a10bc193042d0dbe1a9836e86d70d4c1b5436d86a60db21cac35507290e5e1aa8396881b0d5c2064471896e11c2236c4b708d911be25b846e898712d4261437386a60dca204c357081133960c98ce4996b065465a419b8692066a2cec1910b39344e39586c58ea21b1212dc1b7037a146c12d4d1180520d6a668c0e119a20d6a376c7510dd9343e2bd85948e8f173c1ad87110e8d343605e8cfa9a1710d40744373809a14841b94d09813a026400d435b869a0d6a60ecb65183a049c58f4d0784d609b43f14d05869602545514c73883a31ca63ac425083a31d25efc09102e51b4638486d097bb18f41894b4f969e2f745a6841717bd340e28b854e9a0315dc2ba84ea99ff1cac3a7c7510e9d320e256817b08fe12f2170c2e10ffa0b8c42842e185d60b844064067808200b40334b3b87460ef459d4c7b973631ec20d8c8299fb19c433c865e99f70d3401480df19a20d6a469c8d3103533e634e866099ef2684546841b14d130de6178b67083630da67ac3550aca13aa18ac3470629234e42d82df11a533ce25c84b508b133c6339866299df01040de4409896e12e4204451f8a3e146c3454be9840a0c4a13dc18f04f52c0e134889c847f08d411f8b0296a318f418a4b4f97d22d3c2098b5097d3108420d8be899731a7465c46b38e4a1aca676c02d00d533ae1a9851506dd33a60c8851703710c5e1a3831699cf0d1c31e831699cb1594040821499c71a3c2e1864a99c3060405a425d8696097266fc4f30a71337612c8b378b0615fc2754203831a01cc10143a7966e0e9c59883a316790e9e59b83a707422cca66dc38509e60d6a1d3c3a7166f2ce459b83b9165d33665d68cd911420b8c45c4cd9975a202266bc3a9074a31e2388c7250e211afe39286be99ab189c17b4cd38cba10cc2f34cd18e261b0638386c0991f14846474ccf812a02d2660ccc30d361a2a63fc353097612e41b946f7830a330205cc7550ded02ce05c815d016502c604b80b089ef13dc27f84fb18fd13de5f184f717c93336067840e85770d0c15d46b18d621c32665c2bf191d332608e811907251bce3b286f2998f057c0b780b0998b1ca4365c75d0d95330e31c863709d5330604a80b6837706440dd4c8f8322323a00ac561072a0e4400a863f09d50f2e25d80a1079532fe31f840108d932f604a80b28e5b1cbc3964cbb868e191465cc5750d1532de25b83470c8e1a2a65ac5b7019e0a220a6c5a709d617d42f4414b829605640a64cb389ea0672658cc6b195f01743abc6dd0d631d5c3584cad8af61662655c1890db61c2c39c819d06b6171429c4ca98d3a197a653c1df18d532960c48023047a067a39fc74b0e7d066e30080fd05a10096012818d044a14040cd4ca38b6a191c1454ca182f6055c25e86d30eca1c9a64fc0e10d7b1b843a086bc993b184430e868a99371b1c3978752993315e42cc4c9782ba056c12e867f05a52a8e2bd825c81df0d0c07885f1057a183437e87650e9903a6077800701d101be0378231045e2a8a037ca9b046e2aea036c06f000601b264ac6170c521a2a649c3551925167628b81ed058a01240de45978b2e19cc2ce4c938aca02041ca43cb8b0a0f2a333c34b04b51996332866f0ccd31860ca8c608e2b12ec1e546ab8d561c52378c7550de11cee28583648d5b1ab439d47178d5a1c5a374c7570dd1095e1a582568dcf1d5437340fb81ee03ec00d4c9181f203d400d4c8f809a06f23acc7010eca1d62646c0c3051117b603180650035179e2f684d50bcd2eb65d682e905ba20325d6c8d305b6206a589cb15162608f45ff4b15846208bc10d8b1484572c0c5dd822b1759319e2c9859118cd318606185ad0511314e6468c61077a314a646c3ab074a316a645c2bf05e531ae0c4819a988b31146358c8b17b20a446234c45988a0a9c14782a3178d322664482a705462ef2645c29505562f02635cc6b188b311414d82b1177d31165e88297188932265da82b1182d31ae5e48c3f053e313a60fcc6b0b22163460f4c6b9842164c6354913990e1fbc3f6c91307d61fb23f7c3e307ce0f3c3f74c8787ca0fa41e9890e845308a411a823b1759) (ReplayFast.packedGroup 6 0xa44137860505e62832012c01d06fe32c41d7801d06fe00e450286af0d561c2401286e30d660f5402e4025804a25ea357c01d0a160dfc01c83490d5e1b6c39c805f068614e4174860505e6290a658c50b196234ec54183a512f534ee1a3834b196b1594040821699630ef41d18cb1010225ca658c3470696085c10785650432286663586dd14321ab44f9c58f0a6d156e285834f0d561b64384855b0ab20f041ca8a8293db34e429b49e98ab21b62487c4dd05191fbe27a8d3b068512ce054822f1961055e259808f02ad1af605e829d0d790d061a087ef121e0f543f549e586920d2c4eec521009a06fa4edc0270552041435e49d786920d2c1c8839313a7136c00581be9347110c4c3c04306e124b61a38349019e16dc14648d38b5a0a1a13cc279134522ae00980ea84f3234c4e982790522275c14f8d8b13e5228e6c1819c84f332d413c83490c5a0bca2e5c5030bd109e665a88d313a636040e0834913da13d44ee802b06861b8c37087110e6a09e41c2892d05e6181431389f30b46173c21284110832261c4f2802d1b1109e61a3834906b6228c455841104f2362c4f98425083e261c4f480e905e6050c30289db1afa172a6c5c3490c4e0bca35ec0df0d7a0d0a6c2c3770a16337a65ac9d70692336465a86231b09362606280ea9b0b07d46c04cb5996a00ac4ee4cb593ae27cc1a48cd9196a261c6c088d313a6168c27f86050382067437087350b9e10446c2802d13ba03ac20c80c513c936160f98d80996b0d2466c8d8111a6274c2d184ff0c0a0704013819d0dc21cd42e7842513b9234e6c081c1068e0d241438cb511a616b44f2898713e6107415a802709fe067437087351b0a18141798cd913ad361e0cf8d838b9e1cd43704d81934636041a48d83114136161a38349050e167c2d685cf13e5360e1a482ef1b0a275c42782df101136066c089d30692360a6c2cd8113a60d244d18d8385220a7c4eb89f30c4e0bc26c0c34706920a1c46985ad130e27cc15a89a29aff0d241a58041036d35f6456832111ad34a66948c6a9af713741b78d79880e112a6bbc6a10a9216522d8c5b50b61193631a864c9aeb1a946b9c18509853316338867f0b292ee600e81db09fe0aac3abc05f0eae0672323c1230c8e11b2325c6930c95024e048809300350bfe1998ce684030cbc10082fe8ec3076c5dc4327864e1d82570cae1198a2f340eb8c12998b07940ef8bb495c32b4457081d915652c860bd811508ee331467a42bd85c603c42f882bc961b2c3411e823717712c36590823116192c5e6b98b1704622c126b9c23d046e2ed26b8cb2b045e2f3a61ecbeb187a08bc59f45318a6203ba6b7c0fd089531be2f78608819b0e9c3a08c6f077a3202064c0cd019205ca6b6c005001601aa6a0c5450b2d344e337859897fb1f941ef88f49233084c2be8d12922f161405083cc922b2edc58c822517f91fa63f4891907ca24523f4c3e907c6245a2a9c21300f202d22a8c3351a810d061e883eb07c61fa2097c11b16a1041e2d685e8814f15442688552814b044c1a08179014e04bc05280a90d521b1408340a78d9a1b2436284b1014e041a6b0c5851ac135ae2b182149ad318cc3264d219a4204da6b3c29f15b5328e33c8ca305a1359601680689ac7095c1058c909a1309fc6844117822e038c0a348d381860a12325ccf511a6192a6b0c0a104b9357e1e58ce5192d357600680e482671b440994761822618d43b081329ab706a412e816b05a535660d182d917e1355e1028c978142325a6aac02d007a006a6a9c165016d344e2b28714990705ec06b8d131905354608e84910291353e06180ea9a9b134c27185e89a9734a41ad4d178d3e345a6a4c6a51959351e34e8cac9a8b19ec69141b3836609fc00d4119822e04642f64d43822e046400d4d418236339a689cd13021d34fe21b80ea963b2c7c58d83a1163934f62fd868a8b6316c43454d3b8a7234e635686dc986330c41dd83a9184d30c661583a5186134de2b182169a6b18ec24786629a670814691816519cd34c6102866f0ce60c5c0b28d2285ff044c31a82fe9a5f0b4c66c4d2d84ae09742bf82149a570674694c6e50e2511be238846f07fa12a2693c093016d349604a8d23840a199a690c6cd0d8a04223b0c64d0da31b443b04d1f842e091268ec09519c1346e02081ba9a33145c0dd4d17830612742614d158a420dc266ec0950ccd3316662813299b702546504cd78a06153a65cc113026532ce1d78b1a995702541028ca18af6199a64bc5850ccd2fa628b8cee8cdb1cdc33648d38e6e1ca20e9c1d317711b5638886d4807f305460883bd162d00f601e803f02e51da62bc83cc8ecf13f43a347658af2166a3b1c48519e91d7620c8b608eb715ec12c4755819e16dc145475189fa32aa3a5c4ad1941096e0c8825a8e8b0d2c66e44bd8d2e12f2077c2e301dd1d061d58cd68e77007c66d472f8c7232e211fc23b047d1c961a58be885c30b84469471f82be325a384c34f0e750d0e0c48cb2802b0d5400a42bd86860af20d3c18b034d0ae61a182b885f70d0417d424d868a09320cec189033906660c48198833f06240cf427d831e09f21fcc35107f10d961a783648da71c2436941578e5e055a38cc72f0e3d1b3e39786ce8e0f1cbc38c46c78e5e1b1a372c7070dc91ad638386b48df31c1c37c46b98e4a)) (q (ReplayFast.packedGroup 6 0x24a2018c349069633a40f789e5006226e44948379125205bc0af80af0d7a1f5a018c3490696145c0df803119d207040f789e50a020d94148856704f624d450483790966257a1b2c50106920d2c67481c1033a1b8c38883490696145c0df800d000633a40f783651a7e253a1b2c3490696145c0df800d000627941b28a7d06f2163c1ad436586920d2c28b81bf001a000c69f4343919a0b8c47440e781be016c1a4834b0a2e06fc00680031a7e299a06fc05b031e037c073428d8c46152a073ca670692039a06fc349069633a40f78517037e003401881c113ca0d9406f80e7133d037e01585010552067437186bf0d661c441a1835b0ad6037c05e80bf051a15a449a456b820a0dd449f428d868e0d24496828d0b5a2a2a1a1c501055215ac1ac83428ad70d24073894e86cb0d244e580e78c46336202dc18f06920d2c28b81bf006233a40e081ef13ca039c02d84fd0ad626e4494898306f2007c082842506ca1ac41ad456b89fa0aac015819d0dc61c442b8856b020a26541bc88ac8ad713f449f8925084a15aa2b8c4fd00560aac0ce86e30d6615a42b8405b936a24ec508899109fe0aac00e8105033a1b8c359805b015225a2073c18f06920d2c28b81bf001a000c67481c103de16f44da80e7086a03aa073ca5909fe24ec00e82ab033a1b8439a86e30d722844006800312d208bc05486ab0d5e0224092848b01ce174421685a114a91abe039807513fa34ec52846ab801a000c2c745bd86920d2c28b81bf001a00c40018ce9038207bc4f285bd0b1e13f4355801f0d5e0d6c30387130dca1af4155819c8d7b26ac05489548d5f0de453983b914f11aae4a483b9129516f61a4834b0a2e06fc0068031000633a40e081ef13ca163c2de4607803e181a2dec4fd0b7a26e44d5892912aa007c1bc80a90c0f0d6c358805c8b7b05bc0af80af09fa0aac015819d0dc61acc388835b0ae215a402a84350fb515c62b889208b1f1044075456980be016c1bc8a15015225ba0c7c349069633a40e081ed03de27944d78a0d146e24dc51d850100560de42b48c6b0dc61acc0c745698432086c2b489fa8ae30ef44a5418f947628344b18039031d15a61a38349069608444e9820e804b00942b484f509e626d22b4ca5d0a022712012c02504f114d60798c6f08cb326c08443c184d2225a1c5c4251a190d9601c805e8687009c08281db0ead063e054805c8173000c00680ea804b009405c8567031e28142b3829f0ae1063e4da829f144902e601289e50172293452e89b514c2142c0c7893b06fe077c00e87170339063e4f28a4d0a1635fc0f581c1142228dc118858f0c0e066469c8534817300944f283431b0202e41d789c70056063c4a58d7f03d60704521819d0c0e1b743568d84831f00ac1bb850b0b46063c1a6803903be1abc39c86ab0db20d6c1b2841f08320f041c58a8f150e2a0c23289d6868700944f2834314ee2714516802b125a15a454281c10832067437187110ad70dd41ad4343869a27941a189b9145229e40c4802b125a15a453781c10b4210640ce86db0dc61b8438887350e7617446c4856b0db10d0e1bb86bd125a15a40e08343138e2a1c01584190ab7352c0ce43438ad2070449683770a160d341a3834906960d0c4df85a10832156c0df84db09ba0a3400980c3042e260c4d38029031a156436a835a8ab70ddc1a6834706920d2c018800b001a0104146892909c61cec10b870b134e06342ad4569868e0d241a581b7037200344874343805606241bb850b069a06743a886e30dba1c44356835b1b0a14dc2de85690db1009601283428e2f1b7435685370b1e284235ec57114490d0e1a185670ae30ebc5174567868e0d241a584cf850e0a1426e800d037d09ee1a3834904f50d0e1a3834914ce234c512427b9452234c53e4025804a030652e80b9875e2a4a012c349069600946588d890686299c49d8a611afe07ac02081c1142228dc0df82310b1e0a4426884dd03321b6c36e80b90d5a14d430285e9082210ac21b8a551322169406080270d7a0b8c13d434393ca0d241a5802b099e252c54b8a791afe07ac02083770382290c0df829109a213741a186e30dba1c44356835b1b0a104430285e8899f00ac6c489e50746159c69d84cf0aaa15646c189311afe07ac4fb89fb0b1e0a445008377038227b40cf44cf8746159c267859f0b4a15c22b3c02b1b1227944a18a6b0ace35fc1bb81c1143115c61a4834b0ae207040db81b91afe002c26d8945072e11941dc89488ae315c41de89208ae300ac6c489e506920d2c02081bf09a2136c6c18c6b0dbe1b7439f86ad0ae2163c384c3bd12b515c629b85350ae20ddc302864914fa29bc21585e2899f0e8c015834d1b12063c1a384cf0dae1c5c372870903820d0c63582910432089c2b38ce513f607ac498470993ca0d241a581b7037235fc018800b09b624fc4a1839506ee0f043844d8993ca0d241a585070a1606fc020893e8acf19f41a3868706920d2c10c8d8309b6159c0df800b041d360e1a3834b043208c4113821113ed009601281df196100964f28025149a36061d78a78804b0094658c9b5140b0ebc4e340258a160dfc01c801d004a298450286db0dc61b7435586b30d5a1c2402e83e10a6d2816635823d12d11ce600e850b06fe00e41a487130e1a1ad437286ad00ba0d0c63585370a72) (ReplayFast.packedGroup 6 0x12dc2d085a30d76329401a40778a4a1abc4dd899f056a009c2788a1703b206743708735126e293c30284250b9d01864ad8a4f12b624841de8a7a80bf13d40ec80df1a720672019c5070a1a142c019892f12b6232c286850b006624bc13d850713c21bc414e82a9006a11d44a540338a16143429286af0a161434019842d133d00d625c84bb074100ce045850b0a1a26d41c2801f0a56142426284c90996133425c84ab09761adc4c4805f082210cc215835b13221aec38580bf0e360fe41fd846108c626e44a480350206040422087230da600cc0008077040500d6286850b00be10ac35d843313221324208808b0d6e262405f89b5070a007c262835b0e161c6c1fd846307f21c4c35a86c10c4e14ac28484b50956037423b80350a52209202fc955011500d6030805f02f200d401986a90881022e465850b0a1a252c293899f136a0e1400f84c5099204140458411086610ac1ad89910d761c2c38980bf0e361b041fd847b01b9022e082850b0a1a149c4cf81e7136a0e1400f852b098a132c26684b5096e12ec2058cf30d76181420d80bf06b6208c40f88210e161c4c386808b0d821ad435680dd00be14ec08a8477006a1a643a548cb8a16143429286af81da2482293c27b05561bc2216c27b056a1bc213dc9b50a161434216827b0822109420d899f08161aea13dc27b0a161434293899f0ba3189c49b4527885a00a429386f08a5712e425d891f06e62472293c4c50992149a216c50b0a1a09ec26284c90a4a13bc378842d0d6e00ac35d899f0832149e293874706b614a46954527898a1324293852b114511d60f580410d5d0e86515837313a909ee286850b129612d425c83a1127611d449785d10d7602fc13d46bb897212ec4f3837314e11746292895309dd11d633a84b509721a0429285d10742254c4c4893b0a16253c53889bf128202fc286850b096a12e422e84570bba10cc4c8847501c204a4490447589921aec38d83fb08ea11e446549bf883626d24a0c0270de10e861d086f084f7115c262841104f626d21d0c50712821434285894b03ba254c4c4816d0d020b4425a84b9145602f41d0892f12e2276a1d0c50d0a162784283868502e201040df8667129226e433a84b509721a04292845d08ae18bc21983a11369250625c84bb06d524be25c84bb12820dcc4974953896a12e44a9899d886e115a4a9c5250cea12d425c86810ba1252e25c84bb147a0dcc4ec4921897212ec490475783d633ba2adc02b0ab51bc625c84bb137d1ade31386b68dc71b8c14882a314451b8e51a829714410e861d089908d7300dc3ab46b7896a12e421b84548b4b0afc14340df89ea076406f44ef81da254a217c14301d106360c684ef13d10be6215840a81db03b417c83bd13250ea6217840a85f303b44e389d28407280c1b989ce81db019c4e44089802603b2033c3a9126a275c35c899d0112019c4a58a88811312e425d850d0a1610e2033c06712921b8c27a8189096e12ec10185550721019e03989490dc6008c27a84b709761adc36d8c6b128a07040e4894d13e200b403380a3011204941c9801301c9080e1a886f10db2080c2d285a105f228c44bd8a988d731ae41de8a1293af0ea44a486b913f11b8e11e8225140d1ae61d486b9076e267235cc6b90dc6274e1de83bf14b51b8e54883bb14c91ae649a8435132a1b8c35c822f004612d425b84bb0726128c0388125015602224e5c0c301c9265601184f5045e076463543a9875226544e3c43512c527160a184a2928b13d4653443994f60dcc4f84431828612d425b84391289031621880c4937f14342858999934a0dcc4dd499593320eac4ce4989897212ec286850b13120dcc4cb43a9932a0eec1d449b9897212ec286850b13c60dcc53643a98752294a4dac4b90976143428589af93be0dcc52749ab83b2284a4d3c04100d5267e25c84bb13ea0dcc53f499595020e9452d4991897212ec286850b13d60dcc53a497b8b5a25e6061828a8b7b14042de4935926a297a4b8c41108ad25be2088963896a1c8625c84568ba318bc22e408d8ba2049404646a98e421aa24afc43519e510b621680c492b7010c63f49558c4e33ca4a7c4b90976243a4a5c4b9096e12ec1c983910026138c2074949896e12ec04085650731251632e84a4928716b4145493f8cba129a046c649094d022e045808d000124ee25c84b7096524de25a84b908b924d64bc83bd152924c619b8662925b181422c40c5897212dc062440b8b561022062c0c5081512ce1ab8ca480bb14dc259805c925312d425c89258c0a1172490c97106e62562487c04306d9234e6188b1c8ea312043048cff19e91cfe0c881f48e73013468a473383ca27ca38bc03b034d067e11c819e8e23327c27d46f9860208520cfc2af024e327c0cf46e989b606ea36bc565072d039e27780e71a7231aa36ac337048d1afe19882468d7b18ac34546b188be1ac4350868a8d67128408e84a88d63117c2fb84568d5f0afc0de46ab8c0235ba2dec02b033d163e0e18c6a8ae31ba436e456b8c4e334a0abc1570e6515a61d1897a896709a40d343658c4e179a13ec27d0df21b5a13dc105070a33ea13cc16f02be02d20c7c23d18d5039e285858d06f614da06fc5930a6d016e130889a806309a4403402584f20d241a5802519d207bc0c7805b01be039c018802b003e))) (q (q (ReplayFast.packedGroup 6 0xdfe3138504806f20841bf86c10b2207b42a381f10382140c05184ed17c62aec5f78bab006e0e0c43688870b8a181a410c59110411da63b4880086ff0dfc2c886d303e220862c98bea86ff14ec2c2886b06fe1644369881f0a8e220428184d117c62aec4898bef06f217145f3887b089a0daa1bfc53b0da607dc0d585850812207c2c88beb06fe2aea40fc2f10f8514e600285388feb16445e7474b830a134c26886f70e951e56182807d1a591da6422805910ed0dfe1bf8be68ec3211413388688e9702dc3a3c0970b0d1cf624c865e8d5305dc690453b90d209a43e043898712320211ac53b046a1aa239dc8810a6f21ac1748800846b14dc2818bd5046a164443f473381b220ba391c43308bd15b6313845e8a6f19ec33986610ada14da306c5f10c1915b611a887f046a15b2389c12308e11c460218cea8dcf09ac42c46d38f8209c4422456d8ada220a354c53b17ae1b9c3698233179e1aa45f746e78a062faa369c2330a7619ec33986610da62fbc5f585470dcd1bc604a82568dcf220c44085c310d51b4e29d8beb0d8318b405346bb921222dc17488188d6f242c48485c3116d1ad6131889c8d5f09442c346a9854e21aa34cc095015d1a261d783b7161114ee119859310fd14e600580688a6f0ebc5e9452b83020512294c04306dd08ce294823504662c3a294cb07046e2f5a285c4d309a2142a293c85d065e20a2057c181015d017601b870b0e261c3437386b50d5a0172285c2510376002c109450980fa084a283c251042113360118710899719ec68941b3832a06ca264cb0d1879067e065819e8203009c080405f89e6017a25ec4ad097906be07c81ae82e318040b844c58bf635e223dc1831aa111de1a6873a88eb025c3b4408b811627ba231c15902ca02d2230c795079e1e4222ac33b067e046c18c444195c207540f18ab881d700b407544398a22144c34542bb8be20aea08ec11d08d910b633f867b0b723402207c00d01ee35ea205c1f100d9102628c836e8743011c0b942ff87c60f9c1f287f4835f06bc16941e783c2079c3b042f991e20f6c47242f184de21da13dc41f084a2e620d3c50d034d096e12d8c4b056a2dba12dc29f053a2e7a101c02503920714520419f82d2059c0c7c5b10515063625d809702e505c62158d6e824f049c0b888b101aa20520b8c0db01ae2022093c7f91062036441c41038aca020424b839681cf15f427540e18ce619ec32f40dd830a02d205ec2b5054226b202fc3771a2100d602f8a6500be149401a808381da25b201ac05f136e00d4041802701ce08c4509408380be26ac4db405f806a149427983770206017c04180bd03ba26cc4ab80ed0042049c4b780bf054a334205ec08300be040c05e803506ee13cc4b78029017e0d6c38986c10dca04044d98957054a063205ec52501c1020e29280e1017a017c081803506ee13cc019896f005202fc1ad87130e1a1b0437286ad020214e404180dc81c312d425c899d09dd037606e82e901c102f602f81dd020600d41bb84f30a4a255c076802112de02fc1ad87130d82020c06e82e501c1020e25a84b7024a24fc4ab81291385017e041862700be070417b40839362017c0ec8a0e80bf00d41bb84f302e200ac02f896512de0d6c38986e5132a283a02fc171005600d41bb84f30116149431386b709de25bc1ad87130dca067414e808300be063c4ca80bd1299017e4b0805f1245020e0b8802b09e600d41bb85250d6e13bc4b7835b0e261b94019870d0d5a14dc635870b020602fc0c4834f0072181c000826f010625720b8c17112ad063609380e082e300d41bb803309e61494076802112de0d6c38686ad125214e2081c03506ee13cc17c852512ea03b4010896f06b61c4c37289c1132a286a080c2a9033902f602f8a0a81771a5c590408b8a4a022c0768958811700d44b780bb13be13cc1bb8103017a27d40458cfb134a0aa44aa89d8811702f44fa810312de00d44ef8377011613cc1ad870d0d5a05b4340810119e618143138d8513b20b4c16f88a4820302f44fa810312de00d44ef8377011613cc1ad870d0d5a33cc30286271b0a0b944ec40bd820625bc01a89df06ee022c279835b0e1e1cd405e89e7096a12e42d081010c9224b42e44101820612d425b84a1020227aa081c9f1017a279c4b7803513be0ddc04584f306b61c2c08089eb086627d42d081030746278a081c035069e00cc4a489cf031a27c2080c9f1077e256205ec96f006a277c279808b06ee277c25c84b706ae32944ea84b5017a10ac4fa82a10b4624943a340bd93be12e425b8357194a275425a84550816102430289f50b3e0a843a340bb897212dc05f80bd13ce12cc4ea408b8056269202fc1eb00bd01de10282fe806b00d4033c4b90976266201ac035125e019c1c2806080cf019c01a892f006601dc00e84f50e6608c439e86e5128901de25c84bb0871019e25c84bb142e0dcc4e84061897212ec4d7405f857e0bc201ac94f006a29244dd8067124100d629286af129e27844dd86750a4a1a142cd8a170082018426e868902e2009c02f829d055200d44a582bf03d60a1c180825a80bf164c01984b50976231446483d700bd019e4a7807700c2137429284f500ce022c013819f0822102c35d841b149d022e25c84b7017602fc20786ba80ef018426f899f0116253c03b408b8972) (ReplayFast.packedGroup 6 0x36c0428afc8cd306541ab85b709d5183e0c981910de1164e2c987ff100a036c3fb460b8c1e19a430547518cba179a220c44103c22b8239ec89304c21f5a335c7e104c22262318c63107ae2152304c72b0e521d3c39b86090cd6338a2f7c3350cc112be03c821282af0f8c1e88910806f00dc3a885790af61cf42a286310e32097c1e7885481e71a3c1a2883511c6238446e8177095e18cc08a80f30bde055a38cc895079e224a336c66d1ad1193e44c825f10ad171e1e883e311b90bee31a82fa884f121c1ac80d90b8e193c21387190ebd193e24385c70c9d053e043814e8c63214c12f889284fb07640e18ac6834b18c40d2827c8ea300dc3a5c5790c9721e41e7887689031a3c240817f0c9619ac3a841e583ca07340eb8ba88dd72c54375473d8b2e00da399c5e10e791c7606c848706b2042c213871d0d85119623286088e2f021c06a856f091604d4368864e8dcf03f416a460d8dce183441946e781aa035c463460d81b2210a2c9c5930e6620aa2c9c0d501ae21c2287c59304b7096c2878bed05420ad45e2410d81e20b8c086860c8ae305ec1918cb88a770ba4427450f84b62d4a1f9cb5904362d52131c3590912035c5c541a783ee06a417981fc81df14b4077419d80b614ec43f4197905e1d8443f414f81aa04d2051c81904c6201a01bc4d107e6161401b814f032e20e4118822f01460674059852903d607c45888b3f034e2cd21f9c0a31072065c26984d10b0e24fc04b8975016906760518037107208bc10d8231029e13441f9819d032e134c268858709db06ac48143f3814600dc41c822f043608c40a784d10a1e06762c2819d0a520fcc0fa82511812235460343f389a216140ce852904920704276850303de2c445958b410ae20fca0cec1f304a20674473450f90720f8c49f419d8f8a2b32051c19d014620e4131814f032e143c41c8037045e08c440f450f83e225142c2874b11ca135e1ec88f084e70c240b9419d925a20e2051c83904c600dc0cb814f09a61344051854703ea06742c38097125a037444c419d84a22c52051c83904c600dc117821b0462065c0a7892d014607d4373889d0991028e05181ef033a336459541ab812e03720cec06509b219fc169816309ae09cc44c40a38146070427681f3034225142c281ab04a206a438b84091802143c6028bad180e067401c8379195d25163a58898913b098c49f852d113924b61f783dd109a161446e4839907221fa465c0cb02e522261ec83ef1111043664d810c907320e443b48a598a62cac59283a3164d20e60cb883904e70614139488790ee20e61f7887c8ae300ac0118b3287e72cd415583f30ae20672412c0fd05a5207e2c98b3e885f10d421740ef8d2a03ba407c02b03391fc600680688f8b0e0c6024717959a094456446e784a2164c604450f803a00ac5654197832e1fc40cb805b0b0a2584137888687e7143c38b419790fe207c29d8585032d0dfe0d482f2832f0fcc1ec87c482a318b41bf414f806e053c0cb826d02a1065e0cb8858826704540998d68832f053c417858507a621520a8c197116d053e43f87610b0a21e41ec8876826b04d40a78136821f183c3a986c70217043c0a8810a8da7054c0984607845a08c41178b2c8a171b9c369887e8a0f0dbc04e8256846b24940268585081100de01b892d046a181c28588a500c6141c0f785070a8e203c33f827302b634ba21ec43d08b9141e37584d309a219fc0fa82510a0e161c0df8301012e0b440ad80b484e7134c2688ccf04e51c7e4b7893e89af135c26a867f0e3e0b4c41c8825059d1f36405826f0f9a232a46ac37b11cd232e13787e4918b047c2f6450b8c0e00dc41785850dd6142c46248518ffa214416d884e918b203c4a581cb10b209b442a83d9125d229e0f1882783962ea23e6c7b305c60ba43e6480f962e2f3a405c80f1172229c171880a901f209c17482dd101d209e46a82db104d1efe3df87bb0d770f743de405b80b609bc13187ca8d6b1aec13186b5100e0ba4447474785d62062375c8c51195181e4968607128909ce3a380b4834f00ec05181c10492069c37586f504e52516496894512ba1344031803709922084473837b12b20dbc231868710ba06344bac18512df0f8c481496191ce09bc3eb495d925a00dc268895c92b7256c5f1495d9042016c473858509920dec294895882e305c422e495b846e2c224accb0b12a708dc5f3494b975608dc57f46e78dce341c13787b8928b251401b882f0b0a24bc4178095104202d40c2891c928b01b449649418d122f8c1d88b0e927f239c426c263112520be417826304da2132497c8e704da214a496c0b311490c660918318924b01340dd4921955a073c55c491f91ce247647983d712052296452803691972ec410f8b0e918b08dc1108b00914b22943f8c05b0b0a239c46283cf0fe123161ed88f2914b098c13787cb0b0a1f5c443c3d90fb11cf633d86730e791e560b2879504ad2176025844906e120e641c816b1ac520e634386850cfe05cc68482d480b7016c3f1482f90b2097c44d46e78dce341c3df427b971a09ec5cf45918b2616445ce42b781b2171415b48298d1e170c3044037806e21fa3fac4730cbd00de01b882110521fd2412c0f505151fd64358801104a1fd2414c5470e761fd2412c2e51089208e422886b05ca2002303c1f10d81)) (q (ReplayFast.packedGroup 6 0xc140b94149829210d40a24113867a091a079c1130a5a118405980871a8201940794461822614b40438d75030a116c6a085790712091c23081110906091418084e681e70d5c0794305860a1392296c319022512763478906863315e40d743138d0e1a1406388ca841319ec339849d1261044e18980b3010e044c0c0848304110c4e089825f812e3382104c065048a091c10484e68227021c12f811303560af4189831906660614241824509cf1a1c342847d09ca2f7a256c12111890c6633d86730cc2198c24c85e884bf02cc08981ab00ca021c123833d0413097c1ab867f048a157c1048301095a0c6226fc097016912b60f582f319220b52089c1130263240c1f188e6822704c408987e905d222b41f788b48227044c098c81707de2042089c0b30fd21a540288087095a137c18d8333048a11f404880b502ea0fa447288b50a5a20ec46c80d50226042c08786c30b761b2c09880e089cb01f423e44df8cf619cc33087230cc512b605987e900a2137c34a84ac89bf0fbc15b88ac895b239445a8907118e20ea18cc3190b0e146c0fa42b981e20ae2246c3a5171d12162d682888903025c1e4417f916e236c18f883c82f705ec0bf87f888fb157c10b4427800a347a201c51906d50c4e268831287e7082419e40d7916a241c41d881701ae24021c4c793079e1e5a1acc15b10e10cc612282470662085a1abc19304890c9e643891e86331a1c33d86850ce610e4402831389a6161a15bc83511d620e447242618cf619fc27385b90806006a12fc4df09c9053e343867b0d0a19cc0a7424d8aba0e5211bc3eb07a21eea023c04706dd08762af8212840301f40b9415787222cea0a7c51f037d028e1188c02810f06944708087029e028a0aac3591029053e04380bb8af220441e78812811f05646a94087811e23840cb808f109a238404380bb0e3e069205dcd170175021e04781a5109a23840438909116e1ad441e847d1205021e04380bb04c219cc0c287c4810f2134047860d034a08dc4708573121222dc35a883d11f60ca42e280870912053c35486cd0d92055436286fb0e9e1bcc08582b70c16014410d852503ee068412640bb811e0694426826111c219cc4858909116e1ad435b832b0176055c1008481120508060c0881e82af22dc485832b12121a3c47d856f084e24fa05dc90b0656242434786b70e2e20f2047c08f0af223d41e788e8811f023c05d857904c219340d740bb84c2023c05d85710af2069411b825f11c2055c318864e835f171c47883cf11c9055e130808f017615c422e803711c2055c2ba85770af209840d28037016607c43b081af19b1055e05985750aee15e433f80630a52055c0fa81af037d055e17981eb0d5603f433482d481e706142bb85790cfe037423180b302d6024429480f28177098405d8d7508bd02ee074812708be09844708575030a154c2bc81a50176055c10e822d1685055e5ab8221170503ce225835701e502ee3a883f30176171445783cf115903ce2bc86870d0a19fc68080fb081e201a047c08f01e609840c088e10aea154c099c6eb034904462198429085903ce2bc8837079e20d205dc8ed079e237a047c23704c2023c6ba8473017612342268579034a1c6407988f7079e23aa079c177024a15e40d285730d1e03cc043856f02660f3c47740d781aa045205dc125034a1c6405d88fd01ae23f445d833f0bce03a42e28b848177069438c8125067e179c09380e9170a170c2e0408f82ee04942ba8579034a00dc33d845f011e241c3ce879f0d1e122c68080870ade0c9c46c80bb0802048c2388c93067e0c5a05dc8f1094e24041c88388811f15e40ab8697095a00dc0d288e1046e1c640bb81250aea15e433d85730402121467a87270e521cdc05d83190e2634042cf875910561e1c19f8783115e22a4240808f062616fc08888a08eb319ec18c87131a0215d417487588e270d5c1aa879b0e261e3a18cc193032a1e6418c878c8eb30cfc66c831311511c661948705865e22ea11bc237109a238444d464d893a35d22b8c4991ae9120e0ad8842846f15e447087188403121410084830e0a08dc367857084c323841304483865e08043ac864c84c3069402d848304c21b462bc87d9079e1f5a241c7cb034a016c2bc83d5112911f634b832901aa120a232c0d502ee1a3c2e18464822b18cc23e81150da102ee2428697017608dc6b4484d834a23841f2884c91c7157c10848e191c215ec2c288e7079e23ca470c58507a60f9446e45c18b8222c246ac68f02ee035c2e08464918f14b406a85c3021d04c623981308fef176422f4761962e35c23a5c4950fed1cc6239843a896315242cb41af8cfe06bc0cd80fd081219a422543458a2215320d2c74b03490af626e84e30b0d06963b0887e822317c407883450d1e05dc37e84b10e620af415d811103491b4609886d119c5119607885f108c914262498cbe862b0b4416780f903750c4e14083130a120c5244ec121042520ae34980d5105521c60b580b6908705ac05a48398d1e05ec30444e589ca161a419c5d90cbd20ae2428108903f126c261448389060422369c67b0ce61982304c32d0c1104260bb8cf50e561ca436286cb0da60422304c4850b86182467a4807812605ca402c5110a95039e2c080e68fff0cb441647f7880204723e2c49909851d861f2887681b7) (q (ReplayFast.packedGroup 6 0x15be2e08c5e880715bc3e742b78e7209742c2840284f70adc63a827a8bf7070c0ea8bf68b8b14542a542f192c21f0c1788884856f0adc63e404789ba011a200c401185630ec2128b648b7b108461445bb985630d420d8b648b6f127c33245738cf619bc2ca45718cf619bc29585948a6b150c29e8cc28a5714fc2a28cc2806b00d449a451b8a2a153227cc1ed0d8104b6359852b095104a6094812d16bd0e7e1a9839e845308a442b44e5884a0c62112c6eb04490e9e2af83a689af1a7c3e2417d82fa19a2207c5fb081d13163008824893b148449240f781ee1312097c335025d08d628d82348913120c169439f8a3213aa1cec39f075e0edc1ce8b2e865b0cb41d783b716490cb662d83b1165508ae003800d00d50896115832d1626089459144798aba0e421cfc479073e0ec4638447996660e6c59c446f90c20fa442f44658012003c035446180861022216c85311ce099c44943c38a320f0c294440580820ba215bcc8508362e7a085c2b7021630da200c40116ce107c5b044018846108461740b1830a02c20f2c51b037107260f281c8874f146c357432d8456089c589427d8326090a0f2c1e504fa248218cc5bd0a0200ac6a5430596ea2df420c8b7685fb076c55f42f9817e106c67d42e98a3606ea00fc01f0ecd074e0e984250836318a0e9cc5d083a31520e4c1d315b2072455741d385d2074c5d142e983be071c5fa42bb95b2077455742b7986e10742128c288393077c0e48abe84c70adc1318ad2856f098c1ba8ad484c70df41c18c248453240c13388988447088c3d583e90f59088e1f183e50f5d0826128821c82f706543184029805210943b3415796120de458540cf8b6e033a0aac027154d054e27c84f6826304c448a4137873a0ebc613413184522ffc1118bba824704c41f483e511c904765ca8419171504563068818821f24741f784d682171d745b1410997ba22745a840f388be0ffc22e40db840a0ccc12140bb880212a203fc6870d0a157c10b84e500f205ca00cc2bb02a60bf2008c01101761a52008c6950af20e2434a85790022021c03f820901e60adc08a8357030615dc2ba8019024613ac06d839107aa0422066c3a7019a1d041df83bb18e1042645788dd11de0ba42e1805508f21c74066849b11d903ce07986d10d29036e33d84910e960474202845a810b3364452407f86321a5200cc0870d7e0046043807f0d2a0d5c084815700221fe43bb846101d220440938155010a2bd2008c1090d2a15e4237869500fe021c08481570aea1194213817b04c60d5c07980d5002203a406a801911be235c2e2808509120c7c06d8af90cba2bca00cc69501aa0ba40be867b0ce6042c36186c70d961d4c087831b026e006432f413788e6021409b410f8cf633e400cc5bb021d00462308355002200643c9806901ca01545548aab07462a9a131c579065905ee043869500fe15d40ab810906ae15e43d2883f1172118406a80e9010a2bec57a83b907462be457b848f0721055e34a81090af20be41f883df11b9048e0438305048d043e087860a821303cc3d9810901e6021c03f86950f9e05ec3da857506ae15e406a82470fae1dbc23080e90fb61714131865d091e2e440ab8ba0821303cc3d980f30f6a03cc34a808700fe16fc23287cf0fca061c1ab85770aea19ec33980d5085a0c6c18287e102461a5c3fa8108860b1a5407980870a8a091423e80790a720c12232c08700fe04d6199824682471dbc3fb84ea80ff01fc09186950af2204c1ed8810824703cc03f87b2815301a40fb407f80fe03cc3da86950af211ba03fc07f056e1a542bc80a905d2139c1ed88ae81531a5415b807f02461a3c216831b0af20cb42e180d50152043e29285968153043c305805501521d4c3548134885b091c043432d915e0f6c45641238d2a01fc2bc811591ee0f6c475407f856e05dc03f86950aee15d407985bf065a1194347849d0eda1dbc3e784eb0b86035408a85350fbe1f74202844d0ae2179c091842d05020cf224ecd410d29119607987e6824715cc091432d8fce0cb43e742b782f61a542bc83d511e905ee07987e4824703a42f38b8481af1d54355407f82f6205c07986950af219ec35a817b120a127445a89070b8605f4174883b01aa14d447f81870d0e1a1423288cf01fa048c04280d7049a01fc03d817282f703cc34a85790d6a05ec1ef881282f703cc34a85790d6a05ec1ef883682f71a542bc80f30d6a2ff40bd82e90c9905ee07986950af21ad45fe817b056e1a5c304864d87be22ba15bc64d11760fc415b46b58fc216fc3da87e70fca20e43e7410b80aa042a2c3c43508bd122e2c387d488df0f5441b41238916241a06bc907116a1a3c2e1832d01aa035c09b85350d9e23fc3af846f19c6048c31a88d88d53122c475446189321ccc2308d008d2b1a541f3852c8d2b03cc3f180f307ca1f5a1e0c3c111f519a60bb87b48c9f1d34414464d903a0ba445d46318626006a273c8e909ce2042067c0cf0819171e247865e8b832b941bc8c5c8b7f1f3c3f282e90f65161e2c388d08b3f242c134889e8b0f09a444845738b8617143f945718faa1f9c3ed88d50f6915be45b8269111d14b629688e6826b1b3c09a45538fca2c0c4844031903200c43d9452d84d2224a273c2e91159118633d867310650c163438685048a07f40fb82f3058a) (ReplayFast.packedGroup 6 0x177c0968739191e03f4087834b129e05cc1a98521046a073c035802d08861034227830f035608ac0c8819b024e1acc4a185fa825b0d4c4a7810f0812177c3578521046a323c0e7873901fa01b4021806b005a110c206844f061e08ac0c0812d0336250c0e981e303aa04545a941278d36049c35a412d821e102435782350bbe01b41a9894f0a42323c0e7873901fa010c035802d08861034227830f030206ac0c8834b0c4e04b4252c151198104b619e812d0bf50c3e64b834b041a1294139c17304e60c3c35e8700894b06ac0c085af0e02189c315868b196e18f425285fb91f609ee5a781d904f516be0c88281061613ac345846b8c3e14120e9c1d311f5109e2f08504881b102439c8c8f021e0c844848409191e0afc3a3840d03b21b2c5e5440d96520ec462c4409821e010c1b7cd610812097404a806c821f043c03641a38b5e1032087c10f0346165c1f1842c839f14743008986821f010c23281a306a6043c0e7836f09a2137442b8427085a21541ec8858884f1a9438b41cf8356165c114410f8346043c24e82f7039d068e087849d0086029c388869508c216643468671012e01ac6b6842712321bac0d182f70911068e42288771102200443481a310e9109e2418247048a109c18082f705aa0b8419643a5877a0e94541439f8a3a17dc4c342678ac60c1c10b4241848a065a0e7c5fb114e1a4a0afcd6d0729043e08786a108c21662087c04319da1274216810f0c2e18b431185150912261c4d18451089e08a41f787230f12074c133410f821e025c0218ced129e35b405a815f039e189c315861b0482113c1b884db0a321c54345839708ce11ac21d4241839e043c02181ab08ae186c3158097016a057c0cb806b08ca08ac24e894f05de1b9c120857d032e0e7c1408426873f05441cf42418d1616c412041cf893a10b40e7810f03561c8c11441cf839e17ec3498381104d1c8e21683ef10b1043e4878451021d090617786e705160c2c181824088c315e423046978d2e1c8a087c10f08590d6e280835a859322dc3e78271109d09ce16482728f3b19bc2dc479b920609b442b478f9ac209343c743df90ca0f7c433479987260e723c7cc9304b11e26468881905b622da3c3c82103aa319a1c7c09b071d1e0e2ea85db09d50d6e015835a8eef23241f587d286b734a41ad47679ac2324a31ac6350061099e44b826711f5073e3b38ba7039e2f823b3c1d903862fe23afc3d510c51d7604b809107291b2e1d88b048d2717ec5d281cf1799166e34e859a8bf707642fd455b8af600421c7c38f0e2914be280855a88ff025412e423f812e1b2a101c3e31159049e36285db19810496456898708a222d409286a107de22da092c529130e01b422888b501d220c4092822b109e202445688b1024e17dc4a787890f0a110c224823f08fe22ec10182ef0c4e0d242828cc0840718bc2ed8cc10406260a23fc84f00a21a4c64182d705be22841f784c5116e343c68d423f906222c445a847f109e04ac31681d305be22841a486c3098a066c6518d1b031e18f4692830311761294435832f170104962bc88b7115a213c2978809024a0fbc45a8451089a22e405382f7024e0bac5bc42398d3a343a02cc31b00b208b41194059847e2eec11c8b2280af1d7402b87b700b21ec202bc05700aa1fea3aec8470f86014c40146e78c021b9a3accc0d053a2d9a391c72317c91ba61cb87530dd1119e2b08467072d1d4e35f8c9707251d4626e84d50a951d3e0de8ce9008a199a3a6c02d134d1d2e14f82b1056a2daa3a0c741053a0abc6234741970a0a5c5b846c78352097206bc0d70335083e107809b0d8d1cde13b8c3e8a6312e469e432181fa18040cd82d503520bda182c2a11779006619080188403083c03c8200838b07140e38ad085fb0bf45f841d383a60c120d1c1a30a611cce06786aa8e530bdc16943b5876a0ecc59944058cfe101416947278a82151c275464f875e193a391c69718920a745c8471f89b6134c2a5471d86961a942bd868a8e0317e4168424b9a860512110c24b048a0882125ca6106960d1c65a824a844329841a3822119ca092e3808a508443298450889fd049608841a588688e27004c00280e48e030eac4b4424b804a092c4fe46fd8d421662327c3b1075a2cf2095c62319ad04a60948af102562c6231ac2db091517c625c84bb0e250b764bb8a5b077a2a4200cc2dd04ee17c431a864f0dfa1c0400c45df893a028435745d78bbe175c2754719953e2a9414f8a9a8e2f34042cd47138a2a0daa37dc62308bd191e22186468de7140c2a546d78d461a7c2f346d1878e1b3438a46cf8a2a261a2f1c5030bc51b360b283c508e1190e31f864309d51b2e2bc87148d93025c1e64089800a02220eec1dd14c60edc4b541dd87620ebc4be410183ba04022c7c5010b1d1b1e4718cb50e291b162ea85db01cd1b0e1a485f90d151afe04086d68d5f013435746b78a8614f427546b58bee18ba34bc697056a0a7c5b646af8a420dba354c3071ad51a5e5a682a1178516a62d482588d2b136c269854e8cd316c414345b389fe361a04cc00b013206f455145af8b6616bc345464d8132199a2d4c0990429169e2d485a70d1517d63508cac8be717d42f984ea8c6305ac1e6460d8d3a16621e0c3c10fb5182e28e868a8c1310e42a545c19afa23aa296c52d0fad))))) (q (q (q (ReplayFast.packedGroup 6 0x295c49d8a26815302a453283bf12d902a61dc83bb12fd01a66a084610b3100260048784801f0efc6164009801e0024034879101521db405580550ee902ae0ca81f901561c62134c2b516d107e60ca85b2815302a4134876d01520c740fc8570863b0f542bc84e881530f540548579063a07e4274431d832a06443bd832f063a189410185af0f1502a6054877b01521364270854d065d02a60fc84d909c2152c05441f9801e064400486270c4607e22d7c21b03223562274c4e909b218342f243d587aa16ba2d9caaf1ace2b3a1eac3d507ce1ea22d7c773079e1dc22c7cb6716b60a7c5a24571843609943bd43a18a0617aa025c04b0741119623281468acb02042b282128a6f2f641508bc08a6b027c00d452b87c21aea1fdc0bf07f5013e27085170a2a013c00d45278cfe19cc317451d873e1cbc2a545198a32182a093c1270f05043e093810e8a37049c393450f824e175a275c1270c8512f609387168497049c12544ad824e15c2252c1270a55124e09385348903049c2f94479824e1b12239c1270d6d05ee093817a88df049c2564119824e0462073c12701cd044609381108127049c049446b824e2cda0d9c127036511960938d5488c3049c6804427824e1d12206c12719810536093814c8817049c6614409824e324207dc12701f50f6609385ec8037049c00d439f824e13aa1c7cc930ea611e43264353845e08c45994305860a2eca197c19103920704232425b8b460d4a0b3c16704b50c7626c84e10a9d07161998d32827b0c6c09e41c383860712015c02b0b1d074e01581d2820313d408042618afa0e3a0f1c4e904c1028e1cf81e3014509a610d876d04d21e8213ec0970e29078e0f1827d0efa0c743c241e3832a064c0f18bdd0f1902a60078191001202a20fcc06903f1087e34f8d3483c7078c051839e83c71e9c1cf8219032a064c197821f03c61de21cfc27d0ef90e260c881930eb50c96373845a843f1df43d383250f19086e0c981910f021d6c3078357044a1dfc1f6876a8147064c1c480a3160e087c5d740a38436028a1c4c19312290e1e3b386f086df110c39c435d8c26187c3454355824e190432286b686a70a7c2d9412982523072187c6a11a1d0bf60e282fc861717e4169429b893e10ea113cbfb176a089c60a427b85ca0bac45c4273812a1b1a136c6a50b31096e0b4868a845b140440742038bf20b3a0f1c11b0621074e2808c6a839f19e43304127839e1e8c1c4835306aa049a0e7c35306aa0fb43b781cf09021e5a0e7c3d90f2505d63a58740824f15e41e3410f89a2137429e871680d7253c087834b00d611840e781270d42132c345412782ea078c422810f00d6118403681270406341464786af09be06040ba85990d3a078c6af81d305ee066c1808527160e0ec45e941cf8a3a073c29481e9991e35820e9c175021e01ac0e98d611a0a1c440f4822b90ae1ee41f8885283d31a9468741d383a6078c0ba8845021e049c647806b08c20d2c4a781cf03c6132c345869d040608b4117823103d20cec59641e985ae066c1808b2c83a7043c647812703a6332c19041d383c605d43b0884482eb05d40ea832d021e102403584610696253c64781cf09961a2c35082f682eb01ac23084090bbe1abc115810f0696253c64781cf03c6132c34587150d42340c2818d5f0d2a149434e868d0e3a049c1018d6d01fa0684028835d04b6137c0c081750e9a09b4119830105a20b5c0f486ef0e5a1c1c0e98273121a1d8c41f4273897a110c39886b083a723940e9838684db21f4440826d19ea1cac376853703d109b62398647072d096e12d826b10ee0fc443e425b8f8208cc180840b05a108ae2cb806a84071d6c2ef866683c701ac2308599021e01ac20485df08c2348c03682470bbe338434e833c83a70ec43448b0e824f1ce46b0890e80d7043c03580a70a2a1c4428d839f130e3584050858509aa2fa407e81271a4608ac14584f905a1049e03580a70a2a261c228812703a609b444341d380d6029c28a898708a2049c40c81d30f3622320e9c20305ca21fc3168760824f074c42c812707de2122093c3ef0f3501ae087804306de01ac036412585fe11ba035c739191e043c0938ccb0642049c3138ccb008601ac0168125109e143c12d8697070221820e9c92f108d04f609e82b10e8104f609e8b5505362d1a09ec29905662f1a093c2350bbe1abc39c8c8f01fa043c1a58463031a1c540c0819b00860d4c4a78c97039e06ac1158d6d0a42049c09e81131abd04f61a5828106163334345846b0d4d049e0cd8191024e117c09e8281084e333209ec28b0a121ba2096c13d01990496096812519aa1e1a092c4090d5e01b402181ab025a049422f8739088601ac0168d6d191e073c11a85df021e0d2c4a7843b0e2a1ba423384930d4e1a2a092c73908861abc0368043035601ac016822b191e073c2908191021e0d2c4a78353089e074c0f1818104e609ec1878ccb0a1e0492187c127095109ce313878683c71ce422186af0356323c07e81cf021e325c11a85210bbe06441a5894f06a605cc13981e304f6189c4a1819a83c7113c3598cc102a2049a0e9c8f907de237a096c353129e043c20485df0d5e148411a8c8f039e1ce407e806d008601ac0168443081a113c0d58191069604b40b981d30c4e129435985fa83a71024357806d0086) (ReplayFast.packedGroup 6 0x35dc66c431d8d3a165401b808708c21754293426f8f120c7413787d505b61f3a18ec7b304de2062182c69b0cc10be633c866f0c5d0b76429826b0fad0aee62782b516e5096e1a582510a2e152c119c48100b908b6303823284030ab45ec40c38186006a0efc1df060907e615482ad1779079e338867f0b31077e15a875883b71d840ed408d889e112c33886790cfe1a0c2cc808c83b72c5c60a41d991ba0f8447341c784261a54109821d09b61bf42a641a390da21cc1eb886e8047008c12d418f868e0d5401a418b855e0ac45b3411f8242047c00d4189804217d46814137826e30cc1cd8c2c82eb05d429b8b4a82e70b6c39b404980920114019411d823a05cc5cb841f171105ce20984151721047608e8b9a82db01f40194169856a1392025c3950726158423640018002012a0b0c0010a31041600084648203000428e40ed80020d72064c0010cd1031600081a2817b000464a40ab80020802054c001031d02360008608811700042d3408380021b0a03ac001087101ce00085b080e30004064403d800200f2030c0010e5d017e000851e80bb0004206403b8002327201cc001197500d6000868a806700040b9402785ae079c22082ba800300041d783b112fd008602081ef1a31007e1fa8862800301743428675096a12ec00088bf117a0f742cc88c0800302a416e84b50972115c21a89930852295c05f841108ba181400f894f149e017c0108a690156017425b84bb006626dc1b0835f06c6062427f80271186173c3a186d900021554038838d063900ce25c805d116500a626e84d50a9900864b680a905ba10cc01983bf01da0084014403380ea01cc274402981520b741d48a57017e007c4a78a4f077e00d401d85d1147224d40c5835100021b6c08089b6803f02f405482dd138e00a449e801f12a213fc019805d01520b7425a84b9124e115c22e81f9085218144a385a10b9e1d24372822d03aa24ca014c01f00660b5c02e80a905ba19d425a84b90d0200740ed80bd0052258c208842908ba181431785f1086213fc45180ab0b420de45384029896a1c8405e8033003e076c02e80a905ba104421a852f132629a40828033003e076c02e84110a5e13fc5dc81c70072018200fc92b006624dc00f81050c0a01744db81d9126a17c431189bb139a0de41ea8028803f24dc302892b00ba26140628083126a17c431189bb139a26dc1ea841906f2007a041c52501a61562019c033136e00cc4ab892b02da017449b86050c5a189c49a80ed139a0e141ea8425003d00ce0b6808b010624dc00e805d0c0a18b449a803303be0e143f7408382da0234041862d09ea264a046c05d01520b7425a84b702c21044219842912da299453484f714ae13ec05580bf0dc2133439a808c82c3034c05482dd096a05840b484b70942128c0a2833705f225b411e8a6485f30174435408b811624f20fcc0a905ba109420d89510752251a0ecc05d01520b744db84f3070a0be44e083a9127627340ec89ac818b02a416e89c1018a26120b6c93901520b7425a84b908ae10cc0b641c7803a071c35c41d989fa0e2a0b6ca4700ba02a416e8675096a12e43408429086a117451f898d0c0a18bc2d08a390be200a41bc8a3c817b12d425c856b08ad022e4a683bd1245019e26e85e880bf0d341a78a4e80bb116405482dd085e155c22c831b02da02f402e8067139a261449b86050c5a24d40fc8033017e107448d83d506f626dc02f870b0e1e1c3438d87350d5a0fec1fc85c90a6610fc3488633015212ac2c5858d0cd9019e0b68067056a13c4277406782da13c42ab893500ce076450f40678aae168c49a805d13420fdc67b805f0e1a1ab41bb80331252337a02ec3f70aae12e425d80670b660dcc2f8894f011624d427785af038e00cc0fc82b5004e168c67b8477070a017450f40678aae02f41a889cd07aa26ec03389850be2253c20e8935125607e426c870b08ee26da26cc03303161b6426c89c88b67155c4cb82b514fd16be2ab8951056a249a2d1c55714d20ad44c9455788b2155c0b6445988b202a416e843308b225540b6456b815210cc16e445988b2273452582af134205b405482dd12be260431680ec88b305b405482dd096a12e42b589b3056a263c22c89b3056a03b44b3456b85620acc2ac82b1056626140b680a905ba12d425c84598c5a10d422c43f781520b741fb83a9018a02f20b6c16d147205b42b58a448ae3004c10a456b877a25922acc0ed12ad155e054856b05b912ce0018d5c88632544534837914fd05b605482dd096a12dc0b68559086105b60b680a905ba00d421983be82db05b416b84b301520b742188cd30c4613bc1548556886310c44e682ad130910c615482ab134105b616b868102da068416980a905ba12d425b84310ab310d42ab82ab054627145254557936e255c1de89c889eb02a44af82dc88630b5c05482dd18c210c437189ad051e26ca1c5c2a1071512ce25984f5131a0a8c4c744f585520abc51a44b39362261415289b28733214c1728810863b0e6452940bd896e12e405e84b3063a266a278c4b5097218b422e44e994a625244ff43d58b42168c1ea89c089b3155c2ac89bd129226a21eac93b13590efe3118cf2865f18b417b431d951a0ad44e040bd817a26844c2829f131502f605e8a33053a27320fcc4f109ea2732055c5a10b46)) (q (ReplayFast.packedGroup 6 0x53c0fd43a386e6077c2a4873f0d42043c03181bf03e909ae64c81c304d503ee1998216809f144c28a845f08ba03ec22583ff009d0e6e63283af18ad0e4e065803286ab1a8464c81ae85c30b841aa437386aa0dcc170438782be0e721bcc70914390dce3508c9900aa0dae1a7824486ab077c196434595be0ef45714341850a103c143433b89d616e203ec07d042d031663d83a918e60472038c07101890cae0d48d048647152439f869d06aa3314087834d00c2049a02ac3230d4a326402a864a864333ac3888d2686270df462842fd80421314367414f829e01040fe408f872600d2024c1a1004a0104047804883bf165c19082fc81a7034c0ef42fd865e165a0ebc7ff1105073618982848387070c5da8ab3039a2e920eac57b03c9070e17e81c303ae07545604329809206ea191c05510fa0f8c43b4303860602a2175c08b0b950b9e249862319f10b761be8bda80bf009402f412d999204b20e3c1c7102109ee098883084df0c8c418401b8692102400d803301960b52135c85507a2215a013c02715c108ee13d823b05ce206a11dc23b117108f62ff852284770bac4044231868e00ca02ac0550b2d08b605181270cc1071e17588e880ab015410c80b3044a08b42a185f51ada071a116c21900b2089402a822d195a025434e80b503020cfa116c0b30d2a0dca113cc0f176a08ec60a421d8a26180a0abcb5f056a308a099cc190736306a02ac05500b104c6194832b108102be01b813080b300dc02c8bb7163208f4610408784fe0cea037c037044d015611280551a0a08640378cad0d320fea037c1ef0b2d016e0f880b280ab08642b28037026d00e60b5859d04b900de118834b00b600dc00480af045a0864285857b00aa150c29e86a10c2e017401c405580aa016c17b405580b6021c01b806d00de1d8416e80550b7d021e043826b0ff9021e01b87b280b702bc043862d015e021c2a08133006e0864178821d122611441b5805b03de055a02dc03700b607cc29c8350843b021c057861700b600dc2c28d5b04dd021e10c805b010e02bc10e81ed04ba02746b08ceb03e204cc01b815705e108763758219010e016c0998037015e08b43b087cd035207cc12e853902d61c7c37c82cc80b704cc01b805a826704cc6a4821c86431524179421d826602bc10e8133043202bc2a4808708ba0c843008d5a864308640578549010e00dc137421d83da358401b834082f718041794133806e02bc2a4873d0432021c2cc86a507c619aa01bc21d02f602cc0578321043204cc01b834b0dd608b46b686a901790c86099817b105d0876057813302f6029a099c1330bea087217ac07d0429087605781331a92336c0bd822d04321a5405982f51ada0c8410a4133843205ec1a286a1016616646b6821d02650d1610c808702f602bc05984830b320084338834505a60fda05dc0bb094d0d160bd82f6806f00dc1a2415389fa14040a98bee82af055c037403980720cea0bdc0af046205ec0f78359870e0e72118c2190dd606362b2839c82f706340bd86f702450636118818502f6331c0478359031a24fc1e783e511e508c60bd8122845f038402e4039868e00d401c83a282f71054059415782f60de4117817b06f2055c1188b34882b08640578549010e09b4057854903de07c43b0840d88ba131466c40ff8a720872057c597015e24fc07f84c8860f158c183821087f71a7419f400180020dc2117c22f12a5051e0c081468097012c06642498caa0922150cbd1177e0a845a440af8b2e02bc206806b07f5103605782190166142a190c45d06020c821fdc2190a16025406e8917064d0bd617a83f785c21d821eec69b01050f560c2845c837b017c0de43bf884204721d4c11d084a31ea1d1c641073d0e4e29885ff073d09be1378760815f165c05742e3919e0b8c482438d8d4a117a1c2c1270a4d0d4e35f80cc8493196c01a421b891a2e4a106caf515f60e8c57b4141828213040c3420b8ac200d2057c4c9015e086417880ff870205ea057cd1d015e0e341df80ff03ea09440d6822d043208341058338841b092410d834b0d5203b4282833f041a0ce20bdc35312b503fe057838d077e018c04a824904360d2c116821903d60bb43ca847f0cfe19ec01b85830afe11ac1c28181006605ec009820b01fe0cec1428127088a16e20bdc249043608640f5847f006e11ac33d867f012a018c032834b07b205ec0388392870b092410d821903d611fc01b846b0afe160c33d8d61077e08b419f8339024e082c070838509820ea21dfc249043608b410c86f119ba06b40d487570cf600dc23585270b5a175422a43a986960254124821b07b201c40318065045a08640f5847f067e19fc01b85830afe11ac0bd81270b710e360578219010e11fc0d681a90eae33643b040f398ce239a068c0f301a102be057858507190e4e31385b8871b1bdc19340af83fa07dc0d48095069608b410c80af067e0ce4179863d06ed0e2e30a8621006908361068232870b018c03282490436082c18083d903c6103c22b437b87d21f421bbc61b0c5600d21b9cd6d04250d8e1b18ae906ea2b9a1b1c37d070631a216dc8ad119a0b6c4084361833611721afcd7703390d76252866285c70b8c40b43558cee1a1c2ca4317814611bc18b43518f1e0e721a1c34310210d3e649839c869b149c6bb426f84de) (q (ReplayFast.packedGroup 6 0x13da09ec131027a2f74137427b8cbe0e84332406789a2019a047c08f089504c6098827a86270c4c56f427b84f621aa00dc34900350b6601b82d904490cee330839f05b90a5e14b8b5a862b0214363819c860706a46b0427b8e0a09ea120cb5f04822eda173c0050729097e02f81be8177129c05d833a8223044412f42b38cde0aca11ec5810479094e2af825281870654061404f89c2013a12dc19104b50aee05182e6856719ec181422d8d3608b2034c069191a31120efc18303bd09be454826f10d50aa63b3856484a7094c25742a7854e0fa41f587c8854f1f1c1f6888c840313742fe831480d301a415482a704022d2a153c2a7054a2d52034c2bb00d22f441598b48811f19c404743ab875a0eaa154c2a905460aac5c243ad875a2d9c1528c22875b0a9c1568b5e8757303c60b82b316b90e1638a83c90b020dc217fc2ff07090c9619282f2875304fc09c803c86db001c3f8409b81360f3215bc1f705ed02862cf87e6808f325c023409d856e0274050836c808f011c35784d10a0d09563b38cb4839b133c064825503990e163f683ed07d21faa1b3c0470939062642981890fad0b1e2dd84170b790a6615f84ce84e30a641208bb284af0b1c179418984e2239a023cc970d5e06240238256861b05940ae814482cf0b04161828902ce00ca04dc09b0a6908f61b3823c800b0014455428980660c34063408f8cf219fc341808e8197032c144436186c21dda1aec4eb08e10af615e812a85bb102c330426b806e21da115c69d045505b603c816c846f08dc16e8ab4846f0dd41c18ab684570084004835c840702142cc41e1894a32a20e8c0371001072e35281c38b3232b4008823e800300040e186a519320daa0e1c6a50b32058e042823e800300042cb40f58ca603b2054c021001215d42bb8384800308ac01085490a7a07441a48203061617e4262816302b605ac07a8001154602a42bc81e100aa070c0e58236838700840e141e1845607441a4830b0a7a056c0b184c500021a842a48263069a09aa054c6a1004200240c780a883a308ac2a482290d4209aa0e1c1c3046d072e13181d103c2072c1ba8ac487470dd4577422b881a00840e181f304550d161a28aa0874318f419c439f8cf2148a1cdc5d90bc20e7a02ac05510a50dee1bd82ab052a2ac21bdcadd05222af20e8c1d10396078456141d195a607445f942298452214211bc2370ebe1ef21b9cc8906e60dec611409f879a027c68c439980ea0e7a1c9c5170e9d0e2618a8ce885bf174c26385cc845308a440482df11410e1e30e861100ba022c1d042bb85762f221bdc2ab176d031e063828a844f00dc11343739912303a1b0c3ed06f5048621a8d728037048400d41758c9e0ed463c83b7166104860098121006504f609e817486ab0f8c46442d5911a0f5c44541238042048a15ec65300e9047614582bd015103e61aa8b44818f031c1c940c5818a047421180f884373114435420d841a086c1d583bd170d048616a812112850c06105839085cb2d842098b62846312142d680cb8196031c118828683f307e45da8b5d056a305a157c20b072d09061578240801f0b9458d800f18550b9617283b907762c8a172cc39077a2c7a16ccc93026d092e112830100b1090614e8c0a84530b9416c880c82bf1a6c317406b873a092c036823f00d606ac06e8c93012a0902035c361047e01ac036848302be092c1b989170d9208a420283e90f110dce125832686c30cb40afc39d04960bdc177861b0c560d24105806d02be0d8411f806b122e10b41f18228841715741054015849a00521b0c0dd0eba15742b0837686af099c12341f983f22d141558b6686ab0acc5de434d873222b211dc23b0ffa14ec42d41bd810606f20abc157176d0cae2ed805c8643158c2af838a81a7034c2c7426584ca1592170c917069d005600a803483d307a448b42d3849a119c01a42b1841e089213ac4db09a61532132c917192501f608d807c803f1efc1ef87bf0a56007a12fc46b04b9071e0e3885284970084036418f8d42063a0efc0a30495075e0f8832e826304c40eb41a5871212b20c4c111084d05a601b8274805700dc01541118c1e002202fc1a100bd03465ae8c11176a05a460b4085806e0692034c2af05622df202dc1df073501563eb8265112500862cb80b300b600842a4818509be09b42ba8386804302cc02d81850d4a32641908d490042021402d81e704da35d4352805501ba0d5c241809105aa0b846a0806907b2044407b845a810b016c13685751a92015406e809103f5016e2cb848304be02142fc80d100b6150c16a81890165097e068805b010a0bdc1b041fb848a043c10b40d186aa034207cc417077e31da068c05b010a01540d784750b2e079c06880f9093a32ac0fd423f847e32cc591423f876e0ec461641fb80aa06bc12f85790c1a044a07cc51505a6131407c837083bf0eb41d98c5a829f002c0dd410f848a0c0412340d1857e0b04394405b8b2e016c042832b00aa0d5c059814f0a921a846bb810f069a15d428780d108ad053e059808506561174068c4c50042165a042c0b306e6165c0a781df00aa09140688c930109034622e845f00aa0914123835703de34142a2853f047e11d46668cb50102112422384430996118c18083d90b7210dc068414f86e61a842a48d0f03be0dcc2a48d770746) (ReplayFast.packedGroup 6 0x92e10d82f70daa016405a80091a2e0c1412582a68437080c36a80b5060e016436981cf065600d431b863d12f2086a195c18b06e621aa183c3070daa208c101814300b50c1e1018143066a1b5401b822519ca234a163c0b50543345c1b042038daa080c01b82a1066a0894672813680f319e4183807904b9080e36a80b5058e062c101850a85cb092c04142c7858e034c15083350eaa042c15083350eaa1b5414d887a858f1b5443542a180b216dc36a80b51a2e03e428582e30576117a07cc0f910d5060616382e50b7502d60c08d170169033e067810a816b02d404b83a0853f140c2e2426d8cf209b4168429d8ac602f2134c55b0b3106b60428667033904460d6811084570a841158365053a0c4a115c29f04d105b60b686a8807308ac56b4025804a00e208fc025023d0536012814c865300941d4416d804a05b217cc02505f10586012816081970094065422f804a08ba190c025065103d601280f485d700941754271804a09c2144c0250511031e01280c6855f00941574311804a0c8208ec0250239005601280148417009410542d3804a0b4a180c025060106f601281bc80e300940384249804a0922152c0250715041601281048203009408040ed804a03b2064c025019102ae01280aa80eb009403a4073804a01ca01ec02500790186012806080bb009402e403b804a00ea01ac025006900ce0128032842f00940b68216822316a408842a388d6337205ec02501790a3e012837684c30cbc2ca4253889e0d22045c0250a7e0084004869d00c2022a094c05902520d72115cadb083e2b4a0e4c1c100d60722110c9170aca094a04fc579122e027a102cb7f075e2e0a0bec58d109505e600b80b282ef00940bc40e785460a3c1528b4681bf1b5c26140c1840a0c440b2832a805705dc0be87f8804b0984658802501821434110802b0dba1ab406f40c184c203043438677069608ac07385990339039e11083470696039a130c3790441039e1228cb501cd08ae00b8cc684030084130416f8a2e0e22083c19108c215ec10081d4817710cc083408b8456151404580ba823f16b40ca85030c4604042f240cf893e125c06740a38146047a03cc16f00f10dc60b7837084db19f413642118d3e084218dc6a519310af6176806a856719f415942898a060e1a138c659057907362b381cc84db16d41444213863609c202ac0550042239c1f488e503560f4c46e42118c76171a02ac2110a5a01542ad821304da2392109c3eb0fad084629684b100a905e60b682128073084410a803902d905de0bb81790f650e66223809c872f025408842d591120b521c2c3f511cd03ee12380fb04890e066b08521122d0d965d083af17210d7e2a4845e86bb052c416418d886e15b40748d1706c9022621a8088829b19c433c867f029901e603c818c8683027448b4253878e094c1e440cb80e6032a08fc11f19cd0cae6a2872481bf0e0406f428d8a060a32193c1ef00d50c4e62683af1891057e2fc815e8617005c03642fd83d601aa0c5c69d0a15055e3aa86ab068103e60ab818b01f10be628186230866022c2f1414d806a03b46a6814c85c71b4c2cd42dd81461a6c2a0854705b90a0e2db827d9a2e117a0e7c671039d022e32b865101160e62033c50300ce153a13cc0211a06098603680008497124c2b9423380ae2b420ecc65f03b218e431b851a8447067400740eb86da03aa047c08f08b5078e0fa806a83b30be432f418d8d52094c01a4167838201ac01341078c4e041a065c1670195058e042835e824f068401281910655044e0ec87d681ef089412585710509039e1d2856912e5005e00b818c8177028c16e4017812e01ac17185470a820edc031806503e2118c13c80b5030202ec00980170c46049c07380f703c6113c14180c3070a19cc33f82af0a12044c0b140f7802e039c04b80b50302118c22b80f7080e0f0c1ae8312824f01ac17182790176005c009827d024e138c05e863f072d049e13c827d0a36158405e40bb812e02d40c082e300d607c40f784830616151c2a083b704460f64130851b024e02ec28784a902e902ee03581f1076e0b8c2a0854703de120c1858097016a088c1ec82610a36049c0c080bb0466025c05a81810e26058a05dc2e300d607c40f783b70a8e120c1858097016a088c1ec854104c2146c09386290902060413c8073017605d2119c24507e6091a0b1c085067e0eac02c886a824f01ac1ec82610902025c13c8233024e1b4c0b18637048a0ccc04082850792268c2dc42238042088a171c2e300d607c419642e3876e01ac0f781f1031a025c17e83cd0cfe122417142fd831a01ac0f78d61076e07c417e82e380420d0c17183ef101506361b58021076e01ac0f7818d1ac20c9a0c6c3cf031a08921e7c021075a0ede03581ab01ba02441db85410a8e1a8c30b8279002a0e721dbc0dd00420eda090c12101d10efe0d5834e877b18d42014043808635921ddc6710f390ee60428136876f1c7c3ae839c876b061426b439f873e03540e843b387ca0f3c44543b180420eb61d6887c86ab0f941aa43ad87d221fa15fc2bf01950e860108326873f00dc416437b8b2221fa1b8c20b0eb90cee369833a82c305841b843758146141416e4313894605d2148c23706260aac1bd829107063122189c56f06260a7c1ba8c4086931ccc0cd415382a6)))) (q (q (ReplayFast.packedGroup 6 0x1a9401e81c102a631ac36d871b00361b7c37a8589015a05a200dcaa715d6006c576403d847e00b420881c10b12250401b81d30dbe1bd41ad83e702d100ee636837d15d900e624a86d10d9a061c2348032805b00b41af401b817e168421e83f88027152400d8245005a117c22e803900760e7400d8245002607bc2a2853f199a0eec0878254807710a41fe8352807315240e1402d8a92072a011c02d1aca0ca4072401b803600840114027806e008e3e0887707b60fc443c831b10f9006e0f78219006e089415481368027004c21981748027188c033801300361bec18d871100420024281814d0a7e008400486230a06040403085ab01be056c047401b8df60c6c35280210012188c281859904d2079c656857508c2004c2d680050cba123c075824700460c04084826f0265004e2a485e6800f065400384d10a06176c2f082f319160bdc01e82c30582018c0328013003606142b6401380ca065404b80930a5209fc0ab845a800f007c01d85ad0c7a16941cb828b002634dc0578007050e25ec0ca840b0ca2009c0c2815d0c4e00e400b804e8073090c0c28021025200e402a823d05a900ee00f803b0d360bdc32b8005004201040f8806513960164123812910d60e7c1bd404180761a6c3388027030a056c01e85ad0bd210ac08f845d0a2a023201ecc8b056d00ee00f80bb0cc500e605982bd08b9009e2d6801f004e08c406382c10c7a00cc1848039062e01aa01cc01f007202ec6784039804e08c42d680c70c7a0afc01080cb07ba1a7c17b85e903ee0a7c0b84027804e007c123402782ca007c0138ce70eaa025c04881650176012a013c09102d616b4013817701560c44179827f032a0bdc1ec80b2804f0e5c04a82be803f19740ba400f80be06ea002c00f0daa001405a8d1700720cd40208cd5007a01c4035802700f208ec01d801f00de357c1074079801203d423c801e80e301ac01382390b36238c054823b00de2112020c005001e09c401c403d8012142c138831c807300140078cd50daa02d400480390a160c7415d850304f100e6002800f19aa01ac36a80b5007208ec1138232807730540138c130b2e05f201cc00f00d6001466a8623004e175434d80b50012176c25e8d17024900960fa81fd0082097a007cd17000a003c01285dd007200f402c8cd908ba180401d405783ba029201ec05903b611740bd803b8cb2194c01a40398072345c36a83ac8073003c3064025801e0014012869d1aee0bac2cd402584fa00e401280050076194c0a5403b800a003c0764039807206340024039800a003c05a80b9001235940fe81f30a2e0a243794025801e001432880ed016a1b5400780050ca2195c24f80390b36197402c803500761cec012815d047e06b40ce810300f22292012c0050cae127c6a686510072166c32e84970daa02d401e81650276046c0cf82f500e206b4012403d828a00f46b2403b83fa07dc1528256801f00ec36a8085001d00ee01d8005016a002402b850308f215e44024057816a0024002805708f21b5406780e1191607f406985390411038605a8057019e161436a81f701fe034e00285ad016a15441b6828a819f001405a800900ae16042be839b08f2161436a8d17025e238c04282250e7615b401f4025844a009432e818110f5015e36a8085001e00ee24b867f0ce60c0436a83b8807300ec175402590d6008e1208213052e2d12002c6d5004a008c05a8057019e050c0028039033900160698057019e050c0028372819f034c05a8025019e067400281f881a702d406782a080731b4c0e78038819f0014011832300ae127c13e4057816a00941118023016a002434e81e101c21652012c0250046015c0d28ca880af1b5405a8d1700ae0cd46af891281171a6c0ec40578cca00966a380250796022a012c4970206325c1c7400580ae009419a83371abe0014045c0b51a2e244a03cc15d06fe097202bc0b5000a009419b83351a2e0a9c1588912800b079c0128335066e001401180b50012345c03c808501c215e42bd849f11c608940d1887b00ae034a03cc24903c2166a012c0230da6073c012803981160b8a012c0b5000a091c02c830d004a008c01c80f880af033c2004039862a0bca012c62d0daa186c34d8025004602d400481510072058c042828f00ba18dc31c81108073008c1768005007208e402b80d3058d015e34d802501921d542bf829b021603dc43d40398d36009401182ed016a00e4142829906da07da01cc00501a602d468b859706c1009631e85ee800b1b5405a8023000a00e468b80250b0e1992021c19d047d00e60f881eb00121a6c282802500860cea012c3291ac9001601180b50012345c012803900ae16dc18282e3000a18f431c8215015e0a9a02bc14302e900e616e85470a8218640a1822e804b0a0c01180b50012050c01c81e1004600e40f6814301c204fc19a80b500ae1c7c012405784b2088a01cc14301c2166c09f8335004602d468b81f705e6069c16280ab044a0a9a011c6d50406086c125813f02860384011822505de0bdc1ee869b02da0b1403c40238406092c0a180e1043601ac36a80b5001200e420880e305de0bdc1ee86050d360b9415980570a162b6c5578acf00462a7201cc2030496050c070821b0daa02d401c850b0316098201cc6d510f6080c035824b02861b5401c80b500ad) (ReplayFast.packedGroup 6 0xc1228251048e003402d824907320b82001c0150022003410c800301a100560018054802300340398247026a135428b8979002233f416881bf008a00ca008c42f048d0036001834d0a8e139a001c00303de004465e801f000607b4006801103521abc1e58585008e081c12d84d5002a02043a9821106c10056034817507320922008c00d0d5e1ce400181ed03de145c0c889dd01fa091c199801100ba022c2be80b30282085c12240118666066c3aa8601003e1d444bc801103f2042c00a8361089a22c200ac0b106a900460088249018a10ec05983c0801b091c0068015000607b428b81910666035c014815d02d6008c02e807f048900a6199800d000607b406b801503de098c01d801f046e054c0c886d500521d44018840307aa02da014c1c104321924302808b00520aac15a8d0b00bd00a60cc84030dc202dc39a818512e20b7a006c015000607bc131801f03da145c0df800d048e0ccc1428291080601240c28354802b245c00a8029069e199a014c24f0489005600f89170069000e00f8015003e029c34d86d500061ce4647849d0bbe013411a81bd08a232f407e81870d8209b2001c01f014e1a6c13a851703221b0430b803d0006003401486d3045a00ac04d863d023a05ba014c03d001a007c05386170d8200a41998031051605bc65e801f0592098a01ec01f00521b0468c802b066600c448b826305921bdc0d74031807608dc14882ab056a25e402f402b803e1b543698363038a0f940bf402388ba135c22d401f80261a7464c823f06d6009a00bc1e9036e011400f4015861607bc00b8539002a0dac043401580fa005425f8174802b07bc6b080150d9e005c29c81d7007a008c33f861700ce1d4402181fb043a18c4166401580fa075c00a8017005614e40f780510a4a1144262806719b2010c07d8031007d00f600b853900ea010c1ab8244804707bc6b080170a7201f40eb804f007a114c033804303f6091c0118065059e3364201803e807b07bc6b0801708b6010c2a381ef1ac2005c29c81d7048a091c13380710abe07ec1678083047d005603e8017001201b41938539010a1a8c2a385410c2e00546b0804306620914271855f0079005600a839c810b005c29c832700ce0214043c351008502161988d6106d5020e1de832c80fb005c17f403988be0dbc01c843a80d700840048619031d008e1b68022806700cc259406584560194155806a80f3004c04f40318aa600c4050848b0d1e0432035c295055a2d1a032c36506260a4c1154063930e1ce4000406185ee18b4187405d8bf2151c02e4059802601b2016c57b0aee15e40a7824c803b1a6c39c801d024e1ad2012c02d03a20214012847f034209ac010803710fe03bc440402d84d600b401b83b0805b021466e8021006e114404e822107650096042802704e600dc43a401f893a07941e640078246001c00f80dd012201e2003c1ab004a007c17e802d00b2001c24782f30d3e116c30083010739001e34f827b000e0c92012c059005a03a400b802480b300b41da833f0262005c02c807c805b0374002818500d6018c03281650122020c24d8149005a04140c9806081070244002801f05fa01ac031806500f20bcc19281951a9e024c04381de80f306ac351861b1ae60b4c1ce401f877e01e400f833f015e04c400b807d8042307c43f407983560374048807908f61e6203cc0dd012201ac00b873f023206ac00f806300ca0184248879880c3061426181470cde030c22a402d8936045a012c33f004204c41028c1f0229007e34f8005005a01ac00b873f067201e400f827b0932084431e8121035601f426984e305460094112815f00c101f61c8839c80f3001434f81210356324c03c820d05b2164a03cc1ab192601f2016c0050d3e048410f802d0d7e01e403ec499019901e600280590b260832030c5930e76017a016c06b00c6019405180050d3e048400b81e3015e00b403085ad0bb2164c03c402d815e005c0f1806b00c6019405180050d3e04840168079076a164a03cc20500be039c137402d8d3e061414380c7059600b2030c06300ca028c34f8121002e0dd4369806103620322030c3b5027a0182039c59d065900ce09c813f0065019e26d84d300cd01c605e807500cd006e3148617003501be316801305ed003e00781c880cf153c009854a80c3164c102405f96ea0ebc5bd404f851a004c0954027806e009c010887f004e00840cb806b006e0fa437b887c804f009c285403b80760e0c1d1404b802608ec009806b05ae000428b80210012013c30b805f009e150c16b801300d60004033804b020d013e0308067009e0b5c009806b0002145c2bd85790aea0c8403e812d0485013e2a1801300d60b5c00080210012056c02780610e02019c2bd82e908c2002c140847d0489019e35084cb010501860098228809f004c03582d70002145c01080090c2e013c02fc1b903aa0e4c04c80bd031e35aa027c2d702b61c04025c01300d60b5c000804b0e720d34411803704c5012e3508013009601cc1408579046a055a025c5430d42145c009802100121184239808309d6158c1b382528083004c2cb403d853a146a01ac3a7048900b61b8839c803b19e42fb8160803700d427582ae802705d44a0803d005a10d4009801b003a055200dc549002600b42088435085210cc11f803704d2)) (q (ReplayFast.packedGroup 4 0x1417e80b2800b000c02a809501ba000c02a80251a3a001419e81af0b0a0e0448b834106d205e400a801d1ac10056001802109ce03ca002c095003e03740d74003800a010402a8061000a0104100800500aa01040138023002a000c4754015803200140208023038e01b401b8015001a117c20887d710a623a4408805315ca2acc56f85c30631005600280410029008e00285f500a9006602a8d490009000e2bd859b1a06003400140058066233401188e911ce1f5c1788055115a0014475801907c2235c6ab88dc800b00cc0118811115a0d0c1788055000a00c40148834804700cc466818900aa00d40d0803b11ae008c16b88ad102209dc01582b911d6170437f870305f607fc64b8112804700ec46b8033119a1f5c40880f1007a20d445682db004500f600288eb007a239422988df006600d401d88d7090e060c3518811119a22b42e082db039a09dc06c81731886050c02f403d870a1f5a01dc05505e2355c089403580aa35840894033831201541818112806301dc199863d02b205940608d3104621982015c00500820bc402a80db05ae20d440880298fae235c01180f11199008e06a831f00ad007e2c28d24802b059c42940118d4201ac3b2400d809e1444270862300ce137417c81748007000c0f6800d0a860bda006c4f90007) (q (ReplayFast.packedGroup 3 0x82c1ca800b00f6328403780071089000e48b81b510ba000a008c597044a005c10c8c9319ca004402082f6802f001410c8041001208940408c9304ca33942b28515000200bc03180170366066a008c57900210056037859680270fb400a400980260e740ba80190c5a14f42a1832d0402012c0168089001100660ba8435073a00642ba857905cd00660ba8435071a1662001c00300710026004801a802b000c3eb400f80061f8a004c0030011001e2b9800e8007000c11f4005804201642cb4003873a0014122800307c6001c01084ed1925001e1f28002800b001c05940038006001402a824700490016001805506b2) (ReplayFast.packedGroup 2 0x20f94009400180020f9c00140018002239a001c00f00030e7400280150002001c0058041093a165c0048c8f078a00342bc8ca10636132c2fa80030d7d002e2cb8079000f001c00280110082002c64982448017208c3b48344800f0104649824500220bdc17786a10bf2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18752 : (runProg 6 (evenMask 217) (s18752,get4 s18752 0) p18752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h40 h70 h76 h82 h88 h90 h96 h98 h100 h102 h104 h108 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18752 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4941 u32 32) u76 76) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,Z6314,Z1025,Z1025⟩,⟨Z2115,(R Z7432 u118 118),Z2115,Z2115⟩,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z5371 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1274,Z6616,Z1274,Z1274⟩,⟨(R u38 Z2362 38),(R Z7813 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u127 Z3258 127)⟩,⟨⟨Z567,(R (R Z5743 u32 32) u96 96),Z567,Z567⟩,⟨Z1478,(R (R Z6902 u70 70) u82 82),Z1478,Z1478⟩,(R u49 Z2551 49),Z3589⟩,⟨⟨(R u79 Z786 79),(R Z6100 u70 70),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z1830 40),Z7124,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u127 Z2849 127),(R (R Z4326 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5037 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1080,Z6404,Z1080,Z1080⟩,⟨Z2154,(R (R Z7520 u88 88) u118 118),Z2154,Z2154⟩,Z3110⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5510 u32 32) u90 90) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1298,(R Z6719 u70 70),Z1298,Z1298⟩,(R Z2395 u102 102),(R u127 Z3295 127)⟩,⟨⟨(R u79 Z658 79),(R Z5954 u70 70),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,(R (R Z6956 u70 70) u88 88),Z1507,Z1507⟩,(R u113 Z2636 113),Z3719⟩,⟨⟨Z917,Z6168,Z917,Z917⟩,⟨(R u38 Z1929 38),(R Z7172 u118 118),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u49 Z2920 49),(R (R Z4542 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5147 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z6482,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R Z2214 u44 44),Z7569,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5548 u90 90) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,Z6767,Z1370,Z1370⟩,(R u108 Z2493 108),Z3420⟩,⟨⟨Z713,Z5996,Z713,Z713⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7036 u70 70) u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2682,Z3823⟩,⟨⟨Z970,(R Z6212 u82 82),Z970,Z970⟩,⟨Z1977,(R Z7216 u82 82),Z1977,Z1977⟩,Z2977,(R (R Z4788 u32 32) u96 96)⟩⟩,⟨⟨⟨Z167,(R Z5274 u100 100),Z167,Z167⟩,⟨Z1185,(R (R Z6562 u98 98) u118 118),Z1185,Z1185⟩,⟨Z2300,(R Z7665 u118 118),Z2300,Z2300⟩,(R Z3225 u118 118)⟩,⟨⟨Z484,(R (R (R Z5711 u32 32) u96 96) u100 100),Z484,Z484⟩,⟨Z1403,Z6826,Z1403,Z1403⟩,(R u113 Z2533 113),Z3493⟩,⟨⟨(R u79 Z746 79),(R Z6052 u70 70),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1773,(R (R Z7085 u88 88) u98 98),Z1773,Z1773⟩,(R u113 Z2743 113),Z3879⟩,⟨⟨Z987,Z6260,Z987,Z987⟩,⟨(R u40 Z2040 40),(R (R Z7254 u82 82) u98 98),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3008,(R (R Z4855 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1057,(R Z6350 u88 88),Z1057,Z1057⟩,⟨Z2130,(R Z7486 u118 118),Z2130,Z2130⟩,(R Z3094 u44 44)⟩,⟨⟨Z268,Z5393,Z268,Z268⟩,⟨(R Z1285 u90 90),(R Z6668 u118 118),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u38 Z2366 38),(R u127 Z3262 127)⟩,⟨⟨(R Z588 u44 44),(R (R Z5750 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1490,(R (R (R Z6907 u70 70) u82 82) u98 98),Z1490,Z1490⟩,(R u49 Z2596 49),Z3620⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6108,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1873 38),(R Z7131 u98 98),(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z2859,(R (R (R Z4380 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5062 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1085,Z6414,Z1085,Z1085⟩,⟨(R u108 Z2163 108),(R (R Z7525 u88 88) u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u108 Z3114 108)⟩,⟨⟨Z365,(R (R (R Z5521 u32 32) u90 90) u96 96),Z365,Z365⟩,⟨Z1302,Z6740,Z1302,Z1302⟩,(R Z2400 u102 102),Z3317⟩,⟨⟨Z689,(R Z5962 u82 82),Z689,Z689⟩,⟨Z1517,(R Z6979 u70 70),Z1517,Z1517⟩,Z2656,Z3759⟩,⟨⟨Z948,(R Z6176 u82 82),Z948,Z948⟩,⟨(R u38 Z1933 38),(R Z7185 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u113 Z2943 113),(R Z4558 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5204,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,Z6500,Z1129,Z1129⟩,⟨(R u108 Z2224 108),(R Z7596 u98 98),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3177⟩,⟨⟨(R u65 Z447 65),(R Z5581 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,(R Z6777 u118 118),Z1381,Z1381⟩,(R u49 Z2515 49),Z3451⟩,⟨⟨(R Z721 u70 70),Z6014,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7041 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2691,Z3849⟩,⟨⟨Z974,(R (R Z6228 u82 82) u118 118),Z974,Z974⟩,⟨(R Z2025 u104 104),(R Z7227 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z2986,Z4796⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5316 u32 32) u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1192,(R Z6568 u98 98),Z1192,Z1192⟩,⟨Z2330,(R Z7688 u98 98),Z2330,Z2330⟩,(R u63 Z3233 63)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z5715 u32 32) u96 96) u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1410,Z6830,Z1410,Z1410⟩,(R u113 Z2538 113),Z3500⟩,⟨⟨(R u79 Z750 79),(R (R Z6062 u70 70) u98 98),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,Z7095,Z1809,Z1809⟩,(R u38 Z2756 38),Z3885⟩,⟨⟨Z994,Z6278,Z994,Z994⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z7279 u82 82),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,(R Z3015 u90 90),(R Z4860 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1071,(R (R Z6362 u88 88) u98 98),Z1071,Z1071⟩,⟨Z2136,(R (R Z7502 u88 88) u98 98),Z2136,Z2136⟩,Z3099⟩,⟨⟨(R u79 Z328 79),(R (R Z5432 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1290,(R Z6696 u118 118),Z1290,Z1290⟩,Z2378,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z619 15),(R Z5767 u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1494,(R (R Z6930 u70 70) u118 118),Z1494,Z1494⟩,(R u113 Z2621 113),Z3639⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6130 u98 98),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1918 u102 102),(R Z7136 u98 98),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u40 Z2875 40),(R (R (R Z4514 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5104 u32 32) u90 90) u96 96),Z88,Z88⟩,⟨Z1089,(R Z6444 u118 118),Z1089,Z1089⟩,⟨Z2169,(R Z7542 u88 88),Z2169,Z2169⟩,(R u63 Z3126 63)⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R (R Z5535 u32 32) u90 90) u96 96),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1306,(R Z6751 u82 82),Z1306,Z1306⟩,(R u63 (R u15 Z2420 15) 63),Z3352⟩,⟨⟨Z694,Z5970,Z694,Z694⟩,⟨Z1534,(R (R Z6997 u70 70) u98 98),Z1534,Z1534⟩,Z2667,Z3765⟩,⟨⟨Z952,(R Z6188 u82 82),Z952,Z952⟩,⟨(R u40 (R u38 Z1937 38) 40),(R (R Z7200 u82 82) u118 118),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,(R u113 Z2953 113),(R Z4735 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5236 u32 32) u96 96),Z141,Z141⟩,⟨Z1168,(R Z6538 u98 98),Z1168,Z1168⟩,⟨(R u108 Z2274 108),(R Z7643 u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3209⟩,⟨⟨Z455,(R (R Z5605 u32 32) u96 96),Z455,Z455⟩,⟨Z1390,(R Z6794 u88 88),Z1390,Z1390⟩,(R u113 Z2525 113),Z3458⟩,⟨⟨(R u15 Z727 15),Z6028,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7049 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2698 u100 100),Z3861⟩,⟨⟨Z978,(R Z6240 u88 88),Z978,Z978⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z7237 u82 82),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,Z2990,(R Z4822 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z5333 u90 90),Z194,Z194⟩,⟨Z1201,Z6580,Z1201,Z1201⟩,⟨Z2347,(R (R Z7746 u98 98) u118 118),Z2347,Z2347⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z5728 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z6887 u70 70) u88 88),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u49 Z2543 49),Z3517⟩,⟨⟨(R u79 Z755 79),(R Z6068 u70 70),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1815 u100 100),Z7106,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2775,(R Z4010 u100 100)⟩,⟨⟨Z1016,(R Z6288 u118 118),Z1016,Z1016⟩,⟨(R u40 Z2048 40),(R Z7308 u88 88),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u63 Z3025 63),Z4880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z6370 u88 88),Z1076,Z1076⟩,⟨Z2144,(R (R Z7512 u88 88) u98 98),Z2144,Z2144⟩,Z3106⟩,⟨⟨(R u79 Z340 79),(R (R Z5460 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1294,(R Z6712 u118 118),Z1294,Z1294⟩,Z2386,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z646 79),Z5869,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,(R (R Z6948 u70 70) u88 88),Z1499,Z1499⟩,(R u113 Z2632 113),Z3658⟩,⟨⟨Z886,Z6140,Z886,Z886⟩,⟨Z1923,Z7167,Z1923,Z1923⟩,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R Z4534 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5141 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1093,(R Z6456 u98 98),Z1093,Z1093⟩,⟨Z2181,(R (R Z7562 u88 88) u118 118),Z2181,Z2181⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z5540 u32 32) u90 90) u96 96),(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨Z1362,(R Z6761 u82 82),Z1362,Z1362⟩,(R u127 (R u79 Z2446 79) 127),Z3378⟩,⟨⟨Z703,Z5984,Z703,Z703⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z7014 u70 70) u118 118),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,Z2671,Z3793⟩,⟨⟨Z965,(R Z6198 u82 82),Z965,Z965⟩,⟨(R u38 Z1941 38),(R (R Z7212 u82 82) u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,Z2961,(R (R Z4773 u32 32) u96 96)⟩⟩,⟨⟨⟨Z161,(R (R Z5265 u32 32) u96 96),Z161,Z161⟩,⟨(R Z1177 u88 88),(R Z6554 u98 98),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z7649 u98 98),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3216⟩,⟨⟨Z475,(R (R Z5659 u32 32) u96 96),Z475,Z475⟩,⟨Z1396,(R Z6803 u88 88),Z1396,Z1396⟩,(R u113 Z2529 113),Z3467⟩,⟨⟨(R u79 Z742 79),(R Z6040 u70 70),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1723 38),Z7081,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u49 Z2707 49),Z3873⟩,⟨⟨Z983,Z6248,Z983,Z983⟩,⟨(R u40 Z2036 40),(R Z7247 u82 82),(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z2997,(R (R Z4851 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5365 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1248,(R Z6594 u118 118),Z1248,Z1248⟩,⟨(R u38 Z2356 38),(R (R Z7764 u98 98) u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5734 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,(R Z6897 u70 70),Z1447,Z1447⟩,(R u49 Z2547 49),Z3561⟩,⟨⟨(R u15 Z760 15),(R Z6092 u70 70),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1822,Z7115,Z1822,Z1822⟩,(R u127 Z2840 127),(R (R Z4146 u32 32) u96 96)⟩,⟨⟨(R Z1020 u82 82),(R Z6296 u88 88),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2107,(R Z7359 u98 98),Z2107,Z2107⟩,(R u127 Z3051 127),(R (R (R Z4910 u32 32) u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4942 u76 76) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1048,Z6316,Z1048,Z1048⟩,⟨Z2119,(R Z7442 u118 118),Z2119,Z2119⟩,Z3068⟩,⟨⟨Z250,(R (R Z5372 u32 32) u96 96),Z250,Z250⟩,⟨Z1280,(R Z6622 u118 118),Z1280,Z1280⟩,⟨(R u38 Z2363 38),Z7839,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u127 Z3259 127)⟩,⟨⟨Z576,(R (R Z5747 u32 32) u96 96),Z576,Z576⟩,⟨Z1480,(R (R (R Z6903 u70 70) u82 82) u88 88),Z1480,Z1480⟩,(R u113 Z2569 113),Z3591⟩,⟨⟨(R u79 Z788 79),(R Z6102 u82 82),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 Z1831 40),(R Z7126 u118 118),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u127 Z2850 127),(R (R (R Z4377 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5038 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1081,Z6408,Z1081,Z1081⟩,⟨Z2155,(R Z7521 u88 88),Z2155,Z2155⟩,(R u108 Z3111 108)⟩,⟨⟨Z353,(R (R Z5511 u90 90) u100 100),Z353,Z353⟩,⟨Z1299,(R (R Z6729 u70 70) u118 118),Z1299,Z1299⟩,(R Z2396 u102 102),(R u127 Z3296 127)⟩,⟨⟨(R u79 Z660 79),(R Z5956 u70 70),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1508,(R (R (R Z6957 u70 70) u88 88) u118 118),Z1508,Z1508⟩,Z2645,Z3724⟩,⟨⟨Z922,(R Z6170 u82 82),Z922,Z922⟩,⟨(R u38 Z1930 38),(R (R Z7174 u82 82) u88 88),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u49 Z2921 49),(R (R Z4544 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5175,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z6486 u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2217 108),Z7574,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z440 65),(R Z5561 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R Z6769 u98 98),Z1371,Z1371⟩,(R Z2504 u104 104),Z3433⟩,⟨⟨Z716,Z5998,Z716,Z716⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7038 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2684,Z3842⟩,⟨⟨Z971,(R Z6220 u82 82),Z971,Z971⟩,⟨Z2015,(R (R Z7217 u82 82) u98 98),Z2015,Z2015⟩,Z2978,(R Z4789 u100 100)⟩⟩,⟨⟨⟨Z173,Z5288,Z173,Z173⟩,⟨Z1186,(R (R Z6563 u98 98) u118 118),Z1186,Z1186⟩,⟨Z2302,Z7677,Z2302,Z2302⟩,(R Z3227 u118 118)⟩,⟨⟨Z492,(R (R (R Z5712 u32 32) u96 96) u100 100),Z492,Z492⟩,⟨Z1404,(R Z6827 u118 118),Z1404,Z1404⟩,(R u113 Z2534 113),Z3495⟩,⟨⟨(R u79 Z747 79),(R Z6054 u70 70),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1774,(R Z7089 u88 88),Z1774,Z1774⟩,(R u113 Z2744 113),Z3880⟩,⟨⟨Z988,Z6264,Z988,Z988⟩,⟨(R u40 (R u38 Z2041 38) 40),(R (R (R Z7255 u82 82) u98 98) u118 118),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,Z3012,(R (R Z4856 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4976 u76 76) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1063,(R Z6352 u88 88),Z1063,Z1063⟩,⟨Z2131,(R Z7490 u88 88),Z2131,Z2131⟩,(R Z3095 u44 44)⟩,⟨⟨(R u15 Z315 15),Z5394,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1286 u90 90),Z6670,(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u38 Z2368 38),(R u127 Z3263 127)⟩,⟨⟨(R Z589 u44 44),(R (R Z5751 u32 32) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1491,(R (R Z6908 u70 70) u82 82),Z1491,Z1491⟩,(R u49 Z2597 49),Z3632⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6120,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1874 38),(R Z7133 u98 98),(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u40 Z2865 40),(R (R Z4426 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5074 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1086,Z6416,Z1086,Z1086⟩,⟨(R u108 Z2165 108),(R (R Z7527 u88 88) u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u40 Z369 40),(R (R Z5522 u90 90) u100 100),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1303,(R Z6746 u118 118),Z1303,Z1303⟩,Z2401,Z3318⟩,⟨⟨Z690,(R Z5964 u82 82),Z690,Z690⟩,⟨Z1518,(R (R Z6980 u70 70) u118 118),Z1518,Z1518⟩,Z2657,Z3760⟩,⟨⟨Z949,(R (R Z6178 u82 82) u88 88),Z949,Z949⟩,⟨(R u38 Z1934 38),(R (R Z7186 u82 82) u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u113 Z2946 113),(R Z4574 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5205,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1130,Z6532,Z1130,Z1130⟩,⟨Z2241,Z7631,Z2241,Z2241⟩,Z3200⟩,⟨⟨(R u65 Z449 65),(R Z5583 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,(R Z6783 u98 98),Z1382,Z1382⟩,(R u49 Z2516 49),Z3452⟩,⟨⟨(R Z722 u70 70),(R Z6022 u118 118),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7042 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2694 u100 100),Z3854⟩,⟨⟨Z975,(R Z6230 u82 82),Z975,Z975⟩,⟨(R Z2027 u104 104),(R (R Z7228 u82 82) u98 98),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z2987,(R (R Z4802 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z5329 u32 32) u90 90) u96 96),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1194,Z6570,Z1194,Z1194⟩,⟨Z2338,(R Z7730 u118 118),Z2338,Z2338⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z5716 u32 32) u96 96) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1414,(R Z6842 u98 98),Z1414,Z1414⟩,(R u113 Z2540 113),Z3501⟩,⟨⟨(R u79 Z751 79),(R (R Z6063 u70 70) u98 98),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1812 u100 100),Z7096,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u38 Z2761 38),Z3986⟩,⟨⟨Z1004,Z6280,Z1004,Z1004⟩,⟨(R u40 (R u38 Z2045 38) 40),(R (R Z7290 u82 82) u118 118),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,(R Z3016 u90 90),(R Z4864 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1072,(R (R Z6364 u88 88) u98 98),Z1072,Z1072⟩,⟨Z2141,(R Z7509 u88 88),Z2141,Z2141⟩,(R u108 Z3100 108)⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5454 u32 32) u96 96) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1291,(R Z6702 u118 118),Z1291,Z1291⟩,Z2380,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z621 15),(R Z5783 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1495,(R (R Z6932 u70 70) u88 88),Z1495,Z1495⟩,(R u113 Z2622 113),Z3641⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6132 u98 98),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1919 u102 102),(R Z7150 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u40 Z2878 40),(R (R (R Z4516 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5112 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1090,Z6448,Z1090,Z1090⟩,⟨(R u108 Z2174 108),(R (R Z7544 u88 88) u118 118),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z5536 u32 32) u90 90) u96 96),(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨Z1307,(R Z6752 u82 82),Z1307,Z1307⟩,(R u63 (R u15 Z2421 15) 63),Z3357⟩,⟨⟨Z695,(R Z5976 u88 88),Z695,Z695⟩,⟨Z1535,(R (R (R Z6999 u70 70) u98 98) u118 118),Z1535,Z1535⟩,Z2668,Z3767⟩,⟨⟨Z960,(R Z6192 u82 82),Z960,Z960⟩,⟨(R u40 (R u38 Z1938 38) 40),(R (R Z7202 u82 82) u88 88),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,(R u113 Z2955 113),(R (R (R Z4740 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5258 u32 32) u96 96) u100 100),Z158,Z158⟩,⟨Z1171,(R Z6540 u98 98),Z1171,Z1171⟩,⟨(R u108 Z2280 108),(R Z7644 u98 98),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3210⟩,⟨⟨Z459,(R (R Z5606 u32 32) u96 96),Z459,Z459⟩,⟨Z1392,(R (R Z6796 u88 88) u98 98),Z1392,Z1392⟩,(R u113 Z2526 113),Z3460⟩,⟨⟨(R u15 Z731 15),(R Z6032 u70 70),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7050 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2699 u100 100),Z3863⟩,⟨⟨Z980,Z6242,Z980,Z980⟩,⟨(R u40 (R u38 Z2033 38) 40),(R (R Z7238 u82 82) u98 98),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,Z2991,(R Z4823 u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5336 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1207 u32 32),Z6586,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2348,(R Z7755 u98 98),Z2348,Z2348⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5729 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6890 u70 70),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u49 Z2544 49),Z3536⟩,⟨⟨(R u79 Z757 79),(R Z6070 u70 70),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,Z7107,Z1817,Z1817⟩,Z2806,Z4018⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z6290,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u40 Z2049 40),(R (R Z7310 u88 88) u98 98),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u127 Z3045 127),Z4888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R Z6380 u88 88),Z1077,Z1077⟩,⟨Z2145,(R Z7514 u88 88),Z2145,Z2145⟩,(R u108 Z3107 108)⟩,⟨⟨(R u79 Z341 79),(R (R Z5461 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1295,(R (R Z6714 u70 70) u82 82),Z1295,Z1295⟩,Z2387,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z647 79),(R Z5886 u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1500,(R (R (R Z6949 u70 70) u88 88) u98 98),Z1500,Z1500⟩,(R u113 Z2633 113),Z3697⟩,⟨⟨Z887,Z6148,Z887,Z887⟩,⟨(R u40 (R u38 Z1925 38) 40),Z7169,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,(R (R Z2910 u88 88) u104 104),(R (R Z4536 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5144 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1094,Z6458,Z1094,Z1094⟩,⟨(R Z2187 u98 98),(R Z7563 u88 88),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u127 Z3153 127)⟩,⟨⟨Z406,(R (R (R Z5541 u32 32) u90 90) u96 96),Z406,Z406⟩,⟨Z1364,(R (R Z6762 u82 82) u118 118),Z1364,Z1364⟩,(R u127 (R u79 Z2447 79) 127),Z3412⟩,⟨⟨Z704,(R Z5990 u98 98),Z704,Z704⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z7015 u70 70),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,Z2673,Z3794⟩,⟨⟨Z966,(R Z6200 u82 82),Z966,Z966⟩,⟨(R u38 Z1942 38),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u38 Z1942 38),(R u38 Z1942 38)⟩,Z2965,Z4776⟩⟩,⟨⟨⟨Z162,(R (R Z5266 u32 32) u96 96),Z162,Z162⟩,⟨(R Z1179 u88 88),(R Z6556 u98 98),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z7650 u98 98) u118 118),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3219⟩,⟨⟨Z478,(R (R Z5660 u32 32) u96 96),Z478,Z478⟩,⟨Z1397,(R Z6805 u88 88),Z1397,Z1397⟩,(R u113 Z2530 113),Z3488⟩,⟨⟨(R u79 Z743 79),(R (R Z6046 u70 70) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1736,(R Z7082 u88 88),Z1736,Z1736⟩,(R u49 Z2719 49),Z3874⟩,⟨⟨Z984,Z6250,Z984,Z984⟩,⟨(R u40 Z2037 40),(R (R Z7248 u82 82) u98 98),(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z3002,(R (R Z4852 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5366 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1259,(R Z6596 u118 118),Z1259,Z1259⟩,⟨(R u38 Z2357 38),(R Z7765 u98 98),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5735 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1469,(R (R Z6899 u70 70) u118 118),Z1469,Z1469⟩,(R u49 Z2548 49),Z3566⟩,⟨⟨(R u15 Z762 15),(R (R Z6094 u70 70) u118 118),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 Z1824 40),(R Z7116 u118 118),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u127 Z2841 127),(R (R Z4210 u32 32) u96 96)⟩,⟨⟨(R Z1021 u88 88),Z6302,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2108,(R Z7399 u88 88),Z2108,Z2108⟩,(R u127 Z3056 127),(R Z4921 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4945 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,(R Z6342 u118 118),Z1051,Z1051⟩,⟨Z2121,(R (R Z7451 u98 98) u118 118),Z2121,Z2121⟩,Z3071⟩,⟨⟨(R u38 Z262 38),(R Z5379 u100 100),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1282 u90 90),Z6662,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2364,Z7841,Z2364,Z2364⟩,(R u127 Z3260 127)⟩,⟨⟨Z579,(R (R Z5748 u32 32) u96 96),Z579,Z579⟩,⟨Z1481,(R (R Z6905 u70 70) u82 82),Z1481,Z1481⟩,(R (R (R Z2593 u82 82) u98 98) u118 118),Z3595⟩,⟨⟨(R u79 Z793 79),(R Z6104 u82 82),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1834,Z7127,Z1834,Z1834⟩,(R u127 Z2852 127),(R (R (R Z4378 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5052 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,(R Z6410 u98 98),Z1082,Z1082⟩,⟨Z2156,(R (R Z7522 u88 88) u98 98),Z2156,Z2156⟩,Z3112⟩,⟨⟨Z356,(R Z5514 u90 90),Z356,Z356⟩,⟨Z1300,(R Z6730 u70 70),Z1300,Z1300⟩,Z2397,(R u127 Z3298 127)⟩,⟨⟨Z671,Z5958,Z671,Z671⟩,⟨Z1509,(R (R Z6972 u70 70) u98 98),Z1509,Z1509⟩,Z2647,Z3756⟩,⟨⟨Z935,(R Z6172 u82 82),Z935,Z935⟩,⟨(R u38 Z1931 38),(R Z7176 u82 82),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u49 Z2932 49),(R (R Z4548 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5197 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R Z6488 u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2219 108),Z7577,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z441 65),(R Z5563 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,Z6770,Z1375,Z1375⟩,(R u49 Z2509 49),Z3434⟩,⟨⟨(R Z718 u70 70),Z6006,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7039 u82 82) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2686,Z3847⟩,⟨⟨Z972,(R Z6222 u82 82),Z972,Z972⟩,⟨Z2016,(R Z7224 u82 82),Z2016,Z2016⟩,Z2981,Z4791⟩⟩,⟨⟨⟨Z179,Z5289,Z179,Z179⟩,⟨Z1188,(R (R Z6564 u98 98) u118 118),Z1188,Z1188⟩,⟨Z2326,(R Z7683 u118 118),Z2326,Z2326⟩,(R Z3228 u118 118)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z5713 u32 32) u96 96) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1408,Z6828,Z1408,Z1408⟩,(R u113 Z2535 113),Z3496⟩,⟨⟨(R u79 Z748 79),(R Z6056 u70 70),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1788,(R Z7091 u88 88),Z1788,Z1788⟩,(R u113 Z2745 113),Z3881⟩,⟨⟨Z989,Z6270,Z989,Z989⟩,⟨(R u40 (R u38 Z2042 38) 40),(R (R Z7256 u82 82) u98 98),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,(R Z3013 u90 90),(R (R Z4857 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1064,(R Z6354 u88 88),Z1064,Z1064⟩,⟨Z2134,(R Z7500 u88 88),Z2134,Z2134⟩,(R Z3096 u44 44)⟩,⟨⟨(R u15 Z318 15),Z5412,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1287,Z6672,Z1287,Z1287⟩,Z2375,Z3264⟩,⟨⟨(R Z590 u44 44),(R (R Z5752 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1492,(R (R Z6914 u70 70) u82 82),Z1492,Z1492⟩,(R u49 Z2598 49),Z3633⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6124,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1891,(R Z7134 u98 98),Z1891,Z1891⟩,(R u40 Z2871 40),(R (R Z4470 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5077 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1087,Z6438,Z1087,Z1087⟩,⟨(R u108 Z2166 108),(R (R (R Z7529 u88 88) u98 98) u118 118),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u40 Z372 40),(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1304,(R Z6748 u82 82),Z1304,Z1304⟩,(R u63 (R u15 Z2411 15) 63),Z3320⟩,⟨⟨Z691,Z5966,Z691,Z691⟩,⟨Z1519,(R (R Z6990 u70 70) u118 118),Z1519,Z1519⟩,Z2664,Z3762⟩,⟨⟨Z950,(R Z6184 u82 82),Z950,Z950⟩,⟨(R u40 (R u38 Z1935 38) 40),(R (R Z7188 u82 82) u88 88),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,(R u113 Z2947 113),(R Z4578 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5211 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1155,(R Z6534 u98 98),Z1155,Z1155⟩,⟨(R u108 Z2269 108),(R Z7632 u118 118),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3201⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5598 u32 32) u96 96) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,(R Z6791 u118 118),Z1388,Z1388⟩,(R u49 Z2517 49),Z3454⟩,⟨⟨(R Z723 u70 70),(R Z6024 u118 118),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7043 u82 82) u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2696 u100 100),Z3858⟩,⟨⟨Z976,(R Z6232 u82 82),Z976,Z976⟩,⟨(R Z2028 u104 104),(R Z7235 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z2988,(R Z4813 u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5330 u90 90) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1195,Z6572,Z1195,Z1195⟩,⟨Z2344,(R Z7740 u98 98),Z2344,Z2344⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z510 u90 90),(R (R Z5725 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1429,(R Z6847 u98 98),Z1429,Z1429⟩,Z2541,Z3510⟩,⟨⟨(R u79 Z753 79),(R (R Z6064 u70 70) u98 98),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1813 u100 100),(R Z7097 u98 98),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u38 Z2767 38),(R (R Z4006 u32 32) u96 96)⟩,⟨⟨Z1005,Z6282,Z1005,Z1005⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z7291 u82 82),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,(R Z3017 u90 90),(R Z4865 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1074,(R Z6366 u88 88),Z1074,Z1074⟩,⟨Z2142,(R (R Z7510 u88 88) u118 118),Z2142,Z2142⟩,Z3101⟩,⟨⟨(R u79 Z334 79),(R (R Z5456 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1292,(R Z6704 u118 118),Z1292,Z1292⟩,Z2381,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z622 15),(R Z5784 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1496,(R (R Z6944 u70 70) u118 118),Z1496,Z1496⟩,(R u113 Z2623 113),Z3642⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6134,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1920 u102 102),Z7159,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z2907 u88 88) u118 118),(R (R Z4522 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1091,Z6452,Z1091,Z1091⟩,⟨(R u108 Z2175 108),(R Z7553 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z5538 u32 32) u90 90) u96 96),(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1308,(R (R Z6754 u82 82) u98 98),Z1308,Z1308⟩,(R u127 (R u79 Z2437 79) 127),Z3359⟩,⟨⟨Z696,Z5978,Z696,Z696⟩,⟨Z1536,(R (R Z7007 u70 70) u118 118),Z1536,Z1536⟩,Z2669,Z3773⟩,⟨⟨Z961,(R (R Z6194 u82 82) u98 98),Z961,Z961⟩,⟨(R u40 (R u38 Z1939 38) 40),(R (R Z7203 u82 82) u88 88),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,(R u113 Z2956 113),(R (R Z4757 u32 32) u96 96)⟩⟩,⟨⟨⟨Z159,(R (R Z5260 u32 32) u96 96),Z159,Z159⟩,⟨Z1174,(R Z6546 u98 98),Z1174,Z1174⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7646 u98 98),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3213⟩,⟨⟨Z471,Z5650,Z471,Z471⟩,⟨Z1393,(R Z6797 u88 88),Z1393,Z1393⟩,(R u113 Z2527 113),Z3463⟩,⟨⟨(R u15 Z735 15),(R (R Z6034 u70 70) u82 82),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7052 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2700,Z3866⟩,⟨⟨Z981,Z6244,Z981,Z981⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z7245 u82 82),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,Z2992,(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5341 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1208 u32 32),Z6588,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u38 Z2350 38),(R Z7756 u98 98),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5730 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z6891 u70 70) u98 98),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,(R u49 Z2545 49),Z3547⟩,⟨⟨Z758,(R Z6080 u70 70),Z758,Z758⟩,⟨(R u40 Z1819 40),(R Z7108 u98 98),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u127 Z2834 127),(R (R (R Z4078 u32 32) u76 76) u96 96)⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z6292,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u40 Z2050 40),(R Z7317 u88 88),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u127 Z3049 127),Z4898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1078,(R (R Z6394 u88 88) u118 118),Z1078,Z1078⟩,⟨Z2146,(R Z7518 u88 88),Z2146,Z2146⟩,Z3108⟩,⟨⟨(R u79 Z343 79),(R (R Z5462 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1296,(R (R Z6717 u70 70) u88 88),Z1296,Z1296⟩,Z2390,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z648 79),Z5890,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1505,(R (R Z6951 u70 70) u88 88),Z1505,Z1505⟩,(R u113 Z2634 113),Z3708⟩,⟨⟨Z888,(R Z6164 u118 118),Z888,Z888⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z7170 u118 118),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R Z4538 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5145 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z6460,Z1095,Z1095⟩,⟨Z2189,(R (R Z7564 u88 88) u118 118),Z2189,Z2189⟩,(R u127 Z3154 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5543 u90 90) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R Z6763 u82 82),Z1366,Z1366⟩,(R Z2477 u44 44),Z3417⟩,⟨⟨Z707,(R Z5992 u98 98),Z707,Z707⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z7032 u70 70) u118 118),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,Z2678,Z3800⟩,⟨⟨Z967,(R Z6204 u82 82),Z967,Z967⟩,⟨(R u38 Z1943 38),(R (R Z7214 u82 82) u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z2968,Z4780⟩⟩,⟨⟨⟨Z164,(R (R Z5267 u32 32) u96 96),Z164,Z164⟩,⟨(R Z1180 u88 88),(R Z6558 u98 98),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z7651 u98 98),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3222⟩,⟨⟨Z481,(R (R (R Z5709 u32 32) u96 96) u100 100),Z481,Z481⟩,⟨Z1398,Z6817,Z1398,Z1398⟩,(R u113 Z2531 113),Z3489⟩,⟨⟨(R u79 Z744 79),(R (R Z6048 u70 70) u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R Z7083 u88 88),Z1765,Z1765⟩,(R u113 Z2738 113),Z3875⟩,⟨⟨Z985,(R Z6254 u98 98),Z985,Z985⟩,⟨(R u40 Z2038 40),(R (R Z7251 u82 82) u98 98),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3003,(R (R Z4853 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5369 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1260,Z6598,Z1260,Z1260⟩,⟨Z2358,(R Z7767 u98 98),Z2358,Z2358⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5737 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,(R Z6900 u70 70),Z1470,Z1470⟩,(R u49 Z2549 49),Z3572⟩,⟨⟨(R u15 Z763 15),(R (R Z6095 u70 70) u118 118),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1825 40),Z7117,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u127 Z2846 127),(R (R Z4270 u32 32) u96 96)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R Z6310 u98 98),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2110,(R Z7400 u88 88),Z2110,Z2110⟩,(R u127 Z3057 127),(R (R (R Z4926 u32 32) u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1053,(R Z6344 u118 118),Z1053,Z1053⟩,⟨Z2125,(R Z7459 u118 118),Z2125,Z2125⟩,Z3086⟩,⟨⟨(R u38 Z267 38),(R Z5380 u100 100),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1283 u90 90),(R Z6666 u118 118),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u38 Z2365 38),(R u127 Z3261 127)⟩,⟨⟨Z586,(R (R Z5749 u32 32) u96 96),Z586,Z586⟩,⟨Z1482,(R (R Z6906 u70 70) u82 82),Z1482,Z1482⟩,Z2594,Z3613⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6106,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1842 u44 44),(R Z7129 u98 98),(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z2855,(R (R (R Z4379 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5054 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1083,(R Z6412 u98 98),Z1083,Z1083⟩,⟨(R Z2162 u44 44),(R (R Z7523 u88 88) u98 98),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u108 Z3113 108)⟩,⟨⟨Z359,(R Z5518 u90 90),Z359,Z359⟩,⟨Z1301,(R Z6738 u98 98),Z1301,Z1301⟩,(R Z2398 u102 102),(R Z3316 u96 96)⟩,⟨⟨Z688,Z5960,Z688,Z688⟩,⟨Z1510,(R Z6974 u70 70),Z1510,Z1510⟩,Z2655,Z3758⟩,⟨⟨Z940,(R Z6174 u82 82),Z940,Z940⟩,⟨(R u38 Z1932 38),(R (R Z7178 u82 82) u98 98),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u113 Z2940 113),(R (R Z4550 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5198 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),Z6492,(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2223 108),Z7587,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z446 65),(R Z5569 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,Z6776,Z1376,Z1376⟩,(R u49 Z2511 49),Z3437⟩,⟨⟨(R Z719 u70 70),Z6008,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7040 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2688,Z3848⟩,⟨⟨Z973,(R (R Z6226 u82 82) u118 118),Z973,Z973⟩,⟨(R Z2024 u104 104),(R Z7226 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z2984,Z4795⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5307,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1189,(R Z6566 u98 98),Z1189,Z1189⟩,⟨Z2329,(R Z7685 u118 118),Z2329,Z2329⟩,(R Z3229 u118 118)⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5714 u32 32) u96 96) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1409,(R Z6829 u98 98),Z1409,Z1409⟩,(R u113 Z2537 113),Z3498⟩,⟨⟨(R u79 Z749 79),(R Z6060 u70 70),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,(R Z7094 u88 88),Z1808,Z1808⟩,(R Z2750 u118 118),Z3882⟩,⟨⟨Z990,Z6272,Z990,Z990⟩,⟨(R u40 (R u38 Z2043 38) 40),(R (R Z7263 u82 82) u118 118),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,(R Z3014 u90 90),(R (R Z4858 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4988 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1070,(R Z6356 u88 88),Z1070,Z1070⟩,⟨Z2135,(R Z7501 u88 88),Z2135,Z2135⟩,(R Z3097 u44 44)⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5420 u32 32) u90 90) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1289,(R Z6694 u118 118),Z1289,Z1289⟩,Z2377,(R u63 Z3265 63)⟩,⟨⟨(R Z591 u44 44),(R Z5764 u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1493,(R (R (R Z6915 u70 70) u82 82) u118 118),Z1493,Z1493⟩,(R u49 Z2610 49),Z3637⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6128,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1913,(R (R Z7135 u98 98) u118 118),Z1913,Z1913⟩,Z2872,(R (R Z4472 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),Z5081,(R (R (R Z87 u70 70) u82 82) u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨Z1088,(R Z6442 u118 118),Z1088,Z1088⟩,⟨Z2168,(R (R Z7530 u88 88) u98 98),Z2168,Z2168⟩,Z3119⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R (R Z5534 u32 32) u90 90) u96 96),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1305,(R (R Z6750 u82 82) u88 88),Z1305,Z1305⟩,(R u63 (R u15 Z2417 15) 63),Z3351⟩,⟨⟨Z692,Z5968,Z692,Z692⟩,⟨Z1520,(R (R Z6993 u70 70) u98 98),Z1520,Z1520⟩,Z2666,Z3763⟩,⟨⟨Z951,(R Z6186 u82 82),Z951,Z951⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z7191 u82 82),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,(R u113 Z2952 113),Z4710⟩⟩,⟨⟨⟨Z139,(R (R (R Z5224 u32 32) u90 90) u96 96),Z139,Z139⟩,⟨Z1167,(R Z6536 u98 98),Z1167,Z1167⟩,⟨(R u108 Z2271 108),Z7642,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3203⟩,⟨⟨(R u65 Z452 65),(R (R Z5604 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,(R Z6793 u88 88),Z1389,Z1389⟩,(R u49 Z2524 49),Z3456⟩,⟨⟨(R u15 Z726 15),Z6026,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7047 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2697 u100 100),Z3860⟩,⟨⟨Z977,Z6236,Z977,Z977⟩,⟨(R u40 (R u38 Z2031 38) 40),(R (R Z7236 u82 82) u118 118),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,Z2989,(R (R (R Z4815 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5332 u90 90),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1198,Z6578,Z1198,Z1198⟩,⟨Z2345,(R Z7744 u98 98),Z2345,Z2345⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5727 u32 32) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6855,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u49 Z2542 49),Z3514⟩,⟨⟨(R u79 Z754 79),(R Z6066 u70 70),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1814 u100 100),Z7104,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u38 Z2773 38),(R (R Z4008 u32 32) u96 96)⟩,⟨⟨Z1006,Z6284,Z1006,Z1006⟩,⟨(R u40 Z2047 40),(R (R Z7292 u82 82) u118 118),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u63 Z3024 63),Z4879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1075,(R Z6368 u88 88),Z1075,Z1075⟩,⟨Z2143,(R Z7511 u88 88),Z2143,Z2143⟩,(R u108 Z3105 108)⟩,⟨⟨(R u79 Z335 79),(R (R Z5457 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1293,(R Z6710 u118 118),Z1293,Z1293⟩,Z2384,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z645 79),(R Z5786 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1497,(R (R Z6947 u70 70) u88 88),Z1497,Z1497⟩,(R u113 Z2624 113),Z3644⟩,⟨⟨Z875,Z6136,Z875,Z875⟩,⟨(R Z1922 u102 102),Z7162,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R Z4524 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5140 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1092,(R Z6454 u98 98),Z1092,Z1092⟩,⟨(R u108 Z2178 108),(R Z7556 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R Z5539 u32 32) u90 90) u96 96),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1314,(R Z6755 u82 82),Z1314,Z1314⟩,(R u127 (R u79 Z2443 79) 127),Z3372⟩,⟨⟨Z697,Z5982,Z697,Z697⟩,⟨Z1546,(R Z7012 u70 70),Z1546,Z1546⟩,Z2670,Z3774⟩,⟨⟨Z964,(R (R Z6196 u82 82) u98 98),Z964,Z964⟩,⟨(R u40 (R u38 Z1940 38) 40),(R (R Z7204 u82 82) u88 88),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,(R u113 Z2958 113),Z4768⟩⟩,⟨⟨⟨Z160,(R (R Z5264 u32 32) u96 96),Z160,Z160⟩,⟨(R Z1176 u88 88),(R Z6548 u98 98),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z7648 u98 98),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3215⟩,⟨⟨Z472,(R (R (R Z5653 u32 32) u96 96) u100 100),Z472,Z472⟩,⟨Z1394,(R Z6802 u88 88),Z1394,Z1394⟩,(R u113 Z2528 113),Z3465⟩,⟨⟨(R u15 Z741 15),(R (R Z6036 u70 70) u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7071,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2706 49),Z3868⟩,⟨⟨Z982,Z6246,Z982,Z982⟩,⟨(R u40 Z2035 40),(R (R Z7246 u82 82) u118 118),(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z2994,(R (R (R Z4849 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z5363 u32 32) u96 96) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1236,Z6590,Z1236,Z1236⟩,⟨Z2352,(R Z7758 u98 98),Z2352,Z2352⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z5731 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6893 u70 70),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R u49 Z2546 49),Z3553⟩,⟨⟨(R u15 Z759 15),(R Z6088 u70 70),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1821,Z7112,Z1821,Z1821⟩,(R u127 Z2837 127),(R (R (R Z4080 u32 32) u76 76) u96 96)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R Z6294 u88 88),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2083,Z7340,Z2083,Z2083⟩,(R u127 Z3050 127),(R Z4905 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5029 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R Z6400 u88 88),Z1079,Z1079⟩,⟨Z2153,(R Z7519 u88 88),Z2153,Z2153⟩,(R u108 Z3109 108)⟩,⟨⟨(R u79 Z344 79),(R (R Z5463 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1297,(R Z6718 u70 70),Z1297,Z1297⟩,Z2393,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z656 79),Z5918,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1506,(R (R Z6955 u70 70) u88 88),Z1506,Z1506⟩,(R u113 Z2635 113),Z3713⟩,⟨⟨Z889,Z6166,Z889,Z889⟩,⟨(R u40 (R u38 Z1928 38) 40),Z7171,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,Z2912,(R (R Z4540 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5146 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1096,Z6472,Z1096,Z1096⟩,⟨Z2203,Z7567,Z2203,Z2203⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5547 u90 90) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R Z6765 u88 88),Z1369,Z1369⟩,(R u108 Z2492 108),Z3418⟩,⟨⟨Z709,Z5994,Z709,Z709⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z7034 u70 70) u118 118),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,Z2680,Z3813⟩,⟨⟨Z969,(R Z6210 u82 82),Z969,Z969⟩,⟨(R u38 Z1944 38),(R Z7215 u82 82),(R u38 Z1944 38),(R u38 Z1944 38)⟩,Z2976,Z4781⟩⟩,⟨⟨⟨Z165,(R Z5273 u100 100),Z165,Z165⟩,⟨Z1183,(R Z6560 u98 98),Z1183,Z1183⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z7659,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,(R Z3224 u118 118)⟩,⟨⟨Z483,(R (R (R Z5710 u32 32) u96 96) u100 100),Z483,Z483⟩,⟨Z1402,(R Z6819 u98 98),Z1402,Z1402⟩,(R u113 Z2532 113),Z3491⟩,⟨⟨(R u79 Z745 79),(R Z6050 u70 70),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1770,(R Z7084 u88 88),Z1770,Z1770⟩,(R u113 Z2739 113),Z3878⟩,⟨⟨Z986,(R Z6256 u98 98),Z986,Z986⟩,⟨(R u40 Z2039 40),(R (R Z7253 u82 82) u98 98),(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z3005,(R (R Z4854 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5370 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1273,Z6600,Z1273,Z1273⟩,⟨Z2361,(R (R Z7768 u98 98) u118 118),Z2361,Z2361⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z562 u76 76),(R (R Z5739 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1471,(R (R Z6901 u70 70) u82 82),Z1471,Z1471⟩,(R u49 Z2550 49),Z3574⟩,⟨⟨(R u15 Z765 15),(R (R Z6096 u70 70) u118 118),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1828,(R Z7118 u98 98),Z1828,Z1828⟩,(R u127 Z2847 127),Z4302⟩,⟨⟨Z1023,(R Z6312 u98 98),Z1023,Z1023⟩,⟨Z2113,(R (R Z7409 u88 88) u118 118),Z2113,Z2113⟩,(R u127 Z3061 127),(R (R Z4938 u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18752 ok18752)
