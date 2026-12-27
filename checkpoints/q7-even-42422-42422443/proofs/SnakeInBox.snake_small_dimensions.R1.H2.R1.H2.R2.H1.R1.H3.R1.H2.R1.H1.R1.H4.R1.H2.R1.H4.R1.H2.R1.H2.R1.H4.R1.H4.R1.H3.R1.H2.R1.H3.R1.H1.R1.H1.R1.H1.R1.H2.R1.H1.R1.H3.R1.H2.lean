import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s24327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95668450885678) (lf 57349) (lf 57349)) (node (lf 352293) (lf 9150666010240467468316) (lf 352293) (lf 352293)) (node (lf 48934106603593) (lf 105013293416468) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153058410315055288) (lf 765702103586127908) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5033271307) (lf 927853684363739212) (lf 5033271307) (lf 5033271307)) (node (lf 31339772698647) (lf 1135043453861691432) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709890977949) (lf 13289119814) (lf 123709890977949) (lf 123709890977949)) (node (lf 3219847) (lf 120957688315946) (lf 3219847) (lf 3219847))) (node (node (lf 98966516703378) (lf 102258474024984) (lf 98966516703378) (lf 98966516703378)) (node (lf 1024059) (lf 1008908577555529786) (lf 1024059) (lf 1024059)) (node (lf 1876133) (lf 101164197019656) (lf 1876133) (lf 1876133)) (node (lf 3408207) (lf 15838576744) (lf 3408207) (lf 3408207))) (node (node (lf 8191210140627507527822) (lf 131948912230424) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233316286277107722) (lf 1117015860944044116) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194287) (lf 129749620391948) (lf 16175194287) (lf 16175194287)) (lf 89619862044688))) (node (node (node (lf 7158066364012550996100) (lf 918834390481076278) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419407) (lf 100061195714600) (lf 11745419407) (lf 11745419407)) (node (lf 53332287234073) (lf 972882533879054372) (lf 53332287234073) (lf 53332287234073)) (node (lf 2072701) (lf 108862657576996) (lf 2072701) (lf 2072701))) (node (node (lf 3154255887) (lf 1080977173353726030) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 900818886352961588) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 852063) (lf 778331) (lf 778331)) (node (lf 3375385) (lf 1062950674377506872) (lf 3375385) (lf 3375385))) (node (node (lf 84628054144109948558278664) (lf 918833285130780696) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564855) (lf 136347495596096) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487820872) (lf 7969939270536971042824) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3440993)) (node (node (lf 319523) (lf 85767678656540) (lf 319523) (lf 319523)) (node (lf 59928551710733) (lf 1004393985495842824) (lf 59928551710733) (lf 59928551710733)) (node (lf 7718199347) (lf 1062968266563715084) (lf 7718199347) (lf 7718199347)) (lf 112163272884248))) (node (node (node (lf 1105927) (lf 1008908582051905594) (lf 1105927) (lf 1105927)) (node (lf 92487031319405306755432466) (lf 136347495432232) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139083) (lf 105014769516586) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 1062939679261524004) (lf 2105591) (lf 2105591))) (node (node (lf 1224996691971784716) (lf 1135026965952036954) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524279119913) (lf 9150512901047276126260) (lf 66524279119913) (lf 66524279119913)) (node (lf 1153045214564941984) (lf 74773770108936) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359023) (lf 13556596804) (lf 3359023) (lf 3359023))) (node (node (lf 14698111115) (lf 1116994970222805016) (lf 14698111115) (lf 14698111115)) (node (lf 47834058006599) (lf 109956934828104) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250187) (lf 945846087204503564) (lf 16846250187) (lf 16846250187)) (lf 3441009)) (node (node (lf 30239724216359) (lf 837755296893321244) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532717255) (lf 990896930509520904) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980418741) (lf 828743702276407316) (lf 16980418741) (lf 16980418741)) (lf 900809546141335580))) (node (node (node (lf 40133852274697) (lf 123158389325888) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825639461) (lf 1135019264605519912) (lf 3825639461) (lf 3825639461)) (node (lf 51133398294557) (lf 14966784056) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067521) (lf 8707836071577133973542) (lf 8658067521) (lf 8658067521))) (node (node (lf 12013756563) (lf 900799095143464976) (lf 12013756563) (lf 12013756563)) (node (lf 3959840795) (lf 7527172402059630149686) (lf 3959840795) (lf 3959840795)) (node (lf 1892515) (lf 8117306057544056471560) (lf 1892515) (lf 1892515)) (node (lf 3195205) (lf 13288407110) (lf 3195205) (lf 3195205))) (node (node (lf 270351) (lf 1135017065582231576) (lf 270351) (lf 270351)) (node (lf 57730333745221) (lf 1117004865827668044) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104396091597) (lf 97861098684428) (lf 139104396091597) (lf 139104396091597)) (lf 3506557)) (node (node (lf 31338833158153) (lf 7600977378459460927516) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933972369477) (lf 1826828) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 7969939277134040809492) (lf 2039929) (lf 2039929)) (lf 107214866432040)))) (node (node (node (node (lf 1204357) (lf 1008913530592428078) (lf 1204357) (lf 1204357)) (node (lf 892971) (lf 918829986595848232) (lf 892971) (lf 892971)) (node (lf 66526963769431) (lf 1004400584444756004) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255266875) (lf 101166076067876) (lf 8255266875) (lf 8255266875))) (node (node (lf 13624270987) (lf 112163272966220) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957911) (lf 95663149285422) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218701) (lf 1004421477447696454) (lf 139103322218701) (lf 139103322218701)) (node (lf 3293449) (lf 8117540263416377835562) (lf 3293449) (lf 3293449))) (node (node (lf 3691192343) (lf 5637472280) (lf 3691192343) (lf 3691192343)) (node (lf 8389140533) (lf 1080973869248479296) (lf 8389140533) (lf 8389140533)) (node (lf 7047274535) (lf 891787497708224520) (lf 7047274535) (lf 7047274535)) (lf 3359063)) (node (node (lf 4362346525) (lf 1117015860944044056) (lf 4362346525) (lf 4362346525)) (node (lf 120410282221707) (lf 1135043453861691476) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911023) (lf 13556596748) (lf 16040911023) (lf 16040911023)) (lf 1116999919636250640))) (node (node (node (lf 2483101701) (lf 1008913531129298998) (lf 2483101701) (lf 2483101701)) (node (lf 16174669969) (lf 102258876825640) (lf 16174669969) (lf 16174669969)) (node (lf 136904298930377) (lf 1062954526426628132) (lf 136904298930377) (lf 136904298930377)) (node (lf 139105067180253) (lf 7969903257133114802212) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5301723143) (lf 119859854393428) (lf 5301723143) (lf 5301723143)) (node (lf 31339772813337) (lf 1135006070465888308) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827035) (lf 115461539561554) (lf 1827035) (lf 1827035)) (node (lf 3391773) (lf 8117477220718175928376) (lf 3391773) (lf 3391773))) (node (node (lf 84628054252200188107194376) (lf 1116991671687872536) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 581699) (lf 1117015860944044096) (lf 581699) (lf 581699)) (node (lf 108807751488355205487591464) (lf 990866691792273416) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3539297)) (node (node (lf 1400995) (lf 1134992876326158364) (lf 1400995) (lf 1400995)) (node (lf 59929625468941) (lf 1004403881100640264) (lf 59929625468941) (lf 59929625468941)) (node (lf 1990835) (lf 90169885884436) (lf 1990835) (lf 1990835)) (lf 13086933016))) (node (node (node (lf 4765048839) (lf 109962102112320) (lf 4765048839) (lf 4765048839)) (node (lf 133603213615283) (lf 109956800512040) (lf 133603213615283) (lf 133603213615283)) (node (lf 9224371956933029675210) (lf 1004403883919212594) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 828753595465138214) (lf 2056439) (lf 2056439))) (node (node (lf 10805715081) (lf 1135030264486920288) (lf 10805715081) (lf 10805715081)) (node (lf 66524816023577) (lf 1008905279020646452) (lf 66524816023577) (lf 66524816023577)) (node (lf 942183) (lf 666607516205088776) (lf 942183) (lf 942183)) (node (lf 3326259) (lf 14764703812) (lf 3326259) (lf 3326259))) (node (node (lf 6241361941) (lf 5637668888) (lf 6241361941) (lf 6241361941)) (node (lf 113812943986823) (lf 1135017065582329928) (lf 113812943986823) (lf 113812943986823)) (node (lf 1941613) (lf 765703198936973324) (lf 1941613) (lf 1941613)) (lf 3539313)) (node (node (lf 127005875364007) (lf 9297996768450533867548) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998050958) (lf 105014366601228) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136355684057268) (lf 972858889278619668) (lf 136355684057268) (lf 136355684057268)) (lf 107212853379100))) (node (node (node (lf 79791760605869319544422404) (lf 138549404860480) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716973740197) (lf 131948912214056) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332555767885) (lf 1004421476508172344) (lf 53332555767885) (lf 53332555767885)) (node (lf 8657969249) (lf 7305739408983605051434) (lf 8657969249) (lf 8657969249))) (node (node (lf 1220629) (lf 7527172381168909221904) (lf 1220629) (lf 1220629)) (node (lf 138001260109979) (lf 900822184887844922) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 91268592222216) (lf 1990851) (lf 1990851)) (node (lf 3342661) (lf 120959835799626) (lf 3342661) (lf 3342661))) (node (node (lf 1319063) (lf 1080976068271767576) (lf 1319063) (lf 1319063)) (node (lf 12101532535098123534344) (lf 8265123241897275113548) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1080994218402152652) (lf 891813885987192844) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3506559)) (node (node (lf 10920940896786378424328) (lf 8265060165114212745244) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 46734814781461) (lf 12818645004) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259417176) (lf 8117540251321749930004) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 112161125400616)))) (node (node (node (node (lf 1204359) (lf 98966985769012) (lf 1204359) (lf 1204359)) (node (lf 7315169293) (lf 900818886352863272) (lf 7315169293) (lf 7315169293)) (node (lf 66526426882073) (lf 122606552907812) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599003) (lf 891802890871013412) (lf 16980599003) (lf 16980599003))) (node (node (lf 909820593553129611) (lf 1080976071694614604) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 135802102669463) (lf 819754092523339828) (lf 135802102669463) (lf 135802102669463)) (node (lf 1135030266232520908) (lf 13557555274) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3326221) (lf 11945934898) (lf 3326221) (lf 3326221))) (node (node (lf 12282159239) (lf 136347495235608) (lf 12282159239) (lf 12282159239)) (node (lf 434205) (lf 1080976068271767616) (lf 434205) (lf 434205)) (node (lf 16577781959) (lf 990866690986770440) (lf 16577781959) (lf 16577781959)) (lf 3277145)) (node (node (lf 6509830169) (lf 1135043453861691416) (lf 6509830169) (lf 6509830169)) (node (lf 8634004080183119200394) (lf 9150666047623862812768) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657386792662171752) (lf 14496235532) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 13086556184))) (node (node (node (lf 4630618117) (lf 900827140340645946) (lf 4630618117) (lf 4630618117)) (node (lf 16107552912) (lf 1135009369000722472) (lf 16107552912) (lf 16107552912)) (node (lf 136354476007624) (lf 122606687125542) (lf 136354476007624) (lf 136354476007624)) (node (lf 1153060609606910172) (lf 11006705700) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 11745239183) (lf 138551552344148) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023607) (lf 8265042163909842763828) (lf 66524816023607) (lf 66524816023607)) (node (lf 12986944728738600517664) (lf 666607512983797768) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178789) (lf 12348883000) (lf 3178789) (lf 3178789))) (node (node (lf 6107389979) (lf 100061195714584) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 918844280784126024) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 9932275724) (lf 7181262891) (lf 7181262891)) (lf 3211625)) (node (node (lf 6778331173) (lf 810733699129049116) (lf 6778331173) (lf 6778331173)) (node (lf 129757137707210) (lf 1004411577682149384) (lf 129757137707210) (lf 129757137707210)) (node (lf 16846315699) (lf 91269397528596) (lf 16846315699) (lf 16846315699)) (lf 136352529055768))) (node (node (node (lf 13355786375) (lf 113260637044800) (lf 13355786375) (lf 13355786375)) (node (lf 8929061900174174208146) (lf 1117002666804314152) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956382669815962) (lf 1004418177570586674) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 11140628518) (lf 2023663) (lf 2023663))) (node (node (lf 5570207763) (lf 79169132363792) (lf 5570207763) (lf 5570207763)) (node (lf 136901614297269) (lf 7527109351664846848054) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892581) (lf 666607518621007880) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 990907372917112900) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682645) (lf 131948912050200) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035937878814244998) (lf 9150593976835685220424) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584194637) (lf 972868784883023884) (lf 7584194637) (lf 7584194637)) (lf 3449251)) (node (node (lf 1035927981061849222) (lf 1008892084880932892) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102158438002440724053245970) (lf 122606955347980) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 108861583835156) (lf 8121147479) (lf 8121147479)) (lf 1080971123422527516))) (node (node (node (lf 110510650499205) (lf 109964249694280) (lf 110510650499205) (lf 110510650499205)) (node (lf 12148170901) (lf 136347495612456) (lf 12148170901) (lf 12148170901)) (node (lf 53332555702301) (lf 122608834625604) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249050865) (lf 8707691958588081111082) (lf 17249050865) (lf 17249050865))) (node (node (lf 83417800140907063963435012) (lf 900805692213133336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126004372998013082) (lf 1008908577555349562) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315726437) (lf 6789167505832317108232) (lf 7315726437) (lf 7315726437)) (node (lf 3424585) (lf 8707836091368343273546) (lf 3424585) (lf 3424585))) (node (node (lf 1269911) (lf 1117005965339246616) (lf 1269911) (lf 1269911)) (node (lf 13490503816) (lf 1008919572671791182) (lf 13490503816) (lf 13490503816)) (node (lf 1957999) (lf 990893079265738764) (lf 1957999) (lf 1957999)) (lf 107212047712272)) (node (node (lf 102816082649227) (lf 85767679016988) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995510293) (lf 860277698713649172) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070709319761976) (lf 91270471270436) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 119859854393384)))) (node (node (node (node (lf 1335435) (lf 1008913530995081268) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594819598) (lf 1135006070465789992) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526426865737) (lf 12819136548) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846250203) (lf 972867685371641892) (lf 16846250203) (lf 16846250203))) (node (node (lf 5167521805) (lf 1135019269370642508) (lf 5167521805) (lf 5167521805)) (node (lf 7010591510958326464662) (lf 837768491032854580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135028616763637916) (lf 14497079384) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3522833) (lf 12348588088) (lf 3522833) (lf 3522833))) (node (node (lf 31337759285257) (lf 819754091852234776) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 1117005965339246656) (lf 516155) (lf 516155)) (node (lf 66528037642313) (lf 118756383326216) (lf 66528037642313) (lf 66528037642313)) (lf 3490139)) (node (node (lf 10805813393) (lf 85766202261532) (lf 10805813393) (lf 10805813393)) (node (lf 51132458688581) (lf 122604673400840) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194349) (lf 990907372917112844) (lf 16175194349) (lf 16175194349)) (lf 107214866432024))) (node (node (node (lf 10000343173) (lf 927848738104918074) (lf 10000343173) (lf 10000343173)) (node (lf 63225610002451) (lf 5771886632) (lf 63225610002451) (lf 63225610002451)) (node (lf 104576584825608357357961242) (lf 1004421475300212774) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007727) (lf 8117540260117842952228) (lf 1007727) (lf 1007727))) (node (node (lf 11745222791) (lf 136352529055830) (lf 11745222791) (lf 11745222791)) (node (lf 35737953542185) (lf 8043699249423435006004) (lf 35737953542185) (lf 35737953542185)) (node (lf 141302345474265) (lf 828737101985054728) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326245) (lf 8707836081472738623544) (lf 3326245) (lf 3326245))) (node (node (lf 14698127515) (lf 1116992771199516696) (lf 14698127515) (lf 14698127515)) (node (lf 97926681079912863791333380) (lf 9150503904843137646664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726091) (lf 828752495148040204) (lf 15906726091) (lf 15906726091)) (lf 3244397)) (node (node (lf 125355399856260) (lf 6863008536317934354460) (lf 125355399856260) (lf 125355399856260)) (node (lf 15839494349) (lf 945860934235734024) (lf 15839494349) (lf 15839494349)) (node (lf 16980533429) (lf 7969795161945964691476) (lf 16980533429) (lf 16980533429)) (lf 837759151358033948))) (node (node (node (lf 13356032135) (lf 13086933056) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579221) (lf 981896874993221672) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057755) (lf 122607895085112) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958079) (lf 118758396592166) (lf 1958079) (lf 1958079))) (node (node (lf 12013707411) (lf 7379400270195359711248) (lf 12013707411) (lf 12013707411)) (node (lf 16644513974) (lf 1008906378532094006) (lf 16644513974) (lf 16644513974)) (node (lf 1876131) (lf 738665110243147784) (lf 1876131) (lf 1876131)) (node (lf 3506497) (lf 1062968266563715140) (lf 3506497) (lf 3506497))) (node (node (lf 120957017759898) (lf 109956800512024) (lf 120957017759898) (lf 120957017759898)) (node (lf 57729259987013) (lf 9298276015816687157320) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057873101) (lf 93463052107788) (lf 132507057873101) (lf 132507057873101)) (lf 3187075)) (node (node (lf 57727112241189) (lf 900805693018800156) (lf 57727112241189) (lf 57727112241189)) (node (lf 133055068520594) (lf 12818350092) (lf 133055068520594) (lf 133055068520594)) (node (lf 16712130791) (lf 115458653700116) (lf 16712130791) (lf 16712130791)) (lf 107214463729704))) (node (node (node (lf 109960357789828) (lf 1080973874818842696) (lf 109960357789828) (lf 109960357789828)) (node (lf 12148056213) (lf 1117015860944044072) (lf 12148056213) (lf 12148056213)) (node (lf 68725718556701) (lf 122610042732612) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248952545) (lf 1062942977796112426) (lf 17248952545) (lf 17248952545))) (node (node (lf 99516339626131) (lf 1116978477548142616) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362559517) (lf 8265042167208377647162) (lf 4362559517) (lf 4362559517)) (node (lf 7315693605) (lf 765686710423339016) (lf 7315693605) (lf 7315693605)) (node (lf 3375437) (lf 14496366680) (lf 3375437) (lf 3375437))) (node (node (lf 1237135) (lf 131948912214040) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 138546787303508) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 557068) (lf 7449731119) (lf 7449731119)) (lf 900827137522073616)) (node (node (lf 1053944579064422562) (lf 1134992876326518812) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 103367511432038939215151126) (lf 105013293121556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018073) (lf 6789167521225479897124) (lf 17249018073) (lf 17249018073)) (lf 136352529055784))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107214061174830) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984269) (lf 837765192095219752) (lf 2885984269) (lf 2885984269)) (node (lf 66526426882133) (lf 1004393987374891044) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056315) (lf 7969795170742057713700) (lf 2056315) (lf 2056315))) (node (node (lf 5033517067) (lf 112161125466188) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407855638) (lf 9150395804158429397038) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766861) (lf 14966898758) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178761) (lf 11409358890) (lf 3178761) (lf 3178761))) (node (node (lf 98966046916740) (lf 4295295000) (lf 98966046916740) (lf 98966046916740)) (node (lf 8389091357) (lf 9298276008120105762874) (lf 8389091357) (lf 8389091357)) (node (lf 1892455) (lf 7969822176946659196936) (lf 1892455) (lf 1892455)) (node (lf 3490127) (lf 8117540285406610391122) (lf 3490127) (lf 3490127))) (node (node (lf 1318945) (lf 136347495612440) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 1135030259721961556) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943823) (lf 13288128524) (lf 16040943823) (lf 16040943823)) (lf 981874338628845584))) (node (node (node (lf 1089541) (lf 107214598209590) (lf 1089541) (lf 1089541)) (node (lf 16040452263) (lf 1008906378532012072) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769369) (lf 1004421475165995044) (lf 66526963769369) (lf 66526963769369)) (node (lf 14020102025499227553884) (lf 891802893152731172) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5301739535) (lf 1117005970372755534) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 918833285130879028) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 1826920) (lf 778327) (lf 778327)) (node (lf 3424537) (lf 108863999754296) (lf 3424537) (lf 3424537))) (node (node (lf 84628054252200188107210772) (lf 98961684070424) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564847) (lf 138546787287104) (lf 1564847) (lf 1564847)) (node (lf 108807751488355205487820840) (lf 8117513223126915891208) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3473761)) (node (node (lf 417827) (lf 1008892084880736284) (lf 417827) (lf 417827)) (node (lf 59929625468997) (lf 860280996443275272) (lf 59929625468997) (lf 59929625468997)) (node (lf 2023667) (lf 129749620686860) (lf 2023667) (lf 2023667)) (lf 113262784528408))) (node (node (node (lf 1543577607) (lf 1008913531397734458) (lf 1543577607) (lf 1543577607)) (node (lf 102816619602099) (lf 138546787123240) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733373595) (lf 891817740988891178) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 7305676356389798494246) (lf 2105583) (lf 2105583))) (node (node (lf 1224996691971784712) (lf 1080987068958376032) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279119897) (lf 98961818550324) (lf 66524279119897) (lf 66524279119897)) (node (lf 1153045214564909216) (lf 1062924286097981448) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3440943) (lf 972888576092618820) (lf 3440943) (lf 3440943))) (node (node (lf 14698373275) (lf 109955995140120) (lf 14698373275) (lf 14698373275)) (node (lf 98531217785703672605851654) (lf 1008916274136907848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 972867685371379724) (lf 16846250155) (lf 16846250155)) (lf 3457393)) (node (node (lf 88858040197222780681601030) (lf 7379535384781250838556) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113813078204559) (lf 105012488110088) (lf 113813078204559) (lf 113813078204559)) (node (lf 138555110080740) (lf 8707691946493453205524) (lf 138555110080740) (lf 138555110080740)) (lf 900827138327379996))) (node (node (node (lf 40134926016521) (lf 131952334995520) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825639445) (lf 5772050472) (lf 3825639445) (lf 3825639445)) (node (lf 68725718605901) (lf 945860937456959544) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034801) (lf 990883184466690086) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161240211) (lf 918813493921382416) (lf 14161240211) (lf 14161240211)) (node (lf 67623924949035) (lf 900819986669961270) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 738665112659066888) (lf 1990891) (lf 1990891)) (node (lf 3227973) (lf 129755660517446) (lf 3227973) (lf 3227973))) (node (node (lf 188431) (lf 112155823800344) (lf 188431) (lf 188431)) (node (lf 48933166948361) (lf 1135019264605585484) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127590605) (lf 11945787404) (lf 139104127590605) (lf 139104127590605)) (lf 3359103)) (node (node (lf 57728185999397) (lf 918820091528314908) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933972369429) (lf 122609640030220) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926621024345) (lf 8117513229723985657876) (lf 70926621024345) (lf 70926621024345)) (lf 10939269160)))) (node (node (node (node (lf 1335429) (lf 1080971124630487086) (lf 1335429) (lf 1335429)) (node (lf 7315218445) (lf 819754091852234792) (lf 7315218445) (lf 7315218445)) (node (lf 53332287348761) (lf 860288694903832612) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255135803) (lf 7969822192339821985828) (lf 8255135803) (lf 8255135803))) (node (node (lf 11476885643) (lf 981896879892283468) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669491) (lf 7527172397661583638574) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890863261) (lf 990900782491205702) (lf 123709890863261) (lf 123709890863261)) (node (lf 3326217) (lf 972870984980430890) (lf 3326217) (lf 3326217))) (node (node (lf 5838675991) (lf 5771690008) (lf 5838675991) (lf 5838675991)) (node (lf 532509) (lf 1117002666804314176) (lf 532509) (lf 532509)) (node (lf 6912794663) (lf 9127362568) (lf 6912794663) (lf 6912794663)) (lf 3408215)) (node (node (lf 6509830173) (lf 1135030259721961496) (lf 6509830173) (lf 6509830173)) (node (lf 120410416439435) (lf 1080987063388209238) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040714415) (lf 972888576092618764) (lf 16040714415) (lf 16040714415)) (lf 1134996725959720976))) (node (node (node (lf 4630585349) (lf 1080971125167358006) (lf 4630585349) (lf 4630585349)) (node (lf 1425552) (lf 900822184887795752) (lf 1425552) (lf 1425552)) (node (lf 15034163400) (lf 1062972118612672548) (lf 15034163400) (lf 15034163400)) (node (lf 17249050861) (lf 8707773020082839044132) (lf 17249050861) (lf 17249050861))) (node (node (lf 5301985295) (lf 123158389325908) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136309) (lf 7527172400960118521908) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 118760074444888) (lf 1827023) (lf 1827023)) (node (lf 3359007) (lf 8707773031077955321912) (lf 3359007) (lf 3359007))) (node (node (lf 1269787) (lf 100059853537304) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 1117024657037197376) (lf 614467) (lf 614467)) (node (lf 108807751488355205353373736) (lf 1062924286098735112) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3162467)) (node (node (lf 1466531) (lf 783712102706954268) (lf 1466531) (lf 1466531)) (node (lf 12249124504285601153036) (lf 105012487815176) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880275) (lf 7748371182666264117268) (lf 16577880275) (lf 16577880275)) (lf 119859854393368))) (node (node (node (lf 9597689991) (lf 109964249595968) (lf 9597689991) (lf 9597689991)) (node (lf 6863008549520194945170) (lf 981894675969933352) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8191345281055680184474) (lf 105015306387506) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 101166210285606) (lf 2056431) (lf 2056431))) (node (node (lf 87970662170760) (lf 1117024662070427760) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524279021593) (lf 8265123228703135580212) (lf 66524279021593) (lf 66524279021593)) (node (lf 843843) (lf 81372987424776) (lf 843843) (lf 843843)) (node (lf 3359031) (lf 852036) (lf 3359031) (lf 3359031))) (node (node (lf 6241361933) (lf 5771886616) (lf 6241361933) (lf 6241361933)) (node (lf 1035941177416278210) (lf 1008916274136924232) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 7584194661) (lf 91264028819468) (lf 7584194661) (lf 7584194661)) (lf 3252619)) (node (node (lf 819750800901554310) (lf 900805692213428252) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071978770998018190) (lf 122606552645644) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 138554707312820) (lf 990873288056537108) (lf 138554707312820) (lf 138554707312820)) (lf 107212853395484))) (node (node (node (lf 79791760605869320014209030) (lf 138551552344128) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 101716973740181) (lf 136347495596072) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725987057749) (lf 990896933730746424) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657969217) (lf 101166478721066) (lf 8657969217) (lf 8657969217))) (node (node (lf 29139004497941) (lf 85764591550488) (lf 29139004497941) (lf 29139004497941)) (node (lf 855786745484361882) (lf 918836583665762362) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990819) (lf 7969741112153366380552) (lf 1990819) (lf 1990819)) (node (lf 3162439) (lf 13556842570) (lf 3162439) (lf 3162439))) (node (node (lf 1319055) (lf 1117004865827602456) (lf 1319055) (lf 1319055)) (node (lf 119310502125705) (lf 9298140910026889052236) (lf 119310502125705) (lf 119310502125705)) (node (lf 1135039063399416012) (lf 909828284765110284) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 107212047581200)) (node (node (lf 1400875) (lf 8855355975473992138780) (lf 1400875) (lf 1400875)) (node (lf 51133264076869) (lf 14966128652) (lf 51133264076869) (lf 51133264076869)) (node (lf 13872528070710259286072) (lf 8707836061681529323540) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 113262784528424)))) (node (node (node (node (lf 1335431) (lf 900827139937992756) (lf 1335431) (lf 1335431)) (node (lf 892941) (lf 918833285130780712) (lf 892941) (lf 892941)) (node (lf 53332287332425) (lf 891817740586237988) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980598971) (lf 909817289648930852) (lf 16980598971) (lf 16980598971))) (node (node (lf 42332338626571) (lf 1117004868713644108) (lf 42332338626571) (lf 42332338626571)) (node (lf 100617327796375) (lf 7379517383576880857140) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008927827197264028) (lf 14966931530) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3375377) (lf 11946229810) (lf 3375377) (lf 3375377))) (node (node (lf 100065692762246) (lf 138546786926616) (lf 100065692762246) (lf 100065692762246)) (node (lf 1024053) (lf 1117004865827602496) (lf 1024053) (lf 1024053)) (node (lf 16577781927) (lf 108860778528776) (lf 16577781927) (lf 16577781927)) (lf 3359067)) (node (node (lf 4362346513) (lf 810733698323644444) (lf 4362346513) (lf 4362346513)) (node (lf 8634058123378647646346) (lf 9298276037806919712880) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200723052) (lf 14764703756) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 107214061027352))) (node (node (node (lf 2483200005) (lf 918836589504331834) (lf 2483200005) (lf 2483200005)) (node (lf 16107552912) (lf 109955995140136) (lf 16107552912) (lf 16107552912)) (node (lf 136354476007624) (lf 12819152934) (lf 136354476007624) (lf 136354476007624)) (node (lf 1056891) (lf 129753378816036) (lf 1056891) (lf 1056891))) (node (node (lf 13892722831) (lf 119859854393430) (lf 13892722831) (lf 13892722831)) (node (lf 31339772715033) (lf 9298059832039456702516) (lf 31339772715033) (lf 31339772715033)) (node (lf 106390194929471084095537184) (lf 738665108095467528) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3195173) (lf 129754720993336) (lf 3195173) (lf 3195173))) (node (node (lf 10537361555) (lf 100061329932312) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 918844280918343752) (lf 1728707) (lf 1728707)) (node (lf 109412288176133265261412394) (lf 972858889278226444) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3309929)) (node (node (lf 88255274414891845003001860) (lf 810733700471226396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14765629642) (lf 909832137216704520) (lf 14765629642) (lf 14765629642)) (node (lf 16309182643) (lf 7748380189865518874644) (lf 16309182643) (lf 16309182643)) (lf 138551552344088))) (node (node (node (lf 11208351879) (lf 113262784528448) (lf 11208351879) (lf 11208351879)) (node (lf 8929061901273685835922) (lf 1135017065582231592) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 1062954527366152242) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 990883183661187110) (lf 2023647) (lf 2023647))) (node (node (lf 5570453523) (lf 918813493921251344) (lf 5570453523) (lf 5570453523)) (node (lf 12416630964) (lf 900819985864589366) (lf 12416630964) (lf 12416630964)) (node (lf 1925349) (lf 8707529810309797806088) (lf 1925349) (lf 1925349)) (node (lf 3375425) (lf 1062964968028782660) (lf 3375425) (lf 3375425))) (node (node (lf 87971467575444) (lf 136347495432216) (lf 87971467575444) (lf 87971467575444)) (node (lf 1035941177349128326) (lf 9298167929425630068808) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8389501005) (lf 91266444738572) (lf 8389501005) (lf 8389501005)) (lf 3473785)) (node (node (lf 8486322024707295297670) (lf 1116978477548437532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020455122562727954) (lf 122607492284428) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 111060607123476) (lf 8121147447) (lf 8121147447)) (lf 1116999920441557020))) (node (node (node (lf 79174032212100) (lf 109964249710664) (lf 79174032212100) (lf 79174032212100)) (node (lf 101716973625493) (lf 138546787303464) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057693) (lf 1564740) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050849) (lf 11409063978) (lf 17249050849) (lf 17249050849))) (node (node (lf 83418980732527781374738436) (lf 918820090991050776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227823600260169882) (lf 1116994970222854202) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 7305676339897124077576) (lf 7047258181) (lf 7047258181)) (node (lf 3457353) (lf 118761349382226) (lf 3457353) (lf 3457353))) (node (node (lf 1269903) (lf 5772050456) (lf 1269903) (lf 1269903)) (node (lf 118760746303624) (lf 123151745466452) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584211023) (lf 101162049536012) (lf 7584211023) (lf 7584211023)) (lf 837759150552727568)) (node (node (lf 129205167055019) (lf 981870486714220572) (lf 129205167055019) (lf 129205167055019)) (node (lf 48934106587207) (lf 1004392886789505044) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130777) (lf 7969741127546529169444) (lf 16712130777) (lf 16712130777)) (lf 123158389325864)))) (node (node (node (node (lf 1597579) (lf 1116991674574110772) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 100059853537320) (lf 11745452199) (lf 11745452199)) (node (lf 48933972287513) (lf 14966620196) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846250171) (lf 990882084149559332) (lf 16846250171) (lf 16846250171))) (node (node (lf 5167620109) (lf 113262784577614) (lf 5167620109) (lf 5167620109)) (node (lf 9076653869361651925158) (lf 7379535397975390371892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232406172) (lf 14967046232) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3195157) (lf 972878680487919672) (lf 3195157) (lf 3195157))) (node (node (lf 48929945329673) (lf 837768490630152216) (lf 48929945329673) (lf 48929945329673)) (node (lf 516151) (lf 5772050496) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 120955406614536) (lf 66528037642281) (lf 66528037642281)) (lf 3318163)) (node (node (lf 15100813469) (lf 900805692213231644) (lf 15100813469) (lf 15100813469)) (node (lf 59928551710789) (lf 860268901815189512) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248952557) (lf 115455700910092) (lf 17248952557) (lf 17248952557)) (lf 13086752792))) (node (node (node (lf 11074084997) (lf 107214866645050) (lf 11074084997) (lf 11074084997)) (node (lf 63225878437907) (lf 119852807749672) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357895706) (lf 1004423674323501094) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 972867686445547556) (lf 974959) (lf 974959))) (node (node (lf 13892706439) (lf 1008926176385433690) (lf 13892706439) (lf 13892706439)) (node (lf 35737953542169) (lf 8265060178308352278580) (lf 35737953542169) (lf 35737953542169)) (node (lf 1153045214564942040) (lf 891787497707765768) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162407) (lf 1062950674377801784) (lf 3162407) (lf 3162407))) (node (node (lf 12550627475) (lf 1135007169977434136) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115941660810297348) (lf 9298077857433082495048) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726059) (lf 90164517175308) (lf 15906726059) (lf 15906726059)) (lf 3285391)) (node (node (lf 1026919682161262724) (lf 819740898383806492) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1695823) (lf 1004418174752014344) (lf 1695823) (lf 1695823)) (node (lf 16980582629) (lf 101165002326036) (lf 16980582629) (lf 16980582629)) (lf 878304192388087836))) (node (node (node (lf 1122313) (lf 119857706909760) (lf 1122313) (lf 1122313)) (node (lf 3557187621) (lf 1008918473160097832) (lf 3557187621) (lf 3557187621)) (node (lf 53332555816989) (lf 891817741928415288) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445859000902036996286) (lf 11140923430) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161191059) (lf 7526974222785304559632) (lf 14161191059) (lf 14161191059)) (node (lf 16644513972) (lf 1080963973643763766) (lf 16644513972) (lf 16644513972)) (node (lf 1925351) (lf 7305649318299359805448) (lf 1925351) (lf 1925351)) (node (lf 3522881) (lf 120953259130948) (lf 3522881) (lf 3522881))) (node (node (lf 120956816408724) (lf 109956934729752) (lf 120956816408724) (lf 120956816408724)) (node (lf 40136939708425) (lf 112155958083660) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639757) (lf 11408850956) (lf 139104127639757) (lf 139104127639757)) (lf 3219847)) (node (node (lf 31338833174537) (lf 8855337961075482624028) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089990970752647314) (lf 14965833740) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130743) (lf 118757188632596) (lf 16712130743) (lf 16712130743)) (lf 100066497314856))) (node (node (node (lf 109960827576454) (lf 1117002671837872200) (lf 109960827576454) (lf 109960827576454)) (node (lf 828761849185206420) (lf 1135030259721961512) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725718491165) (lf 12818645060) (lf 68725718491165) (lf 68725718491165)) (node (lf 1157563659344281824) (lf 891806191687614506) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 99516339626117) (lf 1134992876326060056) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389140539) (lf 9298059835337991585850) (lf 8389140539) (lf 8389140539)) (node (lf 6778560549) (lf 8707628889501600137224) (lf 6778560549) (lf 6778560549)) (node (lf 3391821) (lf 129756868477016) (lf 3391821) (lf 3391821))) (node (node (lf 1826967) (lf 136347495596056) (lf 1826967) (lf 1826967)) (node (lf 50033081294923) (lf 1008926169741606996) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 115454224400396) (lf 16175194347) (lf 16175194347)) (lf 918823943845543952)) (node (node (lf 1053937981793255562) (lf 8265123215508996046876) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 103367511432038939215052822) (lf 1004411578487455764) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249018041) (lf 765702101170208804) (lf 17249018041) (lf 17249018041)) (lf 138549404860456))))) (node (node (node (node (node (lf 1106053) (lf 900827139535339566) (lf 1106053) (lf 1106053)) (node (lf 7315218469) (lf 95661806960680) (lf 7315218469) (lf 7315218469)) (node (lf 48934106603545) (lf 860280998322323492) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389615707) (lf 801730900605157412) (lf 8389615707) (lf 8389615707))) (node (node (lf 80396297311661228071944203) (lf 112163272949836) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 93696104730989123407757334) (lf 819750793988456494) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733389981) (lf 1004418178912763974) (lf 121510733389981) (lf 121510733389981)) (node (lf 3211529) (lf 129753781469226) (lf 3211529) (lf 3211529))) (node (node (lf 98966516703364) (lf 109955994943512) (lf 98966516703364) (lf 98966516703364)) (node (lf 532533) (lf 918844280247222336) (lf 532533) (lf 532533)) (node (lf 7986815079) (lf 828737105206640648) (lf 7986815079) (lf 7986815079)) (node (lf 3539279) (lf 8707836095766389784658) (lf 3539279) (lf 3539279))) (node (node (lf 2214830105) (lf 138546787303448) (lf 2214830105) (lf 2214830105)) (node (lf 129206509478091) (lf 1117024657037197396) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943791) (lf 108858631045132) (lf 16040943791) (lf 16040943791)) (lf 1008913528579162128))) (node (node (node (lf 872488965) (lf 107214598225974) (lf 872488965) (lf 872488965)) (node (lf 16040452239) (lf 1116992771199516712) (lf 16040452239) (lf 16040452239)) (node (lf 66526426767385) (lf 990896932388569124) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980599021) (lf 8707755005684329529380) (lf 16980599021) (lf 16980599021))) (node (node (lf 3154239499) (lf 1135020366734786638) (lf 3154239499) (lf 3154239499)) (node (lf 35737953558581) (lf 98961684168756) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 15839256684) (lf 778319) (lf 778319)) (node (lf 3473689) (lf 8707755016679445807160) (lf 3473689) (lf 3473689))) (node (node (lf 84628054252196339615170568) (lf 98961818288152) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11806492703664705568800) (lf 123151745466432) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 108807456308923179341512744) (lf 972852293282758664) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490145)) (node (node (lf 1351843) (lf 1080949679992406044) (lf 1351843) (lf 1351843)) (node (lf 51132458639373) (lf 860285394489851912) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056435) (lf 6789140490831622602772) (lf 2056435) (lf 2056435)) (lf 13086916632))) (node (node (node (lf 2617319431) (lf 1080966176089964602) (lf 2617319431) (lf 2617319431)) (node (lf 100617462112403) (lf 918844280247222312) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003542139035) (lf 12819185706) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105567) (lf 93469628776486) (lf 2105567) (lf 2105567))) (node (node (lf 1224996691971768328) (lf 1117015865977405536) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35737953443865) (lf 981883680853753908) (lf 35737953443865) (lf 35737953443865)) (node (lf 843877) (lf 6051198663690790535176) (lf 843877) (lf 843877)) (node (lf 3506479) (lf 14093533252) (lf 3506479) (lf 3506479))) (node (node (lf 1286173) (lf 112155286831128) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 1080973869248577608) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 90166933094412) (lf 15772246187) (lf 15772246187)) (lf 3482023)) (node (node (lf 88859811084653856798556166) (lf 7527109337371195686940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770998051014) (lf 1062954524547579912) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135043461781422260) (lf 9932668948) (lf 1135043461781422260) (lf 1135043461781422260)) (lf 918823944650850332))) (node (node (node (lf 40134926082057) (lf 131954482479168) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339638464533) (lf 119852807913512) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398229021) (lf 1004418177973239864) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034785) (lf 1062940778773151782) (lf 8658034785) (lf 8658034785))) (node (node (lf 14161436819) (lf 9150395787665754980368) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 9150503894947532996662) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 8707601867903835865096) (lf 1925315) (lf 1925315)) (node (lf 3260741) (lf 972886378143219782) (lf 3260741) (lf 3260741))) (node (node (lf 86441664369572614215221262) (lf 112155958018072) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259970569) (lf 1008918473160179788) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298240007368016167116) (lf 97863514603532) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3383707)) (node (node (lf 57727112224777) (lf 918820091662532636) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132995625029) (lf 122610042732556) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926621024313) (lf 945837292588253204) (lf 70926621024313) (lf 70926621024313)) (lf 13086752808)))) (node (node (node (node (lf 1597573) (lf 1116999921649516590) (lf 1597573) (lf 1597573)) (node (lf 303117) (lf 837768490630152232) (lf 303117) (lf 303117)) (node (lf 66526426882121) (lf 1004403882979688484) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599027) (lf 828752498369429540) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624369291) (lf 981896882039767116) (lf 13624369291) (lf 13624369291)) (node (lf 101717107859607) (lf 1135002771931168814) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218653) (lf 1004423676470984774) (lf 139103322218653) (lf 139103322218653)) (node (lf 3522827) (lf 8707836073776157229098) (lf 3522827) (lf 3522827))) (node (node (lf 5838921751) (lf 123151745089560) (lf 5838921751) (lf 5838921751)) (node (lf 1024065) (lf 1135017065582231616) (lf 1024065) (lf 1024065)) (node (lf 16040911047) (lf 945830694041976840) (lf 16040911047) (lf 16040911047)) (lf 3424599)) (node (node (lf 2214797329) (lf 1117024657037197336) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478226456770) (lf 1117015860944044118) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974385) (lf 1062960569982205964) (lf 1974385) (lf 1974385)) (lf 107212852920344))) (node (node (node (lf 1409392645) (lf 102265520652346) (lf 1409392645) (lf 1409392645)) (node (lf 1966254) (lf 918836583665713192) (lf 1966254) (lf 1966254)) (node (lf 16644833497) (lf 1004400584578973734) (lf 16644833497) (lf 16644833497)) (node (lf 141304224653533) (lf 118758262374436) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 9731956875) (lf 131954482479188) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558569) (lf 900818887158333492) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843297) (lf 120959097700444) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 118759604551736) (lf 3490079) (lf 3490079))) (node (node (lf 1946378251) (lf 900819985864507416) (lf 1946378251) (lf 1946378251)) (node (lf 680003) (lf 1135039055815114816) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 738671705165299724) (lf 7315742795) (lf 7315742795)) (lf 3195235)) (node (node (lf 1351717) (lf 6715425576528734748700) (lf 1351717) (lf 1351717)) (node (lf 12249124504285601103884) (lf 122604673859592) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577880243) (lf 7969732111551181389844) (lf 16577880243) (lf 16577880243)) (lf 123158389325848))) (node (node (node (lf 10134560903) (lf 112161125400640) (lf 10134560903) (lf 10134560903)) (node (lf 8929061901273753084066) (lf 1008916274136809512) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956933029675162) (lf 12819251250) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 7969822193439333613606) (lf 2056415) (lf 2056415))) (node (node (lf 1204243) (lf 1135043458626453624) (lf 1204243) (lf 1204243)) (node (lf 94298575369917379513745432) (lf 9150593965840568942644) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 843811) (lf 7748299118475156291592) (lf 843811) (lf 843811)) (node (lf 3424567) (lf 15838576708) (lf 3424567) (lf 3424567))) (node (node (lf 85837127537679366701088780) (lf 119852807749656) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 927851487757353094) (lf 1117002666804428872) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 68727060930637) (lf 891803990382395404) (lf 68727060930637) (lf 68727060930637)) (lf 3375481)) (node (node (lf 1035927981531652258) (lf 918820090991345692) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8781650092016033906830) (lf 122606686879756) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138555109966004) (lf 81370840334356) (lf 138555109966004) (lf 138555109966004)) (lf 981891931620196380))) (node (node (node (lf 79791760605869320014209028) (lf 918844286085726280) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12416622771) (lf 138546787287080) (lf 12416622771) (lf 12416622771)) (node (lf 53332555767837) (lf 105015709335608) (lf 53332555767837) (lf 53332555767837)) (node (lf 8657838145) (lf 7969822195638356869162) (lf 8657838145) (lf 8657838145))) (node (node (lf 46731190542357) (lf 810733698323546136) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004372998078634) (lf 102260219052090) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1597603) (lf 8117315064743311228936) (lf 1597603) (lf 1597603)) (node (lf 3211591) (lf 129755928952906) (lf 3211591) (lf 3211591))) (node (node (lf 1564833) (lf 1135019264605519896) (lf 1564833) (lf 1564833)) (node (lf 14497161414) (lf 9150593979034708475980) (lf 14497161414) (lf 14497161414)) (node (lf 1135037413930598604) (lf 12348489740) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 734172510832263184)) (node (node (lf 3959808043) (lf 9150503880653881835548) (lf 3959808043) (lf 3959808043)) (node (lf 51133264076821) (lf 129755190755340) (lf 51133264076821) (lf 51133264076821)) (node (lf 13872496543862660726840) (lf 6272640672762163413028) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 13086916648)))) (node (node (node (node (lf 1597575) (lf 107214463991860) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 98961684070440) (lf 1433647) (lf 1433647)) (node (lf 66526963769429) (lf 1004411579561197604) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846315739) (lf 11006410788) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946296333) (lf 1117004870861127756) (lf 1946296333) (lf 1946296333)) (node (lf 135801968418983) (lf 819754093865517108) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232520860) (lf 990902981514461258) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3457297) (lf 129754318340146) (lf 3457297) (lf 3457297))) (node (node (lf 31337759301653) (lf 819750793317302296) (lf 31337759301653) (lf 31337759301653)) (node (lf 1024029) (lf 1135019264605519936) (lf 1024029) (lf 1024029)) (node (lf 15503777959) (lf 7969885227341442498568) (lf 15503777959) (lf 15503777959)) (lf 3391835)) (node (node (lf 6509830161) (lf 819740897712603164) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 122606687084582) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723048) (lf 851980) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 107214463729688))) (node (node (node (lf 4630683653) (lf 918841538850160698) (lf 4630683653) (lf 4630683653)) (node (lf 1966224) (lf 112155286831144) (lf 1966224) (lf 1966224)) (node (lf 1794139) (lf 14966636582) (lf 1794139) (lf 1794139)) (node (lf 1056887) (lf 7969939285930133831716) (lf 1056887) (lf 1056887))) (node (node (lf 11745222795) (lf 123158389325910) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136297) (lf 918833285667848244) (lf 66524279136297) (lf 66524279136297)) (node (lf 12987084341976450695200) (lf 747672307484426248) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260709) (lf 8707809059874974351416) (lf 3260709) (lf 3260709))) (node (node (lf 10537361547) (lf 1008906378532012056) (lf 10537361547) (lf 10537361547)) (node (lf 46734412161093) (lf 8043699260418551283784) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040960235) (lf 747687700647411724) (lf 16040960235) (lf 16040960235)) (lf 3342697)) (node (node (lf 98967120789636) (lf 9150395794262824747036) (lf 98967120789636) (lf 98967120789636)) (node (lf 15839371466) (lf 12818907144) (lf 15839371466) (lf 15839371466)) (node (lf 16980582643) (lf 6789167512429386874900) (lf 16980582643) (lf 16980582643)) (lf 89620666974236))) (node (node (node (lf 13355835527) (lf 10939433024) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 927853678659469352) (lf 1482805) (lf 1482805)) (node (lf 53332555817045) (lf 1062972119552196658) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023615) (lf 108862791794726) (lf 2023615) (lf 2023615))) (node (node (lf 10134659219) (lf 1116971880478343184) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475188) (lf 918834384642506806) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990885) (lf 6272631650169745866760) (lf 1990885) (lf 1990885)) (node (lf 3440961) (lf 990910671452045380) (lf 3440961) (lf 3440961))) (node (node (lf 990879889489084564) (lf 138546787123224) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1646665) (lf 9150666034429723279432) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623630630988) (lf 1062940778772611084) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3506553)) (node (node (lf 31338833174565) (lf 1134992876326354972) (lf 31338833174565) (lf 31338833174565)) (node (lf 133055538421954) (lf 105015708942348) (lf 133055538421954) (lf 133055538421954)) (node (lf 7986667575) (lf 7748542319452104507412) (lf 7986667575) (lf 7986667575)) (lf 1135014318951071772))) (node (node (node (lf 900799099506311300) (lf 981894683016511560) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12416622757) (lf 1008926169741606952) (lf 12416622757) (lf 12416622757)) (node (lf 68725718556749) (lf 1826884) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249018097) (lf 972870983906525226) (lf 17249018097) (lf 17249018097))) (node (node (lf 83418980840614172431630340) (lf 85767544340504) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362559541) (lf 1135009369000771642) (lf 4362559541) (lf 4362559541)) (node (lf 7047258149) (lf 93467615510536) (lf 7047258149) (lf 7047258149)) (node (lf 3490121) (lf 129756465823826) (lf 3490121) (lf 3490121))) (node (node (lf 1564827) (lf 119852807913496) (lf 1564827) (lf 1564827)) (node (lf 118760746303624) (lf 131948912230484) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584210991) (lf 1062950674377408524) (lf 7584210991) (lf 7584210991)) (lf 89619861864464)) (node (node (lf 129204361715851) (lf 1008892084881096732) (lf 129204361715851) (lf 129204361715851)) (node (lf 65426781003847) (lf 1004393986301149204) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130745) (lf 8117315080136474017828) (lf 16712130745) (lf 16712130745)) (lf 131954482479144)))) (node (node (node (node (lf 1335443) (lf 1116999922052169780) (lf 1335443) (lf 1335443)) (node (lf 11745452175) (lf 900819985864507432) (lf 11745452175) (lf 11745452175)) (node (lf 66526426865689) (lf 945860936114782244) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846119099) (lf 90166933356580) (lf 16846119099) (lf 16846119099))) (node (node (lf 81000833945388945089052676) (lf 113262784593998) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653869361651925142) (lf 837768492375031860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 14967079004) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 990893079265837112) (lf 3277077) (lf 3277077))) (node (node (lf 48932092846101) (lf 98960341893144) (lf 48932092846101) (lf 48932092846101)) (node (lf 516143) (lf 123151745450048) (lf 516143) (lf 516143)) (node (lf 62129453998121) (lf 9127657480) (lf 62129453998121) (lf 62129453998121)) (lf 3375457)) (node (node (lf 15100813457) (lf 918820090991149084) (lf 15100813457) (lf 15100813457)) (node (lf 42336231399437) (lf 860277697908342792) (lf 42336231399437) (lf 42336231399437)) (node (lf 140753663541484) (lf 990910671452045324) (lf 140753663541484) (lf 140753663541484)) (lf 109964249595928))) (node (node (node (lf 11074183301) (lf 107214866661434) (lf 11074183301) (lf 11074183301)) (node (lf 92487031319406406334308386) (lf 123151745286184) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 121510733439179) (lf 860285396771553322) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 8707836070477622345764) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13892968591) (lf 1080983770423492698) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023605) (lf 9150503893848021368884) (lf 66524816023605) (lf 66524816023605)) (node (lf 1013431976714764448) (lf 9126903816) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309863) (lf 13288128580) (lf 3309863) (lf 3309863))) (node (node (lf 14698111123) (lf 102258876825624) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115943859833552900) (lf 927851480038883400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943819) (lf 909817289648668684) (lf 16040943819) (lf 16040943819)) (lf 3375473)) (node (node (lf 1026919682161262724) (lf 7527091322972686172188) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12322920488879339945998) (lf 972882532000006152) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980582581) (lf 7748461254658811691028) (lf 16980582581) (lf 16980582581)) (lf 89620667170844))) (node (node (node (lf 22541666164743) (lf 119859854393408) (lf 22541666164743) (lf 22541666164743)) (node (lf 3557187605) (lf 1080976068271767592) (lf 3557187605) (lf 3557187605)) (node (lf 51133398294605) (lf 1004411580903374904) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067569) (lf 129753513033766) (lf 8658067569) (lf 8658067569))) (node (node (lf 12013723795) (lf 819734300642836496) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 1116992771199598646) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 90169080578056) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 129749620686916) (lf 3547567) (lf 3547567))) (node (node (lf 120957017759892) (lf 1008916274136809496) (lf 120957017759892) (lf 120957017759892)) (node (lf 57730333745223) (lf 981896874993287244) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104396091621) (lf 972870983906312204) (lf 139104396091621) (lf 139104396091621)) (lf 3391869)) (node (node (lf 57728185999399) (lf 9150485866255372320796) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089990970752647314) (lf 122608834625548) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 9932963860) (lf 16577880247) (lf 16577880247)) (lf 107214597963816))) (node (node (node (lf 109960827576452) (lf 1135017068199903304) (lf 109960827576452) (lf 109960827576452)) (node (lf 1499191) (lf 1117024657037197352) (lf 1499191) (lf 1499191)) (node (lf 123709890977997) (lf 129755190755396) (lf 123709890977997) (lf 123709890977997)) (node (lf 3162371) (lf 8707755008982864412714) (lf 3162371) (lf 3162371))) (node (node (lf 810733704834072708) (lf 98959536488472) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 483381) (lf 9298077849736501100602) (lf 483381) (lf 483381)) (node (lf 1941733) (lf 828737102790721544) (lf 1941733) (lf 1941733)) (node (lf 3457357) (lf 14764802140) (lf 3457357) (lf 3457357))) (node (node (lf 1564815) (lf 138546787287064) (lf 1564815) (lf 1564815)) (node (lf 58829174317131) (lf 1135026961187029076) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194343) (lf 118753161936908) (lf 16175194343) (lf 16175194343)) (lf 89619862028304)) (node (node (lf 1053944578863022218) (lf 9298140883638609985564) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1777753) (lf 14966489108) (lf 1777753) (lf 1777753)) (node (lf 16711884985) (lf 93469494558756) (lf 16711884985) (lf 16711884985)) (lf 138551552344104))))) (node (node (node (node (node (lf 1138821) (lf 107214061338670) (lf 1138821) (lf 1138821)) (node (lf 352269) (lf 900815587817930792) (lf 352269) (lf 352269)) (node (lf 53332287348809) (lf 860285396368900132) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389615675) (lf 828752495953510436) (lf 8389615675) (lf 8389615675))) (node (node (lf 11476787339) (lf 112161125482572) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957927) (lf 837765193840148526) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 972886383981690950) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260681) (lf 8117513241818613563434) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 112155286634520) (lf 1237015) (lf 1237015)) (node (lf 4362510365) (lf 109956800512064) (lf 4362510365) (lf 4362510365)) (node (lf 7047274567) (lf 8707691939896383438856) (lf 7047274567) (lf 7047274567)) (node (lf 3162451) (lf 1062968266563846232) (lf 3162451) (lf 3162451))) (node (node (lf 2214830097) (lf 1080987063388209176) (lf 2214830097) (lf 2214830097)) (node (lf 113813212455051) (lf 1135039055815114836) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911055) (lf 1062958370958917644) (lf 16040911055) (lf 16040911055)) (lf 1080971122617221136))) (node (node (node (lf 1409359877) (lf 981891933365026870) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959233624260750) (lf 1135007169977434152) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103972048106303450790821912) (lf 105014367158308) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980599005) (lf 111061680865316) (lf 16980599005) (lf 16980599005))) (node (node (lf 5301723147) (lf 13086933076) (lf 5301723147) (lf 5301723147)) (node (lf 31339772813353) (lf 1116991671687970868) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843423) (lf 1004421478253002834) (lf 1843423) (lf 1843423)) (node (lf 3490073) (lf 111063023042616) (lf 3490073) (lf 3490073))) (node (node (lf 84628054252200188107210760) (lf 1008905279020367896) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 565315) (lf 136347495612480) (lf 565315) (lf 565315)) (node (lf 108807751456828358694338600) (lf 8707836055084459556872) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3514795)) (node (node (lf 1368227) (lf 1116978477548240924) (lf 1368227) (lf 1368227)) (node (lf 59928551661581) (lf 860288693024784392) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990867) (lf 738671707312914452) (lf 1990867) (lf 1990867)) (lf 10939449368))) (node (node (node (lf 4764803079) (lf 1116999922454822970) (lf 4764803079) (lf 4764803079)) (node (lf 133602945179827) (lf 927851479636181032) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003407790235) (lf 105014769811498) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105535) (lf 765703203097755686) (lf 2105535) (lf 2105535))) (node (node (lf 9731956873) (lf 1135030262339436640) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023593) (lf 1008905279020630068) (lf 66524816023593) (lf 66524816023593)) (node (lf 942181) (lf 6272559592575707807752) (lf 942181) (lf 942181)) (node (lf 3162419) (lf 14496235588) (lf 3162419) (lf 3162419))) (node (node (lf 1946329101) (lf 113254932676632) (lf 1946329101) (lf 1946329101)) (node (lf 127007486189767) (lf 1117002666804412488) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224444023324234301610) (lf 1062939679260966924) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506545)) (node (node (lf 88859811120682653817520134) (lf 9150422815860589019164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 999912930287337614) (lf 122605478772748) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 138555110080692) (lf 945837291111743508) (lf 138555110080692) (lf 138555110080692)) (lf 918841536836894748))) (node (node (node (lf 79791760605864921497911300) (lf 136352529055808) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3557072917) (lf 123151745450024) (lf 3557072917) (lf 3557072917)) (node (lf 68725718605853) (lf 972882535221231672) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034753) (lf 828755794488393770) (lf 8658034753) (lf 8658034753))) (node (node (lf 7748434236364146507923) (lf 1116971880478670864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109995) (lf 100061330178102) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 6272640657369000624136) (lf 1925283) (lf 1925283)) (node (lf 3293509) (lf 115462277578826) (lf 3293509) (lf 3293509))) (node (node (lf 1319067) (lf 1008918473160097816) (lf 1319067) (lf 1319067)) (node (lf 57730333745161) (lf 1117004865827684428) (lf 57730333745161) (lf 57730333745161)) (node (lf 1135039063399416036) (lf 101159633616908) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3441023)) (node (node (lf 57728185999369) (lf 8043699236229295472668) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132995624981) (lf 122610311200780) (lf 51132995624981) (lf 51132995624981)) (node (lf 66527500640313) (lf 8707809040083765051412) (lf 66527500640313) (lf 66527500640313)) (lf 109964249595944)))) (node (node (node (node (lf 1138823) (lf 1135002774548742190) (lf 1138823) (lf 1138823)) (node (lf 892965) (lf 98960341893160) (lf 892965) (lf 892965)) (node (lf 48934106505241) (lf 105014366863396) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980599019) (lf 8707691955289546227748) (lf 16980599019) (lf 16980599019))) (node (node (lf 13624500363) (lf 1008918479804039244) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669479) (lf 6863008549512073887796) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053652125) (lf 108864469794886) (lf 139103053652125) (lf 139103053652125)) (node (lf 3178765) (lf 1062942977796407338) (lf 3178765) (lf 3178765))) (node (node (lf 12282159251) (lf 131948911853592) (lf 12282159251) (lf 12282159251)) (node (lf 8389140509) (lf 112155823800384) (lf 8389140509) (lf 8389140509)) (node (lf 16040911015) (lf 972852292208853000) (lf 16040911015) (lf 16040911015)) (lf 3539287)) (node (node (lf 4362346521) (lf 1135039055815114776) (lf 4362346521) (lf 4362346521)) (node (lf 8043708269824413548682) (lf 9298167939321234718810) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856946281) (lf 14093533196) (lf 62129856946281) (lf 62129856946281)) (lf 10939072536))) (node (node (node (lf 2483134469) (lf 107214866481210) (lf 2483134469) (lf 2483134469)) (node (lf 16107552912) (lf 1116994970222805032) (lf 16107552912) (lf 16107552912)) (node (lf 16644776136) (lf 1004403883113906214) (lf 16644776136) (lf 16644776136)) (node (lf 16980484317) (lf 120957285662756) (lf 16980484317) (lf 16980484317))) (node (node (lf 9731956871) (lf 136352529055828) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558553) (lf 900818887292551220) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450695256) (lf 129755190755432) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3522847) (lf 120958627840056) (lf 3522847) (lf 3522847))) (node (node (lf 6107144219) (lf 918834384642424856) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 1135043453861691456) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 828743699054886924) (lf 7315742763) (lf 7315742763)) (lf 3178857)) (node (node (lf 3557105701) (lf 6862999529118679597084) (lf 3557105701) (lf 3557105701)) (node (lf 130306960629963) (lf 891817738707189768) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846315731) (lf 747678906567671828) (lf 16846315731) (lf 16846315731)) (lf 131954482479128))) (node (node (node (lf 11208302727) (lf 112163272884288) (lf 11208302727) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 1080973869248479272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956933029609626) (lf 14966734898) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 8707691956389057855526) (lf 2056383) (lf 2056383))) (node (node (lf 3422724115) (lf 79167521751056) (lf 3422724115) (lf 3422724115)) (node (lf 94300641405253634983526424) (lf 9298276004821570879540) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 106994141370981130044981282) (lf 8117233999950018412552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277113) (lf 972892974139195460) (lf 3277113) (lf 3277113))) (node (node (lf 121506572230805) (lf 123151745286168) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486430125394151096454) (lf 8855446071655795523656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389533805) (lf 11140382732) (lf 8389533805) (lf 8389533805)) (lf 3424633)) (node (node (lf 1035923583015338118) (lf 85767544635420) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033618231379) (lf 105014769303564) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 1062930883168206868) (lf 2023543) (lf 2023543)) (lf 1008913529384468508))) (node (node (node (lf 110510650499207) (lf 927851487487967304) (lf 110510650499207) (lf 110510650499207)) (node (lf 12148170917) (lf 123151745466408) (lf 12148170917) (lf 12148170917)) (node (lf 68725987057741) (lf 108864469516356) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249050873) (lf 828755796904312874) (lf 17249050873) (lf 17249050873))) (node (node (lf 46732801155093) (lf 85766202163224) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004372998078618) (lf 981886979388473402) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8929278100447367282850) (lf 8707610875103090622472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293511) (lf 8117513259410799607882) (lf 3293511) (lf 3293511))) (node (node (lf 1826977) (lf 113255335444504) (lf 1826977) (lf 1826977)) (node (lf 118760746303624) (lf 113255469711438) (lf 118760746303624) (lf 118760746303624)) (node (lf 1135039063399366860) (lf 972878680487821324) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 878287698908119056)) (node (node (lf 58827831861259) (lf 9298077833243826683932) (lf 58827831861259) (lf 58827831861259)) (node (lf 48933972254741) (lf 129757338238988) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445145505848) (lf 7305658340891777351716) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 13086933032)))) (node (node (node (node (lf 1204363) (lf 107214464008244) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852366) (lf 1116991671687872552) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332287332377) (lf 909832139095752740) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846315707) (lf 945846087204765732) (lf 16846315707) (lf 16846315707))) (node (node (lf 42333143965709) (lf 1135019267223158860) (lf 42333143965709) (lf 42333143965709)) (node (lf 135801968320663) (lf 9150404814656219037748) (lf 135801968320663) (lf 135801968320663)) (node (lf 9298167940976811278492) (lf 14966997074) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3490065) (lf 909828284765208632) (lf 3490065) (lf 3490065))) (node (node (lf 31338296188949) (lf 95661806960664) (lf 31338296188949) (lf 31338296188949)) (node (lf 532543) (lf 113255335444544) (lf 532543) (lf 532543)) (node (lf 1108016365720617126) (lf 115457848393736) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473755)) (node (node (lf 6510092321) (lf 837755296490520604) (lf 6510092321) (lf 6510092321)) (node (lf 1679437) (lf 122608834625599) (lf 1679437) (lf 1679437)) (node (lf 1657395039200706664) (lf 15838576652) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 107214597963800))) (node (node (node (lf 4630814725) (lf 927843788759089210) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 5637668904) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 1004418176765280294) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056879) (lf 8117513238520078680100) (lf 1056879) (lf 1056879))) (node (node (lf 13892706443) (lf 131954482479190) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136281) (lf 918833285802065972) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450662432) (lf 765686706262343688) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3309861) (lf 972878681561825336) (lf 3309861) (lf 3309861))) (node (node (lf 12550643867) (lf 1080963973643681816) (lf 12550643867) (lf 12550643867)) (node (lf 97926681115943860034904130) (lf 8855355999663247949896) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16846266603) (lf 801730896981164044) (lf 16846266603) (lf 16846266603)) (lf 3539307)) (node (node (lf 125356406513826) (lf 9297969746852769595420) (lf 125356406513826) (lf 125356406513826)) (node (lf 129757137707210) (lf 14966390792) (lf 129757137707210) (lf 129757137707210)) (node (lf 16712097973) (lf 7969759133148945661972) (lf 16712097973) (lf 16712097973)) (lf 107212853018652))) (node (node (node (lf 13355901063) (lf 13086916672) (lf 13355901063) (lf 13355901063)) (node (lf 3825639475) (lf 112155823800360) (lf 3825639475) (lf 3825639475)) (node (lf 53332555817037) (lf 105015709040696) (lf 53332555817037) (lf 53332555817037)) (node (lf 1958111) (lf 891803992664358950) (lf 1958111) (lf 1958111))) (node (node (lf 10403094675) (lf 702640709391581200) (lf 10403094675) (lf 10403094675)) (node (lf 136351858475188) (lf 100061195796534) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876163) (lf 6789140484234552836104) (lf 1876163) (lf 1876163)) (node (lf 3473729) (lf 118754235842628) (lf 3473729) (lf 3473729))) (node (node (lf 990879889489084564) (lf 918844280247222296) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 48933166964805) (lf 9298239987019668127816) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104396091627) (lf 828755793682972684) (lf 139104396091627) (lf 139104396091627)) (lf 3539321)) (node (node (lf 22542605918217) (lf 7527172387765978988572) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860928987282) (lf 122607894986764) (lf 119860928987282) (lf 119860928987282)) (node (lf 16712130803) (lf 7969903248337021779988) (lf 16712130803) (lf 16712130803)) (lf 107214061027368))) (node (node (node (lf 900799099506311300) (lf 1008916280780783688) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12416622741) (lf 1080987063388209192) (lf 12416622741) (lf 12416622741)) (node (lf 51132995575837) (lf 122609640030276) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249018081) (lf 990885382684442666) (lf 17249018081) (lf 17249018081))) (node (node (lf 83418980840616371454885892) (lf 1008892084880637976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 532539) (lf 900822185693216826) (lf 532539) (lf 532539)) (node (lf 7315693637) (lf 7969759126551875895304) (lf 7315693637) (lf 7315693637)) (node (lf 3162443) (lf 120960775323736) (lf 3162443) (lf 3162443))) (node (node (lf 1826971) (lf 123151745450008) (lf 1826971) (lf 1826971)) (node (lf 14497161352) (lf 136347495612500) (lf 14497161352) (lf 14497161352)) (node (lf 7449960527) (lf 108856349327372) (lf 7449960527) (lf 7449960527)) (lf 107212047908880)) (node (node (lf 837765199679471754) (lf 1080949679992766492) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 47834326425623) (lf 1004403881905946644) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775325369) (lf 8707610890496253411364) (lf 136905775325369) (lf 136905775325369)) (lf 136350381572136)))) (node (node (node (node (lf 1597587) (lf 900827140072210486) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 918834384642424872) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769417) (lf 1004418176631062564) (lf 66526963769417) (lf 66526963769417)) (node (lf 9298289549712696230074) (lf 1062939679261229092) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1171471) (lf 1008919579315667022) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 9150422829054728552500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 1564776) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 101162049634360) (lf 3326229) (lf 3326229))) (node (node (lf 48932092846089) (lf 900818886352863256) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564859) (lf 131948912214080) (lf 1564859) (lf 1564859)) (node (lf 66527500509225) (lf 129751499767816) (lf 66527500509225) (lf 66527500509225)) (lf 3408225)) (node (node (lf 303139) (lf 85767544438812) (lf 303139) (lf 303139)) (node (lf 51132458688525) (lf 1004392885984198664) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 118754235842572) (lf 1990771) (lf 1990771)) (lf 112161125400600))) (node (node (node (lf 90169886703749) (lf 981891933633462330) (lf 90169886703749) (lf 90169886703749)) (node (lf 92487031301390908245950482) (lf 131948912050216) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139091) (lf 860288695306485802) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105595) (lf 990882084955062308) (lf 2105595) (lf 2105595))) (node (node (lf 1187857) (lf 1117012567442522202) (lf 1187857) (lf 1187857)) (node (lf 31339638497305) (lf 927840484922605620) (lf 31339638497305) (lf 31339638497305)) (node (lf 9445746397716005191840) (lf 972852292208394248) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424553) (lf 972886377069330500) (lf 3424553) (lf 3424553))) (node (node (lf 12550627467) (lf 102260219002904) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 9150512912042392404040) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 11006148620) (lf 16040943787) (lf 16040943787)) (lf 3408241)) (node (node (lf 1368103) (lf 819740899725983772) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 1004421473286946824) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16711983285) (lf 8117396136133673811988) (lf 16711983285) (lf 16711983285)) (lf 107212853215260))) (node (node (node (lf 22541666230281) (lf 123156241842240) (lf 22541666230281) (lf 22541666230281)) (node (lf 29140480991253) (lf 1117004865827602472) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718605909) (lf 12819300408) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067553) (lf 972868785957175334) (lf 8658067553) (lf 8658067553))) (node (node (lf 14161207443) (lf 79169132494864) (lf 14161207443) (lf 14161207443)) (node (lf 3959840811) (lf 1135007169977516086) (lf 3959840811) (lf 3959840811)) (node (lf 1892547) (lf 7969732104954111623176) (lf 1892547) (lf 1892547)) (node (lf 3178821) (lf 118760544075846) (lf 3178821) (lf 3178821))) (node (node (lf 270359) (lf 1117002666804314136) (lf 270359) (lf 270359)) (node (lf 57729259986953) (lf 1008918473160163404) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057823949) (lf 93465468026892) (lf 132507057823949) (lf 132507057823949)) (lf 3416479)) (node (node (lf 57727112241161) (lf 9298059818845317169180) (lf 57727112241161) (lf 57727112241161)) (node (lf 51133264076883) (lf 1564684) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781943) (lf 129752305074196) (lf 16577781943) (lf 16577781943)) (lf 102265520603176))) (node (node (node (lf 1138699) (lf 1135017070347386952) (lf 1138699) (lf 1138699)) (node (lf 31339772796967) (lf 1135039055815114792) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218715) (lf 129757338239044) (lf 139103322218715) (lf 139103322218715)) (node (lf 3187075) (lf 118758665027626) (lf 3187075) (lf 3187075))) (node (node (lf 85771907383428) (lf 100059182333976) (lf 85771907383428) (lf 85771907383428)) (node (lf 483357) (lf 1008908577555513402) (lf 483357) (lf 483357)) (node (lf 15906676901) (lf 7305739390291907379208) (lf 15906676901) (lf 15906676901)) (node (lf 3359055) (lf 129757136912476) (lf 3359055) (lf 3359055))) (node (node (lf 1826959) (lf 123151745466392) (lf 1826959) (lf 1826959)) (node (lf 58829174300683) (lf 1080987063388209236) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194319) (lf 6979878924) (lf 16175194319) (lf 16175194319)) (lf 107212048072720)) (node (node (lf 8633913991695749628042) (lf 9298167905236374257692) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53332287348821) (lf 1004418175557320724) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956054201) (lf 7969759141945038684196) (lf 141303956054201) (lf 141303956054201)) (lf 837765199141748782))))))
set_option maxRecDepth 524288 in
private def p24327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16cc1ee4f2f86523cba78cc31f1e313c4e2438f12836b00f40da42278646089a0dbc1a5036d0f3625583cc83ef06a40fb41fb835207ea0fcc1a903f111262548448872b0cc41ca438f86620e3a1c6c33107193aa60d58ea8878f12ac1e343c589560f121e5c4ab07950a6e190829a853f0c8414f42a186420a821eac33307a90bce18f82f285db0c7c17642eb863e0baa0e8c1a703a107360d381cc83a7069c0e941fd835207f2125c1ab0495093e0d5824e87af0ccc1eb41cb834e072a1a8c32f06a10a661908298853b0c8414e42538356094a126c1ab049909460d5825083ff06a40ff4353865e0d4a1a7c32f069d0d2e197834a869b0cbc1a6439186620e421c9c33107250f6e19983da897f129c25f445189521142226c4a90899112e254844a889f12a42274f0d86623c3225ec4a7097912ee25384ba8983129c2604fa7865e3ee27cdc3331f353e060d48f8089db13b47d341bb8a0206ea7e2c1231f871c84351c7510d45073e28a81ce9f8300d419d4f7381ee3dcc19d46bf8ea21afa366c7510d993efe09b81529f7b087404381fa9f77155c2ae84ee820305040804fb980b214541a940b9817202d4010433b864e0cea7dbc00d09ae06e2569c4df002a3d3250ec49f0cda12ca496cfaf0b391c2e385892d120a0abc50e492d858a24b2385c94315a60acc51940e58666039221cc665094610e41e787130e2a1d943af871d0e163db40af83f8887304c430583cf08713ed630982ec896f127c25b4fb3882a100c5374fb1883a1054201897e9f5f15f42bd84ee8e9f1d443a74fad893e062c23684b29f573eac7d68903056223fa7d6c2c9056e286a7d5c2cb056a0b1c4954f979f2e1e4416487e49f2f0b2c163879a8f6f1edc3f282f90fc1289601c8072938f0c9c01a80f51ee60cea072c5b301c924e6512893887b33e5c4e982f7138d039607283d890cf19c479c8f9909dd1fe63fc8867058a1ec27d4c86705f2211a7d3c4df002a0742177c31f05dd2b7601d804f00e5289656e82c5055e289256eca4105662b7249cc93912220ab44a94fa5801a00540394fa39f323e727d0c01100e53e7e253842c9f3b013c0e84f9b89520f527ccc5130a1e196a11fc1a3047d3e5e17f830b15e53e5619980db07b13e4e30982ee9e7319c479c4f9186660f62496c92d055a250a7c7c4ff03713e3628380470a4e01a438dc7330d131c6c3444f8b807201e237bc29f022201e2360c6f70d813e2605082189f0f06642478f8285e30c7c1784f85863e184c1784f83826e05627c0c545011e07f27bfc4f30a4d3df62c4858509dd109e1f98426898719e42614ee591d202544eb4ebf9dca3b5c1af8ebe9dcb0d941ad8ee49ef710945a54f798822102c2078b509a6734cc08f811b1a5d34ce6b781191a6536d61b284f306752a5e6788db5023639b2155c2ab1ef23dec54882c9152d3dee15782b7154d3de6155892912320ac448e4f778c9218fc30046e78e361b9a7bac5010b893dce374869f8da21a7a7b8c4db09ba187a7b7c4d309aa187a2e6c5150b993db620a84b28793129c05983c89ed7127c33484b48377069413c81ba9ed33d3c337865a9ecf0cbc25583529ecb089c04480bd07211b1e3ac86c6837700f40dd4f638166032a1eec0e507b90a0e18d82829ec31a143704f5f87fe102c4b14f3b862e3cea7aec02b0671073e0d380590446073a7adc3ff081625f27accec7074e36427abc139026a0e3a7aac6d31ea71d94360417d82da05f40654f51893e12d40a6871f0d531d7c3544f4f8c1e18342774f4d834e073a2e6c1a70b993d167a58ecd1e8a3b027a5cf4b073a0e6c6cb4f4b9dda0e9c6c44f498c22121c3184f47825e10ea7a2c3a1073635e2791c4ab017a3c8a7a1cf431d9a0e946cb4f4387460ea46bc4eff9b263bfc1d38ec89e83127c0cb8f3b096a3cfe36c87258e4e1c9279ec31b055a3cee0cb83248c370c7c30d8f398af6196a79bc4a9063e187432d415d8b4613bc2ec85c882b7056c0b3815c9e6b033c07b4f33858a0acc56a4f3189ea06ca797c50b00920d12796c0670eb71acc342c75b0d091d2e309865a8e731d2c39c4f2b89b2134c0fd4f298316059425986ab0eca1c723aac6b50d3b1cec34e41058d4e1c9c3aa41018c22113203ec1050012040203dc07d000a01ea793c4a709853c961988f2481fb035c07e4f258a8a023c1c84f198c360bb206bc0d701aa060235dcf190d753c8e2c583c89e4308246fe4f1f835609c47544f1d89560f22377c71b0ddd3c6e31e85950ec61bde3b2873c8dd71d6437b467f8cfe1baa78cc7590e5d1bf63a286fc8e63141c1a146818d021cc2376c025005635e2139c6810dd906d60d2827303693c5e0d281b4837306940dc46958eb21aea0dec1a50379031606287230adf1d1434a456b8ade134c2b54f158222043c0104f138c2204e42264f118aa60eae04c83aa8b9b01640e845c78b9a13542e342ab9e223c4c16182ab12553c4e7888add0552254a788c2bd054a0aec49c4f0f882e10541ff898295df0c1457682fd15e211545774aed85fa2bb2754c0d90b52093a74ec16902e2056274bce971d3a0e747544e97873e0e9474b4b6d92d62db42058b669e1b04d409c83929d573c3475583a71d2d3c361d0839d1d413c2e0b5817302b13c261ac836506c23452444c3cf1111378e1f083eb1bc5) (q (ReplayFast.packedGroup 6 0x415a838c3190c0e1ab22d6c5b10b5941be33c8f8ca0db0674261500581564012835c19902b141a6034875b0365419e05680af0041409e33990268d2f1a5c19250658bbe0a82831c65f08b212d2830c45706f63ba282fc19b097d41760ce8f26a0430654810505b832a12da82cc5d5021a0a1282bc10b0ba20fe282ac47314d9414e27d833aa0a33c5401082450539370e683811b1b85413e23384611705410620f84232081411e28d8eba9ef7104420e8b729ef3146453b497f9ef226244ae840d12fd3de67bc8f7b1719101e2039046a09b3e040d48451011604f40fe84e50041412e28d8f64880f10842034feb83223faa824c191024d411e8238b4d0846256a823c4090816257a203c41f080e260a822c5d10bd5038e2118b6c81bf038c06f81809de33bc46d0839d1db1410e28e8368931f15444c75041882a256281fc03901fd40f618f81370301207605d857f103940ee09b82f0a073162c05e83caa06f04d47e3c0b71f8d3d5629d81fa842f3d5410b4fd78c163f5a81ac1371f2540ce2d485c88da71b4c19250118d5a4042818c4fd0b89071e02281c6a05f0184093501b831a406a814c3330662112a798c0951e61403e29390038d021b827e1c15b1e1605647e180ca9fc3066c7f84fc3807201bc0994acf9fc20c92566c31f20052a9e01c863d00412a7e3518a178daa0c924dac18b082e03b47e18fac925315842ce481b954e206c4da8199153e285c55389b5159e3db4566866d08a624a43ac4a9f9f062a7a804c03902053d1e1008d3e9d53134c27185c8958314040db4abd9e2e06dc0038f2a953f0bdc54f4a838e1a1c82472cf47077920761a483ca903726d455388e505ee2a7c09b8acf0c26206c40e8a8302b62f845ef82ef046a19c431885a91d5216647dd85df0cb523964728099157a08d44da8aa7159e19c4804856120512a0e4da8acf1eda2b3433688e5032a114c2478487096a2af417b872301322a7c2b7900f026e184c17880c1150607cc0f880a307263c8c560502d9b2608347174acf959e0c34553502b9a3a33740ec8ce8a053192c2ce49b5936a0c2c5535027891213020a6c0ed0299409638a871ea047066c2458ff0a043028c060501f8b1a08ca80ecfe70675406e2b980a31e613db63398f6ca0331c2438e84b6826704cc09a802092530b1449450178212049a80ac5a71f29404e38a8700a0231cf42c94f298a3a018c794500f832a028406086930ade3d4c39184b50c6e197c10b8acf03d607b454f900d826e3e127e1cfc30251402e32086490c61402633890090ac218c2804c48f061a2b3a803c37b200b15e41de50038c2e0bbc2d6c5ad0cb540062bc82169fff00f40de4ffd8a4e3fee34086b29ff31b6439284b69e8f3d1c0604ff7814203027fac651044d3fce239865f09693fc633c84c09fdf14ec0fc4fed866a3b02379c6f30e453e267c485929fd712dc7e181269fd319cc2448f8c9fcf1ae43744fe59ea61a4a7f1c60b06f610ea7f0c6a7024d3f7e30e84509fbb175408683be9fb708446ad4fd99aba08447464fd7826210ea7eac04f1e993f4e08581269fa313fc0db4fcf8272113a7e6c57307793f2e28a83509f9305cc0654fc7870e02421c1c3831e45165e0cd848b098116462cb86370b213eae24084c09f4716042ce46978d2e1b627b6c48d1ed93e5e01d81bc8e931b6c3a44f8d833a13027c4cf51096d3db60cd84c08d4f1a9c36c4f658ae616527aec4b51ea31c943a34f478dfe1a4a7a1c57904313ca60618f290b293d061ce8e149e7b066c7934f39810e023c78e463d809601340c040c5818a3daa0b2c1650c793cc606085931e531a643a44eff8afe0f2a6dac57f0b3924e605180c290cf00ec78b47f9834e219a3b4c49f1e5110e62e884388def0c8437b476786be3e323b2c1a71f451d8e0c58f508ebf0cc47b2475d8cca3db23acc3171e811d467a18efe8e8b00ac6da460f8c1e3ce23a1cf970ff11cee18e8f888e6f3eac49c4731864e3d72393c4a11e8d0ca619487308e33067c79846dd8cda3cf2192c3170649085e18e8216896b127c25a434586520d12142c31b0509071e0d081c6838b06840e241c38342070a10cc31d043106ce0cf81b28483068c120423d834608f219cc32706710cde1938336867b0c9c19e43d1865a0f421a1c329068510ee250843a877b12941de468d8dba1a32042c6dd01091b6e36e86da8d331b7434c41658e4e0592381c7270e051bd639387188d2f1c9c34b46d18e4e1bd2353c7270d4d1ae636886b88d231b44348468b8da21a2a364c6d10d911cb63a287428de71d14379470d8ea21c32378c7510de11cae3af875c8e2b1d7c38a46fb8ebe1bea356c7650d5919f63b2867c8e271d9438947098eca1c2237fc7650dfd1b2e3b286ca8e231cec38846cf8e761b3a355c7590d55000e3ac80028e0f1d64383463d8ed218f2357c7670c791ab63b1863c8a671cdc29944cf8e5a133a355c72b099d059635681648d1b1abc0b2467d8d560592042c68d0109000e33e800287f70ee41c943f989460fe21dfc4a307f50e0625283be86570cac1c043d3865a0f4a259c49f096512be24f84ae8963127c2584de387de378a7dec1a91f7904062548100943b065c50e4fb5863e3ed2261c4a709853e760d38f9c9f270c7c7c94f6b832a3daa7dcc66d1e753d5e1988f5687bb) (ReplayFast.packedGroup 6 0x1a0429282398b1a15aa0f7c321064606cc0148bab0ada013c65240419866021404182570472010439a86b9036600dc84281ee84730c840f181e520ee0b645d340419866424c0208c6f0a0e14946198085010613f42c685690a7607be1008c4082c713f42e184e30ac9024e0148328808330cc0428083212601048428201188501066198085006e020c12b81b30d6e1b9c19d86b10cfe141c226852501260fa41f786630b1a30cc041854906420c8c0f781d300820d0c1a285730ba2164c3a0873d0e1a3d4c1fc905702c6043410c891483df134426d8568812730cc0418257010a1134283803703661adc373833b0d121ac433f8549012641dc5da40938cc6011c1be806706860d14202818d0ae6024c0f782c9150907be0859045020b04140914093a0e61b0439d40858106067c6078257010a024a0d1c4fd0c5e170a049c3210e6e0b646054085a126304c61383210646021483b8b9d03960734139800f0022136c26e8c07063e0c8c0ff8c050346011c1ac8507064e024c36f867f06860eec1c88f91182e3074298909481270c9c3a282770bfa2fc41f78c20810b17848498c13184e152460585b704720d6428383270056011c0f3876720fe0464397873317e219fc36386890dce09c41a180670672301c05181a31f2a30742d080d30d560904001857703de0dfc30482e101260214299419f8106067c12b8c0f0556424c6098c2706b2167c83b83eb0bfa2e745f88c2106e6046c48f459f8106067c12b909320ee304c6078c2706b2302c1b88a9285ab41e450542ab86420aac16a8c0a889b00dc5dc81b286fb011c034419f8106095c8498be906fa00cc041825721260c9c5e0819f191e11340f281b30d6e1b9c3a2908507de0fc46218c871916246c547444da1262f220cfc19f06b20d6c2cf419f978211340cf859e889b033c02385c5089a31b447289c707de0fc46558cad123717f484048e58642046c16a85fd19551136019811903c241a21bec08304ae424c6128bc1089a016c1be835b0b8a3004472908318da246c8428c4691cb0dcc6558aaf07e6405465445c5806e0c9c27e832103ca17140d988e50c5e1acc3a2868120fe178416a85c90556169c63583e518c50df602d8bc104ae424c18f8c8f06ca42146218a8f21060dcc1be4a8fa126316c48dc31f06420b7c54c8a8f055e246a226d0930b3e11345e4459fa0ee2f0a226cc25033f2f04849831f06420c8c1ac819f03c6072c0e69077174e003c26d908303fe0dcc5d1837d85be2a6a0cfc35915a200dc19384fd033e193c0ba8321064606cc35886b70d6619fc3738681067241fc2f085c70b9218bc26e859f09c6169c0e986ab089a0104007804f06860e4c1be8bb2984b424c5f4cc6f18f60ca4283832103ca00a41af81b30d661a0429385e105560b5462b45c58a0e13f40f2835f03661acc34085250a4e16342f085650b1f138c2e2425784aa092c12b8c0f04b6312a12bcbe904aa092c603825718160fac12e8bf087d713f48498c1320ee2e74023802b184e0d6428390831842163c3178c2507d60cec36f867f068a0fcc80a8c1c97d3095412d8bc08b1f0c84191858f0b952f16002801102052f061259085040230f25dcc6b30d0241fa2a3d01d036509ce18f832106462ee40e54083863e0c84191808304e6151c5dcc01104a6163e26e81cc8a8f0c8419181ca899f011c08c806884e70c841918c0718a6072c13984db063e0c8c00781ff040a30f2139c32106460732125c31f06420c8c126824b09ba00440e9423b847631bc1af83288477424c1ac83651791020e0418c27195e08445f44083810608ec1398329a0ee2eaa139c27320ee2f12139c547099e4264139852f0b1d09ce2a384cf04e6168419444cfa0ee2eca194c03721260c8419181cb039a41dc194800f09b62ebc5dc867f07260d6436f843d06720e8c5e042738a8e0c9c56881a3099e09cc194d09306420c8c0e581cd20ee010400784db175e2ecc1c8835907760ca22a3c3790a8d2b4684983210646140c28381d3009e2eba2a3c64f063e1964190832315a2136c2a381d3001e07da5e4d077175d2b4618f8323040a07e42c7d077174508ee0418239a0ee2e72041d093063e0c84191858f03ca072c0e68c0f182630a4020800f09b6140c015836503fe30140418c1707220eec194867f0dbe2f2439840838a5e0c9c0d1831f06420e6c04183390dbe1aac001823b04722b422c7c58f212632022c7c58f18312f261d38bc8994b136c0e9458f98e623941af858f0e612396014850706be011c19186e90dc21a2c3408067203e14922c7c029194a0e9c1cd909b0a0e0d7c02386b10d6e1acc33f86890d020ca403480670a4a0634051858f11c9426e12d8718a1330c7c1918545011e07fa5b6c4d10399038e5b68b6501c6259284bc3210e6d2db65b684090822259a7fec4f51ffa1c6284ac5a10d55424e19083230a2a01640e9509180a201e2847c05106a142362ce822c950b0c841918a85056e245a845c5a70b85422628081b8a10f07e40fb84d3000e06e2842c31f06463fba841c3210bfa0b52840c62f0b8d1d5601980f50eaa06ca83fc3590a0e3dfa83ec0db02052a4e1908a93123e0abc550507b801206f280fc0bf203d41e683c82ad0566247283cc8fd055e283a83bc321064641d602781caa0e715d42c950578822))) (q (q (ReplayFast.packedGroup 6 0x11483440db97a2036a626c35d06b231e2621cbd117c103160ca80c481b7036c5ed4c3d88ce11cc5bd4c3ba0063dfa61cd00306712f3e5e786e098670d9439841c58a1201140ef81c483ff0d940ff4c318a7607f2614c03d1f1d30561aa842a980714242838c031f4e3052612c5a904e215da5fdc1970cda0c9479f8a1c97eb12ac284850717ea3e9c5fd4c21894e10aa16bc4ab05ad307625585090a0e30c47d38c70982f12ac61c8fa71911301601c8bed809e01e25f5c4ab0a12141c61d8fa719192f465e88bfc97cf129c254846108da2da25eec53b0acd2f460dd820d18352f3e3408520979b16a406c827104a11abe78f8c548bd317a43a786ae97672f342538bb316ed2f362538b02978f09d40db4a21946e0abc5104bb98b420f425d9c40b17012c0e2118f7a960301447b341d389a2074a31bc4a7095227e45be845b1705178e0478545072916ce2d48250815318dc25a40a7814e02a4001459f894e12a42cf43dd89520f722cfc97512ee116c47a45958b52172a1a1c0ab20010b5e1b58bb4842f19b479d80ab0af2085a07acf510b29036e255854917d613cc5dc8bcf17ca03d458080db160617842f385e317ae09dc2d9833b0dbe1a542cf8b9906862f747d38bcd0c1209f416b43438dd21a2c1a1459f84ee05ec32984ab00720b5c2cf82a1009e3e9c2e3459f89fa167a1a1c34306f92c0e5e78be501ea036c5808beb177213cc5d987330dce16cc19d40db87c2036c5f14b0197d612ac0dd8bcb03b207945e68b99009e3e9c01c85c786da01e22d9c03703762f2a07acbc7006a2fac5dc84f3179e2f941f7833b0dd21a7c2d984a702de05dc25480f50bc2171c12a85bd01ee054c24a814917cd171e01a8bb909e60cec3708681176613f4374869f0b6612ac0db8bcb03b2099c5e680f71f4e05241008bdd17ce2f44283862f0a7614842c6856681eb2f1c01a8bb909e62f941f7833b0dc21a04374869f01ea2ecc5f68bd70b8e16cc01a864d02ee095413680f705de05245f3831505fe18bc58140f5978e00d45dc84f317ca0fbc19d86e90d3e16cc32684a702ee179c5eb85c704aa09b407a80f705de108c20882ff1601171e2e38bc6979f2fac5dc84f3180a2f3c60e8bc7006a305c19d86e10d022ecc2f08c208b6712a406680d1019e2f8c5e985b307b5308601a8c1706761ba434f85c789fa171c2e4862f0b4e16a45f38be317a60524068825d01ed30765e78beb09fa307401b8fff179530766028bb909e6129c0b78177095201f421681590bc218bc5d984910e660e5c373833881b712a406d4bcf979e00dc01a8bcb04f22f1a5e7cbeb180a2ee42798c1d179e0cea60ec25517d613cc60b8bc71f3e17845d982790e6a2f2c35c81b2982f0fa45f18c138b4e3e6a06dc0db07ad301e2f0842c87bb0ccc1ee4c0597da2f5c600c4a717e317f42164bed83c6079c5e58b9917d300ec7c74bcf8dc21a045d985e11f3d0d0e37086810dd21a2c36f867f0a0e0d0c02385252036019a5e4cbdd1f4e2f325e1c4ff1ffd2f0625484ab177b14e41c64bb989560d541b2835917322f745dac05106992ece27984ab20fe2f747d38bcd0a12149c1aa8365069a01445cc4baf8ce6123482f4ba788b227ca5d2c61d02860bc25d1c0591f952e7633a86008e9719c43a54b9ba00614925b6c36109e62b462f381dd0a4d2abe0b38fc8953719dc7c6404980920712549c20319f52a3e328859c950b10a42614a0b8c2211224dcc53b0ad1246e10d8f54922b16342b448e58a720e4239ec1fb09b63d3239dc54507251c6600381fa8d83124409c849a8d57084468f43438a0e0d7c02383428c1314240e345c586960d4c02883768b3f09c481945778c5e14ce27e85ca8a633064100820f179e42145f643eb823601a21ddc6db0ead0dfe4dc81c1132d09ce3338324849b134c125c4e30b85067e08c819e83df0c7c19085a904de09320cfc365138d024e26a84e30ad9010602081ef193e067c61981e520ee09cc5d24041833e30cc02080370125010661981ef033e327c27a8041072e313412582550e3241dc35b8c73176a1b9c1b283388653019c38d852483df30cc83b832918e630cc0cf8c9f09ea01041cb909303de0ce45da86e90d720ca40cf8c9f03ca426a194cc3320ee067c0148bb485c3047407a42ab8a0e14920cfcc19033e30ca12bc5a71f2109060d98fe7067108ee13081b284733d8419d40419866067c02041ff83ce00ac37486e10d161a0403482b71efd067e1908323033d07be1ac8365175d067e5b6819e83a7136c2b6419f86420c8c0e58085800a06e2041c68906f90106020808309ea13cc607408398f613ec6134041993e30cc042819f0106095c8498321064601042f081ff09fa16f411d823918de09040f7835f09b62eac02781d2847308ec01b81b3089a1acc34082ab06ca08e429542aba1260c841918ad1175e148c027858d03a6136c2b2423b83c6079483b8ba683ff30cc2f09093063e0c84191907703960734139800f09b6140c0ff82ab047607945d78ba5174617f413b8359177a0dcc5cd83ef05be2bda11dc03704750aae1918c33064207342689077212631bc5d585bd03ca0d7c120423b836611343598baf0d020d947bf41efa12631bc28381ef0aca1acc2c686810a450106619909304760102120cc33212631bc28381ef0d66) (ReplayFast.packedGroup 6 0x31ae52e855314fd318e5218c5d860228a2628c1990929313e028834e97372e6c19c4c3794860c544cc474d8e9a17aa61ac08b03f51136279844c8873102421c4765a0ee1d923afc3230ebd1d660708758899f3ec426743d189ea0f4212cc40904b103de27980f68e970c7c3a54b6d8a122db2619c0ab200d30be0988fe28ebb127c3ae4c1189f630425f3c47717cd18260ef8608985b066c7d5474583163fca193c3270e8930760748c42982f02cc77f4c1589523c4a608c0370671301e28385091ca9300e09b82f297eb002c0068fae97d713cc6194be3887a0e4a5ebc1991f852f2e028836b1f152f26279803719012f1e2d4826d0b910a0e2e98282977312047f04bb3833612f25d8c05706992e8629e8394972f14341a74b5380aa06025a4cb4916a62e0c20d898a96932e5c5a4841712c12e5e209842112f9096e5cb8db904b636b25cbc26704ba380a5cac10302a925d60cc80af03011ea65ca87a912ea0d7c76547a98f52342a5cacb950f5234225cac9751d792e361ac8e2092eb0d941ad8ee08f5334741ac8d128f4f01040ec81d518d91d660bb81750e2316b41284707834e0cbc28a8f4e8dcb1e9c3d484ee899f3c3c4c48f0f080a2e32265c58309dd13263368758884f153c32e859287bb16a42e14373811a110c1c9425f83323d8a11cc3e307de08e212cc6650322406482b40f786b23f02066cc13192d00b662180f7005a067c626833f06e6132c1b680cd07ba1324279803506761b94388819f04b2109c64b4259894e2e5a066c19f005a0dcc12c80f70992313427980cd138e095412f88670e0d097e12f8c4e819b033426789748e0f067c01684cb01ee132462684f3006a0cec36f87071812033c6098b94972f41044ae4b9584be307c1f98bb892eb03440678c508a0b298c2048a66899f12a41eb437386e6132e12c802d033e0cfc1b68c35009e00b403c8be5007608346114373899200b40cf8c4d067e0db425384ce84b31324016819f189a0cfc253837304b2132c267cb4108162d0a265c02d19350966016819f067e0dcc2648c4d12b103de07b8239982631da07bc0f7033e00b463c83f3099231345a0819f067e0db207bcbd117b500b663a819f09e60d6428280f70472078c12c8bcb17a200b40a384c901a2098c7b9425983ce067c1ac84f31886132401a80d106761b7c37486c70d3e0964267886718e609544ba8bd2847303dc282819f06b213cc2658c430a02132401a80d104720cec374869f022a133e2678b98899703dc2828c43033e0d6427984c9006a034419d86e90d3e1ae42658bcb099f098c4ba42398056067c1ac84f3099208e4267425981a2168412c89c7056608fa07bcc010a0a067c1ac84f317ae2f4401684c901a20cec374869f172a3034280814701ee09540db4b95841a2f5a580c4db03f125d60a380f68a0b304c5f1850512ea319255fc7090e9925d660984cd041a307a282cbd1005a067c1ac84f309920cec37486b90d161a7c4ba81e303ce307c2828bba92eb00b42678bbb0996307c282c86718e6095462881471e69132e13281b2899313241338c13099213d40cf84a718ea0fbc1f48ca7180231940f18c0708991326265819f182631dc60f84f3006a0fbc2808ca7099a045463284c9177513362808bc68997067c1f483e3182231e41e9833f094e0dc421544c99f3e079c08c849d8bc21d9a1e9c50102290b862538c14833f12ac61a8fa71905045e486890b07fe242208ac03b037103ce06883e305c1029e13a88668087140c284850700862ec45808c2c8087045412a850300b6010c1fe819f06ce029c0f28c031886046c0798f6706e62562079c0051e2d029e02181170a12141c08d80e902de05dc5e48153028e23aa021c5070a12305c6008c430a0e142461781190a0e14240f38c17183a0d9401583d3098a132c26684a7095212ac6098f9f093a17841f480d1067625dc4b789750dbe1ba437080a70d3e1a2c34080f300d214ac097845b008619a43b443d183ca06ca08ac1150a0e14241e88c170bfa3e7c60b43d389562e5c7d38b9487a3141c28483d1182612721e8cc1d06c2067c2838509098a13242828beb18ba131426484a701a200d44e3833b17661b7c37487070d3e0f441e980f708162b1c2de904e8a0b129c2548c5d01a200d44e3833b17661b7c37487070d3e0f4407b840b028a2b1c2de8494833f141c2848c13093a0f8460e4115988604542838509182e30bc08e86530c8a18042f384a71312260c1ff897a822b14242838c2f098a2e841ee81151762045c24e8c1d01a20fa40cf449d895630dc7d38c84822f318c5fe411597420f7428382d7190a318c5fa8c6f18d6142461784c5094e307408a86b70dce305419d411587ba141c16b8c8518de31ac0688b9707fa141426284c90996133424e8c2106aa0cec4e386df0dd2045c08a87070d3e0f4c1e880f7077e04bc387868d014e2afc1378c031903078c0d94abf89562afa639c50104de3e5a637c3e9183931ae01a8c1c974314242838c2f18c62fd45d08c2d8a0e320a5d0c509098a140c25484ab1f4e0d2c7b382d7185a2e841aa8011019e046460e89c707d20f5c61b4bb189562ec47d38ba098c7142428380e918bb2f445e44c2f895631747d38c2e979312ac5e44c5b8d2a1a0a62bc1d903ca2e822a3c0370a8d300e2558c0298a7)) (q (ReplayFast.packedGroup 6 0x29f653e8a3f0592243a6fdc065024d3526116858b0b12444c6a4822d0162032c0cc864b043e2abc1789113130535261a587a8970b147c28e8b848e931d248674d299bf6081c69d4ced841a08046a4410182022392670cced19c207646945113955e17042dc85bd0c5e44348359112a22b35140eb8d52a22743ac55790d10c961944116821f1efa0bc40d281ab0f6a0a8416c90f0a22342f41b84c5b808a316a673cce71966081c66a4ce7a21e080c673510f996a07646604e3f9a8a077c69a4df59c7e077c6fa510d865e0dc2885c90714be0b2451a51099bee077c72049c781a20fa44e34edd89ee13cc72044f989ea13e427d8edca20f3df411651058a1e3d32881c50f04463d32880c50921ff07647fe4cf9853e1cda673ccf903b2339a1ddc51b07752d2e5a5840512b92d365a6822c8ff3196432586570ca22b4c3fc50f78b8216e47d747b58fc61ed417c87dea1e343c487b50fd8b7a10ca87dd0fb03ce076c72d50fb9d62077c72550f9960a0b144ab50f1a1f243c466e50f983b607846f850f79c9638240eb8d00a1eb3ac472581df1a0143ce4eb830b160943c60ea8ce8a1df3a6468083651d6143b67268eb703be340a7c4cf89083e10844884f89921a109453c4a4f94a2293c52689050cca3e2220aca511492105452650eb844608b2815d0e7205543a687481df03ca37b2874ce0103ae391a873d0e703be07946f850e79c62075c72d4fc3a1ce3f0c67a50e784023cea65bccb7040a32ca872c20b1bf9438e1018e8e9527330c5498ce4849314fc0fc824909dd3f661028fd8a1c313c427b8ed6a1b736b408c8e0a9e5b00a479681b29c071cc40158e0299e333c41028cd6a197399c1028e069cab011c0228e54969b17048654983a1b6272c17f8ae891ef260c5a6418591ee061286fc64b0c8618c207ac66901e9437622d8b5ca1b70c2c17b89c29c5719a47154f8983223e220c2d0bb030943664f1841711e5435e6cb82071d090eee33383bb064942e606f83d69c5715447c44b4d9c5642e45a384051699435633583249ff33fe47dc424984924112869c6691f112dde5bb840b12f53ec65818fb1081310244bb50459f6a41147c94e39840638e2868c16902f2032a867c66b0b254336197836e91ef42ec0c7818911ed432e2dc8f7c9d4f0e7475345ed89120ee21ddc3bb0bd943261bd8d88a18f17440b24fcf89023f3a34fc69f0e6943163958622937f059c26049ad937e26b2861c42f20d90aae1ac82aaa183101c75650bf88663ab2379c6f306d1271685f89ef05f6271285fc30f05f22bf285ec50d06a50f1e05983c6a177065c0c5819111dd42e620e8411168138ae4ac895b0806257a4c1c983081e109420d8b76930738ac4bd8401130542de68c8ec706ca3be24e8c50d069525fe0ce84be880f101c4bf4185929e06144e850b58a7a0e42859c84b0f860c1c4094f758b523dd2858c055069d42be29f81faa15b11c452b50ab811606024b9c3e9064d10262048972a153090c7c981710539429e2bd81f903f6022c82050a586ca32fa851c48d20dd420684086a0a143116c0978768a13f14fc0fc509d86f63bb24dfc0eb01de26fa803c41d200d426e0768a148e9b1d3414150998b8a0db284ac24720d1424e0e09058a107004c1a75081825e19f283fc169098104160c786670212174c08250798576206a834c29d053604447a6504f85da30d661a82eea08b04fc0fd501da03a0a82820c57b0c960bbc17881ab049207ec00d8faea0670cd46e2501f8852417280ec17105e5406e29a8566a03304dc12182ee9bcf069c0d5829a8b0f14d42b444cb8b0e132a6e7cde707c2373a809c48b1f19401e0778104a003091c14d4fc5848e0a72711c417032203b47e28fac8be3105c822435b9c460d6c70e45ed8be218d42f64fff810e07ea7f9cf9108a13b7e77c8ec706b23b7a7f1cc2f202630ca7e5c0ef133d3a8e7588ea306b23a627e4c4871f9d041608285ea9f873a0c1b28e729f8311c47d5c0971b252a5608683f8935b26b40768a949f3732f46ca83651af11bbe37780489f2f197c23584b29f2b2e347184b95802e04d45ca4b8d971a38527bdc1091fd53dce1218f929ecf090c7c9817105413d860848282889f113c224813d1f213d4e2e883be9ea319a425b4f3f8cd212ba75fc47f089d32be75f8cae9c230d941af8e109e77337470a83651c613cd62058b74867b00dc19e4c87808e321c1554eab81ae044a6b5ceab1aea359c1cd8d6a9e5f00dc0178d809e2700dc0d946d18da21d1a285ce8f1cf20d6473e415f9b4636041ac8d868253347c780835f1dc501262858048824b04a40af81249e1f0b2c4a84e2b881a10644b94d479c3e351c1ce8e2a9e13243c534841714ed38962a78b149c43153c2a88b3a84b30f3c12c4d099a1226345c284171721384e02c8f4c9c073d840364db98a9e15445304d3d808a3212689c509038a1aec2924d099a12261c20a89789a13108c20e8b7e995f34947848d0e995b07ec655c0071953003c03c4ca5809e01341504c9f8cca064421184b6991f390471283591c3d1bbe35e86ef1e5d323636690588de71bcc25b4c8b8baa32261a083be990f1c6c0334c858056019c640cf610e6131de63b8e13074234ea63bc3a7073634f2639ce15074e34fa637c5d30e9b1b2c3a64c5b98b6019a636c19902a5) (ReplayFast.packedGroup 6 0x432e35390d48c6b18d4192505b8cd2416a858c2c91f7101b6338857f125202cc60b825f00a201b42bf8f1d0ce216742ab8f0d18bf3e2c63645ab8332032a036c57f0ce2167460b8347103a0cbc2bf80b31e3a12ac33881990ac2155c2ae806d09de3d3c2d5865b064216d416c873718bd195619082d90e6e1e9c60545ab9e1a19542d585dd030230540898017072501b62bf856101663c742ab801907263054275801d1f2101ae338859c800301b4000806aa14f19dc21484baa12b14e41ca4f759eea2922841c5110cb5407e0d382269feb3fd4150500589162eca02ac0550699092e27e824b0acd2bb619884e509ae159c1d845a78b4e0f5254ecaed060a0bdc54e4aed95da2a927edc4e121052ace7ed8aa1061a2aca7edc30506262c327e4c4d109b6159a7e2c34b06a2015478e4f7594d6146453443bb858e0eea7b0c5370acd1c0e325863f0b391b161a190050e061b1279ac02d19453b7633b8f268eab13ec1f480d10ea93afe17d89968d831b04636849a926b0b1415689349c2726645218303145137fe28e85909a930ad4751443988aa10e266ac4fb1db92c4e1378f7495cb184475f4ad5856e3d821e8c02907a1293e33b901e8f6f18447e442498a2a384a057c0af04921edc5278cab07720ed42418a5f1741293e527864320ba02bc1248cab19aa293c2de87b714be42d47a28b032181297e2c5857f0459293e1248a4e856b297c56a82b516252b5615682c715c9293e2de842e856b0ad456a40f581ea3d423dbc6430f6e41743db8cd5049202bc2cc822d1a9243ac2c58589189e16f45f485490ae237fc2038edf1b4e293a6ffcbe90b7a101c7e24da79b4e078c0ee8df29b4f38ec0ea8e5e8a5f0b14163897a849333542de82490e6e1d0c29786511bce0db42e0850d0b8a162c84a84ca849302bc0388f351b4e33546b580af0a5e01bc12a91031fb60db42e0832f0a1a37fc0d4821f04913f6e1aa8e0f1d42393c12081d91d7514be0578cd50b7a01bc32891030a5e1cdc3a18de70536091c2e08fdb1f5e08b2851cf451607442c8518b031625428e16382cb128941a67588e4b03b23822297c0af00e214bc79ac5c1037137fe6b6820b1cd535ae7598d6d074e3a62297c5bd0a5e3fa4216452f9b4e170466a83550a5e3cd26abcf211bfd14be6ab8d6b0b02429c2c6852e9aaf15fc19890b5003243da297c6211bfe432c27b90690dc61ce42aa852f1aae08446fc5069867230440188d389b4f16646d35041827241aa7edc6510e6e1d0c6f3829b048e3df27e2ce0b1ade080c7364e619ada39ac1018e089b9b396c0ea8e3096ef0e946b64b03858a25aa267c009002201e2204c4cf08122ddc5c044099606102266ace611b9a160466a82751dc139862cc8dcc998333046cb82031c6538f67838e3d03b239827c4c53d071937366e682751e6b35247704e419c82438c6d14ee19e42435a76dc1d91b290d7676d8ebd06ba3b2a76dc36106ae3b82742c00b002601e26e6cda71b9a02bc2b186510b7a0b642dc826d194a01e4005800d220d39fe0288b969cb338b4729ce5903b23be26e6c5c10b0d36be7168d91040639fa56dcadb16fd369e057806f0f6e08b42c590bd06d9352e7c083b29a871fe469dcdfd040e34fa695c50d0782313a694c04f22092fd61cc8d8888cb11942388b7a848313ec01b82408f6f1edc0ce86430c5e13025a6cd35040e37b23fcc20d040233b40ec8d5e8fb71f6c69447f7840208346ad47db840208346ac47b78b7a10b23dac1d91bc91e3e6d38daf03b23732287cd4b1a7607646bf41059ca6386c0ec8eda815f02bc5a690d11d0a41b432885bd0b3216042be81050a1e0a7c39b878f034a3edc87b478fa1e23ab420acf890829143e32885bd0a1e42a48348407213e09bc32bcd431a5504161bb80af969a16642c0857f0afa15ec32881050f1e16f432b819d21463fa4837847f019643441c680af2162441414f87370f5235ac879478f969a160432b819d21a2032c05791050f6e3cd232bd0fd020b2d3432886590cae2abc86883fd0b0215f474285bd0f6a428c63689751fb603a413c8271220a43dc87890690fee1e3c3f187db0e6e04123dacb4d1d0a2abc86885810ff2143c2e090410b722fd43da81b921e11fe632885811f8a0a7c2e087f893130b1c4c44e859d0a3cd62de82d89d0b2d342c090d10f6e069c56990f699833c8474247b785a233023dac7b70f6a43da731c19d1ec537d6076837b1bab0f3c6ea4ce199c237d40f281d71cc5143e28781cc95b72b6c4bc898187fe260256dc4171e692b6656c82b3129d254656d82b312a13d763348f5d0b2529465198a51059224127edc42d21991d263a490d49ccb090c7da4cf9880a29ba211c4cf121229ac2118a66969b2d346a48f211cca352467c4e658b7a3992790cf21040a3f6a7ecca3309922932732d0eb21a2330632882d904da0a8265accc103ba32d250fc907146a0abc50f4a5f94be28d41588a1e969b06947db8b4c9a93087c1164cf99a9243ac67c8dff9bfe383a67cc6510b7a33e26ffcd75040639c266ac53f213e09b48224cb799aa32da6a1cfd91bfe082c6a14cd58416084466a4d2b9d1a36841018e3c99df33bc7328e4103ae34aa677d10919ca0764677510983ca442288cc20d1b21445e11691138162032a67cd0d119f1433e519830b1335)))) (q (q (ReplayFast.packedGroup 6 0xcbc198857f07991dbe1998f031daa0fa46f440758d4e007c00a800d20de3f843b78aed0f8601d43c680ff00c231bc6648d1107d2333a664c3e707ca3322637c333199a348c1f88d0c95db41bc3b786790f1a12ec0c687bf07fa10a43e987cb0592438a56ac1392051230623a845d11811a9e3e48157026e1a9c41d48238afe0f121a1d0211fca0d0a0abc85702ae452a40ad02315d9055e0ab8f6d1155055e0ab88150f4a45348a786a710763dcc7c9882310ae452433685bd115e31bc56a51518216229a8a7c40b114d45368a5885695ab08dc1218ad51045452e18688b0a2930b143f64d4784860b7a353c2f710ad055e12a8857114e007c00687a50206055c3f6810b0332066c3bf88ab08161a9a63bcc771a8d451e16582c712a9451627e8568a27f18441ed462d8c5a18a432d49f3875e3c72379c24305b5107e3348519083e1bca238c45708e211a44f94c95874a0e7464a511588de11a453650f7833a3b72154c2bb0552286a85cc5350a6e196a855c46b14c142561618a0ea11b09dc16d50578cde1802821cf231f4d163e269858ea04b0e3c7a2501f8cee3cf26d6ce191c6a0fa46d64b8b882e2e2a70fc26507de151a70ec6510c86180266ac4f919aa387c2788e1c9eb316d42dd84ee9ea3150c1774f418a220d4a5d5cbab1b29370613c82751d6e0fbc6e043dd87ba09ea793c03109e614245cd454789f6151a787ca4f00e53c162bf90bc9deb02cc8994ed9881612da755c18b08b612d261dcf510e421bc48214beb86ca30ec5f54ad18a122b42753c71b0a4d32a62a0844107253246047854503f5020e04186b698fb134c27185ca847f19b411f4c7b84423d32346c31b02121a32625c17105dd10ee25a9025087531060f29114810f07dc04390aa981f176c3004bf9884212da5ecc43f07a91e86427884d00411e7e3d0879f00412a7e1e79056847f04940c78a9e81a7034c11f46c98d921cd25d9cf411c4d2eae76583a71e012e4e29c839296cf063c8714b619d56060259ac39d19212cce27384d90ad92bf66b68ea71d31280e1d990950771171658a830115d5103618682f715f90e361d38e3284d72ecc245906d1eda15ac1c68efb081a2ecc245819b1dba280c5b0838d131a2c0c0378ead065e066c79386411dba0b6c16c8b3302f202c405982490b8a0a84270826b03dd2cce0cd8edd05b23c9c31f82db2032066c2538f270c8e0cbc321906d045a28140998181051a089c87b85c509a206e459a498d9eb23bea1c6c19b1766122c8368edd1eda25ac599838c92f70b1c7874419931a0b14595438d894e066c89f8bb31e4e191c2458b61081a2d9c1c680b321723b744b5832f00de280c20c81a70b9a04cc0c0828d1ad63bd47668f0107c2179c4bd8a6b058a2c8220cd13f1766122c5b3873b03363c9c321906d018e10621c6c5c509b60e325b3cbb30916066c76e8f4512d52d861b6840c966b36441088e2c93230b144c84b33966a2ccc2a88553170d2cd62a8855317252cce201841d0aa626124b5cb33166a2d9c202896a966b100c20e89649667258c5ad841116c1159627284d70ac910365d9848b1406066c7938643227e103439d8b3319520e3a599d06d01660f2c5d18419844e08b2206d06d1766122c7b6856b03363c9c3238643227e3b7425383c91e8a2ed420683d7018e037a206c56b081a2ccc59c8b31166e2cd42018e21079e3c12206c40d1dbe100420c8b66881b2d6c5b0840d1dbd28160d4901e9407066c79386431766122c836913f1dba3db40028007001201c401c803b140a15ac47b83d7140640e41c78f451b2238b447b856b1dbe2cc41088ed2940b41b41164a03869a0d441e484db07250dfe19186790b02196a16fc5db05390916122829883df04cc0a9416d82da303c107820118fa4214620416d83de312c0dd8bf9140605b40ba8bd902a6051c1bf82df188242141098c7c86ff010418f832106fd280e32c86470646280c5d58be92119280e020831f0646281476c8a02940b01041918c7b03be0bdc5024ed983be31ea769cdcf1bd63b641f48f049b9f373c1f783e31da5446e007911aa287066c2615081a102048a8a0c3230b12196a89fc481176504f60a0813c897b067425e513d89fa159289dc16d098144e627e859ca26f0dc4219513582d2054a895c33109fa44aa09ec13d00413f7e3088450937f050c7ef46198ce611fc4df8ae48c2b185430c84eea26715fc78e513181660f2a5f1c43d17c6138c1ea512f84360922896c5370a721122895c53909dd44a62cc865aa24f0dac84751258ad6448e339905ca12300ec84851218afe447e33a859ca23b004407f511b800e01ca79cc4cf01fd384601d80788b4319e425d423f8b4208fa0ffc509008a1b7c0ff8695038d2a0e7a88a83077d338e2bf8f391ea9336e2da85bb0995336619085db0cb51cee047873a92af016466c435b92ae38441ad4cd98a2a0d3a4abcce319b20d6466d48e992ae23a402f8a44a21716942d1865aa213184c1794f318c0a117c3114187830e3cc27a1c0f901f602e2634c0ab1e85319e6348c6703013fe633681971ff1441e2ec85d709dd1a9e16286a6a1fb16d47dd469783261a5a87bc58b1f020f22875c5d1082217ba34bc69701851a9e02f90490d4e3ee2871c5d10cce0c9436a85eb8e9e17aa7a9c10b08223d4a817c18d205d) (q (ReplayFast.packedGroup 6 0x1e9238ac3ff080a1eb2380c4170dc91b16114807687cf05dc32d40a9866602a43b783e707e23b3a21bc277020502a619883331b92375c6f08de9086e0f9405445c7837a0054006832f0b8d12fe27d8f128893176c14d43a1812e201a166c31b062e0b32054c331066622a41d5902915aa112445881670c7e12fc054439b9de20e6c76183a11af918ce197836c87370e6c1d38d8a8c471fbc1a087ea837b0cbc65781bc87ef090c14d82990c92312a17ac2131aa106f617a81bd219a0fdc27686330d8a1f9c72f81db03ae188c71d46c58fce07940f381df1c9a09d46f94633a19a1f9c6758d2503b2077466f82751a050fde86687e70c660fdc69281e31f6e337a1fbc32f1a2a433419988731a420fdc0de8d0305a207b43ce887b031e199c5674633a19a21cc0de8fb70c661b1416881ed0f3a2d9c43d46c5a19a3ab4319c7e703c2079c71d46239b8221c217ad0cd1a1e1f9c76b81e51f6e38620ded0cd037a188c319881305ea43343ce82bf0fcd0bd60de83331c6a0cc471488130fce1c0417a86c5086e1d12380c09715a637cc0ef8e3a8d8b204c1848bfb216621fc5d788768c67337c311d0cd102606bc3f341bd89ae00340de46218aea15cc45183cd101915966408068893f006c27281fb201908ce22b8fe283db08cc43081ed0aca21ac00f80150036003419883c710a6127c3d086210c461efc0c58d0d0769188e241801b091e280a310c56510d60054006801f003607b41e3849f0f42120c30cc4531405120e24183aa878f0cbc19883c6893f08cc430849f0aca21ac04b8803063a0ccc42980ab0c32217460a83ab06861efc229812b03161884258871d0cfa2164085879a8c43215c119862110c11866119885310c2159443580971006115c1bd8c331fc61c0437f882f0e2a1c7430c87bf201a07ac36246198e4e18cc755423383da1594435801f001a0cbc19883331fd23104427885d10ae0f1c7b6879b01fe21644298df50f7d07b604b82330aca21ac00f80150036003419881ed0f4215841da41ed83da188a1a1c33106663f7a0f6c61910c21ddc0ca809710060cc419980991fee0d0c34981ed0dfe20bc6198c6e8c330e5c2b2886b076e186442940c1832a0302311c3b710a515962b2854906620ed42a9884e8acb215c2b28861062a1efc3118ad510ba116432f87e50c4212bc34cd0c50e3d188e2b288610cbe1f94229862310ae114c2b288610cbe1d8439284af0c430ffc42c4565862a1efc3108565091620521d8c33107611596310884f0d32159437e4699862a1efc42b884f0d3221740cd862109d2135c1db885306f6212c54285c28fcb0cc4199860719910ede19783311045025e1db80970fca21aa04bc09710ca2bb442e83ab09062452576caed076e1efc63b886108b6062c1e68853012e343448a88658452219248acaed09ae139448a4d0d8a92158443285731eb931de1e68853012e3fa44278c4110ba0dec1db87bf003e0034198833310ae1e6c07f885901da3752425c84f06623fb44254c4188fe0eaa1dbc09704520edc4358865079a214c26b84e50ace0cc41998c41137e2174667884f0a9e0cc484e4c4190d60c0441743b7812e0cc43db885d079a214c114886518820edc42785512139310626b84e5066215a424783b295db0cc41da8f45109d0ede198848f076d282e14781d090eb15a47a2483188163faa3e1c7ab137e1e623a2c331066620c44df88748e2f310471f4705821622d237ec3311e891be67d290cc88e711cc4628669119511ce331866511850ef6785822687570cc41998a0a818b15cc86940a9815211e423988aa81531f2423587ce812f0f34429877706620ccc382884f012e20bc4df885d06f602641988d88812f02a443083cd10a61c1404b861910d5025e1d580a910c21ddc382884f018a3f843df809708f6364a1d5c0a910c21ddc1e688530e0a213c30c886b07560c0c3df43ab88a60f34429869910ba0dec61787170dfa3c42054c74508a61ddc382884f032a0eac435865f096a1c7c3958333066202a442e89bf105e154c303862287570ccc19880a910ba26fc4178c1505fe1efa054c74508a61ddc0ca83cd10a61c1442780a306f61f0c2a483ab0df21bf437f872301520ef23e1c3cd10a61c14427837b0eee0cc47db809918ee083c6c64745879a214c3828777109e0cc4830885d15aa3f043df4705818a1c1443083310f861ddc1d881950a921584435865f0e8a1c7c39583150f7e2b5442e84590c0a188a3a2c74520c62bb23e1c3cd10a61ddc062870510c206540518453199e1584435865f096a1c8c2b787770f86030a667c33107691c16382848910d6408c3f2c3150f7d1c1619883b28c33213c3bb83311eda18643df885d012e4322062c0c50fc91a662408ad4818b0f3442988650ae61ddc051832f1f4a0314435865d1a223ca41b8884a818b21943bb869910ba1f0c06246999f4a1ddc3e18865079a214c0518ccf10c234347e687050d32030c688c18d0f35343600f8015003600341bd87a109120ccc6858d171a360f9442b4ccf818a21740ca80c30ade1c8c7b5845510ad031619883330f6e18443df844908a6120c23f884f10c2025c0624ccd890a2b522a6c54d0b250f362c583cc999320bc3028c6f937e2172576c85d15aa1efa1e6c32f066202f41e647c38eee1e6c02f87e48f1b) (ReplayFast.packedGroup 6 0xb1417b87e081ff19d411840a983da0abc16287dd003e176c0f682bb058a0a8c3ec90a9061a1ff2050c5db053d01d632f84b2803f058413c801f0592096200fc333066202a44df80a104f203fc0c881610cca007c20080750f921f2c18b875d0bd61c8203ac0a1104601d40918885091e1a9a091c0a9104640d411b861306660cc44df827901fe06440b0840102460a0c80c814d104e1b6422a87250eb90a0e27484d70b91053607f82790f7e0582091c6650ba604243a640a9814209e407f819102c2007c4118075093e100441d88350f760534241848f107e11543ae87210d461d0c09180e9085a02a2050c16101fe199413c882300ea127c20080a1107620d47d684830e4220fc3868a9f1079053613c849f021620f2050c333066226fc0b0827901420b24141816104f20b2407f84011152116c5fd40a186660cc44df816101fe199413c8401012e0964141814d1152454440390a1014202ac310428382c203fc3328279003e100419789b500b644dc0de4259812e09e424f816105460adc16582c30fba2b4c12c40ff83da007c18e87850df209e40c6882300ea223c24188bb093e210c309870502c21f9439388ab0802199c1649007103203fc3e7901910520a0c36940ff894203fa18ec01f104601d4447849f10863e1c3e7830b03d90c5e18b845508da1f3218bc7cf08c222ea13cc7a5062e09e424f83cf0f850c5e27484d709ca137c3724279803e10b420083331de5055e015856481ff03b4840401f904612247b6815700ea1f1c442801f002a006c006879f01fe03b4427415780ea2214444815684b31f841fb87d882af01d424f8331066620d44df888c829b0c5c18e83a080eb01d40ab84e909ae0cc41998ec11dce0fa41f28dd31dd217242e182790c5e389c1078eec80eb13a426b814d105e13a426b85c3093e1c4c0a683b704b201d427481a30df9096641f837b107101d612c871302ae1c741db8075075a0dec1e7889c875b006c272876103f60c2c04b42598e26055c229847700e905360ab814d08a61c541d5854c829b055c24f816108020cc41998259137e210c33284af0e3e1aa44118c1506861eec095818b075a0e740a68798875b0ccc24f8c150c2205843328401095e1c7c37d8333066226fc3dd8015001a413404d8d5904120eb212cc713093e0edc12c87a306f61f0a12cc1610e260edc3b18665080212bc390874f02ae17c41bd8259113917c60b08157116617c40f6476391760dec44f4713872e135c272833110e915361cb854d08ea1c4c3ea476182ae40341d587cd08ee135c7da81ed02c213a419885c9178e399441382b11d2e35c238ec33106663bbc768839d1b311c56234845d1175055e0b081ed10a622c424f883b08020c2c3e4813702ae114c24688ab0fda0b1c5fd45f18cca0b242f8471388a62b54460462191360f1c3bf454d8a9a11ec23b88b08a9b226423c88848963063c86a4489866212241d9449f85ee07b2249cced169911ce22a845711090ec61e78a9482c30584239884682c3208c1998331137e22fc2008761118a0ec444a8715119622bc2348f3f0e3a1bfc3108493093e228c1bd8fcd02c238aa24fc3cd093d11ce2008761118a0ec444a8715119622bc2348f3f0e3a1c4c24984b1066211cc46687b7117e30bc3cd447388021d8446283b1112a1c5446588af08d23cfc391872d0c4211cc2a6471589260cc41998715117e26fc60a8847119a0bec0f647158ec223141d88895065e12c460b88a3115e11a420081ed143a1c7437f8c330e29124e25883b1112a1d84462832f0662203424988bf0ec6305c83088a28ec71f4c40688bf025e1e243b088c5115e0ec444a846908e61ec43b1480d86620ccc4df8fa90fa51e263e983b101362252258c7890ec223141d88895115e11a4200819509621c8c2b780991fee20341e6902111450ec63b0833110ae232c239884b0e461cb41d8880d10b241ca1d8c7611096215c23988cb0c421c8c396859310ae232c04b854f119a0ec418587d28763123c1d8484b8ec22314457884b117e115442b8473080212ba3cdc3c711450ec63b088c51096215c465840100360ec482d879b0f110ec61d887230e5a152442b88cb0c421d8423985929097212c66687d29097120c46683330662212a42cc5490769215e42b8561199d215e4668853861a07b23d8c0ed0f61213e1998dd8909726fc1818846905f31042e1476189d20cc44178761112a068c7a24761905e0e5c2448761062a2332417c331076622bc44a88230ce631047b68f8d117e1f4c3c4845d1f55208e27484d70b851c56114880c85071e1437c84a10e4e1b2c33e8715050604c411b903510851c563e787270f0a04bc37c867c8d5b0cc419986ad20e2181438a481580f21ea2401c2bf0596206a3f2c5d111691be605180a10df11f0e19883330f851f2e2e887ca8f7f42c40f647a187c63b423cdc3c714051dde1ef8dc68edf19b433088c88e8b146c78d4727862e0c7404b88088e2b22ec4df88428e0315cc2ba86f9913e0f3440444018e021c5438086f90e4e1e7420087a48e4f101420788708df31d1439383fd0df11c0638088b5114e0ff427484d709ca137c372841d083622e443986f9949e1be2380c8a709d2135c27284df0e011d863e9848b11291d1620884030f491c9e45784050f611c5638a88ab229e))) (q (q (ReplayFast.packedGroup 6 0xf6c773877d079e1e0a13cc37b17721e0a0f6c1a5035236241bd81ed0f0509662738019072208940d281a904b202646c4837b10b607b657281ec84b306ac0d48237061a1fec88482f70fbd08de00981a5034e002c039902a844b06ac0d48851061a229488482f7106d086638b910f196507ee33b84c0832704c427384d90ad200641c88f4482cb139c0988019072208a427384d910e904ae0de812b0452061a095c1bd02560594436877b002606940d4800b030e1b143f48063196e2a4c7b68b3282cb1dec3e28165030f069426c84e7035215a4770416590da004c00586c50fd2018c04a8cbc82571dec0de81a7035204ac0c388910b02089c0b58164830f061c335884c830f1f140de8131110215cc05181a503523c840c3412b8ef604c4440819b02561204246888b112e220c0b288910ae619742a784270e7e1cac7984165950a2134581889312d6221c0c990e2825704ac7f08890826302f42c58a0482571dec0d5801d0026006427381a70352002c1c88881094a15cc051812b110e05945028ff50c86192c083817120be3f3c179879f0852222c419818d11260c6430581310cc6431a0b2c1ab034e221c00e8013003206a4005817302f20a842e786490bb63f3c17988930f3e222c41986630216063418c860b02620592095c77b034e06a41de88211102028c25284e700320e440cd84a706460074009800b0c86192c112905f1f9e220c1fe879f1116221c089810b031a17541e7818107f204ac346870e83db2ccc77041bd90020bdc18687ff101e06ac0d48fb482c31614113412586821bfc38483810c763222091c00d0cea24b2086d0eb157e3d4a077c21b045902ae2f985f90cb502a67d98504812f142427a81d90a4d01de2ec8516803f19b434b401b88c211e42368b8e802b2abc0a9400d83da048c03b8279062e006c054801f001a10a440c8015012e0b440f68829031e432c0554097802a09e400f800d085222d425188ab00361c0418b88190e4e01dc2c680a90802135c272832f066616f42b388c90cba153c75a8ea51d420fd41f486ad0d42049200ac0ef001b09e400f82590fce21dc2538677012e00340f285fd1f6e02a4704400d862e204c3f3800d002a01e426b801b0b1a3edc054801f021a43c42768ad30446086c66c82830b7a3d82086c31d04f1025e13c801f001a005403c80a9012e17f4682409780ee003400a80790612067400d858d222d01de13c801f002a003419780770f5a10a403c81fa80ef048c0f6405d83a240aa00dc31b00ba006c04b807703da007c1978161182e08a452781bd105220240e0810c837b02a420081971f721b5435186cd037a20947e98796837b02a427484d709ca137c05586e521261e4a055c0a90802405a03bc09700ee0c6c00d825901550436054889f18d21b0c3669059116902ae054832f103e1de460b822910de201405585790382086436186cd20b221ca04bc09710f201dc3c3801b1056017405484010f5e04240f6818f024e0f1c35088b711421c24645409780ee1e1c00d882b06360174054801f0802293c45b87af1186175408690490d421a8c36586d5012e0a1203bc0bf1f4a01da04bc1c110161b7404b4077a21a003400a80bf00ee0c6c00d84df03a208dc200800d002a02fc03b81bd063b17f400f431b80ba006c3fa87dd06361dc418e87e70f2202a42008109205e0634352856f018624e404f878d0fd50c7600d805d0fea1f740b0831b863602a400f8401065e305c11487eb0fae1294055831d149e1fbc3c887f30216175482481910fda1a8435187090cfa1c841d8812b1f2e1fc41a187fc863b0cbc00a800d102a1f9a091c0a908023fe202ec05b221a0172077c05b2219017607780150036137c0e8832f024621e43f3879d103e08a402e880503820c7472b81e51f6e37ba18ec01b103e21e4114880503820cbc60b886f1ca2396c27981c10152007c2f085070a421cbc634867f0d8632341a2412380b6048a077c3090f220d6c3ce401b803e006c16880ef001a005403c832f062e1ea44094317860a07b2184c3090ef2017c3f3430980ca01843b841fb8f521e72077c01f003607b416880a9080218cc21480ef0f4a1eb43ca830917f61ecc229845507561eaa077c01f0c6610a41978371031e02a4200805b03f61b543518125024e042c8a880ef102d07ee0548fb9060a206200dc0a9003e100413c81ed00361ebc45b810b03f610a445688c30cda2fec711845308aa1f4456a88bc83f71fd43d780a9002a003443c807900ca340200dc01b003e0c5c0508ad3079a3e940b081fb06620c74032835b80c61daa198c3310f390c5e7d2832f015213a426b84e509be05e43c6816103f60cc4372876b0f461e74031831686630c74032805f0ef10c760548d0083f73e94054832f0f221dc43f386230639006e0f682790152007c2008331003608a4886842915a6016c050810702e22bf40fd87ad111e063c09383b50ac21a8c3b78a1683f702a4200833117f6114c81483b308e6223200dc00d002a01e47db832f182e02a400d84e5045207ec56990f10fce188c1ad8e69040635a218ec06119fd0c5e1a08cfe850733c468342798802171a12cc015001a0cbc40a42379f6e43c20b0c32f1f4a0dc20a6c62f0ad902a60f6801f01521e4415c87950b7a0c343d94123865e1ea2054c0a903da) (ReplayFast.packedGroup 6 0x46401681df0752009c0d080430152006c25380690d061a1c345869500061a7436787350c12071405280f1059a149c14082b1025a17943b4894e806b00b40218c13094e00d4279816f17522eec27481dd07d210ac216835509ad05be27980350086129c1d4836503be0f3c0b7842d0bc23dfc39986890dce01a4193811907d231920b7c17f02f605bc0bb8c67194e07fc4b944e9806a02a45d48bbb177e2db434f80f2895718bc24a426784ea3f4212ec377080d036e3ad84e8815312ac12e80a901b6099c5fe8bd104f203645e944d78bc2403c19d40db89ae306a054c4d701522e7c1338bd1173102a605484ab01b6099c5e88c0117c9036e26b84ab094e2fc461140a999463cd40ef84d704ba095400d8c9d0152302462185a901d215dc1e784f1185502a665183671e6a077c021825d09ea0f3c07480db0152149c39786950c1209f410786ae8153077c25380a8879f328c1b383a90086129c5fe83cf1f623a9a274c029008a075c03444d784aa2b02255c4d704ba31240bd86531e6a06fc14f8f1f0956135c12e8c490b520954329817b1e6a06fc14f824f00123c5a12ec25d188513860028f4c89af098c62144cb8a02194c0bd829f0b5241ec12744bf894e1022255c4ab04ce09845fb44ab981a098c5f9433d89f6099419e445f88be0afc15c894288bf241415d8a32873331342558c7918e20d9c5da8bac867b0cf47f384be82ab146428e89a6803713a46008f351946135c79a81bf0ca605ec14f84e907fa328c021845f003605541cc8397094e3164279842d09c210ac2f085bd06aa132c03e833717fa1b844d680eb0d0227d429385210cd2077c7bd44e9894e13a420484eb1e6a05ec651817f02de05dc63384d783ba135a275c4eb09d23cd426b8ca3094e077c2048bbe89d713a479a8ca3094e029c26b81d90812308a274c4d70c8a194c30084e9014e3cd465181d9183513a6322801b0b7a3cd465184530c9a135c26f8fd10c61139625f84fb1fce0cf2270c45f02aa167a26bc45f02aa129c25484d689bf06fc62b81df173d135e4cf8a6708b6299222fcc13192e0f9463a401b82aa006c26b86368037129c254801b09be115422f89fe89bf12a4253801b13fa11ac4fd44d782aa129c25484d7174e27d226bc4a7095230f2265c155094e12a45638ac508b626ca019c03321fd1296003801702050306391856f018112862e886630e890e661cc815588a605bc0bb8c1d02a91166530845914b1127e7af8965082e2d6a241c48308d611545b5448396c611645ae4399873212a42418489891211b486e448993ce11544f143a389c613542b443998746324c1cc8c7487472f041d143a9808a011c0cf43a3874631fc1d48bda87470e8c1d28bee8907129c254848313ea27a422e89fa8907129c2548be702ca2d7a23fc31f094e19cc30983cc88e711fc7c643098f4e0c22232c59b225110fe2ac855f065d10ee2ad8563076d10de2df85b7065d109e6f48de31b950fe6242813907f1100602b8b5287f306640aa43f58e521b6c85843eb817600821f3c2491e46255a097c12f031610ea1edc52b098a14a21e7c02707d50f362869082801b00347ac43c7801a185209ec00d027907be00681ee8267003409943bd801a43f21dbc00d220d0ec60068f42875b003466d43ab801a132a1d0c00d17ad0e46006906687030034828437f801a3df21bdc00d154d0d6e0068fba868b00347d74343801a3da20aec00d02b90cce0068f4e8663003478a4021801a0082197c00d09dd0c76085866d10610c6e2d7843f07b50c5e69a8df7041637b2184c041184e077460542f383aa354c1018e46850b16642cd828382ea0f9a13cc039086d096605989f2848b06445fc41ff83b607fa11bc2d11a8d07b62d78bd8837b129c1bf4193821e091205cc00d042a002c05c416588ee1192095c5610bd900760d281a9003a3d1c6ad40c381663c7204fc41717f5007e0ee81e31bed002e00f800b0fc5007e17b81bd001604ac3ef401d834a06a4103820d1bf9002e00581bd0356069c0d4801d0b02089c0b9801f10be0c34463910904b1007e0de801d034e06a42c08227013e07b400f81a51dc1007e0ca81a5034e439c0c980c3054615bc00f8723046e1584434865f02ca12d211bc1a5034e213404c82259a9e3b6c69f41ed834e06a40de801d0b02089c0b9822903561dd40f6878b22120bdc3b941ed84520c343ba41878ce224a200ec01d030d064e0c981a5034e41a40d281a71b99064e0d281a720d207740f18df0803b007411b416588d6215200ec01d037a064c2429040803b06f40588a050c96069426c84e7035207b40b2801d105a3b842b380af05fa204200ec1bd003204c430c801c82cb06ac0d48c02803b06f40588a050ae200740b2800b037a04ac112825985ee2102112c1971eb905960de812b02c907b60c981bc803b06940d48f20801706f400e800b016228143218597032704ac0c987bd05fe20b20c9c2f706161ee20b2c86305ee2112095c1ab03520bac17681730c962812005c01d037a002c11a401388fa0e52005c131034e06a411485812046089c0b590270016004c7ed87a90f822124187887c8027004c270835306e1002e009800b00e500760de813109d6007400c84e7034e06a41c8812b02ca064c2c0822702e6089412c81ed01361db413c8bb90f02)) (q (ReplayFast.packedGroup 6 0x72c39e828d079d057e0f28c8682871d3c0a18129191e057c08a84d109a63f542068c91040e142a1accee31d9a0d6478041438f520d547ca8115007613442698fd5081a050c3a5475b9b0a082c73d440d8076219c1da8f450eb609a4827840c8eb70d5437b8d488e9f083c106815e8e9b0b2c1628b0a8383070457046fba1f229122e2c6fb0b8a270418089d48e97084c1048d5a8e8b2aec5fd8aa2842f28d452d8a55042e28223a1c903061623aa276c4ed1c591cfe4c4894e8e6738246b682111d651cbe5198ff914991cae57b82f7160d1ca6519850585ee28aa172c31f05ca1412393c08b00411c8e6a2820b1c011c7e38b910e8e3b309c1018c468e2b084c1048d5e810b0d2c1a684d101091c4e10982071ce11c4620386568e1f23f448182bd12211c1671d81e719bd1c0651682f714691bfe677820f04261c5c65946fda1e20c240bb81cc8b8b0bdc18689c8881b10342e246fb86160c5417f8af48df31be4586830115d11be618682f715f5135e18a84d68dcb0c14188831313a91b762ab855d06661a92329cb5f09922c3a14ec6370539191632986448da70ee423e85e28d9b022c0fe45ef8cc617ba365c41b158d196e08c8dde81fb0c7c06d80fd0cb51aa633886a88d8b0c9c2b34505819a037428246c3864e187a2c7c4fd0b1e159a357c5630ab618da273c2812061136627384d90acd188600786208d5b000c1a946a986860d421c3c3871e391a9e00183508d4b18dc06d469f893e2d7a346c66f04fd1a26168828d0cf60674066467f919e0abc46e467d855e289a0e8c17703a1199614780da8cbb14dc32dc617065d02a605489491636102c58e40a98152105c2028b24852b0a54669811d1a4d194e6998cb1023a32fa326c0df1f2119166998cb88c7b154c4c746378bbe177419746338a82036a318c5f50bf6036a316c4370a6e02aa311c53b065d188600b81128bff17dc2ff80da8c370c544aa46198472159230ac0af2035183e018854c8be300ac2798c868bdb15b4306832e8bd7026c04c88d88bcb367c8528d7c8bab03e41c845d3864e0b842b645cf9e4a3d122e3c4ff17b916be2898a0a852b047c08c8dea837f06fc02081d7052a0c9c19745ad827603322cfc1d102660cc406645658b3e15944e5459f861a0c2c4ef45978b2e0c3418589f88b2f2c8c18a89ce8b0730dc185830d135115e608980cc829b13f40a645778c560a022b7c301061a28a22b2c315161915362798b9a8653011428483288a572e74294c4fd076d149e09980cc8a1b0374089450583ae093a223c447072b15041ca44ef888e0e52174c4dd009e013400882d30642419413f817f05d20942276c20f041a3682275c13d07120242274c13f0276008226fc08d07250d761ae8ede81cf043c07344d786162aa2265c40b1c5512fe2108ff889530e4406543f587ea327a253c19100ca30ea0a1c0c90bc601e40bf81431f0102e605c822688cb05cc7ab8f0d0b060f2a034c36503ca151a013c04703ce0d7c08c802700d103de01c80f6880302f477f43cf811603321e6ce21166e154c5ab43a989fa14cc63e85a30b4a0cb42b343998ca21444061834e86f70dec1cc811f023636921ccccd7023a33121bdd0db19bd000e00184008687000c1e6432d80061192055c00301550c9e00190b885c3000c31642d780062d82043c003010d0b3600191408563000c38842818006442a13fc00319b108e600189748467000c3a541d7800616b20d0c0032079037e00180de833f000c1bd418180062b320bfc0030c7905ee001860e82ef000c7cc416f80061d9208bc003068503f6001861a81ef000c07e40d78006035a06dc0030cb5033600181808153253c1ff894a8087045c0218a670816298a021c41719f100d65238a45140e29345158233149500ce0018401069d006e00181a70c4a18ac2ad8f99065d000e00d82e10005006e00d8c9a8007006c64d80cd1f3e17840018ca300860b5c6418c7518023cd463081dd1efe1ccc62186e707d203da00dc03300360fcc066403397c2328c0cf8c7509e60d84001803100660cec370868116da00d463080a7183500d663a80a903b2151a00dc4a700361022019cc7507c2033200dc01b006616f45bc830d163500ce00d83fd18ea191432983e10472304c5ff82770c01006e05484a7003605dc20b8ac88007000c5db402d83c63ff2001cc1d005a00d464d800301523e7c6518f3517fa17840218032806b129c1aa842b193500b606d8003005a047c01a40038006306a016c00318362edc014802d0152328c02181e51f3e30841aa85e11ff900b664d8bb718c212fc0b7802d04ee2ff2016c17b0236000c651802d09be24220bdc16f000605ec6098277183e0f8c5fe417b82de09dc06d8bfd023600d20bbc0a9094e2b1c561840b003505be2f080db000602a46518043005a304c26f8177183e310c08d83e302dd05de0148ffc82df02a4491412d96960ffc20b895a81e72d0c5a0840b12b1036e1b38ca2814b00a40eb8c52806b02a46518f3501b60f42001c0031945006e05484a71246249c1ff89248007133463084cd183a310c01a80a5176e304c64b802d03be310c08c83a9004e01a434186950c1209fc343869d037e02a400d8c9d094e12a406880f301e2000c0a284f1092a18bc62a826f09950296253835508560e62001c0d1065a) (ReplayFast.packedGroup 6 0xc84158861f194a04e47c58152849f193c114801f03a611446558f55099e024c2cc801d049e13f4895856d1dea14dc78c8c4f09f11ab63fb8f948c9f007c0e9859b003a193c114801f03a611446558f550126166400e912b086e3bd429b8c4f207613e627c80ab0caf0d7437c44f9803e08a47aa84f917bd114600f8093018e032400e8a4f00de01c41d081ef026614cc0e9859b003a1144327c3210923176c2bc4451892203e404981d3003a3e4416b864f2256114232aca4305662b7a323c347182d17c62798c390a4115e619384368aab243451e82af14451536557817d1ec61ab2286c531188a080c60c44f982da010400f8c1709f2239459a81c08a0f05fc2bc44f99f2a080c622448988da11ac4d4446188e22da45af846113d111c6238848889c313844ce8469133d138623690ac892f2a044898a4314e60b245b3440d99c63d540078352866f0a042e1432b833a2abc73186ac838329140e08a8a85830c7c0b685310612325438042b59cde35cc1018e0c84d313cc5e78336842f200c0bd82b90582254a0bdc17b103507e6046862118ce033432a842283d73a2471c8d9c837341bc216417b85960b1c48e4129976634fa02bcb771d5d00967338d670406381a00fc025003e19d46da859d081a007c33a859d1b6a0ad4114802509c2435a00fc48d04520094124801f025205ec0da82d905b609a4150817100ae31b41758f050b3a19c42e2417b8252007c15a848d0452009412485550e6e0a7c1e990d0825306e400fc2b51982007c16c812921a205ea094c22919223bd40f5801f05460ad4012824902520dac83683b51e8a038c71e821682f708a40128249091a0814190832b03f206640bd85c4803f0ad42468229004a092424b829f21a2015c782859d0cf213e47208d570a0e0dac32b801f0845141e218871089f3123411480250492125c14f90d1056a32441da8f451606383c75d8229004a092472785090b1a04a41aa80811d410ad615a874a89e306942808437036d12363208a8e856b0ad40dcc0250452324477a848d06a600140078f2b0371123626884db0e3206e2233caaf02fa119c06542b59e42123415a857f004a08a4270d0af001e44445cb44978e6e1cca246c2b50afe0094206c05121790ad6790840d0b3a19e433a8641045200946488ef5192207ac8688249076a3d1415a82a30dfe085a233c0031f7a136c1a942b5a1e20a7c15a8216881b3c8401280510192167433c86750c8e18fc3208229049207ac6488ef5076a3d14581821720d20b64195817105120d4c1778b008657021c102c29f0de60a820d6caaf019600cc26d8fbc825300941148c911dea313c26d8cac810300dc2a6402586561674114858d010206b4094840d06e20814371812906e2081405f802509c202bc283402588ce00946aa8d810be2330a012c48d004a13cc1038e78804b00941948e5c891b081c67d44679b46081c747440d8dee06b6040832b0b3a08a42c687a9155e434432c80bf06e206b4102840d0eb6119c88284e1047202bc2b2446789e2119c6bb8d4d0e9e32ea233c4f1041633cc2468e42881b1ea41b881ad08ce1384057840c88cf081405f84670e2a35e465e85f11a9d119e05f820b08cd1236012832888cf33d43768e831c8a077c389420599222af41da8f45015e0f3a0d6cf2106e21ea464890af076a3d140078a45220a40aa040c3d31dc2020406380c9065616742bd86590452163410281ad1c6508161aa8cac82bf00dc284854c81030204233832b0a16219c08a84d50e9641bc06380c90b3a19643258229192242bc84f83b5002e022c0668f910c4226fc80c849881031d2c195859d0af602042be81a9086e219c2854143840a08446af408184520cac2ce864b0af60204433814304d213e43a54143818e03243a588671a52196432590af210e003c04580cd09f20fdc28640818b1a08a460b832b0b3a196423386510c96050c0af8cd5092e31cc05f83b50101119e114832b0b3a15ec60b80af10ce1d74233906f1fd212342398f891e8a1d845278b0515560c1c4eb47619e8a219c16d876088cf08a4195859d0af602bc2be846710ce3b840d4800c8a9b07642a64467815e219c16d820f18e61d84648840908cd1d861da8b030e651d761aa8cad1dc11d3e01583288be3077c2f8473d8aca04dc37c473994660c34529432983be0ca2389c4f1190d1bde6cb820d1c651bae0bf80788a5b2fb437b450b8426083c69f432b8452305c320863f0c8e19c433a81430b1a0cac285850786e21bac283450b8286142c08a84d30a5a1bae64890d68dc7361c1038e7c8c1f171437c806f03dd15563898d748a5b0ed47a28b0310ce3acc13484f921ad142e0af8e32865708a460b86410c7e191c338867502860cac206c40d0a1513860db8f1709a21382285c3710a0f0ed47a283ce89f330d4843432b8b1a08a460b86470ce219d433c86410c7e050c0af832a892f32447904467885a195a21ac4d109ba170a1e7cb05061a2cea195c3cf06561036648874a865713c405f83b51e8a0f4c040cd3f1c2a389c01883390a5a020436f86e90dc61bac3488739065602742aa8435028a119c24b8e2e879f084c6ca415f817e083c1e784f91e5e3b8c68f815f1e010f3e10780c9018e06b60d68ee11b2e3b8c7668f0119223d2c283860f03c607643998e5d009e))))) (q (q (q (ReplayFast.packedGroup 6 0x83470c417b8562007a0b6c6e509ae1b944d8830d136d044e0208321018e032400f80350ac215642af801d0c6e0cb40378071049e08e40668355072e166c2cc858d01220ebc1d085c50dca160c07e82eb0a2e0a24121836b010214ac0bd404180e201bc06380c906aa007c01a8561072e00742c6811302ea0c7c020908502da0b0430783a1075e024401080f905a60c242988f270e39044e038806f018e032400f80350ac200740898583038207ba089c01f0452032406381131a850ac62b082d10a6508e60b881410b620a820e0c13305ad044e7aa8fef002e04fc28340ad85fe26c201ac01f006a155c0e0801d0aba195a01ac01f006a2abc08981d303820c8411482390b06066412f80cb006602b43d48f550df22acc12182ea8473007c01a90d1155e044c0e981c1064208a411c82491e9a1ea430c42398226007c0e98035045207346718c911eaa0ac4007834f0f520f3a089c01f038200d41bb811306e208a4124823886570b2418689128473074c19090d1065602842164113845200d400f83710492074c089840d0399044e01a8aaf003a044c16d85830332054c07d80f90951073667390e9040e1c5a0e0c491039a070401a801f0b3608a400e817d155e094c39b90ef09261bf43248238892728cc5228afd19223e14282449185b2007c0e68557003a15741db8239803e00d411481cd0b3208cc7f78fc3038205f455790d10e5240ac0e582391305073600f80350452074c0e6849121e207040be87390f523f0c2c18ce3033206b2248c03502fa007c16c801d0b36074c1ad82d288a33cec1dec20d0e3d0d6e2fa85788383070401a817c85cb0bdc18589ae84a715742ab83b70a1907060e08035003e166400e837706e2094c248851105c206e215ac28106b5094e2cd83bd0c4a0d0a0fcca81061a29020ecc3a10b05070601a801f06e2070411481d3039a43c42a681990b05070616c8035022717f41bb406d89fa170a01ac01f003a01b419081f9003e08a40ec8cab1eaa044c01a81d31faa070477a8c4f04a62aca0ecc06d0642007c00e81d903f3155c2ae864e83b3044c15a8229003e074c7ea806f03f23bd41a9809306aa00d42c6836d03b23d547f7808b002e0b9424c81b885cb18747f941d985b6124c372858303b205ec04041f98452007c01a82e506d6305c0fc42e58452324437182b580da007c2cd859904fe1894036801f0b360c842ed832709fa15b20a0c141027e187a127c3210662008406680e1054107e612785c4838323948478c1680db07e4036801f0382155c0a6906f085507061149075003e01b46558f550926044c1698035003a074c049912b1dea313c129870b038101b6114907502260b4c06380c9003e166c2cc801d0b1a0d54037807103f20dac60b86f30e6e13e4228806d15fa02047aa8fef01160b947c9408189260ad40128509010234e41038df88de707e41b5822920ea044c00f8599003a01dc1de80930a6501b629c806c83f3044c06380c9003e166c2cc822903f21bcc7aa8fef01160b940c08f9320611bce0fc86e39b5e41b420441f982260b4c00f801d173a14ac2eb85570a65044e00f801d0226155c2ae81f90caf0c84327c6370a1b189419644f9803e421439b82d917aa081c61f41f9803e07e4842850c83f308a483a801f022607e46558f550b7a193c27c84308c9f1cdc16c906d0c5a41a420a462d9ade081c73641f9803e044c24885bd03f210b427cc62f20dd01b6472806d0c4203320fcc2d90e6e191c114806f03960d5428180c70192007c2cd858d20da07e41b68afd0686038c3098e4d1d6e3fbc0128afd01c6020470541f985b207e447244918aba166c2cc801d06660d6c2d180da822700d406380c90582044c06b903e8563076415842539f2a1fe42c1424f99222e945de4113803e00742cd81d3006a0b04248801f049e024c0e9803502263bd462782530e6e0b64751856484a7007c0e9824f012632ac26782291eaa044c77a8c4f006a0b042cc801d09f209ec21b82530a6e02ac178835d0e7913e600f80350582074c2cc801d086e14dc31844918922166414e424f803e00d4160859b0b32093c14ec4fd066d093e037801f006a0b040e9859b0b3200741278ef50c5a0a72160c31f0b890a761b68f410af1093e04981d302270074895406d827a137a01ac2c100da007c2ae8557049e031c064859b0b3208a400e803505b6044c01c862f02b20e847c18e9d0eb23c340998bed1fde0a7402884930e6e3a8c0e0cafd0381044e00f84f9058100d67b6811319563d54472900d0f6e13e401c8bed00f2101c219805106ba396401a44f98c5e056a089c01d00de01c41d081ef0266121c07c8bbd004202448428fef019a3dcc0894451812640c2174c01711c90b0612780c7019200741608cab099e0ba401c807900a201340d084510642195c0cf8433029e41ba228c73705b23a8c37c42e9803e0b0465581d3049e03246368fbf02722e4c77a8c4f0cae430c21842c1803a007c049824f03460e82158c129041a353a0ecc12903b208346ca424f8192007c2cd8599003a093c2ab855d00da0edc158845105820b4c19086dd0ba60ba47c5815a858332ac47290570c5e189416080aa88a3007431783a0856316f4127c451003e024c064859b0b32133c327824f0642176c13f8327056204dc80481528563) (q (ReplayFast.packedGroup 6 0x89a375c67902f51b8e2048f811b5d1b862cd855f066d1b7e15086c982e244d2361c59b09fa0a040bd83370bbe119a354c59b0d4b0a040d1469181c636ba2d6c5db049d03862d6802081bb0374070468f89de15aa33ec01f05c215aa307c677181d0a9647f82a512051416282860e85530afc154466d89fa0c9c31285668a6314c456d465794da105c4894655839201da2a0c5410ca90c765a0895916860c74583465592420b14551464f8a7a0e4a323c2bf05720a9c495438d9c2a0e3469f463388fa2a6a2ffc00d0929150615f82b9128914f629e863288bf34a4898443d8a7a15042ff439f887a0f5a1cecd79073e3b02187cecb073a3baa181c30308be0c3c5504217842e1c3c32382c920f1191e84a8a408c3309fc0e846178b6a0dfc0dc45438a8614fc31846158642176c19345058a3e1414595460f8a0a28fa306c3210d49175e16282ad12750e761ce8d9485c302bc17045d5a16a32a406d45cf8ad60c842d784ee85630ac415a45b188820ed21c0c5db0701158e2b182f8883329f44bd84188af3264459745638152010c49a82c5055a0ffc49945318a6226044c34531880a2e2a009c0130771149e23e8f7085f30be41608ad705662522173c2e7143d06e633781b886b717ec1ad452589aa159a0aac1551402147c4d24521a2560eca289c3ab079514360878a508a0b147428c8a4089f327ac28d89ec89df13f431583270ad1135e0048fa0898f2c3c5af8b5b063a258a22dcaa3156e2aec18e892082ef19d419085db02ee09fa00dc563003504be22d812e896b183489f41ef803a07ba228c18f08a105be320816e85cb0c1417244a78842129a249c01f0c291036335840c88e719cc2394491806e414a21fc01d087d119e2ae8557003a0cba228c40321c51116331904a881b14747b243cf83be344a1c0cde707010f1e1a285168743091c13d43998596239a1c8c3970b9d004e00983b4871f0f841f78dbc85cf3ccc173438985720afc4aa430f858a247a184c30f06110d3e7748d93073a3b2218fca6b146e0b24484431b858e0b144b8430f8e7e0b141658b28861328f453c82c912190c0e22f8a1081c3038406642f994422422173c945055a24ba160c2c5055a24c2142c01d072108a64e2822885070a1414142b58caa2552158c67d12250a16709830f05f228c2141c9a91d7e266211ecaf908362bfa114caeb139a0c0c58a41d98cbe1a6425a41cd9a363b241b28efc839732640dc416f834e192431b816e83730edc31280da836302341c74175827205d20d6c199018e01bc0388526834b03e407d802082eb05d414181370d8505f6336824482f70cb40bbc32709fa18942b641459c163adc0f28d02828300e479c40fd8f521c2a04ec57b0afa10da042c3430d4d00d62ce8db51741007e01a801f1f1e00f4003800517d208a47aa8aaf02fa027407e856118da3e144c187a90d5218445c98ef50109043e3a68943058e257a04ec01f006a2fa40be859b0b3213fc1bb837101fa1584087809d0a22174c0dc409d813a03f2087c01f006a2fa407e817d034a094a07ec035003e3e3c01e8be9155e31b411480071eaa13fc0db85c504de0baa04ec035003e2fa40be859b0b32069415a40419c92077c67e40358082007c01a8561013a2abc86880fd0f52043a089cd9503ca32f2087c01d0aca1be4559819918da068407d85d481fb08a4124801f013a05f402080350ac203f467181ad03321594228858281fb3f0c0e68738813b007c01a80410ab208a4656801f006a158402080c901fa027435640fd8e7a159437c8ab318da0c7c07d86ea813b031c0648041003e00d42ac85610b3208a402882491a86160c07e83af04b20e6404e828518bd03f600e815902b600e4099409d989e1374242861f1762068203fd055133d010600f80350abe15642b08229003a01040be90d106e2092403f863705420cb404e81cd03b2007c114809d039a00d455785610b063094636409d85ce3fba040c30d141d01fe1148035003e01fc1d98c910ac200741d0804106e209240e6858280ff08a400f804106e22abc0be80350ac2166c2cc825900fe14441a1809d0b0606642428c6d08ce02047b8409d84b209240e68fef08ce3cdc0ce8c5081033094175407f8452007c020837104922abc0be8355006a157c2ac85610b36166400e832f03023fbc03f8a4f0bae0cb42a683c718a101fe01a83970b1a1cdc16c80808083007c01a855f0ab215841cb859b0b3208a400e858d0192031c0378071008241dc7ea81cb02ee1374289864704fa05041d98113019a043c1468293066203f418d807f1fde0b7479b85c30a0613741aa80bf0bc2293c24a8533028a09540bd81b1048202746a28d411a6e13cc11e8524836338541068d611af635fc06984f50d9214920bdc17b013a06c46a28d411a6e13cc290823d8d92034a0d8c1b118221b7c37086c70d021484160409d841a00c404e868f0d221b1c3748339098e13cc11e8e0482f738541068d6703c635fa0a0c4dd003a32440bd8141071203347b8829305d505ee19884ef0199044e26e8141088a008409d8f7081fb05c40488330808301c403780c9003e00d42af85590ac2166c2cc8229003a01041908637065a044c6488fef0c2e3cdc17380fd0536145c1b5906d02f60ecc1588494858335940698d9a8563007484681ee8473) (ReplayFast.packedGroup 6 0xf141538303035e0f8a181cac1037a3822153c1bd1d5a0fb40dec3fb15820a9c0de8302854f1c140f081e31a4906f615381bd0d96249a0dec41303790a9e15382bf057238747bb892b0d1a0c4c1c444218a9e16421fdc3fb1c3a3ddc0408a190d1a0b521fdce1d1eee0fec18989130d1a0a921fdcf771c3a0aec1fd831314850fee34682a887db0fb41b383631d3d0fb6682836119f90f8e558891f082e2ab21e2c905149a105c52443a58cea08d2128c0dd04a10e766dc8c6a872b32fc1038cf6863b4464716405780ae3a62177c3ab07890a1e0538035806a0966191822b84b208aa045c5db011508b66f1822d07da1dda116cde30f42109a01ac035045a0b6416d8287085e01ec89184071d0a13b400f828f1b5d0a1e03d801f049610bc47b84ec845b00d403d801f045a031c2678cab1d0a016c2fe85fb21ee0a1c1699009063a0bbc3188281211e134426d81c90b96089c30981fc863b17f42fd83950bea0a8c81c835d04ae0c74769839d0b6a16ec045c37f01150e761e6834f0c62087c790439589fa185430b83a8850f00d403d85fb0bea007c74285bf050e04121a7c3b9076a11041ca42ef94be39fa146c4e30a490a2e585851b161109b67bc8a78837b10844914035806a09b4145828d06da007c115848d0e0606f4216428d806a09b400f822b05160b642c084fd0b360a043618581003a156421f86370392145a136c28d05b20b6c1368235003a0a3c08242e18da60ed2147c4fd0a762f7424981ac84db3b84136828d05b60b6411a806f018e13f41168493044e173c7f4824a84db3b8414682db05b208d403780c709fa08b42498227051e09b42e7428d806a0a2a143c327050d0a2e2fe836c84f328d47fc8a5a84d30d3c1d2839c84b7158411a424f9d060804718423982122b9a0c3caff1fae2dea0b2c16513e9057e7188d9504223c0209ec13d02be100c208894882bf254c2028b20827b2c9c4a5841d163504ae20e890a820b142c37b408b8caa045a01ac08b006a17ec082812384563e8c11a40f782be1a7a070c1230469022e06480c700a2022c03881ef01ae09e2045c24f05a600d452780710192031c082805104b204ac50280e1044e061c04540e1825628142fd85f5051a14547d380cd1e4604f4046853d0bfe0fea045c03500a209640958631018e281412780c901ee0b4c5278071020a0dac151805b04d2089c2d68347002e023c0458391076a116c11c80e1096a1b9211cc627051503862258461047203843298de304b5093e038827700a203240f7801d006a0b442e685b70b7a04142df8255149e031c1b583550546016c32682590256089c3188543065e0d1c1c8828b0772093c263428b892a16c43604259803e08b2082c035003a041400f825905a6176c2fd84fd0c2a0a1e11686170d8909a62d68227011e3c8c1a94259806a041400f85bf0bea17ec2de86c48473248455b8abb08161d120afc49f16ca10144b3410580a2289426b801d006a0dac1aa82350b1a19d42cc81050b9a0b4c12a82810b7a3e442fa817b06b60e5c2818239049e407c2c1826902be0962134ce531b59057e1f783e11b6636ac0af8de4849f093c1348dad041a35f2134c04304b3143c3c7820d07c6385a127c24f1b5a394c120424f80860fbc1f08db30f6a36aa11cc3970b1a17841aa824f02ee096411c8d7c84b309a471d8e5309c905d60ba8152849f407c2cb417781520c345c18f5b16f1041633a82d102ee09fc2b085a50a65038676a8105008500d6070803505b20dac028822d046a085406380c900e24174005864104b20a2c1da82870436023c1274287846a0b6411680c704d6417431f86430ce6089c14382ed0b890a2e02882d9006a08b411a80c7019201c4070836b04d6417432086430ce60854005828b049e089c0f885c48517014416c8035045a08d4063807101c20dac13584bd20ba19cc10a800b05b61a2409e849884b3417433986430c8212f416d867d04b23f2484c41ad8c561894306412b8b1642f2070c03505b201441168235042a031c0648071001604ac0d6828b076a0814113808f1f020cc4070428b845a08d416d82d90516085400586af015e0b847b38d4b044d0a2e116828b040a089a145c4fd17b906b60958035045a0854005823500e2032406382db05b201442d7828d0a2a03340d6813d04da0ed41dc8fa7070a1254144c5c10b720cba136c4fd04da16e400d426d8cf61b12095c12b006a0dac2768d0901c6154437b42298e763c8a102ca5f217904ae01a822d046a031c16d856b015e04ac11385c11371061e14480dd0e4e0332095c2d9006a01442e7403586d6007c88d8229030e168433c812b08fa00d20c3c22905b60b640c383b5091a1c0c136828b0486312c102428b9f023b82136c01f0e060ed411582d906d6086c14382ed0dc5061e114801f045616040c386e084530a2c00f82db05b20dac11585810d521b7c24687030b3a19c41368691054205c424d82ef0ea208a236fc01f0456160436182d88d53014400f8a2505b60b641b586a9091a1a4413686de8d2308ac10d869108122632354c051003e28940ad822b0b021aa21d2c3a517e9080e6c98e2f04063a0201ac0350b321b8201ac03507690a2e00f828b091a1c0c0de822a85170dac261816b02ce007c88d82d90b32007c11586eb0c920a3c14582ef1862))) (q (q (ReplayFast.packedGroup 6 0xc60188d3e83af14e426f417ba072173405e41758b9a0db2096c31b16320b2c096416985fe0c5457d40fd94b642ac52b40bb88f2268a020c04102ea05a40bd80bb0cf200742ab8253029a44ea05dc17b09fa010433c8175056a05ec0eb8169003a024c2cc81d30ada14e430a80bb069603f20edc5eb1dc905a60ba817b0abe007402086790ac2076c1908449014216a40b4843f068a14cc260807706860fdc29341db808205ec2b0902303b60ad204dc1e5013623ba0f2c30b0c35076e158830d062a160c47782b31375075e214837682eb007c15a8175160607940ff83fd0082075c7b68497072a15ba0ebc04102ea0ad4581873702f619e41ca81db098209a40b485391f020a7c32881d683b7007c15a81751606079410b873702f6010433c801d0b06155c2ae86290c6e40040fa417582f60ad4020801d072e157c39b821706f6091c0ba41d78ebe08aa0bdc25d008105d639b8321042e19e400e83970ac215641bd860d0c6e075c121861f053e11f483f409d9b1e0fa4698408182f608ca020c081013a3f440208675010216742bd857d09e10206020801d010205d40c1c25904a505d60208175010105ee00e857b0afa0032040c09d21e202020bac675003a16d42dd83450b39027604e8041089209bc13885bd014205a412190f102e2054c141409d84b2027205dcf1d05de02ec1a8409d8882010433a817b063e010433a801f003a02742de85b70882116c0ba843f00ee0d0c30182b10a920be42aa83ff08d606540ec417b82f617cc0ff41758a9243c40ed82b105f230a405585f3061a180c56c846b0896060c0ba90ba88b7110487a8041003a027433a85e1063e3ab405585f30a6e05ec21b83970a06116a246cc910765116e7588d0117d63a6215ac58d21de0ad2225c65f0d3201d204dc30d11f5025604d899d012a238a220c041003a027488f43ff8cfe237a1f6c39116050226044839280830fb4219804086f7007458187370ab20dea1f6c42d06ed0f3e188899c873728d4185899c873315dc312834308cd0ad611582151d623a647258d0109e60f3a040c08114860c1450c41e583ca0ad21cac73707ee085a0f2c09903c9091e123834481030c4c040431f87fa07fa17aca631212104453542d5863e14bc4a482cb16410ad615a82c507310ad646882c711a904b618d894681e704b407942a587120a9416a41ff80820bd415a86770c020ddc2ec85a309fa387430790f71dba407c00e816b22560edc78e834b06ba1c2c57e81ff0ab208d20ffcee503fd0ad602082f50cee0ad482e8234856b0bd402086771c3a1672158c2b50bae0ac217ac04105ea0e3e0ce8303a22608aa14ac95705290bd602082f5228608d217ac04105ea19cc0918041046a08ac2c082f50ce600742ab855d097618a4306873706ee23dc75642f586ee0bd410b87370a1a1ea42e28ba307ed0bd61bb90ef0ac90aa612c829c84bb08ac11ec6791f4507fe4748cb883eb155c1a2860c828b07d41134041847a0aa4020814503fe38742df85bd0b6e13647e48bdd22560e6c0dd862d05ea0e3c1ca825d03ce0c0c482439b828a010415481ff047a16f42df8bdd1b5d07fe0208427047a17841548041028a16f41cd81ff1df50e6e0ed8d031d6e3ae47268e9b0a120e741cb8bea871f17941ca82f5040e0d9473a425d8c5a09741ca42f59b3e081c745429586962ec4288829e84bb191408c82071b6d026e04d809911ad07fe870825d07fe0bd414a838f07da08541b281ff19220e6a213c17704b90ffe1ff8295071e0d941f643ffa1c20a5417a838f079e071435e86e707da154439843ed842635f21c7c213197d07fe0ff8730852b084c6cf41dba1da076c14a8cea817b162c05e42a9808208f45ce85db06ee3ab485b870a83b707740ed8d24852b079c0ed8e5e84bb097410982071d1909766ae82091b4102f605e8226847b0ddc0208ead216e14320f2ccb503ce076c6a94041808209720bbc21b045501060208177173a176c2b1404182ee19d400e814504b207942db85bf211206ec1a2800500123ddc1f686190086095c1bb80f3071e010474f41e583ca010a0bbc295047a0aa40a284090b7a02a40bb82c5061a0ffc4c243fb800a44721bdc63705350dbe11582350162089a14ac295028a0ddc20390ef0b7a25841868942854f25a42a7896c852b0fec153837b05290a9e0a2836f07f6191412e85bd0b8e0a9a209ce2516210fee0dd836e86f7084c322423d847a09721b7c1e5055108f60a285bd047a262c186894e847b0fec11e854f06ee0dba11ec3fb1eee0aa40a28377047a0a540dd90f104e20c3418080ef05da2bc211ec5bd0b7e2f7411e81bb0c8a0a9c08f811d040e331a153c207152d08f62df85bd17ba159c11e837b08260dec2de85bf17ba0a9a11ec2711e320c0411e4413823e04740f18cd0852b0a546e143fb828a16f41bb8b4886df2d3c20d8b7e860708d4115830301620dbc113805906a50aa6154842287c70c3448142a9828a16f41f18657061a0aa448143e394f60c3451e41e59d6234040f28e08874713f41d185c8878b0f6c7fd83d083e707cc11542a9882e28da152c2a905490eae10f90ae8713191c1c4891d055a24621c4c2c505662a42181c3ab01850a9e1008a96837b0dfc115414586ee051410b90c1028b0a9c0de8ac1060605143974303854e) (ReplayFast.packedGroup 6 0xc64275838b160604b42a885731d263a0c1719010816b01d40458a4100e201bc06380c900ee008400e830105fe290c4cc8f6d08820c2424382d5147610e451c408b80ea01c403780770192031c17b80218042022c5178a2905922402045c01d042e007c39b824309d2022a010c01d042e1cdc84b80b9048602d401080d701be04ec07340b5842e1cdc121801f027e022e07782ea80ef01d400e82170e6e0a8c03780710326008405a808b00ee02e605c82c505962bca05cc941058e24f203bc08b00e20a8c03a8737042e064c037801d004201dc00f8419063202e4331851b05960b1c8a38ca11296181c2e880d9027a17a206cc2c7059615c42b98575025a245c79182ef071608a205cc08b00ee01d41808578811701d439b821700e20a8c0c9806f003a008405a807701162a0405c8a2e816b02d411540b985f62902045c071054601d439b8217032601bc00e802100ee022c5218737042e08ac62e80b5817207c412186510c964072045c32b00ef01d410b801f015e01dc0d4836e80ef01d410b80af003e0dbc03a8217015e01c41518737032601bc010808f0186007c14783ec80eb0a8c00e82590456022c00e822b0286087c141807504b201c40378f0f0192031c00f80d901ba02d426884dd08c23f2403b864d06d6369c1c8853101ee0ed404780210702035c15882f90a9e373a06ec071211102d6038806f018e032400e828301b2096415180b50042035c06e827a816b01c403780c9003a0a0c1158143043e036405a843681b3007415285db01b207bc0b64143850601d400e822b04b20a8c063801f06de05842c483d3086e0ea40a1408b811616f4152407580ea0a0e0e08be9003e03bc13841c1803e03bc1234075803a08ac12c807100de0a8c06480c7003e01d422485ad01160a0c0e084d5051a04540824283845601bc10280b9179a12cc14141c1803a08ac038806f0192031c03a85ad08a20424151844904b20f4c27e85bf04a207c47704109865e0dfc05a408b8bb6415c2da85bb06d6022a03ac2a50b7a0ac41f182a505f201c40378f0f0aaa0ac4235801f003a032402d84170382286c0848075060203a40768a291f7e26620e0c2590192031c03782af061626540e084b287db0ed41f641a39eee387430c40938c5e053404981d30a6a068c25ec4fd097602aa142c62f03a619e479e8565050a0a7a253c4a706b912ee29b85ec8173005c00381f1017112d627e8f61203618c42c7437d8e360df20aec0db01563aa40ae44b3833201c403781ee8647101c85f41f780c2238a08bc1fd03ee136c29f8323022d03ee328865909de437a01fc0fb007d12be2c0901a894f313c14f44a3867e129a192c2c506491286085840f1bf504960518939024a1a4a209c51d00ca347212ec539228904867c684328177150451a89070576284a03ac19102421a8c39084b300ea19a453f407f817601fa0d0c07b03fd05662098553034103e60cc815901f203ec12e42a79f922f741bd4015833200520d0c5511659021e36480870d920682145c01f0c7a007c1534285a11e0d7212ec28504b909b6145826d0e5d0ffe7ff8f51010d0c5e339897e84230844704426d8a0a0a2c136415582aa266c4ee851b13b50ba61748f748287355c0a181dd03c60c5a174cb8505d102de05b83fe8937347c0f38f0086f700741bd449989fe15a224acb310aa22d12249c2230cc9110e2028bdc82d305a44ef8301138506c622181b0872b2e8c11380bd13a10b96324863f0cd902b617280ac85170e547fc850505150e5624a84930729125628f851b169d09b67fc826c8287390439181431c81124e28e8b5089130bdc1868a3084e31d2c86b410184e2040223ccb8912fa3d4c5bc43d584b21b1214ec29d0bfa0ddc5f48034853b08d42cc859b04b20a741cc828706e10a7612c859b05390bf6143837685eb0f5412442b38bbe0b3205bc31105fa265a002c005002202da095c12b05e902ee15980bb14f511c600683b705990d8e1b1881a88df0774718412995fa04a40f1830e88c30d1c28942cf8d9e0b3a0b1c163227a17e42f98326889f115c2378b7c86430c84227422d87fa08b2228c5890ca90e061688380828b0b2422840b5816a0512223c08d088d11760d48622839719bc0e5445b834e167a22ac4a30941113e33886dc86570b1c19541bf8322132a0d5c1ab037d0d262c582ef85de02de1a480b68897052c0a48d2e888304cc0ac42e586220b9417e89c0880b14ec8228fee845308a405e43ff93260bfc50643eb9372091a1eac21b048f1fdc69d40ad85ca02b454c41f583ea091c563439597223fe4595438786da0ddc0288a2486f71974178436393620b24476412b825629c420289108257100c095431b8852407a05bc0b707950bbe01080b7070d0ba65a2851b168d0ad63398f8c8567122403f40c1818212ba0e0c0fb03810a868218370835b06b416c423394f6290c54083f51225059612e83fa82a711c41198164820705cc0b5815281b31294081833101b20a8214fd0b7053e0d841b38d0a853f3b2c1b18d1c816f02dc1f5410182022ef2138c3d51f220ba4227425d82a2053c06641cf8b9a073c306425384a611e423b8a6084a726a423a899c848f2b1422b8ab483eb07d455c8455157501fe03f8a6682cb11c40b284608467118422e847713f507d6234845d1595)) (q (ReplayFast.packedGroup 6 0x5f60418065015e041c0be810d1f620eea0bec08305aa01940838b8100423fe409ec3fd06ed041e010838e815f007c0418107003e020c4bc82c516fe14c47fc4065803e020c03280af12f22dfc5a282c5097d02be0418065021a02bc15182b9058214bc1628923018a049e2ed90a905ee24fa086c197031e25da057c0650106435436b872d015e25dc4ac84c91bfe114c2a485510772258a057c08300ca02bc5a180f31ff102be04190d50db21c9436a86a300ca05f42508b7280cb020c005822b00ca0b14057406581620194086813d21aa1b5c396812712b210344b74127a1aa1b5c39686d50d4619ac00f812716822cf40c48fd300b606447f485ab0b2d06462b984950b2506261fe90f711ed049e20684a116dd043600f8107861a0c2c5c38f6d13ed019600f9039067e01944bc8b4516ea063c08584a1081e1a8435187090daa18d41df4065a0720cfc0ce858b0792015407781f11f021514057818f09621b54351870d020e19dc032810d202630b41c9410d93b212844f84107803e0ba447b842f22463c1c2a7847880cb063c87b83fd060e01945a08aad1fba3f4c571805b21a208da032c0650942049c5618107046e08e2057c10d015d04f60c7818911ea04367b680c5861a25f2057c30b11e902a62da85bb06fe16f40ff82f90c262a72045c08305ee0c341858a87151a3e1c4d5408381062a24552808b0622273a045caa501162c747b683131645022e552808b016204f2045c01f163e19a44a48b07048a1c8435f8a370a3a019415f81af03d1020e0418b21151202a40628a4f160e007c58f80af1646153c0458a4f160e007c58f903900aa03bc51b851d1e0102be527801f163e02bc7f48b0f0aa204341e4903908e61cec02a410d949e2c1c045c01f163e2c5c58d808b0682007c58f89490b221d04378836900ca28da062c08316422a24054810d162e252400f8b1f163a0644062854f0b7a2c8a086c5bd0b162c74058801f163e25242cb8a37027a44c42518b06815302a41fe90f681072a2400f8b1f0cc617844a48b1b05aa28dc28d90eb021a1d4c19f872d2072111458b402987a200a4041438b94823fe453c438197d20a1c12cd06903ab09640ea81e31cb509662378df080e301c46b5417f84b205fa06fc25901bd057612c815c810b0964042436584b21a92049c25901250d6e12c84bc834709640d1408784b2021a07cc25901f10d0e12c849282cb09640b2413384b204ca128c25904a10cde12c864e8663096421e42e584b20b92196c2590a790cae12c85d48653096430c432784b21a3a0dcc25903710c9612c8336863309641ad430184b2141a17fc2590d4d0bee12c84e683a309640e842f984b218c2177c2590ba50b8e12c83a880670964019401b84b2006a001c25900050b7612c834285af096419640ab84b202aa167c259064d0b2612c82d68503096414040db84b2036a066c2590199088e1118d28843b1c1c09d414386c2387a048c143012229d20b9c25902e608741ff42c784b212f45ce42b384b212d2155c3651e01058e12c862f02c5033e06780f08493092422f428f809e30140108a24851719d47d1406391d2018c03288d28507007c4874017873e005c5f1424384263b3211cc10b0471087e0a38d78841b00ec028909100e7008403941df808a077c015836506521544642417f82fe38420f8c007002e32ac25440878206021a0e7c2cb208d050e0a18482837f06442a780c4835b32cc1098ce4833f09f41674109872e0a2a00cc0190211064e27982aa82c3063c192414388d2113a09fc02106ed014e0298c7a827b00842d540ef803e03ba095c12b092d04ee0d381ce813b0e9c04e41338ce20e62096c44b1ae2051c6df40f7804201e2077c0f7004213f44dc8bdd01de3fa431786250c56044422e848d05660a1c39b8322822342142bb85a9043e101207bc4fd0a7606a45ee80ef01ee044410f81ac822303dc27e8bdd01de2f1c22140f781ee13f45ee80ef0c5618944dc8fe9210a15dc06d845d0a2244dc0ff40f7843e08aa077c1a909fa19bc29d862508e208aa05dc0bb0b7a2c0a075c2610481039e0738e3109e63852073c4f509f63b2a06fc6790b3a174c26040bd841a3e6a02acba3017a01541ca40dd8abe0f1c21f40d9822a010206bc111053102e612c819e816b008411a4091812229ec2318a5a8123115c22c408b8a3a28da010c28701162fa40108d6d041a3822045c02107a61cca03bcf23045501d61098eb280e30e340f18baa80df01bc7e5899280df03ac84d4021812201d405a808b00e201bc06380c900ee02e4010408b80ea01dc00f80ef016a035c09680910596022c038806f018e03240108b2701b23db41808b2e81b3007c20c83090322102c3a580c481af02d404882cb011601c403780c7019201d403b80212206007400f8419212e0f2c19f836b225e1454593810b017204cc135845b1f8e0c245818191081606fc31d8a8281730b2c16e83d88123022c038806f018e032403a80770042024417f88ee8123032403a8077003a01bc03881330e6e031c84b80cd02ee0cc405a801f0832022c4a9851b012240dc5818bab17d2091a048c07100de031c064807500ee0084045801f0832007405a89530e6e425c09980cd06620a4c0bb80911296174405c894d0c160c64096857308a902e628d8ca10cc6) (ReplayFast.packedGroup 6 0xcdc0448621019904f6025807380e601e207bc03b15ba013c07b404d809a10ca09ccf6d1499030e1b08ad12006030a094c19d0a99018e474806303ee241a07ec0fd024b445453d847514cd045e00e8377022e19e42cc828706da049402881750a2a068c19082a8824b08ac08b84c302ce166433c813f06ee446c0b5822718620604143801d0a7614ac0cd85a117d20db41c38125025210fc0a6412989a20f740b6412588fe119a08bc13f0469043e2448c6282170ed47a2805c8207040c17285670c56036a081c56105c5038612a82e281af091c07781048033010c10b8081003a1cdc1518f6d0812038421684270536035c14c85df0bba17043648019034903867b68409085a09bc27640618ce202047a4405f80c2040a02ec05d01c2042c00f88db11e606344f28411133a017c7e986a30daa09cc4e6410b93ca017408589eb01c201744f285d10bc2267427c85ef0eae1b6c4e680e1096223ca085c40313c50386070805d939a042c479805d1ff20b144ce410ba1b20172081c57f0cea448440e822b08023c8c1a38539058e14ac32485db06d6043a030c01f053a448202ec9ed13d2045c00f88db00ba275c09289e111e60184051810b025227bc4e688f30cc21a5c1518102824b042c02e89d70cee1f14261816b226636d429c852b050e0a7a085c01f11b623cc0c6805d13ae01841fe89e5021604944f0857f025219dc6da85f322720b3c2b6412991e6007c46d805d13ae01840c686770f8a04a41fe89e5021604944f081831b6904a602e89d711e6278c20d87c5025215fc2be84a6825301ac2ab855d0395017611587c50b0208f402e823d0f8a04a421481d3213104a6542816b0852007c89091330a720a74295411793da27a44f5899d046a273433588f302c21b5435182c5031e293c4eb84a113c9040e157860f1379038647982cb133901362c28589042a002c00684fd095d012e025804d02c902be661820f1965006600c822a815323e447782bd11d902067b680430c5e056c21681bb01020c72043c36f025208aa040c0431eda1022021c5bb0086189400e80810aae0edc16b408180860074312862f0b6a16ec2de866f1eda020406d815d0bb210ec22e912b201a1edc2d38087015e06ec0ad40878152040c0438bc301c1040e0438bc3153a0f8474382011c6d038670d82011ced02be0f580a995de07d2043c22d15390206021801d0c5e16d42dd85bd010e0eb411781990b0e41ac04081391405021e10a800b06fd02060038b94808716d42dd85bd0cde00740218613201a02a42f9815d01020dfc1d5822f094a066404340a9808640d42de900d0c2602a478f84a507561a32054c0430b6a04dc309801d0b7631b405482f906fe0d1411840a98086403400e85bb20ae07cc1db4043808616ec2da801d01c1010e08b80430b7a16d405486c90206066412881ff10ce02bc39941178cde16f42dd85b50152056c313801d037a0572054c1bb015200742dd85bd094a045c77040a9979a16f480585db029e05445e282c902f205cc77040438b7a16ec0db80430bfa13b2021c66f1e9200742dd85bd1eda169c09e8627066608ac14382d30392010c2fe801d0b7616f40db80a919de33841ef8213041e350209ec01d0b6a16ec0de82f882530d0c16c41278cea17d416784fd003a16d41a281b8821f0744020410d8f5240ac39c40f3803a024a062c62f015601b2061c36109e60cea05cc29705220102057c2a505be085a038c0b3004232ac267801d03320a8c061807117d202bc09485391e1a02e463640af803e02ec2b5407180e2030c05780b30042066415180c51c2208340bf804d08ca028485140c583aa01c606180b300420a8c0278e1100e21bec0af81e3171a38cc69f912f21c9030e0598021003e030c20c810f0a3a0314010842f2009031621984071df1030e06180b30546008405785db0a5a00e4086815b03320a8c01085db0a5a00e41fc80c5099e0ebc1f3842b07ae0d740798fbf1d8e3bcc6ed83e90e55043601085db0a5a00ec12c40c381660a8c01080af0bb614b401c83f9003a0ed406182a30042176c2968039099e06643648fbf0b660b7a061c0210bb614b401d8039018e16fc06183a100422e8c28985e3048d030e36480a0815f02cc05780210e1614746ca8737071208ac06182131e01031633b90128187008400f80ef17d205ec2de8fc91f3a313c1798f948167066418140af803e254400f82c5055a24da045c64b19523c72041c0030699019610a800480bb15742ab81b8800b020c002890900ba299c1868a6d060a28542de83f514d501760418005061a0c2c5368f6d133d00160418065020e001402e830d1705017604180af000a017436c872500ca041c086866b004204f425b405d8cd605840624005800a017405785510312020c005806502fa049c010808b1ff20ff4054405d8106019408381af061627d2002c083015e002c0328107021a05f409390d50db21bd40d78749032e15c405980c3000a0f2c1a3805d02a606241c2800c82a7030c1bc866f072e08ac114815306521324309818680bb02cc1e58347000a19bc010861104fe0ca402e90f504ea0b4a0d7c19100c9049e15182b905820b140938922832f043433590d50e921b642b9872516de2dc476c896e8323066401083028313020c032810716be258c162849f1ff1)))) (q (q (ReplayFast.packedGroup 6 0x74c0cd82db013e01dc1a5808d156502f600d808700fe037413380c5011a3cec2cc8133017903160ed8219219d02f61de858280ff00d433c80870ac2157c81182870aca0a7c2cc85fd0649018e06e8234806b037411a8267006a032c143902a806b02f401a801b00fe021c1fe82a300c6018413c406387fa0a8c0e6872e806b099c18e8063018a00d42f08255017a099c2c6807f01da018468d8e2f1dfa0d9c1e240ed80c600d406e829d053e291203fc063017a099c2b0827702b601fc81640c585460a1c17e8415053e1cba031c0bd0b32166c06e808700f603b407984151dee346403080c500c503ce2cc859b0502049c29940ed8bfa021c21940bd81ba021c03d8267019640ac03d845305463f6405e8f3a819705dc06540e9974a075c17540dd81de032e1338246818f084c68f40c58ac20bea05bcf45076a038a05ac50104de1652021c04305c5027e811814d07260cc42614091846a28fc534809114ee02dc04f40918122027e18589a48123024400c80b4812312b404f806108d611b452e8a7f0122269204fc09f050502de7b680b5861a29fa048c28314ee00640cc848f1e16032c0ad8a3f00b603a4784823e811b0d54025807b0f51012e1ae8355085602d41aa87a9012a0d746558091016e023404886771f1a1ea41aa82871d4601c40a08cab099e02d404a80c9018e03cc7a2810b01c60b1458780ed018a012a046c0b506aa1ea41438095003e02341ac8cab1d4603741ce40f3865606c42ed830081bb11cc81280ba818b02d41aa87a9050e3a8c04a80c901ee02440bf867702e23e34050808d03623d1417340b7876a18cc1a780b6811b1ea405a83b908fa0d5404a82e1076a03241ae86ad012205fc0468447016f2e8405540b58f52006c1ae4095a07208aa048c35d06aa10ba043c00d053901be0f18174801b003400f8fc9010e0084048837100de0ebc05a8095090a18742e2409583220542037c0910c7e008403781ff012a3e3421640918042024205ac02102510256006806f0042007c0ff84fd027d024600680ef03222abc17885c4801b024400e866f010e156c00f843b001a0b94166822a812301bc010809103fd021e00f802106ee058c27e82e50ad6161c0558086812318bc043c2b5085901be03786250c5e18ac01080ef003e02441ba82dd012a03ec17c8086812b00742ad800d05120b6a048c06f0c5e0ad45f8406f89fa007c00e806f1f920a3418c85c280df007c159406586da006c1b8406180de02447b6809514ce115c532806500c1025603780911eda11a4021890d147a05d40a28a6e812301bc092809508a6024204ac39701fa0254095847500c90256037819908a607ea037c39700de094c4cf847b14d901be0378477061628da037c09508a6268c05a90a70b7a01f4475806f133e40cc4cd40b5933e05d447589a1028a266204ac39709c1024e08b816c81233f8411a40318cde00c2042c1e3028502063248080806b09d401a40818c82021202ec0f918d901360988348809736a40f18ddc8047012c7c5401b8046006c02684fd1d0a01ec00f901b012a024a026c62f056a01ea00dc02300360084214804d04b60202026c24b00da19e42cc82808047008c00d822b016a01ec07780c7009a089a011c023003e007400d84fd00f60dac079816b070217cc04084fd0a9215b48458539225a09a40484023803e007400d84fd0ac2156403d859b0b320dac14080dd087e0edc21a401b8446008c02e8625003602ac05b4093851a15ac7e4852080bb008c11184fd00ba14e42b3801f003601ea02ec3b302f9008e0278073000e246c011822301ee069c317809305c60e5c12a80950b1a007c2cd855900f60a741b2843706aa1784281805d1c6203dc02780730046001c48d862f034e024c1cb82e304aa088c04a858d003e01ec14e859b06ca15641aa85e1086e140c02e85f11c290176127805d1ff90256317828d05ca031202ec1e30be2009200dc0212236246c14783d3053a0d540ad81010036017409680950406093c0a4814b03c634b204ac3d3012a1f6a00dc22309fa0ecc00d853902de040a04ac15b012a01741e782030482052469641018042446c14e84fd072e09a429c88e504ba05e42b6401b851e008414e83d304f616a402780730046446c48d81a709fa0e5c00d83b30a7244ac2b385030b1a0f4c127827b0b520d543ed85f10bc2170a05bc62b0c5e02da040c1810c5618bc04080b7824201ea040c1810c4a0204315862f09fa008414e83d3070202dc2dc83eb0aae05e40808269073502de00e84fd1d5217240ae83a3016e16a42c0904e830300742f98183064d05f600e84fd03a615b41ad824c82f70a04895417582ea29e40bd89a71eda07e20bac175134e05ee1858a4082eb29040ba830d150105d6256801908460e2a030c061046905ce48789110a322412071c94502e625140ba8f6d12ce00640bd80e31ff225120bdc04300ba0c2c4a241798ce208ac200836b043a01020bac30b00b905ce186896c82db0a142d0416b8b320b5c28b84ba8123238c52d8a61012229640ca860503b102be05781678d5606b20b2cead07de36ea061c4f30185058631782b482a723e415d89d2806316ec238402f806200dc0178d78806300c470a4151876612ac1da414d800e003c25281ee827f17cc2fc83d480cb0194115408986e6) (q (ReplayFast.packedGroup 6 0x6c77040499b2a005c69f8d4f044a012435d8096805300a400b8d3f002235e40278d9500aa01445e580791a6200241438d6d03c60994016c755005901560278d95002e34fc008811302e5013e05e80228053005c69f802902260072014c01b0047005c082401d9af202346ca8d83002e34fc27d802f002232f403b80470052055c12a83970aa20e8c6cb4017802e0d5402c8f9a802f35e46ca84f3002206ec56090891a62095400489c70059004600b81bb0021005e6988011002e32f408c84cd1ad9005e1e98011802235e469f802f09f6021c6b682cb058606cc35b86e7003a3644011804f18220e5c0308d9300aa006c6cb8f4500da005c04e406d807204f202acd79002234fc27d802f010e35b416582c303661adc373804f182201846c986b10d8e0adc65e81191a6240546c780d31ac63094082404f9f3635e40118335002234fc27d802f010e35b416582c303661adc373801d1b2202345e5806c804735e40088d3f09f600bc0438d6d05960b0c0d986b70dce00746c8849109ca0d540308d93009e01540118d30809f35e40088d3f09f600bc0438d6d05960b0c0d986b70dce3e6c248401d884a10742484011803a0a1c00e83d31ada35e404c8d911b2a007469f81e3009e01546988039002201ca02ac01b04ca0cf42a38f4506aa015403d404f9af200440398009007234c41f4802d84ae363a008c02f1a7e3654008804f00a20234016825504ca4024698406d86d636546bc8d3100da0fc41f485f91b26363c89381ed05b901a61aa8059a122023200ec0991b2232f405180b31ada04646988d95197a34fc6b68d7904c201a400e8d9307ca019200ecd951af23e6c65e8d3f1ada07841308bc90d661a041ed858d005644046a7844d1b0601647fe850300fe0e5c00e81631e8a05d42f985f906a60cb41e183c1086e02ac252808a8167021c051ccbd099a35b408c81bb1a61026604c8d6d050e32f408d8d31036a021a04cc11d1a6206ec08f8cbd023a34c46bc802f1a7e00e41478d951a9e0d84061910107c2095483e8d8e811f35b4043c0350209020e6ca80818226078c1438d6c80cb40546c740418082019404a4041808201941b6801f0102010600d804100ca023203bcd83197a36541be8192808300d403b8041011e3652020c035008205dc03ec207010d01de01a81ff07fa01941b8801f018e01dc2b0873880ef291c051801d148a018404c87391466060c0ba8667018204e4867406580fa00d4032807706d63e9c020407d806a01dc4ab80830081000e001807c80ef019400d8077174600d402040778b360d1c2bf801d02f601da041c01b00cb020c03280350166074c05c835300a207fa05cc4fd01060194059856d0a7201da059c599026501b66088361085e3642032c59b0b320a042ac80b3006a010400e806506d614ac2b0806c816701942cd85590abe007428a813b0b4a0cba041c01f010300d40d0402d980e00b202fc41504d901563a88397195632a45d5801f0122012c01e8d2b0155013627b84f31e01010e1558d1e807f007c892403d8a3214740ba400b8c5e0c5a001cbcb01662f2c11a803d000601042e6822b001610b40e48581074a0b7c14584fd035500f6001822b046a10b401a828a8017000c2158bcb21a208d406a822b000601047d3800b009a00f401f842d00860a2a005cbcb21a208d411582150016000c02f842c80072f2c11582150016020418d800301620ec4110823505b60102001c19b00aa033400182c9010208141158f6d1796032c083848b0972120411a8123017200d417780db00823dbc89782a1052603a2040c19b00aa000c1028bcb0106020417f84d11cc608d481180de80ab066c09a814f026e0154065c1070195015611580551f020eac0fe84db1f89032e7f88234814f029c65e40a9999637740f38dba811f35b40f38cbc810f018c735406f85160b6a031ce8303ce33d2018d0fb21ea33a40ee8d1c804f009c70a8031041e3b32018cecb006a3a6401885e71d8e006c01a8e99010e39cc04780a90d621a5411582150436018a018c0311d96009c70a803500de3a62054cecb004e385401a8e9903c6039c01781b2811f009c1308e1480633b2c0138e15006a3a640f180871ce6039c2f0808f0062189417285a509fa163422e802f0a06148c39a86b901c206ca047c65107561664193808f09fa0ecc317901a8063021c739853b01de06a401880ff0a52036a018c0871ce614ec01a81a909fa00c405580a8810f009c1008e14804f35e476582131d9a2fa468586ed09fe03b474c80cb01d606ec6e28087043e009c06780f11d2203440728ec4804f0b9434d8685004e3af406e862b05ba081c739811108b903765ee80dc81db03b46bc40eb9af203ac076c035048503ae6bc83d3008205dc06ec2071ce5032e13181bb1b89031e046837111c1029e01a80cb014e031a065c035050e059a062c01f16aa257c59f8b51037e2d6205ec00d046900a61af8028815314ec2958bdc813f00e41fd8072801f0d8c05482c302a5001e007800700e5024e13a82da8113196c68f40879a1604646e2407f83c203aa031cecb1ca20714685403580c6032c043807f012600d2043c087085e027c05e807f006a3db47f080870cf230b40e982670336006c2fb82d1059e022403b834b0219027e05e807f006a3db40438679185a) (ReplayFast.packedGroup 5 0x3c8c0108e85003e0a34895400f8022003c010801d00460cfc0148ba304b100a6016802100b605d420a8003046614641b486d10841008e02d808d2072000c1248258803b008401d820d0a5a19448984011801e008400f822b0e6e40e4758820d0b9a096402f400f801e007c0048737002200a408a400f804200b402d8295011a101c00180c50a36143475840038006003c016801d001a347c0118d01054a1cdc2a785bd0561008e001800f003a003468f8027005a0b4c12a82750046337200ec003001e029c00e40238aa2090200ec003001e1c2c6804011803e002400e80ef1cc1003e00f802100120a1c06b8be90e1601d2001c003001e0a1c01080c901ae2fa408a80f702fe09c426983f70d99003e00780231a3d003e0778cf5040e0042001c00310ce035a001c00315820702001c0270006003c5608035015d003e68e8ce91a02003c66e8217006e09842f09100801f340400f81bb001e332a001c02704fa02fc01580031cb6011403386830d2a071c0e18503098a085469e802f1d62010471881bb0a022abc00a830f175632441bd80ac805f00b401a85511e01000e015827d017e13cc01780390002019c72a800300922b046f84049806a083c72e40039c9604640ff80031b6100e634586850dd21acc19c80391c96012411d8df08093392c00f81bb1b62003e00490d1002a051c050800e808309847964039805a00d42a88e5c805f316c304402d81ae007c04884cd005a03bc5f4807d001100b600f8091045613341e98031043609c2014c029012601d2014c03501de13fc73040178456010400b802904ea01ba014c017008200442c0806b05161c0c0148177005a082c7358b1307a60bb4031810e805b005c014817700821604035828b0e063acc58983d305da126c0874029802e140406c40238426004200ec2111d65005e02081048023002402080228013002400b8011003a3b8464880b6803b002400b84fd048e2f744dc862f0919002600b808f003a34c40048d911af200a46c18357002e34fc70f81e31b29007601c8d790052360c00b8d3f09f600bc008802d197a365424e801c8073005c69f8113005b00240148d83042a0a3c6c880171a9e08946bc83570dde0fcc0324029801200a40ff80291ada00246c880171a7e35e40288d95010a34c401c8072805300d40114009802e021c01480491ada17840048cbd002e34fc7cd8261002e34fc0f08d7909f600bc00880a50366353c35a819f0b99002600b8d3f002235e41b58051179601e46988287001235b413280830059012601485e11b06085400b8d3f1b2a0234024821b010235e400b8d3f09f600bc0088767197a))) (q (q (ReplayFast.packedGroup 4 0x13427b8591001a1d1c3928013003218bc47882b512ba19a40c5831f096d004e006800512c206ec00a831511e100060098007000201c404d40138002035c0038005006205dc03180110a1a0034104849a802316f4560400f8aa200b2000c001000e00643a140018006009c05f80010d0e1a7400783970056035c00f81090ad600440dd8dde8023035c0038263016a3a540f280ce801f02fc7018002801700140444007801603bc003400b800a340401680bf1d66152c00580271c96077c758400b82ee001e735801f040e0022002c287000a035c43385bf02290016010805b001e0014005800700061434008400b803e004a003c069000a00b4007801d007a057a002c00f000a09ac2458006800b006c010801f013e002c28680051d6204b40aa400b80160254106810480370084025805106a2003c7f48434802705842b5400780360ee2002c22b042a0084007850d000e122c04f8005002603bc5f4801b02ca0092009c01305c2134c08a8d56803b006c01f40118042007c6b58b3701c62ce40e783cd004214340078f6d003a43ca005c00f003e006c0058fc90021007602b862f1ad5003e00780210645003e007802100b6007c00c801d0a1a02440ba808d067e0c240c2841e803b0084286808d003a083417a401d811a08340ea40118456) (ReplayFast.packedGroup 3 0xc40bb8cf5001a00141048d1e801b007c008800d09fe00240028fd121a22abc02e82a702d100467f4800503fe0044216400980123fa4002829f06aa0044218400980020d5400a804b0012004c2c14015805a00142094013800a066412f8aaf00650026013801f1f92004c109800880030014000822b016216ac04d4013800a010a000c001000e00b40028019002600540ff822b12060ff428e801b1fd206144a780f50cd218e42b989471e460e0c1bc812f1299006e0008013004e038c19a8948802b004c003801911dd004e003801900020d54002830b060a23b42de842f053d000606b8027000e00b4002800109e6)) (q (ReplayFast.packedGroup 2 0x426680d68003035c0008007003e000c0dd80090ad6001400540098376000c0008007003e02ec004800b093218bc29c82688013001c001800f017500161ce82c502b1000e006801100120e5c0008027000e001405f804d000604640dd80a9190a34f40238db11ba2145402985ab0b05000e00280090006) (ReplayFast.packedGroup 0 0x17046a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24327 : (runProg 6 (evenMask 217) (s24327,get4 s24327 0) p24327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h22 h30 h40 h70 h76 h84 h86 h88 h94 h96 h98 h104 h106 h107 h116 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4326 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u30 (R u22 Z1081 22) 30),Z5190,(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,⟨Z2244,(R Z6158 u116 116),Z2244,Z2244⟩,⟨(R Z3122 u116 116),(R Z7199 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u1 Z201 1),Z4590,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1349,(R Z5312 u84 84),Z1349,Z1349⟩,⟨Z2378,(R (R Z6574 u40 40) u104 104),Z2378,Z2378⟩,⟨Z3320,(R (R Z7470 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4925 u76 76) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u30 (R u22 Z1509 22) 30),(R Z5694 u107 107),(R u30 (R u22 Z1509 22) 30),(R u30 (R u22 Z1509 22) 30)⟩,⟨(R u122 (R u113 Z2576 113) 122),(R (R Z6822 u40 40) u104 104),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3682,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5044 u76 76) u107 107),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1896,(R Z5848 u106 106),Z1896,Z1896⟩,⟨(R u127 Z2841 127),(R (R Z6999 u70 70) u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4026 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4434,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1161 88),(R (R Z5240 u84 84) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2260,Z6214,Z2260,Z2260⟩,⟨Z3177,(R (R Z7258 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z308 15),Z4640,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,(R Z5532 u96 96),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3432,(R Z7650 u98 98),Z3432,Z3432⟩⟩,⟨⟨Z587,(R Z4970 u76 76),Z587,Z587⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5736 u96 96) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2668,Z6869,Z2668,Z2668⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5067 u84 84) u107 107),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1934,Z5968,Z1934,Z1934⟩,⟨(R u49 Z2932 49),(R Z7029 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4088 u76 76)⟩⟩,⟨⟨⟨Z88,Z4498,Z88,Z88⟩,⟨Z1260,(R (R Z5266 u84 84) u96 96),Z1260,Z1260⟩,⟨Z2329,(R Z6310 u98 98),Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R Z7290 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4708,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1409,Z5564,Z1409,Z1409⟩,⟨(R Z2504 u104 104),(R (R Z6728 u70 70) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3536,(R (R (R Z7741 u40 40) u98 98) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z659 79),(R Z5000 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1770,(R (R Z5768 u106 106) u107 107),Z1770,Z1770⟩,⟨(R u113 Z2743 113),(R Z6911 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3828⟩,⟨⟨Z922,(R Z5127 u96 96),Z922,Z922⟩,⟨Z2015,Z6014,Z2015,Z2015⟩,⟨(R u122 Z3009 122),(R Z7115 u116 116),(R u122 Z3009 122),(R u122 Z3009 122)⟩,Z4150⟩⟩,⟨⟨⟨Z159,(R Z4540 u96 96),Z159,Z159⟩,⟨(R u30 Z1299 30),(R Z5284 u84 84),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2355,(R (R Z6468 u40 40) u104 104),Z2355,Z2355⟩,⟨(R u63 Z3268 63),Z7390,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4774 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1453 30),Z5608,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u113 Z2533 113),Z6760,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3633,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z728 15),(R Z5020 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1832,(R Z5800 u106 106),Z1832,Z1832⟩,⟨Z2793,(R (R Z6961 u70 70) u98 98),Z2793,Z2793⟩,Z3878⟩,⟨⟨Z984,Z5157,Z984,Z984⟩,⟨Z2138,(R (R (R Z6076 u40 40) u70 70) u104 104),Z2138,Z2138⟩,⟨Z3071,Z7158,Z3071,Z3071⟩,(R Z4208 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4356,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 (R u22 Z1085 22) 30),(R Z5213 u84 84),(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,⟨Z2248,Z6184,Z2248,Z2248⟩,⟨(R u63 Z3139 63),(R (R Z7231 u40 40) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4600 u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1370,(R (R Z5457 u96 96) u106 106),Z1370,Z1370⟩,⟨Z2388,Z6584,Z2388,Z2388⟩,⟨Z3357,Z7479,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u30 Z1513 30),(R Z5714 u96 96),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u49 Z2598 49),(R Z6839 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3716⟩,⟨⟨(R u15 Z761 15),(R Z5052 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1906,(R Z5852 u106 106),Z1906,Z1906⟩,⟨(R u127 Z2850 127),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4456,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1218 88),(R (R Z5247 u84 84) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2285,Z6226,Z2285,Z2285⟩,⟨Z3211,Z7267,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z318 15),(R Z4656 u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1397,(R Z5541 u96 96),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6662 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3452,Z7663,Z3452,Z3452⟩⟩,⟨⟨Z591,(R Z4977 u76 76),Z591,Z591⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5748 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2672,(R Z6878 u116 116),Z2672,Z2672⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5072 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1944,Z5984,Z1944,Z1944⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z7046 u40 40) u104 104),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,(R (R Z4100 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4514 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1268,(R (R Z5270 u84 84) u106 106),Z1268,Z1268⟩,⟨Z2342,Z6404,Z2342,Z2342⟩,⟨(R u127 Z3253 127),(R Z7333 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4720,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1413,(R Z5573 u107 107),Z1413,Z1413⟩,⟨(R u49 Z2515 49),(R Z6738 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3561,(R (R (R Z7750 u40 40) u98 98) u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u30 Z690 30),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1798,(R Z5773 u106 106),Z1798,Z1798⟩,⟨Z2753,(R Z6917 u70 70),Z2753,Z2753⟩,Z3832⟩,⟨⟨Z961,Z5137,Z961,Z961⟩,⟨(R Z2027 u104 104),(R Z6034 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u122 (R Z3015 u106 106) 122),(R Z7132 u98 98),(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨Z165,(R Z4550 u96 96),Z165,Z165⟩,⟨Z1316,(R (R Z5295 u84 84) u106 106),Z1316,Z1316⟩,⟨Z2359,Z6476,Z2359,Z2359⟩,⟨(R u63 Z3272 63),Z7425,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z459,Z4859,Z459,Z459⟩,⟨Z1492,(R Z5653 u96 96),Z1492,Z1492⟩,⟨(R u113 Z2537 113),(R (R Z6772 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3641,(R (R Z7799 u40 40) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z743 79),(R Z5026 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1843 u40 40),Z5807,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2802 u86 86),(R Z6973 u70 70),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3885⟩,⟨⟨(R Z996 u24 24),Z5161,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2145,(R (R Z6090 u70 70) u116 116),Z2145,Z2145⟩,⟨(R Z3092 u58 58),Z7163,(R Z3092 u58 58),(R Z3092 u58 58)⟩,(R Z4218 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4378 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1095 22),(R Z5225 u84 84),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2252,(R Z6196 u98 98),Z2252,Z2252⟩,⟨(R u127 Z3153 127),(R Z7248 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z244 u70 70),Z4610,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1377,(R Z5510 u96 96),Z1377,Z1377⟩,⟨(R Z2395 u106 106),(R (R Z6602 u40 40) u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3380,(R (R (R Z7590 u40 40) u98 98) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4935 u76 76) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u30 (R u22 Z1517 22) 30),(R Z5722 u96 96),(R u30 (R u22 Z1517 22) 30),(R u30 (R u22 Z1517 22) 30)⟩,⟨(R u113 Z2634 113),(R Z6844 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3729⟩,⟨⟨(R u15 Z765 15),(R Z5056 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1920,Z5869,Z1920,Z1920⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7017 u40 40) u70 70) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,(R (R Z4056 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4476,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5257 u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6256 u98 98),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R Z3227 u94 94),(R (R (R Z7275 u40 40) u104 104) u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4672 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1401,Z5547,Z1401,Z1401⟩,⟨(R Z2476 u40 40),(R Z6713 u70 70),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3488,(R (R (R Z7670 u40 40) u104 104) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4984 u76 76) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5754 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R (R (R Z6894 u40 40) u70 70) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3794⟩,⟨⟨(R u22 Z877 22),(R Z5104 u96 96),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5996,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u113 Z2956 113),(R (R Z7061 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4522 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1286,(R Z5275 u84 84),Z1286,Z1286⟩,⟨Z2347,Z6428,Z2347,Z2347⟩,⟨(R u127 Z3257 127),(R (R (R Z7355 u40 40) u98 98) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4740 u76 76) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1424,Z5589,Z1424,Z1424⟩,⟨(R u113 Z2525 113),(R Z6745 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3613,(R Z7755 u98 98),Z3613,Z3613⟩⟩,⟨⟨Z710,(R (R Z5009 u76 76) u96 96),Z710,Z710⟩,⟨(R Z1815 u107 107),Z5784,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u22 Z2769 22),(R Z6927 u70 70),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3861⟩,⟨⟨(R Z967 u84 84),(R Z5144 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2107,(R Z6044 u70 70),Z2107,Z2107⟩,⟨(R u63 Z3024 63),(R (R Z7138 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4180⟩⟩,⟨⟨⟨Z180,(R Z4564 u106 106),Z180,Z180⟩,⟨(R u122 Z1324 122),(R (R Z5301 u84 84) u107 107),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2363,(R Z6536 u98 98),Z2363,Z2363⟩,⟨(R u127 Z3292 127),Z7432,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z480,(R Z4911 u76 76),Z480,Z480⟩,⟨(R Z1497 u94 94),(R Z5659 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2542 49),Z6781,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3654,Z7810,Z3654,Z3654⟩⟩,⟨⟨(R u79 Z747 79),(R Z5034 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5819 u106 106),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2806,(R Z6978 u70 70),Z2806,Z2806⟩,(R Z3984 u84 84)⟩,⟨⟨Z1063,(R (R Z5172 u106 106) u107 107),Z1063,Z1063⟩,⟨Z2154,Z6102,Z2154,Z2154⟩,⟨(R Z3097 u58 58),(R (R Z7181 u40 40) u104 104),(R Z3097 u58 58),(R Z3097 u58 58)⟩,(R Z4236 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4408,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1154 u24 24),(R Z5234 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2256,(R (R Z6206 u40 40) u104 104),Z2256,Z2256⟩,⟨(R u127 Z3164 127),(R Z7252 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u22 Z263 22),Z4620,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1388,(R Z5521 u96 96),Z1388,Z1388⟩,⟨(R Z2399 u106 106),(R (R Z6634 u40 40) u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3399,(R (R (R Z7645 u40 40) u98 98) u104 104),Z3399,Z3399⟩⟩,⟨⟨Z579,(R Z4966 u76 76),Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5730 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2664,(R (R Z6864 u40 40) u104 104),Z2664,Z2664⟩,Z3739⟩,⟨⟨(R u79 Z786 79),(R (R Z5062 u84 84) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1929,(R Z5956 u70 70),Z1929,Z1929⟩,⟨(R u88 Z2889 88),(R Z7023 u70 70),(R u88 Z2889 88),(R u88 Z2889 88)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4484,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1251,(R (R (R Z5262 u84 84) u96 96) u107 107),Z1251,Z1251⟩,⟨Z2318,Z6276,Z2318,Z2318⟩,⟨(R u63 Z3238 63),Z7283,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4688 u107 107),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1405,Z5554,Z1405,Z1405⟩,⟨Z2492,(R Z6719 u70 70),Z2492,Z2492⟩,⟨Z3496,Z7680,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z648 79),(R Z4989 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1735,Z5759,Z1735,Z1735⟩,⟨(R u113 Z2732 113),(R Z6905 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3813⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5115,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R (R Z1976 u70 70) u98 98) u104 104),Z6006,(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R (R Z1976 u70 70) u98 98) u104 104)⟩,⟨(R u122 Z2998 122),Z7102,(R u122 Z2998 122),(R u122 Z2998 122)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4532 u96 96) u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1291,(R Z5280 u84 84),Z1291,Z1291⟩,⟨Z2351,(R Z6456 u98 98),Z2351,Z2351⟩,⟨(R u127 Z3261 127),(R (R Z7378 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4758,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5604 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2529 113),(R Z6754 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3618,(R Z7761 u98 98),Z3618,Z3618⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z5014 u76 76) u106 106),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1821,Z5788,Z1821,Z1821⟩,⟨Z2782,(R (R Z6936 u70 70) u98 98),Z2782,Z2782⟩,Z3866⟩,⟨⟨Z974,(R Z5150 u106 106),Z974,Z974⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R Z6062 u70 70) u98 98),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u127 Z3049 127),(R (R Z7152 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4200 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4580,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u122 Z1334 122),(R Z5308 u84 84),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2367,(R Z6552 u98 98),Z2367,Z2367⟩,⟨(R u127 Z3298 127),(R Z7451 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z491,(R Z4919 u76 76),Z491,Z491⟩,⟨(R u30 Z1503 30),Z5668,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 Z2548 49),(R Z6790 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3671,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3671,Z3671⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5039 u76 76) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R (R Z5842 u106 106) u107 107),Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R (R (R (R Z6994 u40 40) u70 70) u98 98) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4012⟩,⟨⟨(R Z1071 u86 86),(R Z5177 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2212,(R Z6130 u98 98),Z2212,Z2212⟩,⟨(R u122 Z3109 122),Z7190,(R u122 Z3109 122),(R u122 Z3109 122)⟩,(R Z4248 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4328 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1082 22),(R Z5210 u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2245,Z6172,Z2245,Z2245⟩,⟨Z3124,Z7222,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z213 1),(R Z4594 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1364,Z5429,Z1364,Z1364⟩,⟨Z2382,(R (R Z6576 u40 40) u104 104),Z2382,Z2382⟩,⟨Z3351,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4926 u76 76) u84 84) u96 96),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u30 Z1510 30),Z5707,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2594,Z6824,Z2594,Z2594⟩,⟨Z3686,Z7833,Z3686,Z3686⟩⟩,⟨⟨Z758,(R (R Z5045 u76 76) u107 107),Z758,Z758⟩,⟨Z1899,(R Z5849 u106 106),Z1899,Z1899⟩,⟨(R u127 Z2846 127),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4030⟩⟩,⟨⟨⟨Z35,(R Z4444 u106 106),Z35,Z35⟩,⟨(R u88 Z1162 88),(R Z5243 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2261,Z6216,Z2261,Z2261⟩,⟨(R Z3198 u58 58),(R Z7262 u116 116),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z309 15),Z4644,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,(R Z5533 u96 96),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3434,(R (R Z7653 u40 40) u104 104),Z3434,Z3434⟩⟩,⟨⟨Z588,(R (R Z4972 u76 76) u106 106),Z588,Z588⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5737 u96 96) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2669,Z6870,Z2669,Z2669⟩,Z3761⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5069 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1941,Z5970,Z1941,Z1941⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R Z7034 u70 70) u116 116),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4500,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1262,(R (R Z5267 u84 84) u96 96),Z1262,Z1262⟩,⟨Z2330,Z6314,Z2330,Z2330⟩,⟨(R u127 Z3250 127),Z7298,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4712,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1410,(R (R Z5566 u106 106) u107 107),Z1410,Z1410⟩,⟨(R Z2505 u104 104),(R Z6729 u70 70),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3539,(R Z7743 u98 98),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5002 u76 76) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1788,(R Z5770 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2744 113),(R Z6912 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3829⟩,⟨⟨Z938,Z5128,Z938,Z938⟩,⟨Z2016,(R Z6018 u116 116),Z2016,Z2016⟩,⟨(R u122 (R Z3012 u106 106) 122),Z7116,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩,Z4152⟩⟩,⟨⟨⟨Z160,(R Z4542 u96 96),Z160,Z160⟩,⟨(R u30 Z1300 30),(R (R (R Z5292 u84 84) u106 106) u107 107),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2356,Z6470,Z2356,Z2356⟩,⟨(R u63 Z3269 63),(R Z7392 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4775 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1465,(R Z5610 u106 106),Z1465,Z1465⟩,⟨(R u113 Z2534 113),(R Z6761 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3635,(R (R Z7780 u40 40) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5022 u76 76) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1833,(R Z5801 u106 106),Z1833,Z1833⟩,⟨Z2796,(R (R (R Z6964 u40 40) u70 70) u104 104),Z2796,Z2796⟩,Z3880⟩,⟨⟨Z985,(R Z5158 u106 106),Z985,Z985⟩,⟨Z2140,(R Z6080 u70 70),Z2140,Z2140⟩,⟨Z3088,Z7159,Z3088,Z3088⟩,(R (R Z4210 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4360,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1086 22),(R Z5222 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2249,Z6186,Z2249,Z2249⟩,⟨(R u63 Z3140 63),Z7233,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4602,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1371,Z5464,Z1371,Z1371⟩,⟨Z2389,Z6586,Z2389,Z2389⟩,⟨Z3359,(R Z7480 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4931 u76 76) u84 84) u107 107),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u30 (R u22 Z1514 22) 30),(R Z5715 u96 96),(R u30 (R u22 Z1514 22) 30),(R u30 (R u22 Z1514 22) 30)⟩,⟨(R u49 Z2610 49),(R (R (R Z6841 u40 40) u98 98) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3718⟩,⟨⟨(R u15 Z762 15),(R Z5053 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1912,(R Z5857 u107 107),Z1912,Z1912⟩,⟨(R u127 Z2852 127),(R Z7011 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4460,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5248 u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6228,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u122 Z3214 122),Z7270,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4660 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1398,Z5542,Z1398,Z1398⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6678 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3460,Z7665,Z3460,Z3460⟩⟩,⟨⟨Z618,(R (R Z4980 u76 76) u96 96),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5750 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2673,(R Z6881 u116 116),Z2673,Z2673⟩,Z3765⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5095 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1948 u40 40),(R Z5990 u98 98),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2952 113),Z7047,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4516 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1282,(R Z5272 u84 84),Z1282,Z1282⟩,⟨Z2343,(R Z6410 u98 98),Z2343,Z2343⟩,⟨(R u127 Z3254 127),(R (R Z7336 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4724,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1414,Z5577,Z1414,Z1414⟩,⟨(R u49 Z2516 49),(R (R Z6741 u40 40) u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3572,(R (R (R (R Z7751 u40 40) u98 98) u104 104) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u30 Z691 30),(R (R (R Z5006 u76 76) u96 96) u107 107),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1812 u107 107),(R Z5775 u107 107),(R Z1812 u107 107),(R Z1812 u107 107)⟩,⟨(R u22 Z2766 22),(R (R Z6922 u70 70) u98 98),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3854⟩,⟨⟨(R Z964 u84 84),(R Z5138 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2028 u104 104),(R Z6036 u70 70),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u122 (R Z3016 u106 106) 122),(R Z7133 u98 98),(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩,(R Z4168 u107 107)⟩⟩,⟨⟨⟨Z166,(R Z4552 u96 96),Z166,Z166⟩,⟨Z1317,(R (R Z5296 u84 84) u106 106),Z1317,Z1317⟩,⟨Z2360,Z6478,Z2360,Z2360⟩,⟨(R u63 Z3273 63),(R (R Z7427 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z471,(R (R Z4904 u76 76) u84 84),Z471,Z471⟩,⟨(R Z1494 u94 94),(R Z5654 u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2538 113),Z6774,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3642,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z744 79),(R Z5027 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1853,Z5810,Z1853,Z1853⟩,⟨(R Z2803 u86 86),(R Z6974 u70 70),(R Z2803 u86 86),(R Z2803 u86 86)⟩,(R Z3976 u76 76)⟩,⟨⟨Z1023,Z5162,Z1023,Z1023⟩,⟨Z2147,(R (R Z6092 u70 70) u116 116),Z2147,Z2147⟩,⟨(R Z3094 u58 58),Z7165,(R Z3094 u58 58),(R Z3094 u58 58)⟩,(R Z4224 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u30 (R u22 Z1096 22) 30),(R Z5226 u84 84),(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,⟨Z2253,Z6198,Z2253,Z2253⟩,⟨(R u127 Z3154 127),(R Z7249 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z251,Z4614,Z251,Z251⟩,⟨Z1381,Z5511,Z1381,Z1381⟩,⟨(R Z2396 u106 106),(R (R Z6604 u40 40) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3392,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z4936 u76 76) u84 84),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u30 (R u22 Z1518 22) 30),(R Z5723 u96 96),(R u30 (R u22 Z1518 22) 30),(R u30 (R u22 Z1518 22) 30)⟩,⟨(R u113 Z2635 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3733⟩,⟨⟨(R u15 Z766 15),(R Z5059 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1922,Z5872,Z1922,Z1922⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7018 u40 40) u70 70) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4478,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5258 u84 84) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6266 u40 40) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u63 Z3232 63),(R (R Z7276 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4676 u107 107),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1402,Z5550,Z1402,Z1402⟩,⟨Z2477,(R Z6714 u70 70),Z2477,Z2477⟩,⟨Z3489,(R (R Z7671 u40 40) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4985 u76 76) u107 107),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5755 u107 107),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2724,(R Z6896 u70 70),Z2724,Z2724⟩,Z3799⟩,⟨⟨Z888,(R Z5108 u106 106),Z888,Z888⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z5998,(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R u113 Z2958 113),Z7062,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4524 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1287,(R Z5276 u84 84),Z1287,Z1287⟩,⟨Z2348,Z6442,Z2348,Z2348⟩,⟨(R u127 Z3258 127),(R Z7358 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4742 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5598 u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2526 113),Z6746,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3614,(R Z7757 u98 98),Z3614,Z3614⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5010 u76 76) u96 96),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1817 u107 107),Z5785,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u22 Z2773 22),(R (R Z6929 u70 70) u116 116),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3862⟩,⟨⟨Z969,(R Z5146 u96 96),Z969,Z969⟩,⟨Z2108,(R Z6052 u70 70),Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R (R Z7145 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4184⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4568 u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1328,(R (R Z5302 u84 84) u107 107),Z1328,Z1328⟩,⟨Z2364,(R (R (R Z6542 u40 40) u98 98) u104 104),Z2364,Z2364⟩,⟨(R u127 Z3293 127),(R (R (R Z7446 u40 40) u98 98) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z481,(R Z4912 u76 76),Z481,Z481⟩,⟨Z1499,(R Z5661 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z6784,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3656,(R (R Z7818 u40 40) u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5036 u76 76) u106 106) u107 107),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z5839 u106 106) u107 107),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u63 Z2814 63),(R (R Z6979 u70 70) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4002⟩,⟨⟨Z1064,(R Z5173 u106 106),Z1064,Z1064⟩,⟨Z2191,Z6104,Z2191,Z2191⟩,⟨(R u122 Z3100 122),Z7183,(R u122 Z3100 122),(R u122 Z3100 122)⟩,(R Z4240 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4414,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1156 88),(R (R Z5236 u84 84) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2257,(R (R Z6208 u40 40) u104 104),Z2257,Z2257⟩,⟨(R u127 Z3165 127),(R Z7253 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4624 u106 106),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1389,Z5522,Z1389,Z1389⟩,⟨(R Z2400 u106 106),(R (R Z6636 u40 40) u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3413,(R Z7647 u98 98),Z3413,Z3413⟩⟩,⟨⟨Z580,(R Z4967 u76 76),Z580,Z580⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5732 u96 96) u106 106) u107 107),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,(R (R Z6865 u40 40) u104 104),Z2665,Z2665⟩,Z3756⟩,⟨⟨(R u79 Z788 79),(R Z5063 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1930,Z5958,Z1930,Z1930⟩,⟨(R u88 Z2900 88),(R (R Z7024 u70 70) u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,(R (R Z4080 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4488 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,(R (R Z5263 u84 84) u96 96),Z1254,Z1254⟩,⟨Z2319,Z6280,Z2319,Z2319⟩,⟨(R u63 Z3241 63),(R Z7284 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4696,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1406,Z5555,Z1406,Z1406⟩,⟨(R Z2501 u104 104),(R Z6722 u70 70),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3498,(R Z7685 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z656 79),(R Z4990 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1736,Z5760,Z1736,Z1736⟩,⟨(R u113 Z2733 113),(R (R Z6907 u70 70) u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3823⟩,⟨⟨(R Z914 u84 84),(R Z5116 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1977,Z6008,Z1977,Z1977⟩,⟨(R u122 Z3002 122),(R (R Z7111 u40 40) u104 104),(R u122 Z3002 122),(R u122 Z3002 122)⟩,Z4144⟩⟩,⟨⟨⟨Z141,(R Z4534 u96 96),Z141,Z141⟩,⟨(R u30 Z1293 30),(R Z5281 u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2352,Z6458,Z2352,Z2352⟩,⟨(R u127 Z3263 127),(R (R (R Z7380 u40 40) u104 104) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4759,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5605 u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2530 113),Z6755,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3619,(R (R Z7763 u98 98) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5015 u76 76) u107 107),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1822,(R (R Z5796 u106 106) u107 107),Z1822,Z1822⟩,⟨Z2787,(R (R (R Z6939 u40 40) u70 70) u104 104),Z2787,Z2787⟩,Z3868⟩,⟨⟨Z978,Z5154,Z978,Z978⟩,⟨(R Z2134 u106 106),(R (R Z6064 u70 70) u98 98),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3051 127),(R (R Z7153 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4202 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4584,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1335 u94 94),(R Z5309 u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2368,(R (R Z6558 u98 98) u116 116),Z2368,Z2368⟩,⟨(R Z3316 u96 96),(R Z7458 u116 116),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z502,(R Z4920 u76 76),Z502,Z502⟩,⟨(R u30 Z1504 30),Z5671,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2551 49),Z6791,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3672,(R (R Z7825 u40 40) u104 104),Z3672,Z3672⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5040 u76 76) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1873,(R Z5843 u106 106),Z1873,Z1873⟩,⟨(R u127 Z2834 127),(R (R Z6995 u70 70) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z4014⟩,⟨⟨(R Z1072 u86 86),Z5183,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2214,Z6136,Z2214,Z2214⟩,⟨(R u122 Z3110 122),(R Z7192 u98 98),(R u122 Z3110 122),(R u122 Z3110 122)⟩,(R Z4250 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4332,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1083 22),(R (R Z5211 u84 84) u96 96),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2246,Z6174,Z2246,Z2246⟩,⟨(R u63 Z3127 63),(R Z7224 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z218,(R Z4596 u106 106),Z218,Z218⟩,⟨Z1366,(R Z5432 u96 96),Z1366,Z1366⟩,⟨Z2383,Z6580,Z2383,Z2383⟩,⟨Z3352,(R (R Z7472 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4927 u76 76) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u30 (R u22 Z1511 22) 30),(R Z5708 u96 96),(R u30 (R u22 Z1511 22) 30),(R u30 (R u22 Z1511 22) 30)⟩,⟨(R u49 Z2596 49),(R Z6826 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3688,Z7835,Z3688,Z3688⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5046 u76 76) u107 107),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1900,(R Z5850 u106 106),Z1900,Z1900⟩,⟨(R u127 Z2847 127),(R (R Z7006 u70 70) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4448 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1165 88),(R Z5245 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2262,Z6218,Z2262,Z2262⟩,⟨(R u122 Z3208 122),Z7263,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u15 Z314 15),Z4646,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1395,(R (R Z5535 u96 96) u106 106),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6646 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3436,Z7658,Z3436,Z3436⟩⟩,⟨⟨Z589,(R (R Z4973 u76 76) u107 107),Z589,Z589⟩,⟨(R Z1631 u24 24),(R (R Z5739 u96 96) u107 107),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2670,(R Z6875 u116 116),Z2670,Z2670⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5070 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1942,Z5978,Z1942,Z1942⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7041,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4502,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1264,(R Z5268 u84 84),Z1264,Z1264⟩,⟨Z2331,(R (R Z6322 u40 40) u104 104),Z2331,Z2331⟩,⟨(R u127 Z3251 127),(R (R Z7300 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4716,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1411,(R Z5567 u106 106),Z1411,Z1411⟩,⟨(R u49 Z2509 49),Z6731,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3542,(R (R (R Z7748 u40 40) u98 98) u104 104),Z3542,Z3542⟩⟩,⟨⟨Z671,(R (R Z5003 u76 76) u96 96),Z671,Z671⟩,⟨Z1789,(R Z5771 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2745 113),(R (R Z6914 u70 70) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3830⟩,⟨⟨Z940,Z5129,Z940,Z940⟩,⟨(R Z2024 u104 104),Z6022,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u122 Z3013 122),(R (R (R Z7130 u40 40) u98 98) u104 104),(R u122 Z3013 122),(R u122 Z3013 122)⟩,Z4154⟩⟩,⟨⟨⟨Z161,(R Z4544 u96 96),Z161,Z161⟩,⟨Z1302,(R (R Z5293 u84 84) u106 106),Z1302,Z1302⟩,⟨Z2357,Z6472,Z2357,Z2357⟩,⟨(R u63 Z3270 63),(R Z7395 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4824,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,Z5623,Z1490,Z1490⟩,⟨(R u113 Z2535 113),Z6762,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3637,(R Z7788 u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5023 u76 76) u107 107),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1834,(R Z5803 u107 107),Z1834,Z1834⟩,⟨Z2800,(R (R Z6968 u70 70) u116 116),Z2800,Z2800⟩,Z3881⟩,⟨⟨Z986,(R Z5159 u107 107),Z986,Z986⟩,⟨Z2141,(R Z6084 u70 70),Z2141,Z2141⟩,⟨Z3089,(R Z7160 u116 116),Z3089,Z3089⟩,(R (R Z4212 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4364,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 (R u22 Z1093 22) 30),(R Z5223 u84 84),(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,⟨Z2250,Z6188,Z2250,Z2250⟩,⟨(R u127 Z3151 127),(R Z7235 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4604,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1375,(R Z5493 u106 106),Z1375,Z1375⟩,⟨Z2390,Z6588,Z2390,Z2390⟩,⟨Z3370,Z7481,Z3370,Z3370⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4933 u76 76) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u30 (R u22 Z1515 22) 30),(R Z5716 u96 96),(R u30 (R u22 Z1515 22) 30),(R u30 (R u22 Z1515 22) 30)⟩,⟨(R u113 Z2632 113),(R Z6842 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3719⟩,⟨⟨(R u15 Z763 15),(R Z5054 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1918,(R Z5858 u107 107),Z1918,Z1918⟩,⟨Z2859,(R Z7014 u70 70),Z2859,Z2859⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4470 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5249 u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6244,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3217,(R (R Z7273 u40 40) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z328 79),(R Z4664 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1399,(R Z5544 u106 106),Z1399,Z1399⟩,⟨Z2454,(R Z6690 u116 116),Z2454,Z2454⟩,⟨Z3465,(R (R Z7668 u40 40) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z620 15),(R Z4981 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5751 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6884 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3767⟩,⟨⟨Z864,Z5102,Z864,Z864⟩,⟨(R Z1950 u40 40),(R Z5992 u98 98),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2953 113),Z7048,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4518 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1283,(R Z5273 u84 84),Z1283,Z1283⟩,⟨Z2344,(R (R Z6422 u40 40) u104 104),Z2344,Z2344⟩,⟨(R u127 Z3255 127),Z7338,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z406,Z4732,Z406,Z406⟩,⟨Z1415,Z5582,Z1415,Z1415⟩,⟨(R u49 Z2517 49),Z6742,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3575,(R (R (R Z7752 u40 40) u98 98) u104 104),Z3575,Z3575⟩⟩,⟨⟨Z693,(R (R Z5007 u76 76) u96 96),Z693,Z693⟩,⟨(R Z1813 u107 107),(R Z5777 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2767,(R Z6923 u70 70),Z2767,Z2767⟩,Z3858⟩,⟨⟨(R Z965 u84 84),(R Z5139 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2029,(R Z6040 u70 70),Z2029,Z2029⟩,⟨(R u122 (R Z3017 u106 106) 122),(R (R Z7134 u98 98) u116 116),(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩,Z4172⟩⟩,⟨⟨⟨Z167,Z4554,Z167,Z167⟩,⟨(R u122 Z1318 122),(R (R Z5297 u84 84) u106 106),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2361,(R Z6482 u116 116),Z2361,Z2361⟩,⟨(R u63 Z3274 63),Z7429,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z472,(R Z4907 u76 76),Z472,Z472⟩,⟨(R Z1495 u94 94),(R (R Z5656 u96 96) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2539 113),Z6775,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3644,(R (R Z7801 u40 40) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z745 79),(R Z5028 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z5812,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R Z2804 u86 86),(R (R (R Z6975 u40 40) u70 70) u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3978⟩,⟨⟨(R u22 Z1025 22),Z5163,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2149,(R Z6094 u70 70),Z2149,Z2149⟩,⟨(R Z3095 u58 58),Z7173,(R Z3095 u58 58),(R Z3095 u58 58)⟩,(R (R Z4228 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4396 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,(R (R Z5228 u84 84) u106 106),Z1129,Z1129⟩,⟨Z2254,Z6200,Z2254,Z2254⟩,⟨(R u127 Z3162 127),(R (R (R Z7250 u40 40) u98 98) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4616,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1382,(R Z5514 u106 106),Z1382,Z1382⟩,⟨(R Z2397 u106 106),Z6614,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3395,(R (R Z7616 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z568,(R Z4953 u76 76),Z568,Z568⟩,⟨(R u30 (R u22 Z1520 22) 30),(R Z5724 u96 96),(R u30 (R u22 Z1520 22) 30),(R u30 (R u22 Z1520 22) 30)⟩,⟨(R u113 Z2636 113),Z6851,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3735⟩,⟨⟨(R u15 Z767 15),(R Z5060 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,Z5890,Z1923,Z1923⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R (R Z7019 u40 40) u70 70) u104 104) u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,(R Z4068 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4480,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5259 u84 84) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2295,(R (R Z6268 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u63 Z3233 63),Z7278,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4680 u107 107),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1403,(R Z5552 u106 106),Z1403,Z1403⟩,⟨(R Z2478 u40 40),(R Z6715 u70 70),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3493,Z7676,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z646 79),(R Z4987 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1723,Z5756,Z1723,Z1723⟩,⟨(R u113 Z2727 113),(R Z6901 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3800⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5113,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R Z6002 u40 40) u104 104),(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R (R Z1973 u70 70) u98 98) u104 104)⟩,⟨(R u122 Z2992 122),Z7070,(R u122 Z2992 122),(R u122 Z2992 122)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4526 u96 96) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1288,(R Z5277 u84 84),Z1288,Z1288⟩,⟨Z2349,Z6444,Z2349,Z2349⟩,⟨(R u127 Z3259 127),(R (R Z7363 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4749 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5599 u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2527 113),Z6749,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3616,(R Z7759 u98 98),Z3616,Z3616⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z5011 u76 76) u96 96),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1818,Z5786,Z1818,Z1818⟩,⟨Z2774,(R Z6930 u70 70),Z2774,Z2774⟩,Z3863⟩,⟨⟨Z972,(R Z5147 u96 96),Z972,Z972⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z6054 u70 70),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u63 Z3037 63),Z7146,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4188⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4572,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u122 Z1329 122),(R Z5303 u84 84),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2365,(R (R (R Z6544 u40 40) u98 98) u104 104),Z2365,Z2365⟩,⟨(R u127 Z3295 127),(R Z7448 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z483,(R (R Z4914 u76 76) u106 106),Z483,Z483⟩,⟨(R u30 Z1501 30),(R Z5662 u96 96),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u49 Z2545 49),(R (R Z6786 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3658,(R (R Z7821 u40 40) u104 104),Z3658,Z3658⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5037 u76 76) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5840 u106 106) u107 107),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u63 Z2815 63),(R Z6980 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4006 u96 96)⟩,⟨⟨Z1065,(R Z5174 u106 106),Z1065,Z1065⟩,⟨Z2203,Z6108,Z2203,Z2203⟩,⟨(R u122 Z3101 122),Z7184,(R u122 Z3101 122),(R u122 Z3101 122)⟩,(R Z4244 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4416,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1158 88),(R Z5237 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2258,Z6210,Z2258,Z2258⟩,⟨(R u127 Z3166 127),(R (R Z7254 u98 98) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z269,(R Z4628 u107 107),Z269,Z269⟩,⟨Z1390,(R Z5525 u106 106),Z1390,Z1390⟩,⟨Z2401,(R (R Z6640 u40 40) u104 104),Z2401,Z2401⟩,⟨Z3417,(R Z7648 u98 98),Z3417,Z3417⟩⟩,⟨⟨Z581,(R (R Z4968 u76 76) u96 96),Z581,Z581⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5734 u96 96) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2666,(R (R (R Z6866 u40 40) u104 104) u116 116),Z2666,Z2666⟩,Z3758⟩,⟨⟨(R u79 Z793 79),(R Z5064 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1931,Z5962,Z1931,Z1931⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7027 u70 70),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4492 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1257,(R (R Z5264 u84 84) u96 96),Z1257,Z1257⟩,⟨Z2326,Z6298,Z2326,Z2326⟩,⟨(R u63 Z3247 63),Z7285,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4700,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1407,Z5557,Z1407,Z1407⟩,⟨(R Z2502 u104 104),(R (R (R Z6724 u40 40) u70 70) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3505,(R (R (R Z7734 u40 40) u98 98) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4991 u76 76) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1737,(R Z5761 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2738 113),(R Z6909 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3826⟩,⟨⟨(R Z915 u86 86),Z5118,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2001 u40 40),Z6010,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u122 Z3004 122),Z7112,(R u122 Z3004 122),(R u122 Z3004 122)⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨Z149,(R Z4536 u96 96),Z149,Z149⟩,⟨(R u30 Z1294 30),(R Z5282 u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2353,Z6460,Z2353,Z2353⟩,⟨(R u63 Z3266 63),(R (R Z7381 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4771 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,(R Z5606 u96 96),Z1447,Z1447⟩,⟨(R u113 Z2531 113),(R (R Z6757 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3620,(R (R Z7766 u98 98) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5017 u76 76),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1826,(R Z5797 u106 106),Z1826,Z1826⟩,⟨Z2790,(R Z6941 u70 70),Z2790,Z2790⟩,Z3874⟩,⟨⟨Z979,Z5155,Z979,Z979⟩,⟨(R Z2135 u107 107),(R Z6068 u70 70),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3057 127),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4204 u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4586,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1341,(R Z5310 u84 84),Z1341,Z1341⟩,⟨Z2376,(R Z6562 u98 98),Z2376,Z2376⟩,⟨Z3317,Z7459,Z3317,Z3317⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4923 u76 76) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u30 (R u22 Z1505 22) 30),Z5679,(R u30 (R u22 Z1505 22) 30),(R u30 (R u22 Z1505 22) 30)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6819 u98 98),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3675,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5041 u76 76) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1874,(R Z5846 u106 106),Z1874,Z1874⟩,⟨(R u127 Z2837 127),(R (R Z6996 u70 70) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z4022 u106 106)⟩,⟨⟨(R Z1074 u86 86),Z5186,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2242,(R (R Z6144 u40 40) u104 104),Z2242,Z2242⟩,⟨(R u122 Z3113 122),(R (R Z7195 u40 40) u104 104),(R u122 Z3113 122),(R u122 Z3113 122)⟩,(R Z4252 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4344 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u30 (R u22 Z1084 22) 30),(R Z5212 u84 84),(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,⟨Z2247,Z6182,Z2247,Z2247⟩,⟨(R u63 Z3128 63),(R Z7228 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4598 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,(R Z5447 u106 106),Z1369,Z1369⟩,⟨Z2384,Z6582,Z2384,Z2384⟩,⟨Z3355,Z7475,Z3355,Z3355⟩⟩,⟨⟨Z512,(R (R Z4928 u76 76) u84 84),Z512,Z512⟩,⟨(R u30 Z1512 30),(R (R Z5710 u96 96) u106 106),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u49 Z2597 49),Z6827,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3697,(R Z7846 u116 116),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z760 15),(R Z5051 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1901,(R Z5851 u106 106),Z1901,Z1901⟩,⟨(R u127 Z2849 127),(R Z7007 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4452,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1181,(R Z5246 u84 84),Z1181,Z1181⟩,⟨Z2266,(R Z6222 u116 116),Z2266,Z2266⟩,⟨(R u122 Z3209 122),(R (R Z7265 u40 40) u104 104),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4652 u106 106) u107 107),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1396,(R Z5540 u96 96),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6656,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3437,(R (R Z7660 u40 40) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z590,(R Z4975 u76 76),Z590,Z590⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5741 u96 96) u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2671,Z6876,Z2671,Z2671⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5071 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1943,Z5982,Z1943,Z1943⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z7043 u98 98),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,(R (R Z4098 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4508,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1265,(R Z5269 u84 84),Z1265,Z1265⟩,⟨Z2341,(R Z6338 u116 116),Z2341,Z2341⟩,⟨(R u127 Z3252 127),(R Z7304 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4718,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1412,(R Z5568 u106 106),Z1412,Z1412⟩,⟨(R u49 Z2511 49),Z6733,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3553,(R (R (R Z7749 u40 40) u98 98) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z5004 u76 76) u96 96),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1797,(R Z5772 u106 106),Z1797,Z1797⟩,⟨Z2750,(R Z6915 u70 70),Z2750,Z2750⟩,Z3831⟩,⟨⟨Z941,Z5136,Z941,Z941⟩,⟨(R Z2025 u104 104),(R Z6032 u70 70),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u122 (R Z3014 u106 106) 122),(R Z7131 u98 98),(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩,Z4156⟩⟩,⟨⟨⟨Z164,(R Z4548 u96 96),Z164,Z164⟩,⟨(R u30 Z1305 30),(R (R Z5294 u84 84) u106 106),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2358,Z6474,Z2358,Z2358⟩,⟨(R u63 Z3271 63),(R Z7424 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z455,(R Z4857 u96 96),Z455,Z455⟩,⟨Z1491,(R (R Z5632 u106 106) u107 107),Z1491,Z1491⟩,⟨(R u113 Z2536 113),Z6764,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3639,(R (R Z7797 u40 40) u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z742 79),(R Z5025 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1838,(R Z5805 u107 107),Z1838,Z1838⟩,⟨(R Z2801 u86 86),(R (R Z6972 u70 70) u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3883⟩,⟨⟨Z990,Z5160,Z990,Z990⟩,⟨Z2143,(R Z6088 u70 70),Z2143,Z2143⟩,⟨Z3091,Z7161,Z3091,Z3091⟩,(R Z4216 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4366,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u30 (R u22 Z1094 22) 30),(R (R Z5224 u84 84) u96 96),(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,⟨Z2251,(R Z6194 u98 98),Z2251,Z2251⟩,⟨(R u127 Z3152 127),Z7236,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4608,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1376,Z5509,Z1376,Z1376⟩,⟨Z2394,(R Z6590 u116 116),Z2394,Z2394⟩,⟨Z3372,(R Z7486 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4934 u76 76) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u30 Z1516 30),(R (R Z5718 u96 96) u106 106),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2633 113),(R Z6843 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3724⟩,⟨⟨(R u15 Z764 15),(R Z5055 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1919,Z5865,Z1919,Z1919⟩,⟨Z2860,(R (R (R Z7016 u40 40) u70 70) u104 104),Z2860,Z2860⟩,(R (R Z4054 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4472 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5256 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6248,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u122 Z3220 122),(R (R Z7274 u40 40) u104 104),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4668 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1400,(R Z5545 u107 107),Z1400,Z1400⟩,⟨(R Z2475 u40 40),(R Z6702 u116 116),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3467,(R (R Z7669 u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z622 15),(R Z4982 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5752 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6889 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3793⟩,⟨⟨(R u22 Z875 22),Z5103,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1958,Z5994,Z1958,Z1958⟩,⟨(R u113 Z2955 113),(R Z7058 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4520 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1285,(R Z5274 u84 84),Z1285,Z1285⟩,⟨Z2345,(R (R Z6424 u40 40) u104 104),Z2345,Z2345⟩,⟨(R u127 Z3256 127),Z7341,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4734 u76 76) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1418,Z5586,Z1418,Z1418⟩,⟨(R u49 Z2524 49),Z6744,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3585,(R Z7754 u98 98),Z3585,Z3585⟩⟩,⟨⟨Z704,(R (R Z5008 u76 76) u96 96),Z704,Z704⟩,⟨Z1814,Z5783,Z1814,Z1814⟩,⟨(R u22 Z2768 22),(R (R (R Z6925 u40 40) u70 70) u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3860⟩,⟨⟨(R Z966 u84 84),(R (R Z5141 u96 96) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2084,(R Z6042 u70 70),Z2084,Z2084⟩,⟨Z3018,(R Z7135 u98 98),Z3018,Z3018⟩,Z4176⟩⟩,⟨⟨⟨Z174,Z4560,Z174,Z174⟩,⟨(R u122 Z1323 122),(R (R Z5299 u84 84) u107 107),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨Z2362,(R Z6534 u98 98),Z2362,Z2362⟩,⟨(R u127 Z3291 127),(R Z7431 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z475,(R (R Z4910 u76 76) u96 96),Z475,Z475⟩,⟨(R Z1496 u94 94),(R Z5658 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2540 113),Z6777,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3649,Z7804,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5029 u76 76) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5817 u106 106) u107 107),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R Z2805 u86 86),(R Z6977 u70 70),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3980⟩,⟨⟨Z1043,Z5164,Z1043,Z1043⟩,⟨Z2151,(R Z6096 u70 70),Z2151,Z2151⟩,⟨Z3096,Z7179,Z3096,Z3096⟩,(R (R Z4232 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4400 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1153 u24 24),(R Z5233 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2255,Z6202,Z2255,Z2255⟩,⟨(R u127 Z3163 127),(R Z7251 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z262,Z4618,Z262,Z262⟩,⟨Z1387,Z5519,Z1387,Z1387⟩,⟨Z2398,(R (R Z6632 u40 40) u104 104),Z2398,Z2398⟩,⟨Z3397,(R Z7644 u98 98),Z3397,Z3397⟩⟩,⟨⟨Z577,(R (R Z4955 u76 76) u96 96),Z577,Z577⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5725 u96 96) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2645 u116 116),(R (R Z6863 u40 40) u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3738⟩,⟨⟨(R u15 Z768 15),(R Z5061 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1924,Z5918,Z1924,Z1924⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z7020 u40 40) u70 70) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4482,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1235,(R (R (R Z5261 u84 84) u96 96) u106 106),Z1235,Z1235⟩,⟨Z2300,Z6272,Z2300,Z2300⟩,⟨(R u63 Z3234 63),Z7279,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4684 u107 107),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1404,(R Z5553 u107 107),Z1404,Z1404⟩,⟨(R Z2479 u40 40),(R Z6716 u70 70),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3495,(R Z7679 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z647 79),(R Z4988 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1733,Z5758,Z1733,Z1733⟩,⟨(R u113 Z2731 113),(R Z6904 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3809⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z5114,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R (R Z1975 u70 70) u98 98),(R (R Z6004 u40 40) u104 104),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R u122 Z2995 122),Z7077,(R u122 Z2995 122),(R u122 Z2995 122)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4528 u96 96) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u30 Z1289 30),(R (R Z5278 u84 84) u106 106),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2350,(R Z6454 u98 98),Z2350,Z2350⟩,⟨(R u127 Z3260 127),(R Z7367 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4751 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5601 u96 96) u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2528 113),Z6752,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3617,(R (R Z7760 u98 98) u116 116),Z3617,Z3617⟩⟩,⟨⟨(R Z720 u94 94),(R Z5012 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1820,Z5787,Z1820,Z1820⟩,⟨Z2781,(R Z6934 u70 70),Z2781,Z2781⟩,Z3864⟩,⟨⟨Z973,Z5148,Z973,Z973⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6056 u70 70),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 Z3045 127),Z7147,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4196 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4576,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u122 Z1330 122),(R Z5307 u84 84),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2366,(R Z6548 u98 98),Z2366,Z2366⟩,⟨(R u127 Z3296 127),(R Z7449 u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z484,(R Z4917 u76 76),Z484,Z484⟩,⟨(R u30 (R u22 Z1502 22) 30),(R Z5665 u106 106),(R u30 (R u22 Z1502 22) 30),(R u30 (R u22 Z1502 22) 30)⟩,⟨(R u49 Z2547 49),Z6788,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3661,(R (R Z7823 u40 40) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5038 u76 76) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R Z5841 u106 106) u107 107),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u63 Z2820 63),(R (R Z6992 u70 70) u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩,(R Z4008 u96 96)⟩,⟨⟨(R Z1070 u86 86),(R Z5175 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2204,Z6124,Z2204,Z2204⟩,⟨Z3107,Z7186,Z3107,Z3107⟩,(R Z4246 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4432,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1159 88),(R Z5238 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2259,Z6212,Z2259,Z2259⟩,⟨Z3175,(R Z7255 u98 98),Z3175,Z3175⟩⟩,⟨⟨Z300,Z4636,Z300,Z300⟩,⟨Z1392,Z5530,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3420,(R (R Z7649 u98 98) u116 116),Z3420,Z3420⟩⟩,⟨⟨Z585,(R Z4969 u76 76),Z585,Z585⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5735 u96 96) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2667,(R (R Z6867 u40 40) u104 104),Z2667,Z2667⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5066 u84 84) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1933,Z5964,Z1933,Z1933⟩,⟨Z2912,(R (R Z7028 u70 70) u116 116),Z2912,Z2912⟩,(R Z4086 u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z4496,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1259,(R (R Z5265 u84 84) u96 96),Z1259,Z1259⟩,⟨Z2327,Z6302,Z2327,Z2327⟩,⟨(R u127 Z3248 127),(R Z7287 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z353,Z4704,Z353,Z353⟩,⟨Z1408,(R Z5559 u106 106),Z1408,Z1408⟩,⟨Z2503,(R Z6726 u70 70),Z2503,Z2503⟩,⟨Z3510,(R Z7736 u98 98),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4995 u76 76) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,Z5766,Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R (R (R Z6910 u40 40) u70 70) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3827⟩,⟨⟨Z917,(R Z5120 u106 106),Z917,Z917⟩,⟨(R Z2002 u40 40),Z6012,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u122 Z3006 122),Z7114,(R u122 Z3006 122),(R u122 Z3006 122)⟩,(R Z4148 u96 96)⟩⟩,⟨⟨⟨Z158,(R Z4538 u96 96),Z158,Z158⟩,⟨Z1296,(R Z5283 u84 84),Z1296,Z1296⟩,⟨Z2354,(R (R Z6466 u40 40) u104 104),Z2354,Z2354⟩,⟨(R u63 Z3267 63),(R Z7389 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4773 u84 84) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u30 Z1452 30),(R Z5607 u96 96),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2532 113),Z6759,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3632,(R (R Z7777 u40 40) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z727 15),(R Z5019 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1828,(R Z5798 u106 106),Z1828,Z1828⟩,⟨Z2791,(R (R Z6943 u70 70) u116 116),Z2791,Z2791⟩,Z3875⟩,⟨⟨Z980,Z5156,Z980,Z980⟩,⟨Z2137,(R (R (R Z6074 u40 40) u70 70) u104 104),Z2137,Z2137⟩,⟨(R u127 Z3062 127),(R (R Z7156 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4206 u84 84)⟩⟩,⟨⟨⟨Z194,Z4588,Z194,Z194⟩,⟨Z1343,(R Z5311 u84 84),Z1343,Z1343⟩,⟨Z2377,(R Z6564 u98 98),Z2377,Z2377⟩,⟨Z3318,(R (R Z7469 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4924 u76 76) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u30 (R u22 Z1508 22) 30),(R Z5689 u106 106),(R u30 (R u22 Z1508 22) 30),(R u30 (R u22 Z1508 22) 30)⟩,⟨(R u113 Z2574 113),Z6820,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3680,(R (R Z7828 u40 40) u104 104),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5043 u76 76) u107 107),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1887,(R Z5847 u106 106),Z1887,Z1887⟩,⟨(R u127 Z2840 127),(R (R (R Z6998 u70 70) u98 98) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4024 u106 106)⟩,⟨⟨Z1075,Z5189,Z1075,Z1075⟩,⟨Z2243,Z6148,Z2243,Z2243⟩,⟨Z3116,Z7197,Z3116,Z3116⟩,Z4322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24327 ok24327)
