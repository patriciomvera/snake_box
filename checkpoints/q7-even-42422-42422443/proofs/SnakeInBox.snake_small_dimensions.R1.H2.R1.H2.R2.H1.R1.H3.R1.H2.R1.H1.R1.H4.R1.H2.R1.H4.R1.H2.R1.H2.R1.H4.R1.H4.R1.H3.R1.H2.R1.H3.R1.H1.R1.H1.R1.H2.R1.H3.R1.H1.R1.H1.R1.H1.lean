import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s33318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 1062968266563715152) (lf 57349)) (node (lf 6912663591) (lf 109955994976280) (lf 6912663591) (lf 6912663591)) (node (lf 14497161412) (lf 8043744299713359953998) (lf 14497161412) (lf 14497161412)) (node (lf 16846266603) (lf 1062970465587003400) (lf 16846266603) (lf 16846266603))) (node (node (lf 24740957921293) (lf 3260743) (lf 24740957921293) (lf 24740957921293)) (node (lf 16107700368) (lf 7600977378459460927516) (lf 16107700368) (lf 16107700368)) (node (lf 100949364644900102929465358) (lf 14966423564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 8707691946493453205524) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 105564793733166) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804250415315) (lf 14765514844) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950812216) (lf 12348883000) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127537679366701088780) (lf 1117010366271782998) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 109963645616186) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 139103053766813) (lf 1004423677276291154) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 101160439038008) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597579) (lf 3162411) (lf 1597579) (lf 1597579)) (node (lf 162734700691494) (lf 900819985864507416) (lf 162734700691494) (lf 162734700691494)) (node (lf 8634058124478226456770) (lf 1135039055815114836) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68726792233005) (lf 118756651761676) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7526974222789667537028) (lf 3195219) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6863008549520194945170) (lf 11677319212) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12396716465226540220488) (lf 1062972117002059788) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 66528306159701) (lf 8117540251321749930004) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 98966046916740) (lf 3441023) (lf 98966046916740) (lf 98966046916740)) (node (lf 136902151184567) (lf 102266661453876) (lf 136902151184567) (lf 136902151184567)) (node (lf 48933972287513) (lf 882798991828877354) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153058410180837560) (lf 14764703814) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14832345229) (lf 8043483056850111528976) (lf 14832345229) (lf 14832345229)) (node (lf 97926681115943860034904130) (lf 8043708263219759530048) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942187) (lf 9395339272) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 972878681561825336) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617319431) (lf 3277107) (lf 2617319431) (lf 2617319431)) (node (lf 1053937981793255562) (lf 13422362648) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132727140421) (lf 1564767) (lf 51132727140421) (lf 51132727140421)) (node (lf 1135039063399416012) (lf 8117477196528920117260) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 13892706443) (lf 3277149) (lf 13892706443) (lf 13892706443)) (node (lf 16443154611) (lf 1116998268757737516) (lf 16443154611) (lf 16443154611)) (node (lf 1089990970954113218) (lf 1004418175557320724) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028021) (lf 120957419880486) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 48929945329673) (lf 12080930868) (lf 48929945329673) (lf 48929945329673)) (node (lf 16845856939) (lf 1080962874132299828) (lf 16845856939) (lf 16845856939)) (node (lf 121510733439179) (lf 1004418178778546244) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 16375513168) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564833) (lf 837748701165731856) (lf 1564833) (lf 1564833)) (node (lf 47834057990151) (lf 8043699260418551283784) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315726437) (lf 14764703752) (lf 7315726437) (lf 7315726437)) (node (lf 17249050817) (lf 1062957271447371844) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 5033271307) (lf 3375425) (lf 5033271307) (lf 5033271307)) (node (lf 11745452175) (lf 810733698323677212) (lf 11745452175) (lf 11745452175)) (node (lf 130306960629957) (lf 6375915528) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040714415) (lf 9932767252) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 3211631) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669479) (lf 119852807913516) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672078421) (lf 14966882372) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130791) (lf 107764085456946) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107389979) (lf 112155823800355) (lf 6107389979) (lf 6107389979)) (node (lf 138551351525556) (lf 7896107283534492270646) (lf 138551351525556) (lf 138551351525556)) (node (lf 51133398294605) (lf 122609103142986) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980599005) (lf 7453367402570055188518) (lf 16980599005) (lf 16980599005))) (node (node (lf 2214797329) (lf 9664364560) (lf 2214797329) (lf 2214797329)) (node (lf 48933703852101) (lf 981896874993287244) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 107759119400968) (lf 16577781927) (lf 16577781927)) (node (lf 3293453) (lf 134148203872326) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 129749620686928) (lf 77978150488493595035746308)) (node (lf 127005338427527) (lf 136347495268376) (lf 127005338427527) (lf 127005338427527)) (node (lf 99739700883462732043010058) (lf 8855419053356566134862) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943787) (lf 6272559594774731063308) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217805837) (lf 3162443) (lf 42334217805837) (lf 42334217805837)) (node (lf 63225878437907) (lf 113260167282716) (lf 63225878437907) (lf 63225878437907)) (node (lf 1071978770998050958) (lf 1004410478438940684) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896691) (lf 882786897804951572) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 963865983540953134) (lf 4362543157) (lf 4362543157)) (node (lf 999917878962176150) (lf 852063) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 136905775554777) (lf 111063828348996) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10478164982626875768844) (lf 16912769148) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 2105537) (lf 1135009369000935482) (lf 2105537) (lf 2105537)) (node (lf 138553297944732) (lf 1099000918718709842) (lf 138553297944732) (lf 138553297944732)) (node (lf 974943) (lf 909828285167910968) (lf 974943) (lf 974943)))) (node (node (node (lf 872488965) (lf 3326251) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 1116992771199516696) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 136353804124246) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824868412175078228012) (lf 134149814779916) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 918820095555379332) (lf 3342675) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8929061901273685835922) (lf 98961684070444) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12396716465226405969936) (lf 1004393986301149204) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 66528305913909) (lf 8707854076080038838292) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3691192343) (lf 10939924496) (lf 3691192343) (lf 3691192343)) (node (lf 1116998273120780468) (lf 105565196386356) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14564376776) (lf 1004418177570586674) (lf 14564376776) (lf 14564376776)) (node (lf 8389615675) (lf 13556645962) (lf 8389615675) (lf 8389615675))) (node (node (lf 270351) (lf 9664036880) (lf 270351) (lf 270351)) (node (lf 97926681115943859833552900) (lf 12885590080) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 81368558239752) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 1062950674377801784) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 11208351879) (lf 11208351879)) (node (lf 164929764409356) (lf 1117004865827602456) (lf 164929764409356) (lf 164929764409356)) (node (lf 51132727140365) (lf 120959097626716) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 76972793921548) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 3195235) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702591025301) (lf 963880277192015916) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929206034056095482002) (lf 1062972117538930708) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513076) (lf 97867943788586) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 84626873552489231146975240) (lf 12215148598) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227823600260169882) (lf 131953475846196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733373595) (lf 107759119622212) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366109) (lf 134154512400466) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564827) (lf 900799095949033488) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 8855365006862502707272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 93463186325512) (lf 7315693637) (lf 7315693637)) (node (lf 1157563659344281792) (lf 9002956971651933814852) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 10403029131) (lf 3506497) (lf 10403029131) (lf 10403029131)) (node (lf 16040452239) (lf 95667980976156) (lf 16040452239) (lf 16040452239)) (node (lf 1062970472097464516) (lf 115455096930312) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946257) (lf 9932963860) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1543675923) (lf 3457393) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 138546787287084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327403610133) (lf 13557555274) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880247) (lf 118759201898546) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698127515) (lf 13825761358) (lf 14698127515) (lf 14698127515)) (node (lf 1564735) (lf 9150503894947532996662) (lf 1564735) (lf 1564735)) (node (lf 51133398229021) (lf 990902975072010314) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224653533) (lf 7969822195638356869162) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12953329821) (lf 119856431841296) (lf 12953329821) (lf 12953329821)) (node (lf 57729259970569) (lf 8043744298613848326220) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 6979895304) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440913) (lf 134148204068934) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 990907373722501202) (lf 1335429)) (node (lf 1035923583015338118) (lf 900818886352863256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 138552290541646) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224444023324234301610) (lf 93467883945996) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321394720907) (lf 3293515) (lf 86321394720907) (lf 86321394720907)) (node (lf 92487031319406406267060242) (lf 1134992876326518812) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 44535523155985) (lf 122604942393356) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880275) (lf 945837291111841812) (lf 16577880275) (lf 16577880275))) (node (node (lf 83417800140907063963435012) (lf 3416479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120639541) (lf 117659421818926) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 15838576735) (lf 1777753) (lf 1777753)) (node (lf 141303956283577) (lf 120959433146436) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506572230797) (lf 927820693310210064) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 138550948364346) (lf 581699) (lf 581699)) (node (lf 778331) (lf 1062968266563772504) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 8707773031077955321912) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630618117) (lf 3506477) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 918839882200645656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162635) (lf 138553095848026) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127639757) (lf 828739304229896204) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5301723147) (lf 3490135) (lf 5301723147) (lf 5301723147)) (node (lf 64324987412501) (lf 100061195714604) (lf 64324987412501) (lf 64324987412501)) (node (lf 63228026216531) (lf 882786897200971796) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676557187077582258228) (lf 93469628776486) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14429642899) (lf 119857706909720) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 109963242962996) (lf 1531963) (lf 1531963)) (node (lf 16644776136) (lf 1004418177973239864) (lf 16644776136) (lf 16644776136)) (node (lf 16980599019) (lf 13556842570) (lf 16980599019) (lf 16980599019))) (node (node (lf 778267) (lf 7600869285471334072336) (lf 778267) (lf 778267)) (node (lf 125907840311429) (lf 119859653066816) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892547) (lf 11945787400) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 107759119417412) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1140924423) (lf 3473719) (lf 1140924423) (lf 1140924423)) (node (lf 1433647) (lf 688152) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 122605478772744) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 8707854071681992327180) (lf 16175194347) (lf 16175194347))) (node (node (lf 18143082815497) (lf 3178857) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772796967) (lf 1135017065582231596) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972369429) (lf 11409285162) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461982748852) (lf 111062083518506) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 84628054252200188107210760) (lf 918844280247222307) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12550840477) (lf 7527109351664846848054) (lf 12550840477) (lf 12550840477)) (node (lf 138003407855771) (lf 111057050353734) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227553884) (lf 14764802140) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1826967) (lf 8855355968876922372112) (lf 1826967) (lf 1826967)) (node (lf 57729259987013) (lf 117661166649416) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 101160438923272) (lf 16443547845) (lf 16443547845)) (node (lf 3219847) (lf 990899677141106756) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624270987) (lf 3195205) (lf 13624270987) (lf 13624270987)) (node (lf 16174817455) (lf 8855247889082935050268) (lf 16174817455) (lf 16174817455)) (node (lf 8707854107422429315212) (lf 120952655151112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577380161132323242088) (lf 7748380189865518874644) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570453523) (lf 3178869) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 16643981356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 1564752) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 134152364916786) (lf 2039929) (lf 2039929))) (node (node (lf 14698111115) (lf 117653516222531) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 117659958689846) (lf 516143) (lf 516143)) (node (lf 68725718556701) (lf 1062972121162809418) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549869) (lf 882806686732550200) (lf 16980549869) (lf 16980549869))) (node (node (lf 352291) (lf 85764859985944) (lf 352291) (lf 352291)) (node (lf 57730333745161) (lf 136353133035596) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121032777) (lf 1098989367538040840) (lf 8121032777) (lf 8121032777)) (node (lf 3178773) (lf 8707836091368343273546) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 9003074072938827055186) (lf 1335431)) (node (lf 7046897703) (lf 1080962874132037656) (lf 7046897703) (lf 7046897703)) (node (lf 120410282221707) (lf 14630469716) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722662957) (lf 9395814412) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 112709673787525) (lf 3211601) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816485367955) (lf 131951865233436) (lf 102816485367955) (lf 102816485367955)) (node (lf 62127843418185) (lf 990868890211549196) (lf 62127843418185) (lf 62127843418185)) (node (lf 16309182643) (lf 8117513229723985657876) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626117) (lf 3539325) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023577) (lf 7379517383576880857140) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526426882121) (lf 16376389748) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315284664) (lf 13556596806) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832378013) (lf 6641530507245635469328) (lf 14832378013) (lf 14832378013)) (node (lf 1663171) (lf 9150485886046581620800) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 1062972122370768988) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 1062950674377605176) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 13221666949) (lf 13221666949)) (node (lf 129205167055019) (lf 1116998268757737496) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 9298276037806919712880) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590605) (lf 8117450174931155845132) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731956871) (lf 3473755) (lf 9731956871) (lf 9731956871)) (node (lf 1387172460663054356) (lf 12482723884) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 102158438020456222074355730) (lf 909808494965243924) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028083) (lf 11140644902) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 963870385950048390) (lf 10940022812) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550824107) (lf 113261777895476) (lf 12550824107) (lf 12550824107)) (node (lf 104576584825608357357961290) (lf 909834883244310596) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315707) (lf 14496235600) (lf 16846315707) (lf 16846315707))) (node (node (lf 86441664369572614215221262) (lf 9297969740255699828752) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026930679425286276) (lf 9150666030031676768320) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990851) (lf 13556596744) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 8707773037675025088580) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4899086345) (lf 3391803) (lf 4899086345) (lf 4899086345)) (node (lf 11142328850567594852366) (lf 16107044888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 112713566560397) (lf 122607894986760) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943823) (lf 101165002326036) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389073414974177288) (lf 3244397) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107957927) (lf 1117004865827602476) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135158341) (lf 12819300408) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 11409358890) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959660571) (lf 13422362691) (lf 3959660571) (lf 3959660571)) (node (lf 16980123829) (lf 105565330604086) (lf 16980123829) (lf 16980123829)) (node (lf 9224371956933029675162) (lf 122610311200838) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245789) (lf 16375513192) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1318945) (lf 113259361976336) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 136352864600136) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 107756837699592) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 118753162035270) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7453250302387237781643) (lf 3342661) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16107700398) (lf 9150449837458353291292) (lf 16107700398) (lf 16107700398)) (node (lf 61028331806795) (lf 134155384815624) (lf 61028331806795) (lf 61028331806795)) (node (lf 13577380161132188991568) (lf 828743700665794580) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813337) (lf 98967723868206) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106587207) (lf 14093639762) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528305946681) (lf 12348686392) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15944730714125) (lf 1597524) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564847) (lf 138550679928886) (lf 1564847) (lf 1564847)) (node (lf 12839492372788972978204) (lf 122610311200848) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1056891) (lf 8117450199120411656248) (lf 1056891) (lf 1056891))) (node (node (lf 1466531) (lf 1080949679992307736) (lf 1466531) (lf 1466531)) (node (lf 14497161412) (lf 963883575726997582) (lf 14497161412) (lf 14497161412)) (node (lf 7315742795) (lf 129749620490248) (lf 7315742795) (lf 7315742795)) (node (lf 3375385) (lf 990907372917112912) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 1098997064119550032) (lf 90117)) (node (lf 88859811120685952352403462) (lf 112155286667288) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 117661569302606) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 129749620686856) (lf 15906726091) (lf 15906726091))) (node (node (lf 42333143965709) (lf 3293511) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 918820091528314908) (lf 1466419) (lf 1466419)) (node (lf 131405532717199) (lf 747674510333100044) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679251) (lf 7748515297854340235284) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 3473785) (lf 14161436819) (lf 14161436819)) (node (lf 3825655833) (lf 7527172397661583638574) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 14764728412) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643491687329514818043960) (lf 129754720993336) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10478164982626875818004) (lf 14631067738) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1441222253865320480) (lf 113262180548666) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 139103053652125) (lf 115455701016658) (lf 139103053652125) (lf 139103053652125)) (node (lf 1007727) (lf 972878680487936056) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335443) (lf 3244331) (lf 1335443) (lf 1335443)) (node (lf 162734700544008) (lf 100061195714584) (lf 162734700544008) (lf 162734700544008)) (node (lf 8043708269824413548682) (lf 119861129461846) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016824881924623630630988) (lf 120955675049996) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918813498284261508) (lf 3227987) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929061901273753084066) (lf 864790088797028396) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12396576851988690042896) (lf 12819005460) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 68727329415253) (lf 972858890352525332) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 810733704834072708) (lf 3506559) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184565) (lf 7379562419573154644020) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426865689) (lf 990885382885965866) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056315) (lf 852038) (lf 2056315) (lf 2056315))) (node (node (lf 8117288054694580748428) (lf 85771570872336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926090784102505085681668) (lf 113262583201856) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 76970511663112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 990893080071340088) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4764803079) (lf 3309875) (lf 4764803079) (lf 4764803079)) (node (lf 1053944578863022218) (lf 1080973869248479256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928820162629) (lf 105015306608690) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598604) (lf 8707773006888699510796) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11745222791) (lf 3318163) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573461) (lf 918844280247222316) (lf 134702322573461) (lf 134702322573461)) (node (lf 981902380672499858) (lf 1004423673115541524) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905641205941) (lf 11140923430) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 48932092846101) (lf 12080144436) (lf 48932092846101) (lf 48932092846101)) (node (lf 16845856923) (lf 1135006070466052148) (lf 16845856923) (lf 16845856923)) (node (lf 138003542139091) (lf 972885278027612228) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 120960372670546) (lf 2072701) (lf 2072701))) (node (node (lf 1826977) (lf 105562780467216) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 112163608428616) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852597349) (lf 851976) (lf 7852597349) (lf 7852597349)) (node (lf 17249018097) (lf 7969939303522319876164) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2885804043) (lf 3408193) (lf 2885804043) (lf 2885804043)) (node (lf 16040452267) (lf 900805692213264412) (lf 16040452267) (lf 16040452267)) (node (lf 121509793800333) (lf 111057050353672) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855513644349823500462) (lf 115458653700116) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715085) (lf 3285391) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 688172) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133264076821) (lf 1564742) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130775) (lf 11945951282) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361555) (lf 13691543628) (lf 10537361555) (lf 10537361555)) (node (lf 138551351525532) (lf 109963377180726) (lf 138551351525532) (lf 138551351525532)) (node (lf 68725718605909) (lf 945866978798223434) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719085) (lf 7748515307749944885286) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362346521) (lf 1134986279256752144) (lf 4362346521) (lf 4362346521)) (node (lf 57729796874309) (lf 13690896460) (lf 57729796874309) (lf 57729796874309)) (node (lf 135255904018598) (lf 5369282568) (lf 135255904018598) (lf 135255904018598)) (node (lf 3326221) (lf 118754235842630) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 134148204068944) (lf 1106053)) (node (lf 127005875298439) (lf 11677319192) (lf 127005875298439) (lf 127005875298439)) (node (lf 99740291179273090748661770) (lf 9298140911126400680014) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 6789068428839538032652) (lf 16846250187) (lf 16846250187))) (node (node (lf 81000833945388945089052676) (lf 3195211) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92487031319406406334308386) (lf 9298086840443081441308) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 130856783569038) (lf 76972189859852) (lf 130856783569038) (lf 130856783569038)) (node (lf 16846332147) (lf 9002893894868871446548) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542169) (lf 981880382318870574) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061571222) (lf 1826920) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554745) (lf 13153992772) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 86322065875085) (lf 702640708586242064) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526433) (lf 117660227125306) (lf 12953526433) (lf 12953526433)) (node (lf 1135028616763637916) (lf 990910671653404760) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 909407) (lf 7969903268128231079992) (lf 909407) (lf 909407)))) (node (node (node (lf 1409359877) (lf 3375405) (lf 1409359877) (lf 1409359877)) (node (lf 32438747504683) (lf 900822184887795736) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 138552827412566) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623227781164) (lf 7453313345080875483148) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1171471) (lf 3424597) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 12080021548) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1004396185324437524) (lf 1728595) (lf 1728595)) (node (lf 68727329300565) (lf 9003001981259928535060) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5838675991) (lf 89620666875928) (lf 5838675991) (lf 5838675991)) (node (lf 136351858475188) (lf 9150449850652492824628) (lf 136351858475188) (lf 136351858475188)) (node (lf 16644776150) (lf 1099000916571226162) (lf 16644776150) (lf 16644776150)) (node (lf 8255332443) (lf 115462277578826) (lf 8255332443) (lf 8255332443))) (node (node (lf 778273) (lf 95667175669776) (lf 778273) (lf 778273)) (node (lf 125907840344261) (lf 1116998268757901376) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 1062930883167813640) (lf 1876131) (lf 1876131)) (node (lf 1827007) (lf 1098979471933636664) (lf 1827007) (lf 1827007)))) (node (node (node (lf 11208417415) (lf 3424565) (lf 11208417415) (lf 11208417415)) (node (lf 164933992292394) (lf 13825064984) (lf 164933992292394) (lf 164933992292394)) (node (lf 59928820162573) (lf 129755190755423) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584210991) (lf 1062926485121794060) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3260771) (lf 1187857) (lf 1187857)) (node (lf 16443154581) (lf 981894675969933356) (lf 16443154581) (lf 16443154581)) (node (lf 51133264076883) (lf 12819152934) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135043461982863540) (lf 101166478721066) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 84628054144109948558278664) (lf 918836589504331834) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12953542837) (lf 136351522422836) (lf 12953542837) (lf 12953542837)) (node (lf 138003542139035) (lf 1062957271447494724) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658419804) (lf 14496366680) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826971) (lf 109960827043856) (lf 1826971) (lf 1826971)) (node (lf 1646665) (lf 963880277192114248) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 97863514603528) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 8117540277710028996676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11476770955) (lf 3522881) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 7379508363183486566428) (lf 131403384938639) (lf 131403384938639)) (node (lf 990904631520952460) (lf 122609640030216) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913489) (lf 129752305074196) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 14362001452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327672045637) (lf 13556768842) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 120958225186866) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 13826023502) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 113261912113206) (lf 532543) (lf 532543)) (node (lf 68725718605853) (lf 1004423676739420234) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050861) (lf 8117396148228301717546) (lf 17249050861) (lf 17249050861))) (node (node (lf 12953329809) (lf 131951059927056) (lf 12953329809) (lf 12953329809)) (node (lf 57730333810761) (lf 117661435084876) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642313) (lf 129749620408328) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457297) (lf 972888576092667978) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 9003002015344788996178) (lf 1597573)) (node (lf 1035927981061849222) (lf 918833285130780696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509478091) (lf 981902372551442516) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941613) (lf 97865930522636) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787531) (lf 3342667) (lf 112709673787531) (lf 112709673787531)) (node (lf 102816619602099) (lf 117658213859356) (lf 102816619602099) (lf 102816619602099)) (node (lf 62127843434569) (lf 1004418175020449804) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577880243) (lf 990873288056635412) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840614172431630340) (lf 3441021) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279119897) (lf 119858445107246) (lf 66524279119897) (lf 66524279119897)) (node (lf 48934106603593) (lf 15839518828) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905641107641) (lf 13154189380) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14832345243) (lf 79170474541072) (lf 14832345243) (lf 14832345243)) (node (lf 614467) (lf 7527172407557188288576) (lf 614467) (lf 614467)) (node (lf 778327) (lf 1062972122102333528) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 972878680488017976) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 927847081589604376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535388921869) (lf 136355548954736) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091621) (lf 8707691942095406694412) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301723143) (lf 3359067) (lf 5301723143) (lf 5301723143)) (node (lf 64325255864341) (lf 12214255660) (lf 64325255864341) (lf 64325255864341)) (node (lf 102158438020456222141603906) (lf 1004410478975811604) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434528969722038816768052) (lf 97867675353126) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159239) (lf 1335320) (lf 12282159239) (lf 12282159239)) (node (lf 32439015923739) (lf 918833285667848244) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 101162049855544) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 129755928952906) (lf 16980599003) (lf 16980599003))) (node (node (lf 188431) (lf 810727103401459728) (lf 188431) (lf 188431)) (node (lf 1026932878649893058) (lf 131954281152576) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892515) (lf 12348489736) (lf 1892515) (lf 1892515)) (node (lf 8658067569) (lf 909834882237677636) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1677795335) (lf 3506487) (lf 1677795335) (lf 1677795335)) (node (lf 61026049777679) (lf 136347495596056) (lf 61026049777679) (lf 61026049777679)) (node (lf 59929625468941) (lf 1564680) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194343) (lf 91269397528596) (lf 16175194343) (lf 16175194343))) (node (node (lf 44531361882121) (lf 3211625) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258023) (lf 112155823800364) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995625029) (lf 14966669354) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 11409162282) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107194376) (lf 109962102210632) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980074677) (lf 102266795671606) (lf 16980074677) (lf 16980074677)) (node (lf 138003407790235) (lf 115455096930374) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020088513050675347548) (lf 129757136912476) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1564815) (lf 927820693713305616) (lf 1564815) (lf 1564815)) (node (lf 40136939708425) (lf 8855401035659521736776) (lf 40136939708425) (lf 40136939708425)) (node (lf 134156258156740) (lf 972878680487821320) (lf 134156258156740) (lf 134156258156740)) (node (lf 3227907) (lf 8707854102468317904964) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11476885643) (lf 3227973) (lf 11476885643) (lf 11476885643)) (node (lf 16174669969) (lf 102265050841116) (lf 16174669969) (lf 16174669969)) (node (lf 1062970472097415308) (lf 122610311200776) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13577312605488510992464) (lf 9002758786880050085908) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10134659219) (lf 3277173) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 16912449580) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632900) (lf 778320) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528440393833) (lf 107764488110136) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698373275) (lf 688163) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 119858981978166) (lf 1581247) (lf 1581247)) (node (lf 68725718491165) (lf 1099000918181838922) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980549853) (lf 7453367412465659838520) (lf 16980549853) (lf 16980549853))) (node (node (lf 417827) (lf 864776894657298456) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877768) (lf 138552156323916) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487820872) (lf 118753162035208) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277077) (lf 8707854105766852788298) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597575) (lf 3424553) (lf 990910672257384536) (lf 1597575)) (node (lf 7046750217) (lf 1116991671687872536) (lf 7046750217) (lf 7046750217)) (node (lf 129207314800843) (lf 16107044948) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930637) (lf 111060070252556) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112710479126669) (lf 3244369) (lf 112710479126669) (lf 112710479126669)) (node (lf 133603213615283) (lf 136349911810076) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535388905489) (lf 1004423672578670604) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056519836713138) (lf 945837292588253204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810733704834072708) (lf 3359103) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120639513) (lf 7896026217641687826484) (lf 8120639513) (lf 8120639513)) (node (lf 48934106505241) (lf 882796792805621798) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445854497302812229816) (lf 655430) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10537312397) (lf 7084252365015470014480) (lf 10537312397) (lf 10537312397)) (node (lf 1728707) (lf 112163071557696) (lf 1728707) (lf 1728707)) (node (lf 1827023) (lf 1098999263142838335) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 1098979471933440056) (lf 2056431) (lf 2056431)))) (node (node (node (lf 107762072780933) (lf 3506479) (lf 107762072780933) (lf 107762072780933)) (node (lf 129204361715851) (lf 918844280247222296) (lf 129204361715851) (lf 129204361715851)) (node (lf 59929625469003) (lf 105012756471820) (lf 59929625469003) (lf 59929625469003)) (node (lf 9298240007368016167116) (lf 8707745985290935238668) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745239183) (lf 3490139) (lf 11745239183) (lf 11745239183)) (node (lf 12416622771) (lf 900825483422728236) (lf 12416622771) (lf 12416622771)) (node (lf 133605361377491) (lf 1004413777510744084) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320629) (lf 111061815083046) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13745439023113) (lf 1335340) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824091) (lf 9298086853637220974644) (lf 12550824091) (lf 12550824091)) (node (lf 104575551798932480008470554) (lf 1004413780731969604) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 14764703824) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319067) (lf 7379517363785671557136) (lf 1319067) (lf 1319067)) (node (lf 1026932878448541828) (lf 7600977402648716738632) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990819) (lf 655368) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 972885277557784644) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4899151881) (lf 3440955) (lf 4899151881) (lf 4899151881)) (node (lf 11142328850567594819598) (lf 16643981336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306960629963) (lf 107758515421192) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040943791) (lf 107762072190996) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389081661512728588) (lf 3260781) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101717107957911) (lf 13825065004) (lf 101717107957911) (lf 101717107957911)) (node (lf 46734814781461) (lf 14966784056) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 129753781469226) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107144219) (lf 13423370312) (lf 6107144219) (lf 6107144219)) (node (lf 16980123805) (lf 8855301946572114755638) (lf 16980123805) (lf 16980123805)) (node (lf 9224371956933029609626) (lf 6980100166) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599029) (lf 134156257230956) (lf 16980599029) (lf 16980599029))) (node (node (lf 2214830105) (lf 8855364976076177129488) (lf 2214830105) (lf 2214830105)) (node (lf 57730333745223) (lf 138551887888456) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 909834881834975240) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 120952453726278) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155085) (lf 3162439) (lf 1155085) (lf 1155085)) (node (lf 16107552912) (lf 7527172387765978988572) (lf 16107552912) (lf 16107552912)) (node (lf 61028331806791) (lf 666609717040283660) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194349) (lf 7748461254658811691028) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013723795) (lf 3375481) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 100067235512366) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426781003847) (lf 14966997074) (lf 65426781003847) (lf 65426781003847)) (node (lf 66527500640313) (lf 115461069619256) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18143888187405) (lf 138549404860500) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 9150666024534118629430) (lf 1581121) (lf 1581121)) (node (lf 12839492372788570325020) (lf 129757338239056) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 1056887) (lf 882806689014251576) (lf 1056887) (lf 1056887))) (node (node (lf 1368103) (lf 98959536521240) (lf 1368103) (lf 1368103)) (node (lf 1646788) (lf 13825114190) (lf 1646788) (lf 1646788)) (node (lf 7315742763) (lf 134148203872264) (lf 7315742763) (lf 7315742763)) (node (lf 3408153) (lf 1098993765584617552) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 1062970465587003472) (lf 155653)) (node (lf 100617059360903) (lf 5637505048) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033081294923) (lf 8855401038958056620110) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726059) (lf 134148204068872) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217707533) (lf 3342663) (lf 42334217707533) (lf 42334217707533)) (node (lf 32439284441139) (lf 112160655638556) (lf 32439284441139) (lf 32439284441139)) (node (lf 130856783569098) (lf 765688908842614796) (lf 130856783569098) (lf 130856783569098)) (node (lf 7852679219) (lf 7969876226739257507860) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 112161863598126) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415255) (lf 14967079004) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643749955258445145505848) (lf 134152767569976) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10478164982626875817996) (lf 16107462768) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1581241) (lf 981886979388637242) (lf 1581241) (lf 1581241)) (node (lf 138553297944780) (lf 1062964968028889170) (lf 138553297944780) (lf 138553297944780)) (node (lf 1007711) (lf 101162049650744) (lf 1007711) (lf 1007711)))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333122668064718856) (lf 12214255640) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 8634004080183119200394) (lf 8855419057754612645974) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016382146554406048989228) (lf 9396092940) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918820095555379338) (lf 3277139) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8929043885775664726162) (lf 900818886352863276) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 101553901283135817486237712) (lf 9932890132) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 68727597867093) (lf 9002983966861419020308) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 98966516703364) (lf 3539327) (lf 98966516703364) (lf 98966516703364)) (node (lf 105565532897460) (lf 7527136372163099492404) (lf 105565532897460) (lf 105565532897460)) (node (lf 66526426767385) (lf 1062942977796333610) (lf 66526426767385) (lf 66526426767385)) (node (lf 8389615723) (lf 15838576710) (lf 8389615723) (lf 8389615723))) (node (node (lf 270363) (lf 900799095143497744) (lf 270363) (lf 270363)) (node (lf 97926681079912863791333380) (lf 9150512907644345892928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 990868890009567240) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 8707854095871248138296) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617368583) (lf 3326259) (lf 2617368583) (lf 2617368583)) (node (lf 8633913991695749628042) (lf 1117002666804314136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388872717) (lf 105015709261880) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135039063399366860) (lf 972854491232206860) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 13892706439) (lf 3514795) (lf 13892706439) (lf 13892706439)) (node (lf 12416622741) (lf 927851479636181036) (lf 12416622741) (lf 12416622741)) (node (lf 1089988771729391762) (lf 81370840555540) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104664461493) (lf 129753513033766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48930482233353) (lf 864791194952532022) (lf 48930482233353) (lf 48930482233353)) (node (lf 102816351084699) (lf 117659824472116) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439131) (lf 1004421477313478724) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084845) (lf 14093713490) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269911) (lf 9150449830861283524624) (lf 1269911) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 927851480038883400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258181) (lf 15838576648) (lf 7047258181) (lf 7047258181)) (node (lf 17249018049) (lf 8117513256112264724548) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 5033517067) (lf 3440961) (lf 5033517067) (lf 5033517067)) (node (lf 11745419407) (lf 85767544471580) (lf 11745419407) (lf 11745419407)) (node (lf 130305886822541) (lf 122609103093768) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 118757188632596) (lf 1974385) (lf 1974385))) (node (node (lf 87970662170764) (lf 3375473) (lf 87970662170764) (lf 87970662170764)) (node (lf 100617327796375) (lf 131948912214060) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327403610181) (lf 778310) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130743) (lf 111062620389426) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361547) (lf 13691805772) (lf 10537361547) (lf 10537361547)) (node (lf 138550948823196) (lf 9150485880549023481910) (lf 138550948823196) (lf 138550948823196)) (node (lf 51133398294557) (lf 1004418179181199434) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719069) (lf 9002893904764476096550) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4362346513) (lf 8043744265628499492880) (lf 4362346513) (lf 4362346513)) (node (lf 44535120437257) (lf 1080976068271833164) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161895) (lf 118753161953288) (lf 7584161895) (lf 7584161895)) (node (lf 3375377) (lf 1062968266563715142) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 8117540285406610391122) (lf 1138821)) (node (lf 819750800901554310) (lf 819754091852234776) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233316286277107722) (lf 131955220676686) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 8117234002149041668108) (lf 16846250155) (lf 16846250155))) (node (node (lf 81000834017446539126980612) (lf 3244363) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92487031301390908245950482) (lf 10469670940) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523156041) (lf 909804096918732812) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662547) (lf 909808493555925012) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801155093) (lf 3375485) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023605) (lf 11677630510) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108007568621101206) (lf 15838576703) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 136905775325369) (lf 115461874925636) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10537361557) (lf 810727101253746704) (lf 10537361557) (lf 10537361557)) (node (lf 17248559289) (lf 119859250413626) (lf 17248559289) (lf 17248559289)) (node (lf 138553297830044) (lf 1004423677678944344) (lf 138553297830044) (lf 138553297830044)) (node (lf 115457138689183988937637950) (lf 8117477220718175928376) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630585349) (lf 3391789) (lf 4630585349) (lf 4630585349)) (node (lf 58827026571307) (lf 12482723864) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921925) (lf 131956025983066) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104396091627) (lf 828739302619283468) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3154255887) (lf 3359063) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579221) (lf 1135006070465789996) (lf 31339638579221) (lf 31339638579221)) (node (lf 50033618231379) (lf 1004400583371014164) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 1062930883168501780) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838921751) (lf 102265520603160) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261814) (lf 7527172400960118521908) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354006221000) (lf 101161445670968) (lf 136354006221000) (lf 136354006221000)) (node (lf 8255135803) (lf 118760812511306) (lf 8255135803) (lf 8255135803))) (node (node (lf 221207) (lf 6715425569931664982032) (lf 221207) (lf 221207)) (node (lf 112713432342661) (lf 8043744292016778559552) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 11140382728) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 107757508804676) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 91269532598407) (lf 3359031) (lf 91269532598407) (lf 91269532598407)) (node (lf 1351139264859291660) (lf 1117005965339246616) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 59929625468997) (lf 76972189384712) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449731119) (lf 1098955282677628940) (lf 7449731119) (lf 7449731119))) (node (node (lf 9346855575561) (lf 3309923) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098979476296319124) (lf 13422362668) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48933972369477) (lf 14966636582) (lf 48933972369477) (lf 48933972369477)) (node (lf 1117027414004498612) (lf 107763548586026) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 84628054252200188107210772) (lf 12483584058) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953542813) (lf 138550545711156) (lf 12953542813) (lf 12953542813)) (node (lf 138003407855819) (lf 1062972120760156228) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619436) (lf 129756868477016) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1237135) (lf 7600977371862391160848) (lf 1237135) (lf 1237135)) (node (lf 44535120453701) (lf 13422461000) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 101159767834632) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 972885278631592004) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 810733700471226396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062962225558880396) (lf 118753631862792) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722695761) (lf 134150351650836) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422724115) (lf 3506545) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 14630469676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995510293) (lf 14966931530) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 11946229810) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 1080977167783411747) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 963870381587464246) (lf 516155) (lf 516155)) (node (lf 68725718556749) (lf 111057654505546) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050845) (lf 8707691958588081111082) (lf 17249050845) (lf 17249050845))) (node (node (lf 105563922071696) (lf 136349106503696) (lf 105563922071696) (lf 105563922071696)) (node (lf 48933703852041) (lf 119860458373196) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121098345) (lf 134148203790344) (lf 8121098345) (lf 8121098345)) (node (lf 3490065) (lf 990902974870585418) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 1062964968028962898) (lf 1138823)) (node (lf 8486322024707295297670) (lf 963869282075574296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455051) (lf 14362001492) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129722712109) (lf 101164465455116) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 112710479093899) (lf 3490127) (lf 112710479093899) (lf 112710479093899)) (node (lf 100617462112403) (lf 119857237147676) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535523123217) (lf 972854491702034444) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846315731) (lf 1098959680724140052) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980840616371454885892) (lf 3473789) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543129) (lf 9298140893534214635566) (lf 4362543129) (lf 4362543129)) (node (lf 66526426882133) (lf 16376127604) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956054201) (lf 129755526299716) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10805813397) (lf 9663873040) (lf 10805813397) (lf 10805813397)) (node (lf 680003) (lf 900825484228100160) (lf 680003) (lf 680003)) (node (lf 778319) (lf 120953259155548) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 990893079265935416) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000375941) (lf 3408175) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 12885426200) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458688581) (lf 138554572243056) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507057823949) (lf 7453367388276404027404) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5301985295) (lf 3391835) (lf 5301985295) (lf 5301985295)) (node (lf 1387172460663054386) (lf 1116992771199516716) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 102158438002440724053245970) (lf 81370236370964) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676543674628493180980) (lf 101166210285606) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429642887) (lf 138549404860440) (lf 14429642887) (lf 14429642887)) (node (lf 11585104751532957909018) (lf 112162266251316) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 51133398278219) (lf 1062972119954849848) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 134153975529546) (lf 16980598971) (lf 16980598971))) (node (node (lf 778263) (lf 98965710602256) (lf 778263) (lf 778263)) (node (lf 918844288368394372) (lf 136352327729216) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990891) (lf 13153894408) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 8117477227315245695044) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1677860873) (lf 3522871) (lf 1677860873) (lf 1677860873)) (node (lf 11142112669538808283150) (lf 14362001432) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121509793849541) (lf 778248) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194319) (lf 93468420816916) (lf 16175194319) (lf 16175194319))) (node (node (lf 44532435656713) (lf 3228009) (lf 44532435656713) (lf 44532435656713)) (node (lf 93696104730989123407855638) (lf 963882476215304236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672045651) (lf 12819251250) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147507) (lf 118758665027626) (lf 8121147507) (lf 8121147507))) (node (node (lf 1269787) (lf 13422362659) (lf 1269787) (lf 1269787)) (node (lf 16980074653) (lf 7379562420672666271798) (lf 16980074653) (lf 16980074653)) (node (lf 9224371956933029675210) (lf 122609640030278) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025498824900700) (lf 134155183489116) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1826959) (lf 7896134284241535614992) (lf 1826959) (lf 1826959)) (node (lf 48933703852103) (lf 119860189937736) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 101162049536008) (lf 1892455) (lf 1892455)) (node (lf 3260675) (lf 9003002007648207601732) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13624369291) (lf 3260741) (lf 13624369291) (lf 13624369291)) (node (lf 16174817425) (lf 7896071240443822080028) (lf 16174817425) (lf 16174817425)) (node (lf 1695823) (lf 6980100104) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242064) (lf 6789167512429386874900) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10403094675) (lf 3309941) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558581) (lf 1117024657037197356) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762089264516544363790356) (lf 1826896) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306077785) (lf 12348604472) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8043618171440365453450) (lf 1335380) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 131953610063926) (lf 1564859) (lf 1564859)) (node (lf 12839492372788973043788) (lf 122609640030288) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 16980484317) (lf 882806687403638840) (lf 16980484317) (lf 16980484317))) (node (node (lf 1368227) (lf 900805692213133336) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485861384) (lf 9150666036628746534988) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 120952453726216) (lf 1925227) (lf 1925227)) (node (lf 3293461) (lf 1062960569982451786) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204363) (lf 3457321) (lf 9003002018643323879512) (lf 1204363)) (node (lf 7046897673) (lf 1135006070465789976) (lf 7046897673) (lf 7046897673)) (node (lf 120410416439435) (lf 16643981396) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930605) (lf 9395896332) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112710479093893) (lf 3260753) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816619585683) (lf 138548935098396) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843418129) (lf 76972794044428) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007157) (lf 8707809040083765051412) (lf 2007157) (lf 2007157))) (node (node (lf 85771907383428) (lf 3383707) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115288719541) (lf 100067638165556) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426882073) (lf 972868785353195558) (lf 66526426882073) (lf 66526426882073)) (node (lf 1121531563521802424) (lf 14093533254) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 121506572181645) (lf 7379400270195359711248) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 9150503900445091135552) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 129749620686943) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 8117513249515194957880) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1105927) (lf 3522863) (lf 1105927) (lf 1105927)) (node (lf 837765199679471754) (lf 109956800512024) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132458688525) (lf 105013293342740) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135039063399416036) (lf 909804095912099852) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892722831) (lf 3539291) (lf 13892722831) (lf 13892722831)) (node (lf 101716973740181) (lf 918839882200645676) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410953375891) (lf 122605479264276) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576181) (lf 11140726822) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48929945346057) (lf 11678277678) (lf 48929945346057) (lf 48929945346057)) (node (lf 16845856947) (lf 981883680853753908) (lf 16845856947) (lf 16845856947)) (node (lf 104576584825608357357961242) (lf 122608700489796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 852048) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319063) (lf 819734302656217104) (lf 1319063) (lf 1319063)) (node (lf 47833655336967) (lf 918844280784126024) (lf 47833655336967) (lf 47833655336967)) (node (lf 8929278100447367282850) (lf 14093533192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050873) (lf 990899676335702084) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1138699) (lf 3506491) (lf 1138699) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 16912449560) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121509793849485) (lf 122608700391432) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 9932685332) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389081661512728584) (lf 3309933) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 135802102669491) (lf 1135020364117164076) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135158293) (lf 13154902084) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 134151828045866) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107127827) (lf 1080973872671359048) (lf 6107127827) (lf 6107127827)) (node (lf 16980025501) (lf 9150449851752004452406) (lf 16980025501) (lf 16980025501)) (node (lf 9224371956382669815962) (lf 129749620613190) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180253) (lf 828753596270444582) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214830097) (lf 9298086833846011674640) (lf 2214830097) (lf 2214830097)) (node (lf 48933166964745) (lf 927853679062138956) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 107757508788232) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 6979977286) (lf 3326211) (lf 3326211)))) (node (node (node (lf 24740957888523) (lf 3211591) (lf 24740957888523) (lf 24740957888523)) (node (lf 131954281660560) (lf 900805693018800156) (lf 131954281660560) (lf 131954281660560)) (node (lf 44535523106831) (lf 12818939916) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248952557) (lf 8117396136133673811988) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161207443) (lf 3408249) (lf 14161207443) (lf 14161207443)) (node (lf 4362543159) (lf 102266258800686) (lf 4362543159) (lf 4362543159)) (node (lf 103366625961301253300994070) (lf 14497079384) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445950943320) (lf 118759604551736) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51129237020685) (lf 14362632278) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441187619047669792) (lf 105565599039546) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 139103053766861) (lf 134155384815696) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056879) (lf 8707746009480191049784) (lf 1056879) (lf 1056879))) (node (node (lf 3691372583) (lf 100059182366744) (lf 3691372583) (lf 3691372583)) (node (lf 14497161412) (lf 1080977167783460942) (lf 14497161412) (lf 14497161412)) (node (lf 7181262891) (lf 118754235842568) (lf 7181262891) (lf 7181262891)) (node (lf 3424537) (lf 990910671452045392) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155655) (lf 3440925) (lf 1098999263142838352) (lf 155655)) (node (lf 127005875364007) (lf 360472) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918146) (lf 119860592590926) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943819) (lf 81373255860236) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740957888517) (lf 3424585) (lf 24740957888517) (lf 24740957888517)) (node (lf 63225610002451) (lf 927827290783072284) (lf 63225610002451) (lf 63225610002451)) (node (lf 122059683872910) (lf 882782499154460684) (lf 122059683872910) (lf 122059683872910)) (node (lf 7718199347) (lf 8117450179329202356244) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 113261375242286) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108007568621101266) (lf 1564776) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 113643749955257345633878072) (lf 13153910852) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10478164980977407000588) (lf 16644333688) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581217) (lf 12482936890) (lf 1581217) (lf 1581217)) (node (lf 121510666272924) (lf 1062972121699680338) (lf 121510666272924) (lf 121510666272924)) (node (lf 974959) (lf 1062950674377523256) (lf 974959) (lf 974959)))) (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (node (lf 162734700691464) (lf 1080963973643681816) (lf 162734700691464) (lf 162734700691464)) (node (lf 8634058123378647646346) (lf 131955757547606) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110016824881924623630434348) (lf 129751768203276) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 918820095354028164) (lf 3293523) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8929061900174174208146) (lf 918833285130780716) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12396716465226540187664) (lf 14966489108) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 68727597867061) (lf 990873288862040084) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 1335363) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780468) (lf 7896071253637961613364) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136903762043081) (lf 882803389875388466) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389615707) (lf 16375513158) (lf 8389615707) (lf 8389615707))) (node (node (lf 270359) (lf 79170474704912) (lf 270359) (lf 270359)) (node (lf 97926681115941660810297348) (lf 9298086860234290741312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 9932275720) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 9003002001051137835064) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4765048839) (lf 3375413) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964941) (lf 13690830872) (lf 59926403964941) (lf 59926403964941)) (node (lf 59929625501773) (lf 107764958093380) (lf 59929625501773) (lf 59929625501773)) (node (lf 1957999) (lf 990868890010124300) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 3162467) (lf 13892968591) (lf 13892968591)) (node (lf 16443187381) (lf 109956800512044) (lf 16443187381) (lf 16443187381)) (node (lf 1089990970752647314) (lf 1062930883168428052) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982863588) (lf 134151559610406) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 48932092846089) (lf 963870386754863158) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001260109979) (lf 119858847760436) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139083) (lf 990899676537126980) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889558125) (lf 129756465823826) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269903) (lf 7527172381168909221904) (lf 1269903) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 113263120072776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 16375513096) (lf 7852630117) (lf 7852630117)) (node (lf 17248952513) (lf 945863680867319876) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9597722763) (lf 3473729) (lf 9597722763) (lf 9597722763)) (node (lf 16040452263) (lf 10469343260) (lf 16040452263) (lf 16040452263)) (node (lf 130306960629901) (lf 14965932040) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856946281) (lf 120956211920916) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1204243) (lf 3441009) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 136347495596076) (lf 135801968418983) (lf 135801968418983)) (node (lf 48933972254741) (lf 1826886) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880279) (lf 11946033202) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550643867) (lf 113255335444515) (lf 12550643867) (lf 12550643867)) (node (lf 138551351476380) (lf 112162400469046) (lf 138551351476380) (lf 138551351476380)) (node (lf 68725718605901) (lf 1004421477716131914) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050869) (lf 9002956955159259398182) (lf 17249050869) (lf 17249050869))) (node (node (lf 10805813393) (lf 117657408552976) (lf 10805813393) (lf 10805813393)) (node (lf 57730333745221) (lf 1135019264605585484) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121032807) (lf 120952453644296) (lf 8121032807) (lf 8121032807)) (node (lf 3408145) (lf 129749620686918) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 9002984000946279481426) (lf 1204357)) (node (lf 1035927981531652258) (lf 864790088797028376) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385788735498) (lf 136353267253326) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 91268860657676) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000834017453136196747268) (lf 3260747) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 92487031319405306755432466) (lf 1080949679992766492) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62127843434573) (lf 1004413776973873164) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443662515) (lf 972858889278636052) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 1135002771931168814) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568553951382) (lf 15839256684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283609) (lf 118760409858116) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537361549) (lf 864770297587499024) (lf 10537361549) (lf 10537361549)) (node (lf 565315) (lf 131953878499386) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 118754235899992) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 909828286778523704) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409392645) (lf 3457325) (lf 1409392645) (lf 1409392645)) (node (lf 32438613270539) (lf 900825483422728216) (lf 32438613270539) (lf 32438613270539)) (node (lf 51132727140427) (lf 136354072559706) (lf 51132727140427) (lf 51132727140427)) (node (lf 132507057873101) (lf 8117396131735627300876) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5301739535) (lf 3424599) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864371) (lf 900819985864507436) (lf 64325255864371) (lf 64325255864371)) (node (lf 50033483997203) (lf 828743701672427540) (lf 50033483997203) (lf 50033483997203)) (node (lf 112434676557187077582389332) (lf 1098959680724336660) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159251) (lf 105564055535640) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261812) (lf 900818887158333492) (lf 136352328261812) (lf 136352328261812)) (node (lf 136354006221000) (lf 122607895183416) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980599027) (lf 120959835799626) (lf 16980599027) (lf 16980599027))) (node (node (lf 221199) (lf 7379508356586416799760) (lf 221199) (lf 221199)) (node (lf 125907571875973) (lf 117660629778496) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 11408850952) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 972885277557702724) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13745036271623) (lf 3424567) (lf 13745036271623) (lf 13745036271623)) (node (lf 164933992292364) (lf 117653516222488) (lf 164933992292364) (lf 164933992292364)) (node (lf 51132458639373) (lf 81370235961352) (lf 51132458639373) (lf 51132458639373)) (node (lf 110620845065368920025317422) (lf 8707836057283482812428) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 44531361898505) (lf 3342691) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 1117002666804314156) (lf 1499191) (lf 1499191)) (node (lf 64327403610195) (lf 12819185706) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135041812513980596) (lf 11409080362) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84628054252196339615170568) (lf 12886237248) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16980123835) (lf 7084387493895012302902) (lf 16980123835) (lf 16980123835)) (node (lf 120410684874907) (lf 1099000917779185732) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619420) (lf 134154915053656) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1564823) (lf 112159850332176) (lf 1564823) (lf 1564823)) (node (lf 48933166964805) (lf 8043744296414825070664) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 909828284765110280) (lf 15906676933) (lf 15906676933)) (node (lf 3195139) (lf 9002983993249698086980) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11476787339) (lf 3178821) (lf 11476787339) (lf 11476787339)) (node (lf 12953444497) (lf 98966515908636) (lf 12953444497) (lf 12953444497)) (node (lf 1062970472097464460) (lf 122610042732552) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 70926084153425) (lf 7231871355800711905300) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 5570207763) (lf 3539313) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 16107044908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327672045589) (lf 655423) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 129754318340146) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627467) (lf 117653516222499) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 12214501430) (lf 516151) (lf 516151)) (node (lf 51132995575837) (lf 1062960569982378058) (lf 51132995575837) (lf 51132995575837)) (node (lf 139104664527069) (lf 1062947375842918450) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 319523) (lf 138548129792016) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 131955086458956) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161865) (lf 111057654333448) (lf 7584161865) (lf 7584161865)) (node (lf 3522833) (lf 1062960569982255178) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 1098993765584797778) (lf 1204359)) (node (lf 3825524745) (lf 12080021528) (lf 3825524745) (lf 3825524745)) (node (lf 129207314784459) (lf 1080981565829988436) (lf 129207314784459) (lf 129207314784459)) (node (lf 68726792478797) (lf 107761535320076) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 86321394720901) (lf 3178833) (lf 86321394720901) (lf 86321394720901)) (node (lf 133602945179827) (lf 9150566931048665137180) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843434513) (lf 1004421473555382284) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 7969939277134040809492) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516339626131) (lf 3506557) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120705081) (lf 7084369478396991160372) (lf 8120705081) (lf 8120705081)) (node (lf 48934106603545) (lf 16375513183) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153058410315284696) (lf 134153572876356) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10805813389) (lf 1116971880478343184) (lf 10805813389) (lf 10805813389)) (node (lf 1614019) (lf 109964048269376) (lf 1614019) (lf 1614019)) (node (lf 1827035) (lf 1062970465587028060) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 101162049732664) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221601413) (lf 3440943) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649227) (lf 1080969471201902616) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551710789) (lf 138555109113976) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091597) (lf 882782498147827724) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9731956875) (lf 3440987) (lf 9731956875) (lf 9731956875)) (node (lf 11363716797751741530132) (lf 102260219002924) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 102158438020455122562727954) (lf 122605479182356) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187076642734132) (lf 107763280150566) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14429905047) (lf 837759151358033948) (lf 14429905047) (lf 14429905047)) (node (lf 11585104751532957843482) (lf 927840484922605620) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 67626206978123) (lf 107758515437636) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 14093533264) (lf 16846315739) (lf 16846315739))) (node (node (lf 516111) (lf 8855247882485865283600) (lf 516111) (lf 516111)) (node (lf 8412634141899923931268) (lf 138551351017536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 573448) (lf 1925283) (lf 1925283)) (node (lf 8658034801) (lf 909834883848290372) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 40133852274697) (lf 3359035) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594852390) (lf 14630469656) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871749) (lf 1826824) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194287) (lf 97866467393556) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035172900632860393480) (lf 3178861) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 13690830892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995624981) (lf 14966734898) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147495) (lf 120957688315946) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946378259) (lf 13423108168) (lf 1946378259) (lf 1946378259)) (node (lf 12953493661) (lf 7527136373262611120182) (lf 12953493661) (lf 12953493661)) (node (lf 8191345281055680184474) (lf 120952655151174) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245805) (lf 15838576744) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8191210140627507527822) (lf 8043708236831480463376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729796874311) (lf 131954818023496) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 1062950674377408520) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 1062957271447568452) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624500363) (lf 3293509) (lf 13624500363) (lf 13624500363)) (node (lf 12886327440) (lf 105563585773596) (lf 12886327440) (lf 12886327440)) (node (lf 44535523139655) (lf 129749620613128) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323209296) (lf 7453313349478921994260) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013707411) (lf 3342709) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 1135043453861691436) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 14094426194) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 111063023042616) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286173) (lf 688195) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 136351656640566) (lf 1564855) (lf 1564855)) (node (lf 12839352759550854397980) (lf 122610042732624) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 9445872513900345131228) (lf 7748515317645549535288) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1400995) (lf 10469212184) (lf 1400995) (lf 1400995)) (node (lf 14497161412) (lf 9298276018015710412876) (lf 14497161412) (lf 14497161412)) (node (lf 7449976939) (lf 6979977224) (lf 7449976939) (lf 7449976939)) (node (lf 3326229) (lf 972892974139195472) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335435) (lf 3522857) (lf 1099008059235991656) (lf 1335435)) (node (lf 162731479318536) (lf 864791188308672536) (lf 162731479318536) (lf 162731479318536)) (node (lf 129206509461643) (lf 16912449620) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722466349) (lf 115458116829196) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 702640716170477700) (lf 3162451) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133603213631667) (lf 900815587817930796) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843385361) (lf 1062926485121916940) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727597867123) (lf 9002956945263654748180) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 98966516703378) (lf 3408255) (lf 98966516703378) (lf 98966516703378)) (node (lf 136901614297269) (lf 9150404814656219037748) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426865737) (lf 1062940778773078054) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410315055288) (lf 14496235590) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14832345237) (lf 702640712344371216) (lf 14832345237) (lf 14832345237)) (node (lf 46734412161093) (lf 7896134310629814681664) (lf 46734412161093) (lf 46734412161093)) (node (lf 942181) (lf 1099008066416705644) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 9002956965054864048184) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1006706695) (lf 3162419) (lf 1006706695) (lf 1006706695)) (node (lf 1053944579064422562) (lf 963880277192015896) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928551710733) (lf 1826879) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080994218402152652) (lf 7969903243938975268876) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11745222795) (lf 3244381) (lf 11745222795) (lf 11745222795)) (node (lf 12148170901) (lf 12885426220) (lf 12148170901) (lf 12148170901)) (node (lf 133605092909203) (lf 945837291984273428) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 118758396592166) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31337759285257) (lf 12080021539) (lf 31337759285257) (lf 31337759285257)) (node (lf 12550758555) (lf 12080283700) (lf 12550758555) (lf 12550758555)) (node (lf 104576584825608357357895706) (lf 945863680263340100) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 15838576720) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319055) (lf 100065222246416) (lf 1319055) (lf 1319055)) (node (lf 56629748359175) (lf 7896125307828606435400) (lf 56629748359175) (lf 56629748359175)) (node (lf 1876069) (lf 14496235528) (lf 1876069) (lf 1876069)) (node (lf 17249050865) (lf 107759119499332) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2885787659) (lf 3350935) (lf 2885787659) (lf 2885787659)) (node (lf 11745452199) (lf 1117024657037197336) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871693) (lf 12818366472) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911023) (lf 111060607123476) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389081661512712200) (lf 3342701) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 101717107859607) (lf 117653516222508) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133264076869) (lf 13154115652) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130803) (lf 101167015591986) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107127819) (lf 1117002669690388552) (lf 6107127819) (lf 6107127819)) (node (lf 105565599989916) (lf 7527172402059630149686) (lf 105565599989916) (lf 105565599989916)) (node (lf 1810525) (lf 134155384815686) (lf 1810525) (lf 1810525)) (node (lf 16980599021) (lf 7969822193439333613606) (lf 16980599021) (lf 16980599021))) (node (node (lf 4362346525) (lf 963849490866536464) (lf 4362346525) (lf 4362346525)) (node (lf 57729259986953) (lf 113263388508236) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 972885277557686280) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 129749620490310) (lf 3178765) (lf 3178765)))) (node (node (node (lf 42333143932939) (lf 3227975) (lf 42333143932939) (lf 42333143932939)) (node (lf 131954281660560) (lf 109961632350236) (lf 131954281660560) (lf 131954281660560)) (node (lf 61028197556295) (lf 9396019212) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753663541484) (lf 828743702276407316) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013756563) (lf 3424633) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 7379562416274619760686) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038939215151126) (lf 14967046232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943288) (lf 120958627840056) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10477894764999764770828) (lf 14362894422) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1441222253865320504) (lf 7527172404258653405242) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 121510733389981) (lf 1004421478253002834) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056863) (lf 9002893914660080746552) (lf 1056863) (lf 1056863))) (node (node (lf 6912598055) (lf 105557411594264) (lf 6912598055) (lf 6912598055)) (node (lf 1769673) (lf 1135020364117213262) (lf 1769673) (lf 1769673)) (node (lf 16040960235) (lf 1062968266563715080) (lf 16040960235) (lf 16040960235)) (node (lf 3473689) (lf 118754235842640) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p33318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x130a106c1f50419143e2cc850e8a1b1664286450b8b32142a174c37705d10bb61bb82ec855307e415442a383f20a8a153c1f9054d09160fb8244884b0e6421244278732109a263c39b098d141e2cc85068a131664284512d8caa40e22aec5970ab915662cb85588aaf165c2ab455b8b2e156a819c399206543c61cd90f0a1cb07dc87250698b3241a2847c1f9211d41d61bb9074a25700e4448512988c2190a893c19f023d1ff648087fca24b19b477c4811902206e2891c033074d206e480881aa243214c458c8c51161213e480884ea23f01240eb511d8d660e9c43b88f49ce703b47b34e6f9cde39ca88dc26100de090288cc7f511e9445e2f0871891a7173c46951158c5a18cc2de511382e20492135c7ad04d6075a2d8c0c3017e00921d3c38f074d006e2d8801b04214166883867e9ec73d8c26784e909ca3a0a7b1cf6309ba13647424f639d2e13c47e14e719ce20c5482c4e71945e0c0c5aa44c587361312737ce6f1ce213c47b14e6f89ba1364737511189ba3f12887c4f109ba3f1a886c171016e075a406c86d1019442e0b0872d095a14f2875d0eb1e1a396c26b8f10a213148c28a8a54a0373f3475184ed2035441e32986510b7923fe48088fea20b0c6c1828317143d440e12f823ea20320fc43750ff9d163f3c2688fc8a1fb3aac7ea84db202543de3c887990eed3d9e1c78033022643341d344c58d3213125aecb5d21ed3d962cc86eb0a1939ce7398f6709b63d92262c103098943ee2b28c2ea1f31efc84990ef0b7941be01b906e9053217c41443bb88aa0eea5aec31506062d7287bca2905fa28e287ac0f9098d43ce2cc852aa1e3165c2cc84c0a1df17842ef87ac851b07cc14650ed873603e426250eba1d6398c2698e66a1d713b426d8f42a1271efc84950e98736131282cca2105fa28ba419d0591065439e056825aa1cb183c03b8242840707bc0208202a1c7197c32d85bc87470e3c1d1423383e2017c11950e1938e29ec0408ac2a1bf437c7e683df1f5d437e1f483d31fc540de2928bd0963f147428d8bd8962f2c5c58f8e39086e394258fcb17163e10d471d4b2b87d217141d34b1f88762c5e7218e41089a38d250dc449088a10cc7da47dfa0a61f7a506d037141a286c58b8319163d286e17f83071655283681b8a1b141a0c0450750dd8f321e3c38f50db8f661d3a86cc3750d161a3c1a450d7887a10e47e950d583e2019411950d38b920ea243bc8c310ed1fd646187f4a1a31dcc36550cf871e113c0be90732116433643c87f790be1fda865c5ad0b5e1d02864c10f0305431e3cf879b0f32081c17881cd04d943163cf879b041209b2861c64b06e202b412c50c18f6a0e0285fc38f088617241d250bd80be420285dd09f0f7a1eb285cc14109d2044a85bc065046120fe484883ea16b42d430e861f17e542d656b861b15e542ce05e80e4a16316f435c863aa15f040c26442d586de0b52856c02d074942ae0368422a15305a40b28422a14f1664322802502c6075a852c8612147247441950a18382074c07248059222201284fc7310e5e16f2054c6070cc50296052800d015108460fa8210a13b01b4212509b835e036a84cc43f086e38da244c59b018e12227e0c06d084d392e84c8fc1089e392a84cc44d08a638da802ce47200a11447de509786de07f4325825b03660b5a84ac3750e7a424e32887aca123165c1ba873f0f59423e34c81030549423634485bd0dc21b32845c2b109e203b408a5089806a066c08d47218e6a1eb238ec7210f221c72843c1a1014d42163df8776915b22b448e87f8a1071d242298628a10300a422580d3011941fe3a484ef0d6941f62fc8624a0f717ec1238624a0f30cfc0eb507790e6236647c88d88faf1f5c47986b4a0eb1bbc09b82ec91132224484886ea0e7172c01984f1075141c62dc85a920df118c1dd506d8d2e1cfc153506b89ba03bc08a50698dde04dc28547f391c61fca833c88912121f7a832c1510e0a418e40088c5120918ae1b781290db60b5c382884d123a23ea092c7330ab1047e092800f023d189e035809e8b3b18ac2ce8626a0c3416c08d505f8bf210ec314505d80d6097c120505b81ea03cc0eb44898cc212221dac397076940d60fc82c3206941162cd84889107230c4414821a08a208282cc91d11c9415e484888890f70e5c1dd47cd8f9a21ea448c397112141562fd85f91da1414e4848820a0a30b14826504f90fa222a826c385065d22963eb88a4a09717641e348d388c20eea3e8c7d111a521063eb884090fb1f4443e5049911a23e445143b9872e0ee2823c7db104d411648488d69033242c40c48918ba20eea3edc7db1121410e72d82c51de5208e47c8822a08303e409147eb91d61faa81fc1e7012e068a322c131026a0092320c6450b4e190281ec133025e009281dc73302d2156281cc597082212220dbc1b7035e1ca419b875110ae2474486438386d60e0a15ec2bd01ee0a92368c08101ad1b2e36885a90d9540de81b903906260bec50f5039a06e2d7417c8a38a06f0c3417a830b145140d607b868f054940ce0b28169084d3e7e27584d31f3d40c61e883e907ce3792817c2d9065140b62498bdea057126c24689d8a05312642478bc6a04f012402581d6a04300dc8105025899a137c74c5023a04640940148e06a04b369c811c02b005e3682810c4590775) (ReplayFast.packedGroup 6 0x472e61989ed092e303a8e4c661018e122a8d9c12d236505861158160a38f065482d51c5807204828e1c33710b2218a8e0c06b237f1814120453f8e5a14fa8dec9ed181e12545ec50c982b6159486448e59196239284dc1dd0fda202c84d50ffa1fe05fa8dad1b502da0a828ddc5cd0d9146d684791b5054546e63068242a36f1c9c3a8515fa2be0622836c2a720da1a642ac51b58d2e15628d2c0f70541215609b850c8f1b21543c650c38456430c8d28336a3671b7416a51b1883205c42ad51af882246b63c787932357156c8d4c1c72089469e4068184a34b216441a515d82b21ca48ae8184901f1ff440740418082176c85c51a3901a1d3a8d0c035013d467e0ad853ca33b071c2ad519ba0b604828ccc7fd10ca0e028a4c7332291465e4028184a32b18dc33f51938b4e16d43664181821606028c8c4ad0a71463e1c18185231b202c4344165812e429a0b1c16302ca00928c5c12902a143b634690ec8fdf17bc02c86730fde037a8c4c1d705ca09b2472c8e50ce9461e23891858ba21b328c1c62923031f8c46f517f8dce1eb2240c64d09011a4e34987ac84b3193412c517d8f4209b28bdc605047d45e62e883b8a2ef1ed48bac38322e71d448b8c8f310c545be1158336a2db05a48a4516b806e0ed28b1c7bb22c545a61c09167a23a05428b2d03d05dd44fe39f855c81b70e0c89f80daa2c745148b0c8ef0ce9457e40387fd029922ce4598802a2bb1d44406c80d123105860b0872d066d14fe0b0853ea2b710442ab509ba13606128acc1a5066d455e2e783b2a2ab04ac0a851538f6a0e0a8a8c7750cfd1fee3fd814aa29f05a42ad514d838e03928a5c15b0ad61c9c29f51498822156a8a3c4110911443647290a310ae443412c477d82e61cfc2ad46798216060a339c6790efa19ca8a2c1df22871eec1c151418cae19fa89fc7ed10d144f61c1913b849e20bc4335139891209ea89bc159030944d603680a6a2671ccc2ad48ef90d623ba898c1830ff720143fd511d900221a2886c1af066d442e0ad8727095a14f2882c38506cd440e326825aa1ff037c3f58808a1f3229443a50e78e4e14f286bc4391e15434e47988e0a19f026c0d150c19052205a85ec47308da10442c44e81825605326d5cdab1d02087475650b98fb22052467c1b9119d42de06d86750fdf1fbc47750b18caa122a856c5cb2239426647185a2a127195433f40dd815e0372845cda709ba371a841c1030d320a9a83fc1f521f109ae1bc826aa0bb1734858504b9ec643fa802c02b217118ae183862a9c97171c83f4b5d8b8e420a595ce4b20091b460ee86d0924b165c88649238b22442a490c43f21ad247e0168b2a8e631cc4849491d83ea440a1ddc3990775246e1b890e6922344145ae490f86d64302485c38f21a524261c790ac920300cc86748f98bfa42da475c247217923161c8904a918710c484c48bb8066422a436c1f720b909661b88258846b07c411a423183e208c2207c393081d0f0e1c883c287930e441e442d786de0b5a12dc37104b509561b8825488170e4c205425d86e2097212bc37104ad0a460f98290851f07cc147428b83e60a2a1c0c36b07010dfe1b5837e86fb0dac1be43a5871e0e921d0c38f07410ea61c783a8896b0e5425a43c587220f121e3c391078d12ce1ca84b289730e5425c453b8b2214ea29fc5910a7d12062ca84808a73164429c481390da204a435c86d10d521564368854907b21b441e481f90da207a3f7c86d0fdd06e646281b8901723144054895918a225242fc8c511751fb646287ec90032314400400990be00223f1c85f0fc5211642f88448fb3230c3ec47e191861f82453c8c3114d23a647588e8907323ac41c482f91d620ba40ec8eb103922ae48088aa9097240442548af920222ba443c901110d23ce488890e916b244445a485992222162424c911109120b6488882c9197247446547dd923a1f72459c91d1165215e48e8856909b247442648e391c623ca460c8e3118122fe47c88be913723e444d488d91f22232327c90b0c9d22664858898918f242446347cb92121f2a44fc909113d1e36492878c91c3247c3c648cf92461e32466c9210f19232e48d878c8c9f238432745a39196168a464c8c90b45231e46385a2902f233c2d14815919a168a0dcc8150371204e40b81b8901f204c0dc47dd901e06e2004c7dd00111f663ec80088fab1f5400447d38fa600223e7c7cf00111f2e3e58008a25f11cc213511b807221ea19ac36d06690cde1b683368a7b164429e44ff8b2613fa27ec59309f940b624c902c88130e4c204440d87261032203c393080d12de1ca84b6a04b139c812511383ee446a469c39711a543d62cb9112824b165c092506f872e41ba86ac39b21e943162fe90d48187030c86250a9873242a2855c399215542be34c90ae9f830e647e05073871e41ca836c1f920d942761cc909ca0e300dc838503b8b0240ea136c37904d908f60fb823c848307dc120423f83ee08fa810c39920410ede1cb83b68aab165c2aa43b3872e0eca214c3990851108e1cc842288430e6421042bd83f20af2243c59b090d12162cd84848917166c24542eb86ee0baa177c37705dd0bc61bb82f089830e6c260434986ea0d22109c1f50425083e0fa820e842b07d410a424383ee090a150c1f905410a960fc82a489930e6c26444c38736)) (q (ReplayFast.packedGroup 6 0x483c9288c7d0f560aac66e8ae1248e328c1ba83770552003c073801d19ee13643418b0b23ea1aca585c03309b223d43fa8877022a41cc0bb842b014d2b869078cf709b21a0c155838f0b6a48a46678ae11a1e2c2c8d28d070d6a23c444f84b70a663f0467485fd1709341e9078cf70d0613642da9229199e469468347f18f961fc28d2c42b08ce117c6808ce900ca17f429a84b720921032683c74324812e1600081ef118e176c6834ae195c22c2e92b8b0a95c32b84585c2bf19452b862da920f19ee136434182ab161623d435a874315c12c2e341926695c30dd41b98749243a34023d5d20f06ea0ddc1bc837305424694151801d0b6a1a3c1228ccf06c233dc66e8ca309b61e7c1ba87ab0f2e0de41b9835f034240ec6808777244e33a429a8b85161608ac570526790ee499c2159072a4cf136c4538877096e41cc29984371f8233a2932c00f003a028a931c01501454986007801d0141497e87c84b4a4b31dd432152418b5216d4321522986ea0de4920522788be489a5aec5fb16b9338e29a840c9997010c1434c5f8f9a0f1a143c477078d00060008c5f18a600a463e400198be00041438ccb1a0e338c629925907be33749319229199d317e62f82870856332c1ba837706f20834107803d002a16b41228d0719c6314c6678cdd07be498c63e805f24be115c6788ce908ee17f4930525f86ea0de46658377041e16b41068015048a317c6678287007a341c6718cdd18a60f7c92f9263885611642328cf119d2343c2fc847700ca4986462904fa09e102a92fc7a90f2e0de41b990a10cfe09fa92ec00b0771317e683837919960ddc10785d50b8a0a1c2158c5f074a21c43e8925d0cca17cc8fac6f123e949761bc837304f1496e34690e8a4b300b4629525781da03bc66a920f19ed49564418814a4a717f486090c4a45b16b4321522986ea0ddc1bc823f245208f2143d22d050e494668385c519b90a1e665922d050d493e2e686c70b6a18ea924c5a50b5a18fa923c37506ee03dc15451eba0c60532143c28719ba47ac8fa52438c064272917c5cd0ede1b1a8fac37706e647ce488832d19b147ae6718d0706ee0de41fe8c53041a083c922800b002a005c2d685af19aa0dd41bc8245199e07cc02183d10bb20e3c8f5886f0f9a0f1c1e4847509ee10948748ce919ee17f491751eb871e247c48491eb1a2a0b243898ca309ce33f28f5c4eb09b213c46808cf71946131c08e8541033a33a421c8c7c87fb341c66c821d18a50a1e14391f319ba47ac9218ce31a0e0f448fa92470e26314c6518cfd07fa050450851f5850e47cc6718cdd1a0e0f4466c83fb23e9490e1bb8373141a490a8f5cd0706ee0dcc68a91eb16961bdc921c32919b139ce2788e728d9316d436451f38556490c66a924f19b247cc1559248a48f17346718c53008600b468383d10bb2073c3d292030a1a33f4923876f1a02137c1d3886f0f9a0f2427c90ed19ed493e155837506e60abc8f88d14a48f0ddc1bc92470d9d493600580170241492e3b886cea4930dd41b991f0a3e70ddc1b991f2a48b0dd41bb837924920832143c37506ee0de41438cd5248a492600b82a9248f16bc107524586ee0de4106524386ea0ddc1bc82a3054216bc00b821498bf0f441f48c5e850f0a1c683524180d609125a8c5ad0baa427423a83c68513017c046428798a607cc1ba837706f208341078cdd19c6343c01e80150b5a16bc2ea838f005a0fa41228ccf0bf60a1c674842508ea23143e6887d10de23244848687248233da143c5fb071e07cc1ba8377086e01941d2886f118e1f2c144828716a149061bb8379089a11446808c7d0a8201b42638427002e16b410a522d99960ddc1bc922d0b4a083a91fc4310c4948f62fd88c6a477002c1db52398bfa102a91ad23516d148de007887aa46b0bfc1838b9ca467002c43d522da45a332a918c8a511011f3e43e87cea45f1a1c463522d86ee0de443d800b041948ae8158bc70922272a914c5ad002a0852913c6031f8148962e7887a878717641e152238a823f02910c0650bfa103290fc775243b06841b1521b82fa2a3290cc6f509d21aca90bc5d120dd485642988010299484e232887aa4231a34363520f86ea0ddc081869905514836301863aa41700dc43d4bb988ca0eda5adcbb9060e2d6a904c37506f247f2903c37506f245ea88cc11322321aca902c68f0545023e02f808ea4070ddc1b992018e260ca2890d12123b547fe1ba837306c147f6035823ca3f7173c23083b2a3f30f7c2ec8043079147de07c8120a3eb0ddc1b98b1914220bfc59151f3a3d60c9a8f8c77106c147be34690d4a3db0ddc1b98324a3d71e5c1bb87a506e60c9438c51d98a3a47628f4c84d10c1479e3dd80db83ca036a8f2cbd7178e125c4e544bf897e143a349c6970d25478e3948750890302d424051e182e61cfc2ac51df816e02e401251dd82b21ca419a51db8dba04b416b51d982561b6427f50b581fa009214ad03d004a0a541765037a06e42d457751d78ad6159460f51d5860e04a436d82d6a06f42d461a862117dd2c7e28e85231829146658f8a5b1482146452a4b1f963e40dc61451d38c3a1d528e8c1370a1d3ed658b89211f6a11447f940fd820203f40eb51cf8c3e186c57b501b8bda406a4f6c9ed0922303a8e6c37502ce075a8c5c169082e156a02bc0572315) (q (ReplayFast.packedGroup 6 0xe6c8574ce38eea067c2c44ca3870a0ca2541c5970b36259e301842092a3165c3ba858491bf1ed43939174914f1f0c38f47218f7e1c82449c1bb22991676030843d19c514ce6d882b11b4d01160228dc6877f16d4121411388ee274a022c533008a10ac34184dd0226115c23080ef1b7237040be8535096e228c45f8576822737146dd8dc3004e171c2998045075a10ac01b800d095619b408984551b821d241df88db0b3a091c4538dae877f137434180ef11c6229435784b50de21bd427b852d1b7d044e2e38db90bf2224c03f888f20ae235c0898247077e36ba449c4771b6d0efe6dc80611b76171c26e868301de0e544208db708ee01fc44987db11be08f42448967178a00241df881491bf0cc419c8db105620a3a453c46f0c1e090413191130486122c8f08428808b011429948838e2e185e3d0867e8a6700e46d3440d8956157c46f40458c2e371c02288a7118a36e43ba88831b5e17f42c28db900c2137434180ef0a6612dc451888d081a10cc6dd48c58c064962453cc5709ba011400684ab1b8205f446289511946109c81d88a71505328e6e084ab1b7214d421e8be112c31ccc2aa49519b8212ac30086031b72237e2aa8535087a2f82462cdc10956229c32186010c0636e42aa88a98a6a2f82453c4491b75220e30286429053181431f481784be46fa3e7c6eb0b791bce30184248c2f371c26e8dc517c6112c6dd43b184820ebe2d68210836f183c2134045806e00e42e885cf07620ebc02281b7211512be225866d0c4906de005800d004e06dc25784dd1c5112be005800d004e06dc26b84d109ba3d642d38f5b1eaa3d3c25782471dba090412f821b1d8d12be68a8d190b4e16fc2d286171e6a109c2a3821d04363c142578ec68c2f185c3f188df02263d0230bc06121023d022f3c061087e02320dbc1b71cd1168e29882330f861eb20dbcda70b4e16fc70381b71cda169c2d284cf09aa397c7328e67084e151c6538ca3043a086c72c8e53095f084c108826705c21eb438a853088eb16140b4858c879316142c683bd82d21572119c5310dc614a20dbce6b1cda1a0c0db90570fb6235c21f85f9072a08cc40a85db1ca60ef40898e60877b091c72a825f048108ce4a883ef1cc106de21f85f900c20e5420684ad095e39742ec83df00860f244a887ce822717e4336923e808b43440228da71c0e044c735417b86720a9a089d1ed1cc101fe03085f923a101162d485a70b7e009c007800d001603bc8f88683008a37146d0807f1152227c3fb882911e2044c15582b11b620a9c1988339046636ba089cdc50d0641ac35a8e4b02ee1d0c2c68dc080ff0e5425a84b70a66109c6db8db90bb201842fc843f177a25841de90b8808b16fc2d2881708ea03bc2d385bf072a01148f6817b03e60ac408987f520d63c6c1ef8043177a01fc3ec417ba3da3b9a09dc5d907be010c1e3411391ea1a0c35986f1008a1ad490c91ed01de0e5478f88a51dce07cc2f385f10b46185c5de40458d0603bc1ca8d111a1a3bbc15888c5051a0a3c44188f50d6a486435987b10e521bc4379920911521fdc835811302f605e40be813b0ea2244c48b884f037206dc02286f705ad220e34180ef1106229c25b8533084e3c947998f3f199717641ef8cca918b1a0c0778843107e1fd445388f1200a1acc378920888eb169410e821b08ea3c0c9018ec488eb086c10e868301de16a42d385bf0b4a47b49078475054e231416c8ef8a41f16a42d282a50426231615d8eb488eb086c10e8475072a231441388a7096e14cc213921c918b0cc4119920f05b2084412f8eca88eb0f7c0218bbd087e487c21384250a6611d425b92311189487e77b82d91d7548761988ef51e4a3c6416c8339087e3ae476789610bb6091c929520f86623b1411983391d6108ce2fd82470465482634180ef1e3f12d425b84f70a66109c2968f4d1e5a3c7c21f83df1779205e40b821d04363854707920385b2084a8fac2bb0549211610d8e0e902f205c1588e12902f1a0c07783950436383c7098e27042608440f982cf04be0a34708883f108a17ec47888170bce1aca8f8ce291eb6371c7a091ed88960fbc5de51d1887e102a8d2c2d9054943467ab8e251b863c8c8688f3ca31f1fdc08950d188960f645de50418dde4742680c01d014d33f61ba8373243d33de1ba8373058e47c2678c71319bb0b1c3654cd9858e1c4c8684cd583be463a620c7711881333e0788687096d31f62e686ce9883173422f8b858c06190a585c86b120d23de47188da90ef11749114803851e1eae422881687531ee41c043338f5633745858cd919aa0ccc8f64369889a242a199cc7d170a0dd41b982ab058a0b1c6518d1501da00cc342836911ea1fd408a817706660d8a1b4c5cb00660dd41b986b50e860d8c0bb81a1022a34043f9887519e20ea2199cd150d0a172c01980ed05560e3c63e8c4100020da43a186b5241223c447a88f7199e20fc3fa8877051a0a3c08a8113075204a419981db008a1f74401818519e31104678404583de018c0228008970b33f467b8b85058a0b1c65184f11a2933f626d84cd09b2328c67e8d15058a480a687c0351a0f03e408e4b8586ea0dcc5c28d0103420d7a5c2c4ed194600d45c24ce98b4e314e2da86c6970b066c8204ae185961b2a3d5cc7d0f562b841608d149617000410b8c5295c3) (ReplayFast.packedGroup 6 0x34541fb87a30f2a1c7c46e8cff17a61bec5ec4bd38f4e1e5433f85991a6234d469784f90cda2f4a94cc0ef01da34a294bc9d720d6339c46e83f7179941ae94b906b19b54a5e10e8c56a52b17343029276a5271c4c948c2c720994a3e3328c58a2431b74096912109fd4a362cc859721e2130c2d4928b801e0ee2944c66d08ee30324a8c46112a1351623b8bfa93af275c6a28ce109e234626a2cd45250b3c7c67d4d4593ae136c2688d450b320fec29449d793ae16a42e890f11a32137467d49d799ce07542cc81c30b2e166c942906f243a275c261800f11a6499c0728c57190233b468989db19e9275e62b921d03aa070c6408ced19f603944eb8cf4a50b4a1468284d719f54a1e22b80b2a50b3c7c68284ef1a31276e06984770cda276a941c01d085149f689084fca4ef1dc431e51a183364682939d27d14a50af616c82bc8d671374359520385b20a9400b9202a4e30c7c2954f6780660e9c437883f01da0a348ea8f66a4cf1e9c3ca867ea4af1e542cc87a30e3214aa925c385064932de65380071a16165c68a8cfb1902489c92b926719da338468285c5086a134c1d0886f113e333c65b8cd6a48f01ac1204cb7994e0b0c65b523d8b9a492a914c19b18d541ae38990f29ab3066c08f48a989a610d44544ce3a0d6285a669c2d905452ee62e78037177133262cb859b00da10a2660c037077131962cb859b08b242aa46ec3db07a235123f1c1f10b8248f2258d199029912be6b885351b0d022e07886871005001e00384af1506115c6538c650116315a091c01d001a0472045ca8308ae10ac685808b0fc621e42588ce08117022c0698cf481172a0c2cb859b0c0610a402e842b1a16022c0bb8123043a336a257cd13000e342c9148cd30bf6091c2e08cf5095e23743f088eb18ad32f62b58c18851321e43f1828899770e1413f4cb78b9a1dc486841238b2e166c3018429003a0034162812299670e14140863706cd32b624b8ada995711dc2ee4c6787d224224d0c19f12db0b1408f44b18b8a2682206c2ed1221001e2068d1319da33d420680071a2a342c3d387950cfe12c467348158436315a258c66d0bf20e4c2e085990b2e166c2ec847700fe30144b68c090fb620542588cfa881b001c633840c9953067c3ba8c6b870a0b141b34c678b2e338a632c03119c12f26302824293430e9448ec3e907c6319a205c5d919cd001e2068d0b197626840308cb7179232cc2e2803108720f441d2886f0f9a20fc82b8cbd08ee0f1c2ee840b000e00f465485a10bea17f4655825f123a083419882cf05220ce46564c59870a0a02628c5970ee616125e4c3931a1626843d387950b32165c2cd8cbd086611dc1eb8c5108c2332433f85c10bf219b403f8bc912da3024602888b20ae1f6c1d587d111ae20545fe85f30c461a0425886a10de21d0c87886c71d3d31462cd8bde881b103465349a18bb232da206c40d00f607540e1859b1342345462880e518b210344d08c5118ca13546be807b03aa070c6af80e518f2275e23b80d313ad319620689a1248e314668a8d651ae613546b0807b03aa070c63249d381ee0a9a4d0cd151b0235ac03d81d50386166c6bc80e513a510364d08c511a0a31ac78f879d18e633042068cfa9987165c2b28bec881b134c2064cc1887a3c7c2cb8d410a6a2fb2639c07b08d531be302863c98d73c7c03d8d651ad634ec22784d308d62f8a628d12b1e3e01ec2378c51198231ac6c68d8118de35e403d81d50b32070c2cb80e518e6034c66189e898df35e42cc859b24ee3562635cf1f00f607540e18c6f1aea49c4072927318d549c66ba927108ee3552938c5970b36301c2b18771182131be29a9247099635dc93880d318dd49c603d9284a48f14d49234cc180f607540e18d651ace35ac6b084cb18cb03949398c6498a301ec895846f1e3e07540e180e5198235946b08c6518a2034c4f08599198712b44f34cc180f607540e180e51e3e166c6608d811af2274e63989d31ab1330603d81d50386039478f859b18a214d462ccd7518d63554069847713b1314603d81d50386039493885d103a21e8c2cb82cb0ee21b2c36787130d1e0bb45a38a5716e60be469780d318b1268678f807b03aa070c0e58597198632ec0d18cc10a6a4a0c9438c51197a039406989a0a50f32ec6618f1f198214d403d8081250b07540e1859701ca27a2941c5352503165c5764ccf8a6a333a93fc68f01ee0b0c153527b89f211dc93d527d983a166458f527b8b32166c60149d381a611dc4eb89d2a4f3166460a527789f211dc5fc527588ba42aa2eec0470bba0f1a909c0370b9e484a939c0d313c149c62cb89e893af16642cb859b13aa12b44eb526f8b2e118c936c1a10b0d49ae2fc843b0a6a101a934c74917fd1f5e3eb8874a45b169491652678b2e1dbc2338584a4af1194895525388c249462e7911aa48f165c60c4b5d848e2d728c7d18f10f148fe16586cea453165c2cd922380ee183c214521f8d1e0a9a90ec4550165486600a809e8167165c2cd8423084200342d3887a816302c405987caa41f13a45285209a2e21d328f8c5990b2e34328f6c33906bd474607b8120a2eb0b1c3bb514d93ee295c2b58a5ca1a31a3c3674259816a0962857c7bb06fd422e8b8874ea103125c601506b8a3a2d1268ac5990b2e345278fc68d21e1345607c84c29a1b)))) (q (q (ReplayFast.packedGroup 6 0xbc2258c10909614c9e01a811ca64b0e6c283532383f20e6c34c85bc832306440534a61852e0bb2096c6dd025a1e6c3d088af109e4c8a4f8ca6113f6281408789f0a64713fc8d984ab05061a6a990c523140d1c1e34686cc8e071c1c3bd870297fb02245fe531f8d4a1d3a98ec57d0ab53a8e2868ea30a0d4c6e037824087a33ffc7dd83d11fb14c665e1852517e14c5e2ae81c50a1d20364068182a2d304ac8b451b78d5a2d2a869d0d3236d4c5642c8810a62715b43568754a6232b3456d848d15ad3dd67cb8f8107a23dd2987c7290f194bc63d886a525e14c360858152a61716048a75309a3d61c02582cb0509222c1a531c08314c54c1e00e801701914c061499074a5a704dc1784533a6024b4c1ef8532951f04b427f4a65951e29945384a8f8212042c5a04a65821a2a3a530d30714ca2982983c10902162aa2982c7930f420c8c38c530386421c62980ce6926023d62726cf411cc20ac47734e499c921bdc726530185623bb297fc34f06b20a9a3c6c36f0dba1e348ed52fd895a13fa5bdc31905fe2dea698c1e71a613a8e09884c69d1f3a1474783d11d4535de6bb8f0aa5f7156c2aa816d21d1485690a91daa5f3447469752f791e623f284cd0990d69437e42782d69bbf437c6ef52f589262e8a1a2c34503ad4bce36d83070e094bc62b68754901f203c0a652ef83c604248cc814ea5db03fc0eb52eb89262b6a974c17302d6131a831c15120c61c02973c13705dd4b9647f86fc9fbf37e480483df1fbd4b8e21d8ad6a58b03fc96241a783be243a0d2c8b510c506260ad91a7236d061e19c82cc82a7061c0d28188829f054c0d3814ea5c306b40c152df86720d8a96ec1a106cd4ade21692b6a5b70d4405352d98096084a0bdc2c102f545a60f19168a5af33642e9846307694b5623180a6a5a73c9c72e82b11dc54af603492bca5a3068423452a7a54e3c542228e2697cb2f9430e8be6a59f15f43bb5031a06230ca966c17306914b2e16392c98e260cba95dc04b257514ce2998dc6a3ab1ee40f191d4a06329642918c1a9bbf37f48188ddea58f05cc0b48364a58b0cec15348cf8db604a446752c38e26174a90cc00b24314b06432884b05714afe7a082af1dcd4af60c7809ea5770b7c10952b980d2063c05352b7a13a3cca8f4cacf06322aea8ead1d523d20e0295ac50303ad4ace19f8242a563068405252af95522ba43538ae6a55b007404f515f83b6457a532c10d14c94aae36d8704a553117484e52a78886112c70b52a580d6028a57bc6ad0d522bda951c0fb05494a8634290aca53f1a14076828e851b03b4146529d802a0902045c39501154a6e303912ea46f1b9c91b4d8183ca360293ec12d24f9474e3d991d280af078402b4c9ba212326a93bc5cd24ed23762e288dc8e430dd4390510b8aca442a118c2470461330e2b78cc2897f1b9c25f518b8afe462a8a9c1df22a545262be9148a2db15fc8b648f983e223e294bc0bd216140ee2cb903aa5130f5c1f18f06a4f70d841b38167069149e60fa8ec71ca613c475b4c678b8a319a933c03708b244d2118c05f0bf608c292fc541084d48de2dd85b92437191428651e5882a030424348558dde215216ac6db05a941ae8358bd49bbb37748f2513782d21562835c9e9092a301a815c7a10f361a6c8834de38e6e378a6fbc1c5037a068a6f1c169097615fc2ac4de1826212fa6eecddd092a127c6064ddd93b2124c4f54dd98c0e10a26ccd02b139e12545ef4d939b2627ac24c89ce9b27127c24d8bee9b1b2e8c24a8b969b0f2f6c60f852114b936061be90a5123535ae09081a29acf079c05c81d687a736046b383d307be35aa6b3cd811ace37741eb8de09b03361c1e98d811ad5361e6b38dd89b030f4c1f78fac9aff0c7c1074d799e7a0f647914d6b9ad63efa1e9c3e507a535de1e883e31e350f4e1f483d31fb935ae1f783d91f61359e6b38df707a2378a6b3c3e3079a37a269ac693054d34c62cd80bd03ad34be0f1814c999b077c0f281e3131530a62c98c28996f12b42b28e989937296c28b8c28992f19642de4c518d1e1b1a60bc06b0485304e3c9879b0eed30263de8716980b079c04d90b297fb077c89b4bd386020bfc52d49d7898616a491b428d8d0a0a3248fc2b119ad23761e89122895f339c0e181cb20d62374257891f192e001c08389d717a6068c003921b1b192f4e3d387950b36487462884611ace364c33f8bfd1aed247e25788dd1e3e339c3d387950b36247c5e98c931b02001c90e8c5108c2275c6b28d870cfe35d45fec4770cda2ff25e9c91f19ce12bc46e8bd3020e001c64d921d191e49ec6484bd399ce13e42cc8ca713ae305248fcce7123e132c27c9278923f157c2578f1f0386072c649800702fa041c4eb81a3151912be46e85d11e3e247c6739217241631943d387950b32166c232867f095e35e46c08d6b1b3219b423b84f9180912be3d387950cfe166c5e984af181235949448d749813166427c84cb0a6a305c3368d6097a72f4c3d387950cfe165c6c38d750cda30b25e9c5990b2e13e42658c12923f237490b8c651e3e41ac67385970b36359c6c68d7f0a6a484c9338d931aee19b423b8c0891bb41ac67f88dd252e329c68a8ce119ce0e4466b8cfb123e13e434380f1099a497a48fcc5719f6133448f48dd99ce41ac46e9297196e329c666903505b2) (ReplayFast.packedGroup 6 0xcb442a93bb12ae40aa292cbd10a2e2902096cddf01c6004c9e980990126026c4a980e10f521e6c3d387930f420d4c1ac8279025a1b049d28c090eee4b5c2be852912b64f542dd8de11b9104b609686c50d7a1dcc1dc846907324f52096c3590f361e4c3bb857d08c6174c29885250f423eec997895b0a3e0b349ea81f9052e3fdc488812c8a4b0aec1ac87a112b64f5c29293d49bbf004c04c89531bbe1b149b34ddf8f361e4c3bb846307a5004e6ef835d276e004c83f93d98d8a4f6283fcddf12a61e8432a8651213a038c070907f274a4f6c604507f9bbe09cc329835d26be084480d8ddf04ea19549ad93cb06ba3ed200dc7a90f361e9c3d0801b20fd4f6635e9106a79745ac1e953b3a7662f0a95ac95712c612644c24ddf8f424ad44ae93d104ce4ad428f916b0cc2196c84e8ddf27954ad61ac82790cb6198484e92b49ebb4f647ae52b592a6038c070879b0f2614c4360835d256a1dda9edd17506ba4ad29eccdbb042e3af27aecf971eba086c6e853d7865a0aec96953cf8cb23f046fe501ba79236ea7afcf5f1f42086c6e9412d92ae2e5c5eb8b6317a2438c096937692bf2f0c5cb8bd714fe40a48b149538f424f5c4a9895d8d8230224a9d2130cf64f3c4ae80e30136024c9eb83d304ce09bc23380990bfe03843d0932f0a3e254c7fb927712b6257c8758bcc92bf1ea43d384c501fa0b34012921b0659257633d93d092a7257c4ae901b12a54f5e33d80e3279e0d6413c82670132024c31c921301c214a41e9895b27aa42d62dd864521694f564ab90e2a79f484c33d85ff27a60d6413c8661213a4f3a9e9c26727a30d6413c53cf87a64f2e5e193cb27664f229e6ced904363ac29e5cdbb1b7210b46da53c99e7a086c75e53c7993625d29acc60926b12c7e58f8c1ca78b399409f8efc8a4b4eec2925395806613c4856535d8d324d726e4c645272936a63b982cc9b47368c6e48da9005e460e2fd824700be460c04653c38d8a174a9c7d38505994ad63d487a70f4214a42c393c3256a4c5a7ddd38f1f7545d63cd879322e94f0e0e285290b0e151428753c18f76187c9ced39d0ce94efe71984331f213dc67ba83e307ae3dc29decbf1148e148c5f1538b8f724e2c1c053bb8f521e9c9dcc0fd09854ede008801f014d3ed67da8bd8a76b078c52053b3a0522f5a9a8c1e312653ed65e68a7f17864d445204bd397a63ed418c8a24a3d347a450053b183c6077c4fa534f9d32136474352f5972e4bd45d945258f361e849a7451f8a4a2904528851f14b52c7e58f8a50a75f1eec33a53ad81ee047212bc22b04ad4eae851825aa753119c07253a78f7619c29d2c7930f424e8e3608718a7431b0438d539f8f7619c49cec8ef2285442658f910914a1282e5058a0714ae0584516539b95c62e1c60c816116194e6623083faa72f024c04c903ca72b05d40eb5393837a073407253918bd619c29c7c1e303be27da406c72902b220329c6c79b02d64bb41a4480d901a1d429c2d2ed05513ed65e98b76962f14449c242d585aa06b419a4921962e3ed44908453089e3ee29c5cb0b0e054e2684190408cf315c433c53879eca16f29bdc7b926f54e167fb8518a7071244606499b83c6076c4cd50039f2e1bd47cd4fff9f26400c37b8ffea70317fc31d511f8f521e9c6f9911f04294d7608184c69b1b36344e14525a6ba14942918bcca6ff004400f80a0a62f1e6c3d09316a6fb2904525848d148d097605a825ca6f71ec45db53799482124c52552ed8f521e9c07d92eca6ef1eec1c053658b9e0fea987c593261d3f6634782a49bfb02f42434b7b8f722eca51bc48f1511013605c804c944f289c1808a3696b72dec5ad4df380964d926f2cdf31bfa0fbc1eb8de49bfb37f41ec8fe29be737cc7ec83df1ffd28365068efca633215428c521b817204cc02648499092218a7fed319148d2d86095812916c13fde992921a9f7728d40ed8a7691533fac7dd8ff711523ff29bacbb31746123c5cd53738ae615ac5f650b58f521e9c3d0804d0a1e0e6c85a53658f521e6c3d3879326c94dc63038424a6df01a403381d6a6db00dc04f50798f521e9c9a9931b20f14dae3048240a6d301cc0eb536787720f4a9b2d0ef04294d8e01185bb098d4d864fb810f142d4d7e0058015014d4d7660e852117b14d6e5d18b9b091a2e5a9acc353047d4d5e1cc839708d54d4629187b906324d423fcc31926ad1f763ee87f8a6af148c9a553558e4e2e329a9c609047d4d46085856f269147ae08585652691457e085856f22bd3fbe8f58704880b123c2028feea69f1af434d534d8cb6197c3d0839b2646438c0fa82f0a42b07f490a47dd82b61f729a4c1db26920e029a5c10b03c615c4487934990ca21a43fe880b25c14d1e09486db26114d161858b4aa687160c31b8c12a6831ea43cd87a70f42441c83f81f703f24cea99fc2ed05d604cc108533d853e4cee99d82f0a6432bc49908ae2811707cc045533b838a0d2299cc5ff0c794cde0fa81f905d54cd63049246a5c34b840a6510b8b26442c39388b5916a2382999c5ff0c7d325e32e8c96a663042c27a53298f621a943804021826e4ca4820401380260084053532f8f521e9c82d811c89630c2c258412d825a2192996c17306c54cae9958acf14121484573532ba65614942918ac6a657280428f8a048963078c25853298d32)) (q (ReplayFast.packedGroup 6 0x4c9c9867b26b213d44a986c51b92281455f46c58c8e4baa27ac6570ca635fc298401b86ba01340098de104ea4e4c00d865722863ad200dcfbb0f361e849d2867b0a22195c32a86530f26191c1a98a61267e0bbc9a9801b03f60fec362839d07561ddc15f852b0abe143c2558a7909ea460c18a8e09862e296a53ccfbb22be382453c831b13e5382618a89f69bc3013400982750cf6195c32a864705e64d641a98de122860d741628e0894170df4432886910c21ff4405885714164e6c08592e09c1338247dd918325d70df443090a325aa2b6c5508ab3016a07f412d52d5940a3722704cdc9140a299a6f0c013009a224c32b867b26b20d4c8ba855f05e609d43d487a72726144432a8647063e254c0fd911f07f602e46b3839d058a03940ec8de10956457c27a857d1c12460e5d4902b957e28d45808b7d021608ac72a4e0986fa219443088ab10ae282c998939a89eb13d45fecba9157e2e6c51a8b0116fa0224085822b1c1113d61be886510d222ac405902b09ea042c5fe8a46a05740ac5714bfd940e2ff4516515f94ee0df45448a6910c202d49d549538f42254a760cec11b81450e2ef820ea1832d641818a34a0ff04a40958b709f4317f486088f89dab4e149bb4de1865a326e820852a809b01349e98eb4809b004c0268de10646326c9e982791daa198480d8a051cdf2b3456fd2eb15dd2a1e70e82471da528166e98e6f279923565638a050a362b7a3efc10b2691013602688d506b2004c3d093d304f23b541288a871eba36cc76587df1c293b561318278809b235402693d31e06371410b8ec4950f4e945434e6f848e211264dc04d27a6372246ac7a111aa326a6e9cdd31b4138fe76a82471c41374e1238dae9187230c22584431c69368e22584311c7d2356288801327a601348ba82f307961d0c0658de10de2149c191835d04f20b141288263203637241fd88d51b864f3471287df91d61f7c11848d5a036408c2e0866d1ba610ac22a8e6f1b4617642f988d511b24b52737c5c1279a086c8c18e0e9ba7309c52c8bef1532306c095844b22bd13f609584fc9b9341fc6e24d7988aa4dc2096cf931ba60fbc7d0404d825a35e41ac87a1009a257400993d3150e37226bcc7a1025a326e4ae8de0950f4e4c7374a43a70a450a096c04d025a257e9d285309203016c0a8412da7a604b480d866f8cde36dc1eb8dc28cdf0fbc6bc412d809a0aec4af8359002614449e9877506ba1dc416282790cc202ec17986130f4204b45cb939301ca19bc17881d908ae0df452188650ffa24040a8812916c524063308a868cdf19bc4804a43a6f2290a480c9011b81257e1ac8613009a0d7499985cf04f2198432383d312bd04b6323812d17ad2c7e64d8b1ea70b23bc9d7404d8ee24f4c75a801306b24f4c02693930f420aec1788c09065948e60329238a6af134427190129d3313a427084cf1d3143d687a86f29203371c6da8da11b4e24046d851eb826e14aa337cec10cde38947ac8f131cd22404776466f84363b1c7298e0f1d6e2404759404d8ee24f4c0268eb48bb7173c999404d8026378419182f327a617fc3ba82c526ca18fc9ab85ff0c7e408c13c80bb01ca079c0ec82630cc2224c9c985110f360fec1d68457009a01e42ad866f0d0216ec01280e723d636846e38dc31b5a36e46d78db700be170c2ed81ef072617f402390b8a3d7406c543cec1108a47ac9c2821b1e6239a45438f22a70b3aec75c8e53150f11dc0be8a86a3d747ac10d8f5909de39a28f5cec709de394a422c8451c493b067a8821b1d8119be309864721c6406c4ba8985127224cc4a78983273e19bc8f550b59e86399c26e8f54a0572e1c5f18bfd151937869e8801327a64e4c3d0826f065a254e15d82f08d7b0e5c1fd401380261af46f080e101c609d41fd90b512a6485c8ba8eb492a742d43d487a7006e1e6c3c9877708c64ae40eb8eb506ba1e4c3cd877708c634049af80130f42254c8158c0892a742d400987a1065a4f5c4a983fea65f10c46dc52ed9e62086c75d507fa0fe3b1296ad0550c4542d601b83970cae1e6c3c981f5223e4f6400a835d25aa1dda856c4630eed378633d86bda16a37843cd879325da42b41cb84630eee45d416086bd265e3ad675a8dc31b5a08646d94eb59d6a087410b8ec2a65f1e840fa85df21c64cfc1074eb59d6a086c78052ed9bc2482c85652d78b9217147ab511f8bbe0842887c5df04ce084285acde126661194856c3fb00253d7e01690ac9bc3004c07080e327a637841ff803700260eac1ae87a90f4e4ae40eb8d0126be004c9978f5f274a40ae293831f02713d7e362835306b216a48158f5f12a541fe10d8f569bc337849e1502b865a4e3a7afc7a127ae0b3497393849cdf0bbc488495392a614aa680c00f1a0137869b280129bbf39bc10d8f59221e39a26d4c5ed271504b60968b9692a70c7c9d2412d8f764ec49ce401381c2038c4a98013025a1e6c3d082730ca6194404c80930f2636a436093a518121ddc6bf92d708c614a41e9895b216a255c2de4da992a604b43cd87a104ea09cc3c98da90eee45d436286bd0582006c17585311222372628f8f5e9b53038407189530026026c096827504e60264049857d08c61dcc2e983d306a614c43b986530ca24cbc28f895b1b9236a40fc92ed0b7a05d414b911f12223d7a6e4c95b0576) (q (ReplayFast.packedGroup 6 0x315467280d30786128c9f5c89b10fd49662bc8d1724b221ec006803717c64fd42598cf998fe33e4681843327d633aa9fac8a110fa500292cc57910f600dc5f1844918fd43e606984a2997f112464f48c5a7fe337c4628d109503100c6c28d9727ea15042da90d527f6331a444c03127ce22241d248c59a2e15e45408445088210b44628cbf1ad2496487c85950eea4ac432080cb0cca129a87cc8970f9a0f0ca154cbf8b86163c1cc8603244e427431f942d0022009c01a90f906661f3c65f88771a0532fe2c98cbf09e23052462cc8d118a3262a0dc67b0f592a062bc8d170b2a2b5ca0d942f0946128406586650c7e4ccc2fa860328660294a188081090a2a02a19c5911f7e2fb2a18c5950b223234203888b10fa0f0c645542f8b8616542c8889711321f3482b887107860e9448490730742009c001803109d61364204942b0c7e32e4626942d80da427494b80a2997332346b48cb91ac550ae3018d50a83715e42ca85910c8619042fa86030cca128444b87cd20ae0f0c2038d50881f16542c880650bfa103a3e7c63f0c8619543df87330f5a1b9c3e7540d8f9a50329ffc57907960f8c1f783b318b515e69ff8578a82b363c1f68c74a7ff318463a83d91ab531861f783d718c115e69ff8d171a125054a0d866d285215e467581a124cd15e62bc8d02a853165421893e90942227644c888a8af319b42ca8591088e1d242508897113a415c46093e90af205dc9338ceaa84f16542c98c031852509632a94238f8619faa10c51107fd507e3e186e30e2d50761e18c60a837173c6885419802e0472a0bc19f198d50562e785951a2231fc336844b28071284a018896a8271f341e18d5ca82319b46a440a1834212cc05084dd006a32c29ffd3ff19bd4f8e01a93e2a81f21f4a06c3c31a6d502e0698c5aa80b01b405153ff9a2e34249ff9404a81311046cb54078b2a110c33684a0a80b50142208d02a80b4fc42df9405074213ac68153ff9a124fc42df93ff088a00c41d2940590de500e3e69401878633929ffcd1727e216fc9ff90f9005a31529ffd3f11a1231fc2d385bf0b2a164467c887719d610b467283c327fb21fc3e6888d10de102400183a49973343c65c53e78b2a16449f353fb89e24fe62c88c18a7ef0f146ad50f989b20e9c87c84b2a7eb365c64f8d6f10ee3612259c5910b261a0c25953f1a7e24fce1f283e318e94fc66a493ef87de316a9f6c4eb09e2355c6878cb4a7d7180c92f53e98b2a16442fc8406878716542c983c2a7cf018420453e5872e0eac9c353e383360132240c0b509014f8624b8b389f4307c47d0522ba4562f0a40fc81f120d4f7e35c86bf192d4f761bb86e50f594f6e30e8f02836f01dc0db53d98dc61c62813d0270429298e0428a62a3730d048dc53d58d260a8a8dbc6a5236d1a4634a86910f594f4e37387ad0d2a143a786c4d51e194f4626c8f42a787173c1db53bb89524ec644d8872a75f1a2c34487aca75707740408184a74b1cd41a4539f8e4e158c3a55103816a440a9cec1fd123522b60858517029a22b427f539b900a218c1be538f8dc21b7c2de405783ca0bfc8cc8056a717181460b53858f86445436f86b90e314d6637193498a1a073424550678bce419c03f51d982561b643dc838110ca1ff445788ff1a5e476426e8700a23b44749bb53318e661cbc3cc85271d454c2e1c28718a5ef1ef43bb52ef8f0e19da975c6b9181147ce1bb91f2a3d3484c8f452e7817a4b860f380e4a3d301ec19951e78f7e19fa8c5c6e30a19462618592eea307180c214517d88de11ac8bac5cf077120ee0fa826c906745f4178467583ca0e0a12dc64b0cea20cc12d44818c9a120441d825aa2c31ab42b184ad20253f4697b874c9f8f3f4426b8fc698a71734629863ca2bf1a3426051358b4a16b431e502d892e479a6d4c3171b5106260ee8081031140ae01c83b49fbb180431e48958f361e3c33f483b912a20ea257c4af1a153dee3dd916106fd3dd618a82fd14493dc67ba8f711ef60f347c24d0f833a343a4cdc1e113352dee3db8b7a94c31ba453040218dde00827dfc733261512fe37792e6826304c425f4fb98e76462a401c1f310053ed61bc91889733198432a827896cb04dc2944b5596ca0c1418b8b5496cb2d9417e8b989f5b1dc41664a53862a0c5c5294e2b862a2942461c44b086238aa1f3c8c307cd3b367d68ecd17393eb618b831b14613d36311907707410a2614483a49d9b0c545244a87950e3cfa721c45d226938fe24789689c7b385c1238ecc9bc3089440d886487cf0f9c21984451f710f9e71d842d1c850f6e1f38fad07b63efa1f3c3e7079e3f7240ec3cf07ce0f847ee47ff903a1ffa6bfd04b1ec6139c2668e9e97fb40b45f7848da05a1234606415182a244741be4b958f361e8428781c50ab129e645f8872941710d471e495f8ad23062362c0750a9e05d227ace1d085a386a026c06d08be029a00dc01b0026013427a82750cf6195c3628eb50f4225748a1885506a614649a98de51dfa47a44a9ce3f1e9913d602682750f42006c009804d12ba0cb4362867b058a195c9ac917505e619543d487a70c8e4e4c44984f506a607ec88f88551ace14646f28fbb0abe457c4a9857d141640ac5ca49539f6a2ff2362c01b07fd13d64a9832c803713d400d895e89eb0d741ac8fbb00360bcc02686570caa) (ReplayFast.packedGroup 6 0x12cc5ea8c190d4a1aa427584d509de30c45a385839a92360c66283ad0aeb0d7468344b38812129a250c78903561dfc18c870516164dda207c0bd0915102602780a1000615e468b85910a4e30641e2cd9509d613bc1d0cd49198a060601c83b8809f16442c9804f0302308c2ca859318d1060600185791a2e0e840c085411b06356c1e585950b260fec63a83c3008612cc91883c48743013c2ca85910b260e845f48c01179e126424d8c25252e27921d0c04f0a8215e41d980031a2e164c6c18d5b1a9213641e68bca83030284027c0030af2345c0c083a1009e10242108427001a01c420783b71a91103e2c88527216230645f68585185e122c61686a9093a27a400d8b468813013c00184a0809f0e840c08575081e01d4213845d0856345c2e580030b2a16442c98a5708120f94484889310de27a43e6804f27ed10262c883a114ae15d420781c50a22000c68b81ab036a1dfc20481011832131c278814b100224142c18527185e1aa435092f3168e0bcc5308b728b07164400185828d431e240d581b50efe4192315c7a10a1d15d61d085950b22301c0df848b0caa30b42ba8bed0b0e12740f389e88aeb000c1d085950b22301c0df848b1a2e15d4293858397aa0f346ad45758b22306461786a50d5230c45a3858300360d640f6440f874216542c88c07081e074c3d4848a881f0e84204935d0a0606042af85111a2e16442c781ab036a075c038925f183213c49f98bd50a4e295c61786a51862160c54a840f029a0bcc251c30720ea2dca207c1b1035644c2204c3a10006345c20493f88743345c00183a10a8210242078d170af2000c0c083a109460e642c78be312ea110c22285750f9e36722bacc3b19fa312a253c3cb0a61103e68b800303020e84251909d081e111464e44a38a821654208840917f50e8600183a1094311546a443a18a82000c2bc8d1707420f0c6a4448d8022008c08e43c3a236360c26e8cc48743150400185790742149c25043a18b2a2fec28880030efe3074528904123922dbc58681fd0c55060630586030c0e0e842a0841708364fd41e1840f0896110c2af85790b2a163c0c08527178e0ecc2468c470b45060628880031a2e16542c781b1035606d43bf8c0f0d4a304481d8a891496042c0c088070ffa23fc0a692f306322dac5d183770dde1f043d644a187663522207c59517bd0e8630183a10787000c6ce43a1881e0f0c1d0440f8b2a16442098c06881313646c143c38b222fb430f8aec8743181c30185950b2230b4603867f0f7e104c2c240a18b22164c61140039a2e000c1d0866d0b2a028463084091a8e34dc22383c327d61282204c0030cda318405085790b2a500c203c42b088e112c43d8037193102866308ce5000619b4a148d170742170c2bc8595072217641e1888110fe1f3443e88a51136234425084a70be610ac22580cb0812101c69f8d39190e01b405044098b86101c69c8c870a8221dc9ae93f90bea349c35081f31191101e8378c7e8743170c1f18443280e225c44c87cd10e2228c85f8909006231341d084d927da354a001cd170b862314215888f0006352c1f1840709d613646ae83c30f9a10244378d6f074a00c454044078b86352c1f1842b074221bc3e688a31ab9000e44788c50006128c9f788c50006223c251845f1a7210ac2ca8591081e17d4203940f1115103e44788c50006128c233845f1a72347c690840f111621f44518d368947117c233842b19d60f8c2ca8d170b86128c1d08871113212843328875118221bc82b85790b22101c20785f51a3e18f469187430ae9128e1f185c309d635a420488a31aad10262ca859127f9000e44788c50856345c2e185950b22128c62a83e311420f0c43f87cd111a21bc1d280030062102464648a387ae0f0a450cc8b11123542251c88f118a345c25188bf1a2e0f8c2e1842b074221c444c845b114210ac1f185951a2e170c1d088711132128433288751182180c2bc8591114615d245fcd17118a223c251845b0c0610ac2bc8d471a6e16542c883d70786220443f88c1113622fa251c45b0856318c9f7842b08b6318c64385952816128ca06889698d310446014c638b860f8c2758c9900620e944388899114131566438d3927ce222c44c8d2518b522fe25085750cca228e3a1863c911f23142158c7708ca118422b888f112e1f3482b88a327ce22fa451c59318d2318a447c579111e345c45084ef1146222c43e88bf1a4a313c01c83b90796507245fc593189a47e464548a38b2a164487c8c8d189a1024207805d190a205c10d8c82914332646928c70911f15e468b888f096622844518899111a22fc62a90f99a4a4f9c6314c558b2a31341f78c54911f16544478c4d07de322c1e1888110fe230444d888d18ab12843328c54911f164c44793e718c6349444b87cd18d347e46a8488f911e222c46088991a4a31a463885910aee05dc0be8c4f0072341a692c59507de43e268fc5950b22305c923877d0912301a63bc8c5085616542c88c7707de4fec64f84591ade35741e1887f111a101c20785f51a4a21b410d8d1ea7f731dc1f788c50856165406984a32826225a62ac5950b2232646468575080e1d0c2fa863c918b4ffc4628c551a214fd62ca8bfaa4b3180c2de4cf987fe0eca62acd1724b2484c9288c7f194a1374277857910f60034909859519f2))))) (q (q (q (ReplayFast.packedGroup 6 0x16f247ed041172a2d9c2af8307268e1c0408588fd150a23cc81d8bf3206e1d2a44cc4bb0306000c243841117862c4c9f844bb830627941fc84bb0a4e121c44c848a897712ec0c183f913ca000c24390b1091630942d585bb130a1b3424e801b125130961cc8003184a18ac3468541192e31564bc85d1179d30963998003038a140c3b98558897710ac0c183f9000612ec29386cb2392121c858848b249e313461285d120421b1c3468b950c5616349c9835704f9309620e839908562f3c2a0862b0c8a40dc6124c4d8b5616ec3634bcf979e313225dc42b030627941fc8003162612ec20d8c550e12226462d85cd0c85316e2c78bcf18961eb42a38c4d9a8e110c6cb4899883a106c1cc800308562c4c32a92b527e241745eb8bcf1132313262ac53107f1312e6238443189531366cb85410c5630943224c3b82160c6c9844c259b0a352c26d8445198e00d464f44bba08a0e842bc8655270212ea600c2c120e92fa62b891a30cf12f3e22084471a952f2e2c787ad0a8e340a589c5d10765060e0c1848691f717441dc80110b79060e47d80030b220e640c189830916325c540c5d107f5060e47d89e5000616440c193f117a9279632e848a91f70fe4001869d0f1216443bf868f0d1a23ec5ea85310d761c4c5a3907514ae2dcc17c8d3307ae34b247dc5110a4e295c61791c9216241045898c2d16e60c1c38088fb2146213484b44b98b22164c69c8d3f190e03c425c904927cd0fe600183f90916279434688a493cb1e847514183873217441dc83b30022060a4bcc3990b9a49621fcc3f90915073e9d7868d0d12073c28548c587321a344b185bc87c3000c2e885cd0cfe222c1f08d431a920fac3368bd687c3000c2e885cd1116110c1f08bc29117352c6c884cd09be36142a08d9687f3000c32a88a507f217442e6888b0822150445f83f717ae2f0c44c94091a952266221941087f3000c452868d0f424c9432c865d07f216f2445c0030ba215e4462888b1a72350c6a483eb0cda50a2445c3e111164fa467543e187c60f846c7488b91162264a038d08918b15e400185cd0ba216fc6b78d4b1b2236741f184e709be22246638d971a1e327a2bcc0030b9a17441d084bb9ade10b46a543f980220fe4215887b085619541fb92b487f3258c2088486874310c42218d3882db1e4c3c89348809f05b401240038006013c1ff40038b2a0e840018bc687430fe4027857907420e6c46284bb0006255c482cc97090a122c20d81cd270d000e02780032829231602780031b1e164c5e883ed000631d245fc8bf1a860f9463648bf87da0f8462d43a18b2622fc00185791a2e0e8460a48bf809e22921fcc04f0b2a16442c983f91846301c452c5090a0e07343d0848a91471b8c28348a1a2e60e02373c10b010631ea1fcc59107f22f54027800314ae30642908d8e87f3164460c85910b2a301c8e48b13009e164c611885516e615e468b83f917da1b9c616849d13d237f405e848b0f42181c28684271be6003443d81fd1a3a139468d46e78b2a1644603859318461954858848526b207340388427185e143430186a50d5230c45a390f706ba161a1fcc5910b2a301c2c98c2313060e6c8f286e70c8a0eb41fc46e79eca14343d086e7090a060e20985bc809f16542c8804f0306301c43ec489090a37f432a827a8743360c26c84dd074121de24284870f4220060e6850e8307013c0c18801090a121c3cd81c70ab920060c1804f090a013c0c183c51bfa0e6c2bc8655100215f443b84bb192e2614494849d12c521de2c98c270b2637f41e289e70afa12745f548019002060c450804f0af2345c2c9887718561a943568c29168a19542448dfd260a09fa43bc39b0976149c64b89870d4a2622400c529009e20043e78182900315e40278183073614a425d84851bfa195464b89571252127c4c243c5890a121c3cd919c878715542ab879b2351060e45080030af2345c2ca859318060f0c60886a5181e149c0c183c48967441c2d141838abe16542c98c031a2e22841e18c110d4a303c5258527178e1444259857f1512042c0c147fb82e644fa0c1c1b1035606d40c1805b0ff512ce2ca85931806345c45083c318221a946078527009e000c2bc8bdf076621f21e1c5951142013c00185791a2e3efc39984b30afa2f7c43b855d078605b42ca8a89149620040858d39196210cc08e8035190d21de2ca8d170af2000c02788a1096615f45ef8fbf151221dc5258801021634e465884331a1e321a259c5951f7e2a242c9859518061444525810b078a149c60786a909662ce418c8359174522862c88c190b2a2fec02784850af2013c44d897512f24c5c25d8c969137164c60a488f9a7211046b44881885a10bc6a3487d9ada10b46a44877809e000c2bc887b006e32742198d6c9003110426c8445085a13c465c47cfa62e1212350c7370e7616f22c1c6552089102630d8d96809f102402780031a2e36542c18d49088213ac5f14583800615e42c1804f0006365420485791a2e11245f1887b09de00e46624583a0423272204c5950b2610242088c030b061024208804f000615e468b8595078a149c60745838812104402780030af2345c2c183c58b2a0f145fd45839b2a16545fd86a50d5213ac26a84ef1822160c59c44b38f1206ac0da877f1fdd102602780031b2a16442048c2f1a2e) (ReplayFast.packedGroup 6 0x187457643c581420e6448188e90026000c34e878b0f0a16443bf83c5272230b21e2c7bf1fa230c21ccc0030d3a1e243bf870107d61bfa0e7c0030d3a1e240d5877f0cda2c2a050c01301421e4c0018591185e1c3c9ac41838306000c34680130f261e442c8859302ca308a0c1c0130f1e1e4c001868d030615640e3848a8307004c00187650f1e1e4c24284110f0a06ac3bf859303060e640e7870f0a550e666158c150f261a743e388c5175d073e2c98c271856305434685a90b6a2fac23a863b0c3615744458d911b0a44ac2688cc68307004c001868d0f261e440b2c8010915004e00184b907321a3443b81830b223064208841d00060e6434685bb0b720f1425c81830d3a06ac3bf8be3039e1ea432a84830c56229460d9041037a04d4288849d09322dbc52889e1179a149c60e80e5060e05949a3858d151a004c1cdc109167d073e347858f275e073c1bb800118862dbc1688cd918890e6625c81830bd20e644ba839b192e121420d85bd0dd62e544f2439b8306000c1e285e90ba217348498c1b073610445f1849907f62f321cdc0030b9a17442af869d0f0a06c40d5857917c615fc2be846d151a2dcc60f439987360e643e745e983064fe21e2c1830b2230641e284b90306000c2c784110bd2071c0e98483275e2e543cc86eb0ab214044ba8c5517c517a62f486fd8f36122a2f4c58f000612e42f489e50822106c1cc81830dfa22242de85d1179e2f8a444c18312e91bf62c78003097217a44f2818312ea25e22f4c68d0ab207140e4862b275d12e60c1889a87c3173431d43c3922623fc994418387c21bc40c180030b22164c61188fb09720f0c54984090d8e17442e68bcf17d6104423444098d161a3489b43c38b2630ac2c7857118920f0c32a93af09761b1a1e1c593185616446118785036206ac61383c317d6493c20443c398561a7420883c30d1a1b1c5b885d118e512e60c1859311f630ac2c88c2307c21bc4001869d0f121e140d5877f0abe25fc309922f0e961a04345868d1226243447f8857130e2a4c2c6842b08221184233855d0ff6071c5c5912d22ba20348ee8c270972139c26d86fd1ac617a42f58888930f1a2c2da85cd0b22164c611916d0c8525fe0c1859311f630ac2c88c2307c21bc4001869d0f0a06c40d589870ba2424c6138bcb17d625fc2bc4bcb8abe10442bf846d15262dce03d8b71a34e436a4c3c00311f6060c2c98c2b0b22308c34e8785036206ac3bf898717d615fc5498b6797d229524c3c00311f60f8437886c70d1a1a2c2af85910b26060c611842b0b1a0ef44c3902125ce279c24e9093184d261e2c885930306308c001868d0d160ef434488fb18560f843788c4b17961954613897f8c3614ac44548fb830616442c98c230e66000c3b9877111f610445f58bcf0ba240844bec407120b32fc6cb48fba5f61a341e143e18306164c1f08a54918b2314246c91910d60e0a1f0c183185216442c98c2300060f8454988fb168a04344828c2b207643b461e848c920b1d0c2c98183000630a447d8b45021a0f845498591184625f4367868b0d1a24148b691370caa4e045f58c270c36505a4bec0030b2617442e69427184e25f46a58cc721da067c6c284d31b2d25f62c9861d15d524162c7868b0d1a4ebc89b819f187923ee2c983e1152625f44bf859118461a743c281ab0efe1b0c36086bb06ae30ac64b8baf118a24644358315121d23163a7856d11322faa1f0c5930d3a1e140d881ab0efe0f845a286c111890f862c983e1175e0dcc08581770d3a1e140d881ab0efe0aac08f848d118b2fa4615448d8b2625f44bf85911846163c39993df27ba1eb45b8870b05f232ba1f0c10b02ee164c4be897f0b22308c3c2858f036206ac3bf83e118561ccc9ef86c1168a047c1858c3d195e1c2c3d643e18d3a2fa20c1c183039a02f41f0848d0b2227a461786e717aa126c24f8bed185a195433f93f108ae1212373c6e30a4e1432246c3e10b2212342918a56891b16440c183e1017a27a4001869d0f1216440d581b50efe295c3738b73060e1232373c69d20824d7483a82f3091912ee2e6867e891b015483143e191f6060c0e9858f000612ec9d780bd172a12141cc848d0a021b9c5b383e112091b9e0c184bb11f62e542468501090a150420d86eb0dc6074c2c78003275e1b9c46285d107ed1b9e373898718a92c2e1c08b0b0dfd31561cc800318aa24124c3c9870a4624ca373c0031b1611042248d43192a1744810448d8976060c47d8b95090a106c1cc86eb0dc61e640e9858f00064ebc05e81c70ab248bc62d8c610d8e16f481d8963125224cc49c848d26fe1b9a630ca810005316e0018b1327e219fc612cbc3139612745eb4b9583a607342c787ad0a1e15342424b6792c6255c24d892891f712ec44cc411090912ee0c180bd039a071c001869d0f0a06c40d5877f0f421e6c32e865909061434287839b0d1a226429388fb09764fc45e18a4122da452453f8be917b522663d08183039a143c001868d0a1a071c44c91490d8e174447ec3fb0a6122663d08183039a143c001868d0736120c05e86550cb219740018d9309760fe61fc8bc2897719542bc8c97130a127449443f992c62d9a0c1c0030d3a1e243c281ab0efe0fe428889e5030612ec44c8527090e42c424583990822106c4b18a4717e223f43468b679502)) (q (ReplayFast.packedGroup 6 0x1eb42a6886a8ed31da43ae87ac94f3116c8224a63a762129250cd2c70686432a4fcc75f245927962a18740935717fc30087ac930f1a34367434585ca0d124bfca6513f2043c50c497d8d86174a4b5c44308623c22364c5a70d9125963d087930e3d107e060841e923f4b5c78a85c11e25246635c86bf0b7918a63e28628921b3a2c2708e86920b1b9417849038dc6142a47dc45f248523162488ba2917f00cc1d248b3817a02dc212489b960a26aa147c685051d22661608f58883f107c822488f9c4a05f4734488b817a160a444c6ef25a522062a0935c90ef1cf41a4486d94c62692307c0770c1e0902435c691098d21362a084c68fdf127c3f74847a71241d241dc5a70b6a1b3a400c59922fd1f7634982a88f9f1a0c0779118875f099410841a996b6297a06fc25f075e21b206cc0d90352037a3c5c7b710ca219c47f88e925de1c123c4c36f0252204a3c2ca59148e123c525477f815e40b23a7d14502b2470a3a5c82d10691cee653891f1a311bfe2d285af0d9d1a9e107820d0b5a4a7231dc23d00de4da218ec31d097d18a619086e50e3d17a6187831b169516e69ae90408af317b4112430d861a4d14524430d861a0c645094577829e12e60f19198896711242238e3a8947128c86b8f28894710cc2228f088943180c213448d8b6e16ac321441b88d6460c23942d588860b52203c61d11bd0fe622284511e7d0f161e28da31fd610fc72243c5a002393c2198ff0877b187c3108c208743473c57a862118710e7e0fb883a87331b9417642fb9c7a3c5216ac39d165611142208e50856b078c0f28994839f17ec31441b58b9e48320d8c2fb050a1ca435381b1108e0ad20d8c84d10ae0b520d5c565233d05c62b290c91166248a0b2c7dd0299013e1bc865f0f59004e0b8804e8007004c2ca8a4b002616540018bc703622a240b28bfb27e2042c1dc8039196a0f646274003802616540d88a8900060ffc2c9859518061a743c481ab036a1dfc288852717f6303c61d8a4a8363004c2ca81cf036222fc2008bc68363073c2ca80130b22301c0d8857f17be2fec2c0816512d625a42c783bd20522f1c606839f188e0e642da873b09650e66009839925520e841e2439987320f163218d4a877b14440e785950026164460381b10afe2f7c2c08c110abe05942c98c0300061a743c487850efe149c3638c0f18a2292c2da868b0d1a0ef484e83990e96244c47f870105e60c1c83a8b6a8733112c2218c86839f004c2ca8591180e06c42bf858102ca164c6018003162621ec00681cf0a4e1b1c2da868b0d1a10941de41cf802616542c88c07036215fc00183ff162506c600180130b2a16446038593180625a44b58165078a073c20d84091f7216f437581690f0a06c40d5877f080e0ee401c903f1bba441c1cc909117060fe433f440792d225ac20d84091f7216f437583ad091a3fdc28684191bee101c237448d8812149c363835d0d99106e7dc840908b200dc04a8fbf0c8a0ee4363852727c9073e1e281652416000c1e2859500262f7c2c88c0702ca25f4204816912d625a40e743c58006004c2ca8591180e10240b4816512d625a41e28bdf179e073e0e785ad0ee2190a1e2c3c50006004c2ca8591180e10240b28473091a2e0c3b8841a891b164c2ca8013180625a40018591180e10240b2896b1f7216f437581690f0a06c40d5877f080e0fe220ec48d0e99101e2048771247d0fe6309869d034637dc0f4877114962e8c608874d121a246442b886b066a0e0414182f305fe0bb45b543c58006004c2ca8591180e10240b483c5080e0fe220dc3510d9d101e21581770b22340c66f819b194a13b4019857714f2242a1fcc595002625a40018591180e10240b2896b02d20f147dc85bd0b2a2b6c04e80950b22301c7dc816912d625a42c98c031a22117c8a785570efa12f45c18243004a3344061822b160d0f160b28595002625ac4b48591180e000c5ef8bcf1102073c2d6909d111d073e35089790ab505960018a8102c905b68d3874e82cb000c2e880130b2a4fc45e340a19b263092009c165002605b405041839482296424f899481430284009878f00061a743c281b103561dfc2c98183235e45b43b28a9318562d9c60a4183839e164c0c180130f26000c5f58399184e127420789e687331f0c3df86c6839f164c00980030b9a17443bf81ab03621e140508165039e2fac5e78765185615e460a83991115073e3c7869d235e10448b6855f0eca11b45498c2b00f62f2c61387c719aa2eba0b2c0a100261e4c44c800300261c3c288818302ca2fc40e786c70f821efc5cd8bef148e17b425041cf80261e4c0b280a1090a106c0018965030616942e893f107f1059600180130e1e02840c187930f22073c3df86c70ba217342bc8165179d0e663108aea839f000c009870f0142060c3c98791039e1d94363857902cb15040b2852a839f02840098003235a073c5e785cd0ec648320e7c013014246b40c180030ba2408420386c70ec62412050c0130142073c2c8859318460bcc3c9879102ca295c9ae84a2839f028437881830026000c34e87890b2206ac3bf85931846073c5ea816d0a221c0454089070d8e21ac1c087c11761073e05080130b220f141cc8c310f821efc5d881cf18590e661e280a10732241c4358591035610741d48bb0883b004c2c887c7185a) (q (ReplayFast.packedGroup 6 0x9e412c801f00220134053892d06c624be00d8984925b07041c2835303a70374128827704f2096467e404d83820b1406e822b04a20e1413b827904b201340fa81f7204632e45028dc90cf64e4c449892b125a0d4c63b848d03a6118476089391311074e0fa81f903ee0d243cc82f1065a1bc416282ab259603740e9894503fa3b0c7598eb71d8e49e44c192a0925b0d8c49b89850112252a0e9c1e3058a4b2c17985110b7607e401181f503ee0d4c63b834909921e6439182f1065a1bc40e981511bbe25ec49c9176925724b4495892f06a631dc0ef8935126215ac46f415183c605420e9c1290256260418f8946838307d475a404d83f207d4444804d24963ad2026c1f5009a30e475a404d83ea3ad40fa81f91112166406e8251058e0e1413c8277065a09643e186e3160e33f400d915104b207d40088ec119ca1ccc2d183830eee07040e9855b009a039267ec1f506c631dc2c48cfc987307d40fc888901ba09441638385187209e2641c2e9267e07143cc83489873507c1964941928211b2482c88906591b463718527114d0e0e0e48c3884b324ec0f381f503ee320c75a86d11a3e096404d8893272628146e48383064a0b149cc81a2870707e40fa890484b3096449d81f503ee12346e483831409347e64181f503f21b4475a8d1d865a222468dc52b07fd320e2d5801126ce255a270c4e1190529e605e8a7896171f145854d179b3248aa64fc16b193d2dc618f8b709a230b2c8934d0f8e664c720dac457036933ce23392b099bf1b7c975441f8cb2107a662c00319e516c61cb825101ba16c2467c36f119d2ff65fe93b2997f4f3c207467983b619e2658c60920f11e362c9878c93074a246bb495f8ade257a4b4c4e926ad258e0ef90c8929b0bfc8ea494188e615fc21443839276096403d809b12c62624310824f105e219c1c18275129d0e0e3da838284b3037412c8941045624ea4a0c355129920d62e4862284b30d6c06e825104ee0d541ae835b252e250406e894d129e25a41848259106a428c42c886107060df43bc9158927b02f48224939927215ac4c1488d911a48e2499d351129d0e0e9a88382907b20f445e492983be45da368c1f5198919d6444852a873f07e40fa8889073e0c7c9e3439f83f207d444482eb278d0bf673582ad1ddd037649e8cb103f207d40fb839f0cae09b413881cd0cea1b444b4894f03ca03743f5886706fa0bcc17e82e9129103760fa93c901b91b4649e839f04e624a233ac93d073e09cc494893d073e195c1388cb112d2253c24889630da219d44c289888da324f4658839f03ea195c0fb827104da02ac0e381bf039a25a42488963129e079449d81f910d2218c3f688f31266015436880d700f6337c6e9863713123ad465f855f03460b141928905065d340e9d2835e8da324f40fa81f704e2253c0f2893b0cae09b405589390da21fac4338675070626243d791948ceb1ed433a4cbf8f6a478c46f894d18ee260a4c2c7bf23290e7e1cf8cbf12c6261449e8cb11c7d0e7e1cf8985197e24a449e8cb1092e25a24bacee71df20ab4730439f92ea0e7c49e826f18ee0d8c49e8cd181763422477d3a711de42ba1cfc9750afa24f405d839f003631dc137835f0136079c0b48d0292eb24f405d826f19a225d4684c09b25c1340e01180111ad525d64a78ce5127226140ef893d01760e7c8a288691016260c46f898900362504864897499a324f41378cd099fb3b04672c98319ca24e2675c01b06bd3346309801f0b6e24f4658842919d611bc49e80bb073e07d407281e719a2162475a801b064933ae03d809b129e261449c81df228a21a4405898302b60614672c56512e9337e0fb8c6099b307949bb4cd183f207d40fb81bd037e20ca663c1f903ee06ec0df83490f360e7a662c3851d6932fe0fa901a997307d465ac8451b4132c60638661073d32be0858cb6829f01540a74c7782e631da3aac65b04d91d4e3aa87790ea53296115864b221a19c264fc29d0691327610d8ebe99330e5c3e19058992b097c13c4c8d8e121c3c3d64c8b97b629fc2b58bd489b713b426d8f9c990f1e843c98716877706fc0e383bb2042068a612c6e10bc5308e7b1904b18463092642c7b521160dfa1eecc8507ba0fb47ed4c859bea0f546f34c8389ca133c7e244cb89c2137c2658fc898ff15942b88c3098f7077c0ee89c298ef07e40fb873f069131d62ae85570e6616324adc1e3223a34ba35ecef51dee11dc77c43a78b960e9a1cbc6bd072e256a639c7c30e2d31c637288a6989f1b746274c6d8ede190a1cbc39707a531a623b8f3098c71ef49d14c619ba6371262dc6e505dd05962c8810b02c913fe25684ff035a439a180c6db06021c021e1c3c325e122d636c88b5124531560f193768fbf1ee418c87de989f12b45474c4b8c2645da624c0ad01ad311e2688fc4988b132c7414c4387d63ec261ec7b506fd30ee0408cd49873072c3d643e385960d9a175c6e505d50f361e883cd07c63f8a312c5c9048e189483b890898531ef49d04c259d4a136c8074c238a2235fa606c5290466143a5f4c61d1b912f3e170821297973d5477582af1dfd2e5680884db1d4d2e0e8068fcb09b240725b9c65509092dc6149839896cf487c84180ff02492c2e19086e506ee0bb417581d10266443c3d64b078a4e507a582c57115092bd618f93009503) (ReplayFast.packedGroup 6 0x20429bc0e513c105de06a853702ee307a29bc59718fe14dc2b18a9c8a6f165c168cc7f1529072e2b18565153a18dc54c40e783960b442cb859b0a6e159460380e708ee1dfc26a8d5e81cf02cc6b980e709d6119469d453783960b4406a85990b2e15ec5498a95095a1dfc23b8d731aca345429b477f9abe14dc68a8d548af7166c54442d185a235d468a8d7d0a6f13bc65342d189aa35f20e5c0d519da2a342cb859b17f6306429b8ce708ee072a0e8cba904de2c320e5c59b17f602cc0bb8c1f0c6e306c324861322c62ea41a781cb06da2e1a0e5c1cb0b362fec32486130f2a163c3d188e50f6e4c2c60e41cb8b3230543ca87a30db21b7460e930316dd05de06a8a8d0b2e32f2073cc8f02fa001a06ac1d119da157c0e581c31896068c06a859b11f630e46898d190e9205da06ac1d101ce157c0e581c31896068c78f80d509ae13b46b28c651a8103562af81cb0386312c0d181d10166035422f8cec81ab03540bbc1d10166157c0e581c31896068c04d807b02ee10ac2cd89e117f6307c2bd835b11822ea446d877f19da344c6648c650bea20d467040d58abe072c0e18c4b0346074406a87431076332467641d183a203542cb8b3f183214d46a98cfa83a3039c26b9285187102be05786490c3a42da073cc4b194d035662580d505823c7c1638ca7095e07443d182ed19ae33ec66d84d705a22dba06acc4b194e03540158c5681ab039c6ab8c390556157c0e581c31896068c0bb80b308562c9406a84650fe61fd447a9257057634a47258d128fe70aac3ca85990f461fca592c2ab0f2a16643d1907310f21fdc3f9c1150a56356c15d871881ab31740738c391a7a0d5c1ae80b30abe072c0e18c4b0346026c03d8b2513c22ea460f80d50f6a1d2489e40e79aae166407387f310ea31e42948c39016610ac1e58d2b0746353a63cc02b18f1039e0738c39055605dc08a80331a56353a073c5990b2e039c07784c31b1134ae61c80b30abe072c0e18c4b0346166c22c8d731afa35146af4c398abe072c0e18c4b034602cc2cc8597194e13bc26b84ed1b12353c8f884c1251a11642328d2b0d02357c1e58d731afa367c63c81f30722010c68585f908ee17042058c389aaf355c3ca87a30e2d356e2cc859701ce130c94c4d298d021a0c34290f11a51355e2cc8b1f19fd324e006801d0241312e0cd855f18952e762758d40964b2c9457192810ac602cc2af87a70386072c2cd81a300f6026c4d48adb15e60d6c55f877f130a2bba592c10703363454592800719252c962cc859715d62bb42568ae294634c548b7430d861a2e7451883131649354e2cc85971a2a47c48af873a9897070c0e581a31902041c00340b3989602cc2cb8c8999122fb2625cc4b0166354c5cd8d5706ba2cd26abca4703c616645f5898317c5354e059859717da0d6c644cbf30ac62f8a541c5b50b5218fa229c7710c8102ce0598453085e10d469e8c890166114c21e842f24263242059ca830165114e2298d3b08823582229c4531ac211249098c8e9a9b010c6734cc38016498a650c5c31a313226059845388a6111c21d8d6088a735c42178d7a8167165c2cd90ab016632846a6845319113286226844f1941312e2cb8c4b151a2a142b08a949897165c661895f17c53006625867e91df0c5c2f688ee92270b1c60044ff922e217c48988af09fd2a3e36e8a8e9aa319f4a0d4d4b8c5e18d42de4d498b2e006c36087bd0e661ddc3d68d478c6218e44bd4d43892e306a69fc6c30d7616f269cc275122134de0cb86268f9f0acc09f87ce9217172c275844d0e921f5c4854d3385820a92696c45d2561349e39992ce8e371b8c38d4d259d92091c7774d23848e3d6a28ec51d22d1348691e867e9a3f3a848128e86997315fc0b48cb899fb31f438b4ce595c6281c28b8aea831315ac0c440db8102036a671c163034532e60f390ce993b19249e04c97808642e2641c0c5004920ce102883298ef01b401b84590146173c30192970c7d30e692a83c6896f03bc25b425da146193412e49898f421e4c38c4983821a0c2c28b812b25f20df248cc03923ed0e5e1cb89188d430e5c3504013872e004a0b1c39702c526061cb938492f70e5c9c7494f872e45924a5c39727bd25261cb9396928f0e5c64b4945872e477a14ac397052924ee1cb90e292730e5c88a4937872e441a49ac397217524ce1cb90a692630e5c846492d872e427a3a9c397207919161cb8644804b0e5c01245bd872e16f20d3c1a722e21d4a495cce316951c86026893a8b672594a1142eb83f207d418f82ea873f383c1238eb084b308ac76541ff81da1a1440141d381ba09440fc81f50b6607dc641404d81ba09440e0838504ee013413c82590e420b1c49681f503fe074c196839f124f3d2c64e8dbe83a70374128827704f2096400f8011014e321c4c281d283ff24cc16382c505e60374115822d03ea07fc1cf894f065a25241be87c30e2e07f443286d31c1e206c4278247043e0b5c09e892a83ff0aac06e81f903ea3d2c75f8ee91cca3d3c0ff80ed0b861a1449388028e4307d475a80dd04a20e1413b80dd04a20e14390825904f1013606e825103820e1413c827704b21c84026892d83ea07dc9e68dae8e430e5c06e8251070a09e42dd81f90b5607d4925832f06be0d9c372934105e20744390404d81ba09440e0838504ee)))) (q (q (ReplayFast.packedGroup 6 0x34ee00a8d3a9be70d0411f4de78d2243a2538c08114e1377e65c874091cb1f144724dd393b608326d1c1e70345367e3cc833d05e12d5e3b08b569b3b4bec2604d998c5a1efc6cbc6330ebe36566a281d69b271e6419e82ec9b230c7c69f87189b1f01241094ceb99d60d8a6c5cf051dbe0ac472c4d89812e33fa6c2c2ef05e20aec1974d83990e259469f83249aff1b9418f8c629afb1ef43494d7b8cae094406e83790f8625ec0eb4d778a224c626bac4b7042535ce0eb84b71a8a084a6b8c2e103ad35be0f6832d05be07526b6c4ed126935ae49a84f121f90be659482f914690a6614c83489ad318046b3c7390b79359640086eb0b79358e50b83071639357e6af8ba89ac3145c4f34d5f946a145c5d74d5d84661f746114d5b872e262239ec73d0b79355e3488d5581fa43a25abc76d03ad0f6e1ed830716ad0cfe19f818f06c5354e27884ef1f95354627384e909c63f526a7cdd11f2e0f7c7c04d4d9cfa3e9c26e8f9c9a8b1bb437485bc9a87004c2ad4d41a4ca028c09c87948c17182c0eb47118e161c440eb4d3d8c0a16f269dc01d027134d67798eff09da3962695c33f00e62f22532c33f03a925fe532897f14a134a63af876b03ad3466386871503ad1cbe321872f0b7934564bd8718933b0224042899c9a2739247164d0d90d61da4321409f80d2027a685c4f122020e9a5e7c5e1179d34160368425014e16b485486ae832301a40c84c7798ee23ea357c1fb000207543a986ae99ff084c0b1875303a9298e2e4844314c6242267dc7990f1e1c62513ca271cc133d623b8ced8276339e9f584a498db173463644af92f612ba667d049199d267e3ca80a29333229c38e85cd12f5264e07180e103a905b60ad872702d9261e2e889869317264c4cc898d021e262a4ccc10b021a26624c9c993136604244cf4ce19c4e17047124cdb838e07340824cd9925a1dda650cca11351335e1b392df059933260098558997b1a842aa4b5b81f604e2513c2b31e8106a65ad8a2703513286566849515b51e7e3cf855a964f32848724a15964e285417f8b1a994f024c0124ca1a3c2488a648c5990549124e2498c34991f124c5444c8d96622ce42498b489903154c63cc60b085115462a8838298cb154c2144c5d9bc20e0262bcc11092a27ba625c6a10ab530fe3998174987311dc8334419928a009426480930026106403c4bc59e7605f470e4b9d9c323c941238ece96d33b5c71182471ea52c960b7816b00490f6e17f831916d10f461ed83d09527251407242578c96095a540c1e70b1d28be02a81e1062a459c66c41c38ae2070a2d8c5b104d927b612f860e93b7012c02481d48cb3071c85490330cb2122a4d5c1030d3246924b1c48f15b525462e5912291770ac414643e389e222ec86683a683170f8c0c581d4926b24d44a88e9f09d63a0a4a8c4d309aa3a2a49ad34f1d55247603981d491cb1b9498147038bda0c6c38148dd884a108c305855891b7173463e883b0d121a2c003863c91832ca41a78b20828723040a18147028239620a1cdb30286369a460d3c51b7d001e0038d50913f001c6464875800e4f52435c007135520560038a808fbb001c4354769800e1da21a2c00706891ec6003919a8c77001c31d47ad800e1f72027c007009d1e9e00393b88f47001c9e9479d800e34d23cac00726dd1a4600386908e63001c9d746af800e409a349c00727b9168e0038d668b37001c2d14599800e1a4a2cbc007238d163e00391cc81fb001c07e4537800e3ed2135c00704d513ee0038730896f001c87744af800e24d2205c00721290f8e0039060850f001c82d41d7800e1eb20eac00703ad070e3d8931e82f7077c9cd896282ef1dc41f1411581d605e408a40e78d1e05ea059c9ed17e1001e6858c57043a02cc68287a703aa1e540e1859b050e315c640800719c248746858ce719da102c6898cf501ca19fc4ed4007850e320462b84af19b6039c25b86f10e26342c0038d1907d205dc2788f5e896f43cc257440b81662544682428799ea102c1438cec881702cc68285970b3649d2143c0b31a0a49bc6858c5719c22474205842d18ce353443787cd050e339a257ccff095e166225ac385065912be3ca87a31a1612bc38b41138b961e7202ec05d0481039e15580b31a0a449c073853719ce346465388150de2342c650811319ea102c07784dd187e05dc1eb88c119c22374437887510e2227c47187d1096e12d435785f309f6163a460c0b31a0a166c90e8bc508ee33b2089c6f109ba02cc68281d50386166c4608ce124de48746408c5719ea03940898cec91830f2c20580ef09ba30fc0bb88dd10de21d4438889f11c61f4425b84b50d5e17cc27d8cf50b1f1ecc39380b30b1e19ac33690d2902b43cc15580b31a0a449c653879501ce1e8c38b8d0b1a3233fc37a80e71aa633ec68c84dd24e633fa257c815095d1fce36492768227034c08945998b322c7a3cec2b11ce50be617c8b588eff0c3c1848a2e8e77002c109457b86b60a0229bc5970b321cec6868cfa82ef1a0c3428cfb23e2335a059c0b301cf12bc40a8d0a81ab350c5fd40b382ee157c3ce87950b32165c2cd877701ce460c943801d098602cc06a8d8909a6353a06ac4d5173902ce06a87950f3a157c0bb8777016618dc073859b11f62a340ea81c317f62b8c2bd8d430a6d15ee0ea81c31922) (ReplayFast.packedGroup 6 0x17d6218889c8bab032c332827304ea1e443cb87bf0f8600a433792970f1e037c1e385d5123e1b245c9804d05e60e4407192290fa21e544c9818f068a3f941b3836305560b1c1988b510bb2317c63290ab0bea10ac9dd8c671e2e412c8214c5fa0aa3cd477281ff1cbd2d4676c8f131e623d642fd844320b63d347a847d1838a3a1c048809720b11b261c88f3d1da617642fd92292792398434f8993031e0d141b383631dce0aac163833103fe3d0234fc2df065917561c880cb1b7636d448f84431b5e370c2fd889d0bb236e49148da7006642fc437887110e61f8c3e888d90be6188c34f8dc7058e1b241b3809b21390f1e06f866f019617541e3863b16a2264c5c9818f24ce103477b4b938862227423b8ced1db110361a2840c96a3032c07080e30c7600dc14683ff10863c0475a8d050d7a3bdc2188cec908747ac488428d838a00dc07180e1009a0a3475a8d051ba61af477b894908622eea146cb55026e0a343a98d770a5e10c40368f2c90070a1c99343c78cde037c2ea866f07f6013406580e3123e18ec4018993078e3bcc22193bb12110f1e1e38b549007032c31d83fb008607143d58ef30886298c48486bd1d6a21bc0258dd304221f344a48b508f572d5409b828d1aee14bc2218f0e8c773cf410e8ef88bab032c2ea80371b5e36cc6dd87210c76264c0c792b924ce10ac44e8db88c7724443a9828d00da4cba2eac3fb009a36cc6dd8db516aa110c14684a593260f1e1768345831e0cec1b1428d92923b3206fc66f01c6038492385ad051a037c7918db714ca4aec124c21b1d71037e307806b03ee038c07080df068a0f1c17991fd0c1e08a40fb807b07f625ac197832d06a23eec124882f14ca219c4a4837d17250d1607180e1248e16b41a293c881bf032c6e18db91b7601fc2ec843108ee037c252803d18be225a1e3c03720b229921a2d2bb14c90a3692385ad23fa017475a407f9b7236ec2188caa80bb083c1a2933e80531efc3cb878f252e09d41398665019619bc9c988931e3e00a403f8b9d150e389c76d90651e663a1c0f385a301ca02dc81d8dc905b20174108407f9e4a183c0658f571c4e3cfc6e28f330bb2010c219847719ce0f1a014cf1f11264e4c1398275252e1e3c3cb87bf0f8619bc3328029173a2a1c743839103ce168c072807f19c2384471281f10bf6176481d82cf140a0b641a48e1306c20aac16282c71c0e38a414686850f5501fe06580b71d0e091c2258a0500fe0cb41088ed105b201762d68429069222cc1b082c5197100a69c987970c1e017470c8f231b6e3c642e08029072617e4030863b1dc607cc10d8eb9065a0b3c197929105560b147df8f271cba0d8c342828d01da0cc442188030fb2175401e821080bb183c9c9866f01960cb402e8e1b1b4238747128cf5886233d202ec2cf0722183c3cb80cb20e63f7c31d8043005217042ec832f25220aac1628fbf06c60cc483b844b00fe3b9472f8f3503e60a3407681ff108617d402e87d8a0ef183c79485f90c763b9c197929105560b147df8f411cc20d8c19881fe9fbf3cf47ef8f30a0e736e47ef8dba9fcf4bb46dc4f1f84e609d43c887970f7e1f0c7f38f031e3e419e8138c60a0cb10cc44e4f1f9e064e4c78f4fe784e609d43c887970f7e1f0c33786651fce418e6309061a04e3fc282ec0f7057e048281dc7c320753f9e9c980cb0c1e3f9c78fc40d0c770ce478f863a9fcf3be44618e151fce3bd2592cb2506c53f9e03f8ef69fbf112c03f4e038b4a16bc363466f8cde3c6c6dd83df1e7937ae7ef8e031fce0fbc6f54e0387ae0f647014dada7ae0cba655c0cb1b7636dc6dc8cab1b591f3e01587ce913b11dc252889d247134160fa84591a090a462188caa800b0014148505b80da11742a48422a0b31d4c196504b83fe3b82655ccab08ee339a824c42b256d3f961b383630576393a7a6c5c909d61d247a64c65a55210a463290852659152e2a5858896bf07f45af4dff9bfe3f941f68dea9bff0f546ff503f90aa2c7a81ec3770b7a35142cc933ea07709d469c832d1fe140de377852aa0671a147a0407f88ee01fc44e84a49c13382451a502d91864efa310c62120534ed48bb8bda8c432f0c3108bdaa04f0874811cf571c4a091c76c50119e9608746df5001841e08342d2923a9fe33c0c70a82471d953fbe75a83fd096e083a7f5c1370dde0a4c1784fe38c5a18cc4968d949fb71d7c30086429fa31f0c3af86331a323a2a7e2c1a10eea3a1a1edc3db24693efe0f383510c753ed60f089a29f63048c8d04f979a8a0bb27c0c03922e91d0630087409ecb01cc9594f6386720a8c2da8c169ebf35141784307860e0c4c58e4f4f8c2216f2743c3671d0e0d8a78fc1e706c53ba60f3818f012e168c67f47058f6e1c12764c7310d991cf61a487390e793aae6a88eaa9d8f43ec60e4ec3821239f275fc521167d3ace03592db23f93a9667593352719041615d82c502093a8e1ba81d71acf102c6b34dff87b237fa74fc739069139963cc8e6494cb299431d4d2ba37e34ac90380b703a93a2e4bd87169d0f0aec1a4442d885a3902741c7710b9a39ce435863c9be718346f94e658c223512727c73f2599392643587409a83065c6a04e458f2a029a71fc6390c6235120b5c16b03aa03ec1a442998126026c012836302d60a6271ec5b70b5618f271dc2db0549)) (q (ReplayFast.packedGroup 6 0x3ad4108800b002a012c1e891bf0b460d9c1b18d9300510f5600283d50c6e09cc13a832d09ea119422b84612726428444984431d6a083410785e11a36005c2d185af0a1e0d8c3be84c689ef1cc4363444387aa001427a84652726115c13a832d0cfa09cc2158d390cca032c2988fef0f3237cc2868519025a110a27ac3fb04ea0cb469c83d51ee2001433e82730c6e1994065804d23e63ad47f7820d0f3237cc94b800b002a012c58b84f509ee026c254899289ef0054449841b0b461cfc1b144f58856116c298844287ab09d400283d5245a0cb4139820f1d6912a61a1836287ab09d4002875f0f7e0cb41398fee87a34ae444943cd87a20f541e68faf07ae3f321eac81d07aa310a252cb5f16050d162f4834506120c4451c44439ed23e2c7c1889d1f2510366a2903d1d460cbc1b182c51b450f1e2de83a58dd6178a1a2cb4b06360c5c5074291894613d20b7c07902c605bc1b1428f86ee19f433d862d1b2d0a361ba81d485171c5c16389648493322c760422d8f2e1ea433f41ff8c8a00dc1fd418b858e492a078c7910c2d037e295840080ff07f44a6402d86c60d9c014c293069100160028f2503fe00146f580290cfe09cc99a80e30ca21ea494b8665019600b401b828d1db63cfc799889d085e10ac7a981911b92276c88f402d83fe00146f580290cfe09cc07180e10ca6194494b82750cca032c0268dc5005a3cfc78a9049074900b699a8edb0f52032c8048dc92286447c099800b002a276c77492b919d610ac0b9889d1bb23fd2002c0290cfe09cc0ff933501c6038432987a9252e09d433280cb0cde01fc6db8f2301be07d40fd9143223e0b3c099800b007a00544ed81551e363b3c0f88ee9257233ac198833b02e63b8c6ec8f190726019401680f1045a20fc002818a845b10ac1e3418b86763b8c19880e301c220fc3e5828b01da0aac0c58e5c81e31a0434289370ba23c9a016cf1900ca0e4c21585fb03e23c6c2e08f0708d200b45318c670abe21bc439905320ae1f2c46c8235244203c43119103107a439a06fc22d00ff07fc014867f04e64cd433780e301c2194c32887a90f361e8494b82750cca032c03f81f52286447c099800b002a005c4ed8249051e037c1468ee9257233ac215833b02e64cfc1488cf51da23b941a283c7912e12a21a2c5d907221f343f191f90d021a1c27b84c91e550a462ec83911da63b9c14890550bb2170446888d70be6188c37887430d91037e065866503fe00a433f8273266a19bc1248275252e194c070865100fe447c8a18133002a1ea407189db051e005c0058345078e42746ec809b01bd0f1e67a896b1e120e969dd8c66868b17642e081f507221ea47858ed30c763ba495c802d05b233ac21583a51dce393c43782918f9a1f8c8fc86810d0e13dc2648f36851f07d43d480cb1b763ba467581731bb2317a124c66504e609d494b80290cfe19440ff807f0f52038c88f89db002a450c09993350cde03843298dc31e7a07d43d480cb051e3ba46ec80df82e633aa03fc66f01960924148828d01be01fa14cc2c524950a4612493350cde038c070804d0522086c06585c11d7a3adc7588cf5088624242fd8ebb1d6a21cc036909d1bb2236404d86230e863f92148d3350f3636d46dd844300fe36bc03692a9213a37642fd8dc1013602647a68ea519d600946e381730692486c86c8d32851f2e4c798428d88b24272124d3351e7a19bc07180e10196013476c85f51e6201b484e8dd91d6a026c04c8fe51d4a009400d921b064907fe0ff8893272600a433f87a90f3609d41398dc92286447c00a85a326d63184675834905b2409c78141ff805219fc13981ff173a4dac00a911f045b3c8c1248db683ff09cc13a80290cfe224c9c987a90f3607fc8a1911f002a168c9b58c6119d60d2416c906083ff1994139866f019607fc3078a0483ff07fc7078e1d0522386a0ffcfdf20e6037e80d8cf51fcd017658f895280534a5c13a82730cca1ebc3c8878f0f2e1efc3e1802901be3c946f5805d1b8a07fc1468f3f01963b6c01b8b511e66013444e87d108564ae44c941ff9bd60fec146804d0722247c14785d91db6372434f899305e601ec914818f068a093c735836706c63bbc41782ab058e0cc44338f5b03fe0dfc1168afe851f3f5c01692290fa23ab44c9818f068a0d9c1b18f6f05560b1c19880ed203e342c147428d9eae0874781405d81c6038402e8dc90d3e299202ed2470b5a47f402e8dc881bf00a43e187bf0f2e1e3c3c8929704ea09cc33283c701be19bc6db84a5006e3b3c79181f1051a48a45a88e5d1e3200ac1c9806504363ae40fa869f1326063c1a292b906ce0d8c771829905560b1c19880ed007a3c9c3ea8841051d0a3678d8ef5051a10344c9428d851a210c1ff44a59b6e19bc1fd891f009a3c6c7838443121221bc41f84a524521f4472e8993031e0d141b383631dc60aac163833101da0a3c79344a59dea1eac2528b54878f19941398275252e1e443c787970f7e1f0c01480df0cde032c1c883c70baa48a45a88c6520aa1b245c98f311cbe17042ec804d0fa2264c0c7834506ce0d8c77282ab058e0cc40ff8f348d9348a402687d11326063c1a2836706c60aac16383310d9131966dd8c5f9b5e17d46dc4b51806e116495c909d132616dc3e846c987223cf42e085d920aa39847a081ff1dcd) (q (ReplayFast.packedGroup 6 0x2ec20b2c5891f7605945d48a35039629dc0858e7c83a7188c5b841658b12184c31d81cb190a39f454e810b183d02d63e180050c6a18bc68a897b0c6e026c850867b000e188439882cb06a21a02026c7210356008c3e180b5009a1c34002867b0c6a18dc309852902ca0d9c1b0832521223a8c34986230b5e1c8c28790d50f9a157c23083d320522e5a0b2c1ab00461f0c13980b5009a14a438680050cf618bc31b8665063e05941b183752122129468c8343252e074c3f1c20d1ba6002c00a80e3230645f231dd14d0fc5074e0e58ec082cb0b1404d81e706a21f348509393112603942308d190b4602dc01d868102620092026c04d000902d60d5802305e61f0c13980050c6a18bc31b867b0e4225ec05a836706c20c948ff8c0521223a8c349862303a616bc31d82f1160e3a2c26081fb0a220fec23087cd020e05945d48bb7175e2ec48b08b2882cb059440e81e306fa219443087fd214605340958c0322062c4240eca1714aa295c8b08a5c8fc745dc52e416594a2078c1be886510c21ff48518e810fc502d6002802303561c8433d87c304e618d431782c71d1602d49038df31a3102d60d582c7160e0c7c16280050cf60bcc3e1802304e618d431786370cca25ec745851127321f341b18fe51f760dd47518d190e460fec22b888b184a07ec40e8ba916b22c041b78a35025220f45cf8bad14ea02d40b2483da3b6214c42888b11072313c8818ba0903b184c0e587d48fc72c248818bf88fab0df443288af22ee30c45bc8c2b189e307a3e6c09b0dd7224c6d1468784e6001431a862f03ee481c6f9897b000d1886390855b91b63452252c35121221622222c12902a10cce0b08e8a83a70b1c46d404d8c6a18bc31b804d02c30b1c67b88da809b1f0c0268e8a820b173467b8620804704140029213000a04140d587c304e6058401181d30e3233ec3728fee83a701ec2e687091fb61292011c005020a0fec011922d00f60ccc94b80e304e617cc179861320364df49ad81e322760df20b0c1ab0f8609cc002867b02c243743498fee82c300140d5867b020a01ec199868703560014011922d020a038c03d922906664a5c3e182730be619ec38b941f0dca0f4c19282bb0f3201ec19982f30802470480d937d26b6078c1be88612146215c0e98161031e34047f28d5d1799058647d91c124823f141a4855b1d8213045ea8c230ace0582082c005020a173c0d587c30cf63f6c3498273088a3fba246c2a524f511160d58005020a173c7ed867b21423464168c3ff22ad04160d58105037a008c0f3836706c62dc40ec83fb000a48b4139820f07a639c475a83d3252e09cc011800505a23f942c586ea85a3184c114860f1786406c9ad837d10c620b41268433088a3d846ed821b1f6d04160828005004648b413990a10be63ad2082c1ab0f9a1c3417983fb000a19ec011922d091a1f0c13990a12726224c07290b30be6346443583d311661f5492582c50076251408282d1097a1614375c6eb17850b4628883d304e60fec168901a8fab36446cf836085a34d6c9be81e306fa21848518b6103a60b4425188448f9b0fec002867b004648b40d5827321424e4c44980e5216617cc69580b707a61bcc4939241245a12343e187cd10d61c5c69f8cfc8f9b406c5cb93b505e60df443090a30f861e643728e872496074c1a88443172e361c9da8c010e522e023d4cfdb113d1bae80d8ec1088311242208e168d0f1734310cfdb0e21110e224842f088238d2206c28702390b469be815126b5008e221807b000a1d7c319862d0ee206ac3e1867b1afa0b44583840d03ae25ec008801900460f4409c899285a300143af81ab088601ec319862d17720b44252c333000d110e002875f0c6618b40d587c30cf642840eb82d1809a25ea0e5c44303960b42221cc1f0f523062206d21306650f565f68be30aca2a120e9c4a51606440c5dd41ab87aa110c0e98275065e0b1417980050c6a18bc31b83770c261994310846508ae118433d93931126222c6d182730cfa3eec1b1877d0e42351420681d71b0a16bc39181fb0d921a1c68d904109561bac3d58bb526f606ac3d48bb083571d4448b885f17622ea40d58a768f57184c1be91770f6a218c479874d0f521eac3528c188f573b1c54b47a98ad6072c54646eb9f762edc1be886910c2217c85186eb0f52302c8818b148f53072c8eb8a908dd730c48cf8a9c8d0f14c46f286868d93144481f462187aa110c0e980050c5e18dc1bb8613065e0b1431085af0dda0fec1e980070d0f1c8c34083510e7e3eec5cb8bdb191645da340cddf06c5188639083d50886001431a862f0c6e0ddc6a286230b7a3614310809b06c61ce40034621800a19ec44982730cfa084475185a306c5074e00286350c5e18dc1bb827503a6351431186211f2e001c31dc33d21960d8c1b082bf1971074e0fa81f903a60ba41b1809b272518862de86230c423e5a311c94927251886530829f06c105865878161171117ce108800b07a2276a221c3d5088617cc00283770b9e3f6c00386178dde346a2f9c0050886173c7ed83d506ee0edc0058273000e1bb437782110bab14bc27ac519124d110e13a83fb07aa0ddc0028273009a0a3c91683d31aee00a419782bb08860b8416f8211000e002c3918df307a2168c7f28b9719161882221c8890a5e249a014d22d06ee) (ReplayFast.packedGroup 6 0x18d42ad402380fe008c0bd8275000a04d499585311df901fe03f84a5004605ec13a83d11a3641d49809041057e0d8c65c935c87a309cc0bd83ff00fe12940118275000a14ac83a9301122604dc82082bf07a24d72252c7210f7e1cfa1e8c1351d6a0ddc014836315ae079c0b4840b0be6068c49285ad24be2bc48168af315c61a947cd41659a8a178a09ac13515820c545044135862e0c6c4ff407f80460594298807f125e05ec011800504ea09cc68d8abf1d6a0ff4106820f0bc2005c09a85af0a1e131c1e881e70f550f4610680b91ba603940c7932c80ff05ec03f82731d6a0834107800b0b4a21ea03fc02302f60fec13a8273000a34e47b88abb153e2b3c557807f14010a2e75a83fd041a374c00583d08397058c5924165804605ec00283ff1a724cac77e4023800a1c840bd87c30c2e19fc25b861304ea19940b283770d261b9443580230e4633ec345922d05961a041a8909115e62afc53381cb12510596390817b0f86185c33f84b704ea09cc0b2864d0f521b8c9ec82cb0d7614cc317929705160d8c1ba84a52122188400347a982f61c843e186170cfe12dc0b285290c9914ce1fe85328c9b1f0c00287210c2e19fc38e89990c5e2c4c32644b793021b846314165800a09d40b28f75157d0a2e1a8809b0d0242840eb416582f64a5c36887c3000a1c8430b867f04ea09cc33284b70c5e18d44bd8d150d3a0b2c145836306ea4244003872302c9185e32886531a7e262225bc00504ea05ec1ff92970da21f0c139867b05160d8c1ba84b70a671b0c3d444b799f63fba214d1e1098a393a20dc1fb041e08b600084b682f7106c214822d0f7e0bcc002872104ea4b2c30b924b065e0a3c849811f0faa149c55585331a4e05ea299cacd0a660b6442947d58c2e1f3600282751089185e13a822d0f7e1c8400d87cd0c2e0cb23e6c22d00361efc390867f0f9a47a4850417b957e299c576817b15c51f3633d862d0ee23f4220dc275045a1efc390841b065e0cb439fc01b0c2f0a3c33f441b8e42106c925801b0f7e257466f867f0dc224e2214c22d04ea0d741978429045a0d749258377000a1c841478713252e079c3df827504e619fc32993430be6214c2938844885308b41ae87212496106e3728c0919be1d6c35f89371af9102e0c78992845b08b42058275000a09763d58abe845b102c13a80050e4208b420d825d06ce0c7c28888411599106e3e18367058e1fe438b862f0c6a25ea205c22d05e6001413a840b065e2afc16286168817001413a825d045a1c8456681e70136039405b90a1180a1f0c3ea851125961c342948841063e0d84205911310a21f3439f841b085200e48be473f9bc61cfc8489137126e001c48c85d290a315fc2dc927b112a11841e9484185e6222c42047d5845a026c9c9918b045a001413a82730faa0c7c42247d5980a0bcc3ea422d84ea08b4196825d0a62215428c8005252e4c4479c422d90a2220c116825d04e609d41b3831f200200143e1909310a5222e02d8a06845b08b4441c85104ba455a116c25d03ce1f0c13980050cfe424c11686530be6214e988901a90a3097400283d31599210655f8a07088a2aca3fcc7c306ce0b1c44147d5a4960a2e1a8828a8fa3151c2c2464d879a2b32145caa115b619343ea425d85160bcc0028275065e0b1412e8abf0c2e1eae5798a0715e22b8c3fc8a668c2f1f341a8855f0f55097613a828b065a0ddc19782bb0c2e0bcc002827307fe225494b825d03ce14ac44481fb0be62afc25b87af06fe21848518aa122062b6a12ec3fb252e185c44a827505160cb41bb832f05760bcc390827304ba038c01b8eb30fa2391212ec27506c622540788273000a224c9c983491b0a08a40fd8fbb157e0df44308aa104ba2b6a3d5caf315e22b8c55c86a50e52321230bc3fb0c2e118423290a10c5e173c14582f3000a1c8413a8665065e0cb455f82c51a8a1f3400383631f761c8c39f87ab15e5185e1fd85cf1fb619f433d828b04ea0cb41bb861703ad0d1e22b8b8485170fec00282750f860d1c33f80f1112a0a2c2938841108b2afc5038aeb15562b8c421c1e3130521061fd87c3068e19fc07888950516149c28880050c8e0bcc13a8273063e2bcc55f8a0715c61f549a5835114cd1f565798abf15422bac5598ab90f6a07f4987428b8ca21f0c13a827318e60a2c2e886cf0d1e0d9c93d81e7248e4e4c65843478f86001413a86130cf61f548ff836107fe1c3468c90910e460d1c41ecaf315c6158c576434795e62afc1a38a068fab0fec2e7867b0c260bcc13a8273000a199416282c7063e2c1c1ff85112426428468c87231be63f6c9cc87cd1fca3eec0e587d5157d20767de8a1b1c710a6e14d829f06491f8e0fd800101c6264c4a48dd28f3f0f7c6dd46878026155a31dc1c90f3d13de0e280790ea5128e62d852a868f078c8bb4291868e03fc15441ab8c6618b433e897b1a2a1d5c00341778b9a1b1a05ac5cd09ed013625182911c2d008e372886b1b21001613a804d038201340d587c3000a008c31a862f1a2a26644bd81770d0e09cc31b8529016a0d9c1b182c115ea0dd47279297000e1624310c3430fc63ad20bbc721000a06ac01186370c5e013436886870f8618d4332897b1a2a1a7405a836706c605dc16083751c9e001c2c4915f0e46074c0b28f75175228d453b8baf195e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbde17b901086131f0c75a90dd0c5209c420d42f785ee1dfc3148b7b16310bde5cf896521ba0bdc18482810f86285445343098f8a18a438f86e316350bde17b830f06122dec1408c71143d2dee3148b7a973f40445cf877f17273ad486e8b92973f2e7c75f8a16973f0c3c1848eb521ba28d45c9c7c50c5209bc20d4a458e3a291452fc51f1df90fc66d983f11e01291638e851f0bd2285c52f85e9062236fc5228059132d2e162f48a09062227ea52fc5e9000a0c445228a5f0bde3d2a5b2c7c516c92c6e50b851b06062c6a5bdc30f05ee28925b6c0bb26352c6658c83031421285634986e314292d963e1828093ff1a04153428d93fe0a3250aca150a36285a2d1c5a3178528a62f4831114512d8630584250a9e120c0ea4b5f893a26d25aac94709092cae9bb838116f630ca505d1c904fd09e61bc827784f209da271d0251416138c6224a0ba04a311c68f44df89be2102272c7351af9069e08581a709ca396a48fc5b5123d23165318109125110f632b87210c5e22cc6a282070bc50b5659582d5087913a635285f289a312749c144b3918a270a21ec4b31fa6112c71c44398cfe424c9b8442d885a10e4505843c899f133c80b84d11d5d133e26784e91d352d4661a89ef092e3042597cc2b0a2e2972592c12916d92c8e371801b0f7a4cc40eb495f92be2a3258bc48f17f5093630f824c962b1c843224b1188663fca584c48f16712c1e8198ee696030d041b04aff800a190257ac27722820a0213cc00504f12bae16d833b03a92b3e3d98c1e87f34a9c1fc41b7836e1222505c44f14150936044824c8a77056c29d41998332064c0ea401380261572562c6a10ab12b060cb818f03a92aee3d08e649573358c5a54ab58b7214aa49ac31b06062ad2340c0fb0d011f5632985e28f2f1e943cb871e896f12dc49a84ef0fa92abe37287169547173443587570c7925ae4b58c1a9543397c79a82b11dc90c2e1859040909b497c2da884c953f1544252428d95460c544fd40ff81fe03ec14682a2952f182c2134a2985ee28a24ffc30f061227fa548c6471da90fe678583f91c392a063de871894ef28f4597810914f9182e303860a94eb31e46ec869294c74de452c4a61928e103a21ece37087a3eca3fccb4927c226d23bfc77f0ff22c8a52bcd7d064929363ad894494731a4c6ba4a278a2e2d1250dc6930649283e1878a50940b0ddc372886a8863112c2188e4094031ef468a49c586ee3652440d075110241022d1c5a3148d260e3c2831526e926067ba8d5e92d7296428b8c26929f273c5ef849717dd25363be8362928b1e643c7871692731e843cd869b128d24be269900e925329fc6478a9885171ef4145492598c644d248fc5a90c79245e4a3848a8a8715342a1846a901b076c08585711019243e865822c8a3b1ee428e490d9c7e242600d8d2891a323e482392208f9f13743e74625891e327228ec3190a3913fe2b184fe88a31144312451583c6145244bc1db112d230e2748d5287c700cc1f14115805e0452180c7b9060122ce3908d4a85231a5c14848b18a8211542d38427003a16a426348ad8e4216f2116c1fb0459228600282768c4b17ec31245158a2a476244bc12b11591f7e29187de91170e4c7d04295a66e0a52441d32d0059214e49b85e290a315b454e48458ae62a3240ec31b1389137e26f881c908321046a8890c874700cc8c783a290833f2c7e784ef1d0914ce3908532903b13947554801944e3be23fcc3151421110e17693370ea50ba67cb81f505d110e62168fed1c8e10e47de442d888610b23eac4d71ada3f223e6c5ad0f57005410847a9862e0c54526473f9c120c5418d8bb486171a64974908285f34cdc4a742f585f20c2c50b82f514490c2e17f830b163910de21b8f8c8d0303fc0ea464d8f861c622b9c56f0ae6307a310c7b5114117ce3da9209121d168e28d8bea8ab71a4465e4533926e3d3a25bd0fd1ad6444449a44a581fa1f72216c81d143610b2211c6330f7e24e4496880087fb37d409f8e9287a335940eb428f8cae450a145c97b1d161d5c0eb427580ea108a139c9db042106ee0488097004901fe0b4807e82f70d9c540836082332b8c50385211599045e08b81190049059e1eb8dec80ff07241c181671c9100a601b84630321008e1608b650731001603f802302f600a40028275026a1c841fe8eb50376188c13989850f42194432986c905da3bf4145932319350a2e29883ab07f509ce002872107fa3ad40dd862304e609d409a836706c2079c0b38d930b1e4c844ed80b71dfa447c1d8859b193e0fec1d68944837709d4139820d2286012c4c2836706c2059c2d14029800a09d403f8135004605ec390827307fa3ad494b81bb00521efc147867f0ca6447c2f9801501c64dc4145402984e609d40bd802303763ad41fe807f06ce0d8401481e702ce22542f985ad07a2491c20582e506910f460f3800504ea04d407288b305173c0c56b88c31df106ee75a820d041e0a2c00a80170b5a16bc0dd81e704820a94681836680ff05ec01187c304ea09cc00283d11d6a07ec94b807f0dca1c6425b83d30ba2497425244b795762a7c5528a01158a0c240f19103214a0df203fc72104e601fa252c211223e16bc690407f9d6a0ff43e18fef2286083c67d88950eae01fc91643d182f6008c36887cc80ff1f0c33f89850c5e) (ReplayFast.packedGroup 6 0x111617f8444984f309c5464cab8ad6299a06ac0d513c1329e5778cad1351053e18d814e80f307140e6807889ef351427b4c9d951215c45a84c9b810229ba1f8c3f103ad323e079850e99073e7c7bf44f789ee0bb22b4c56914cd06de0db80c698f309a413e44e189c22cfa58dcb1b167d1e962d786e9267d1bee3c887a48df33ffc80186f90df6402a639c681054101160228dbc987f4dcc61f463b81a62a6a2adc5af0c76156a638c37705ba21aa622cc451661319663284ef09aa3a424a7c489129d319e96281a289bb31947fc84dd1d25319674a8ffb09ae401a631cea1203a137480649fd8a0614044fe4c5f85ba0cf40eb4c479816122a622cb49093e26d2621c375054130fe5f98569186130d66b4933c95372a6c4f04c2f986e158c6174a9b93de158c4f4456f983a2a6c2b88c3687ab15bc1ea494f890e1214062911e891f123c4a74c33838a0cec17849eb892e2e8a268c9951496125c52c448f89a2276424789ea984b27bc24e8c3494db29b40eb4c0b8182320a216c42d1785113e785844f1c39128624580c109412e962928926970743d44b34a6d845a198a4f2c75d0d2a279203cc0790c89257e3a982f0925f29b459985691679243e4878210899b24bc605895e8997132c266495f9e1a3c5a497cf5527a23c42265c4cb125e13ac5d2492f899624bc7e744e1984a2cd21eac95f07a913365c184e11faa133480946738bda19ca2b7c3d50ac215bc54a4c2b82d2155a33ac6750659309e54e856315290a469228290908b21145f1457780aa15da54fc20f1ba6450c2f081c5038e2a7c2874c258ac22d1a148c20f1ba60a4411646c582021b12605c4eb09a63d22602cb79151e30aa544ca991346125c54447a58f321e843d283d081ff03fc1524ba589aa3f0a5afcb5f1669289e59f8a27142d2d7e5af8b488de71bcc2164a339b42087471247a98f522e9418d8a3297f3083c116873503f60004107820d1ba608b400a8017187d2fbe10e8f5097db2a3404089e08abb1a842ae4bdf939e02045424b05960a2fca5ecd25b0ab924767dc8de30b7901be037891c9713003c956486d90da43823e7c6f70b861f3a587c00f1bcd2676587822b171121b64ce886c9777140440a4bb18f86001457a44359f8210d25d6c75b113d06ae13c81aa97571c8432886531ab52e860cc858c8c2f185c33f4b9f814a028c00a8d40883b1ed420e4b938e42185ca114b7b8a6204625bbc071084d13de0e684f694931cd41af4a138bd2284c1888a48886f178c7514435886a2ddc2268436886b3df47d284351f212ae60ee8994945328a455c4b779ef210ec7b94a5390f6003c3ee499794a6294418d8baa931f1a44260481d931e0c5440e498f931e0c5c4cb4a338f5228ca259c4b317351dfe42a877e8a4b14945e64b1b9696148c50b4b1981920a1a52fc06b210d28ae00b8a2a887f10fc7c4417183ba05c239dc5cf08c20edc916873a94b708b413940b584f202d2522c7c7212528fe1c48df303ad08ee11d826c825b187460f41198f9a04b41ff8118941314d446849fd953e075249ac099194d0c1649a8a09060a27f24ddc19b0149031e33080c686130c245ec412d825a1f368088efc818f031c136423f84be09dc1a5823f0f9a08f2096c12d07fe147a4c0c055139d0c2618d89ba827b4d74166412d825a04f445386e30dca0c244c0412d827a1f0c390812d0e3a1aec3618937061209dc33f88a70dc21aec00288b307fe3be48e48d168d4f097c3534a2b802a05d44ed4a218016506250fc277050202ec1364a159c52348c76e4965a39209ea3cbc19b0e3f09e4161451383d20a02161c0351f62047407080e3050d0afe03580a6828f341c08e80f50ab904f60968513027a0afc39f814714b2296c2f6835912ca3d5a0a3c31b028e30cc1ac8c370c3a371215fc513057e296452d85ed1e010afe0a182bf027a3c0c28982c28aeb18745ed42c3a06218743cb42bf9d6a04f413c812d06b20d7464a82810e3e3fc209ec513025a04f415f814314b2296c37c85ed0aea3d6215fc2bf14b2296c18286f90bda28947ac82c314290afe18d830316ee0afc50a413d8a2604f42bac77118a504f609e8a590a26296c2f685751cfe483c7d54575825a0b2c2ba4a15a0ea2c7a09ec1430aea144c629812d027a3ad22bac5131df23c0478283eb0dea0ffc5ec413d827a100428f413d80722c7c2ba813c93770c14512496594b2187452e4797983e148c61b477fa5b2143238fc0e301c2200a289c12d0e3a1b043bf8a5914ba294430e83ff148217bc2898a550dc61c7c3e28a350f2e244c89a8f751f511e5e38e8eb5122605123bfc12d0e3a0b2c0a146b799a209da358c51314a1167e35b859f0d61062630e87b30311142664a8ff08a0f247c63e44f980d60fc6131936a825b0ffc09642f7928e24f20a2d2d9231504b609681450a3e40420a2c12d14bd04f683485070a12178496c412d825a0bdc52281451dfa229c36990dd12ca1f0c34980051d6a0c240fd8b971b660fc415a837d00aa04f443290df1375051617b8efd025a051452043f194221e5c86e89650e3e1cc43498a39045a1b8c510820f002e28fc12f8ef51fb213e476f8efb050a13247278a2a828b291417b8db3025a1a7402a814502822f5c59889cb17262e5c3dd92c1070104b617b812d05ee0fc213cc37304f1)) (q (ReplayFast.packedGroup 6 0x324c6cf406f84b202ec90381e70c0a3d941aa81d5179201bc28282631a51096612c8cd10c8114b63029113275109668e081e70c0a07dc32091bf240e45ec98d800d002a0d449d487b119c50956006917c8457346c29642198432001412c8ac2843320c45bf8a3b0c822b0c4e3838504e22c0c8bd80ad04562b0c3098ed904963b2c415821921460952418ca3b0c822b0c4e38613069a29ec052886d03ba3574418838504e21fb470a8e25160608746244a3b938e1dc41ad834f06b229ec052886d16fe05640ee8b2d1586184c6ae88311c52202c1c2817f0566385212cc64106b22cb41a78a3b061e2dfc1c2826f160645ec12c4c2d8b9e2bec17b4c11800a1f147418718918b0d5c6b8449389262f6a12bc30304ad205e29486288d4f23146464493892630421a3c5cf068d01ce13c911304be205c353827700e60b7c6c347f193c2045602a8a5081d703ac3f88114980f1224584427f8f8a09fa582cb05108926be4d7808114d5158e06a8b510ac62a6c6038497185938de4b48c629c6b460483d4e2d8caa166a211c721084500be73f802f1c61223e4478f50967326d424a8b389c37071c0df81a29c1f38b40be8e789bc31a346994c838c8a28da429c63510a622ca487c7c704e2243a26cc4d919063e9a26ccde11f3a13647bc4de19f3e13547bb4d41a4260fea66dc28104ee195c1364c8599b6321256dcad71352124456d4a65a5a211b20e4c6ff222d046e0e281c914c903d607a811a9a7b0e1408c4d3b8b9e1002652c0051a792dd6170876f04de0cb220cc0fd08312bee3018e0e8e974494780443fa05a3e6421f8e2c84af2de45598b7515f62d4c3d9822b0e521874652821904961d2c12b4c6d86ba0d122c8c36d0b2122d6160921e817f16f449d80be852f0a5c3d2406f9a7601ba3b7c7990f2208b46a046b38d061aca2c8c72d0b2222d21c0c05b03c61eec2f78de1070117fe233876f18da490491685ff245e259e2e6872f113d1286250896686570cb41ac832a961f2c3c43d4e1981660c5c259472f8c021cba70bc01d001a08dc2d8495189e225423f9c5cd1fba4ce438887f29c2307ac13b4e0f8b9e115c31f4e098dca2a02702c32104ed37ee31183989beb094413b4cf399e6119c3ba8afe9bd71f1c1974de3952e00743ee4ddf83ae227c8c989309b6b0cbc6da4ddb86a60cba6dac345163e14ac77e4da398ce49941534cd98b5a169c8c98cd89b3f305c7b281a29b2f24ec13e4d959a6607526c8ccfb0eed36263e18d529b0f0e2c0ea4d7783ba020487f4d71869605d26b6c32f1ad72abc1924d658b5216949014d63a11e47848da4d5fa3724bda6aec081049d355632b933887030c541c04d538e3219fc36f86e111652406095851b12010b0e3939190833b067416143bf85420a8c00e83be9aa300144c143f1a3720fc26a5c7b50ea128c61b680ad146135260eb82dd10e91976158929e884719742114d4185c2083a47bc23f124d167e3a4859f11ee417a69fc09b0585183630682409a7b18fc30182f689332cd424c8b48918b00144624d39875a2a4a691c465215931a66918ae298cb31a479143d18ed61d7c31883d097ef44d42e78e3d18de1cf25f2c7812651059e5f283ef02cd2f967f483d91c090f7e6fd900b07be3f8226ecc6509b90ef61de8be497eb0e845fb861d17e910ee29a843b11a1343e6879135189534ce2818d5496872d045a1861b166534ae1ad82769a4f0d5c13b4af787aa3b022a9c3d51e750e0e03a855307052ab626282cc8b7316e483a4765a36e2bdc55647598eca1d641c14d2395e615c4533489d8cda2272690c76b1a15347e7bc84db1cf934563b691329a1707ec000886b14d92c6658c8efe8aa7154c2134a6d8ed61d7c694826714d90c2e18590749533099c6b84a378df6143a1e7ca3715310bee5ce8953079e0bea681c0051a05341612880dc8faf15543af92c68b97172c3eb4d03a1662ff2551c7990f1e2a8a67fd02318c20f7c5ce4bd594fe2f5c5ea8b9717021cb43a74b09870a09da576cb3516122d222b4caed0ad22b5a648ce4d1661310e07280bb04ed2ece2e78828856b2b5c4b18aee83670ad40d981e113852ae60ed8ab8909321241be41b3856a28d206bc1b301ad0dde362846882cb18cc316816506ed27ae4e189eb17652736881891b13992b9e6218c908acf307c2b38c18956f23742ab4ab184f239ca08dc18d02352aa613c83d083632ac45738ae9155206c455b4cfd80ce0322666c6ed009d311e0058017188d27ce66689f299ef135c7bb4cf596a21a9406a4ced90d629b22c9c5930b2a300a673c657223d0a56105829499b71ca49aa4c3f9c0648442ae4a95987e2a1454e8567152932c64f0849117f532760eb85e30d41323e09091f7191d30c67ba90c097df3be46dd821d1e792c665f78dc08adb09b466d85b08ad7327406a411d82462c6408e43e1a49e0f84387870910d5158659f8b4d0ac62d1a28ac5610ada30c21bbc37719610bae175856a815f1ecc05744df8a22137a271c51109c510c6223843086330c6428a49e5818a121a32ec65d074908ee30089e4817f02fc11d4c8180ea3202670c1f71a7905be00a816e80470c7c0114cbd83ce362265cc1f519fd32c63df8fe28fc707d43f1456b8dca36420b6c56b02d91abe0fa86ae815f125c0574caf8afa3522656c44d1e99) (q (ReplayFast.packedGroup 6 0x9e452949ff84f235224fec27915d5200e13c880293e709e467649db84f229b24d7c2791a65267e13c8a98933709e4639499384f2317a139c27904e5263e13c8d9892d309e45cf43e184f20f8208ec2790239256e13c8c9c927b09e44fe493384f22a7a486c279174114ce13c8532921309e45d6490784f2263a473c279133d1e7e13c879e8a5b09e429648e184f2296a46dc2791bcd233e13c89fe918709e451548b184f22a5a340c2790d01066613c8198913f09e4591489784f22a8a43cc2791581182e13c860a90eb09e451c487184f23a0a252c279094921b613c8d2890d709e4484428b84f20a2a205c2790815217613c8b5690b709e46b7460f84f2183a42cc2791ae91c4613c8710905709e468c481784f2374a257c279095d205613c89da901309e4686480784f232e23fbc27913251fce13c88da8fd709e4657400784f2001a3eec279113d1ec613c88748f5b09e443547a784f220523d1c2790fb91da613c87688f3b09e43d8479584f21eb23c4c2790f4d1d1e13c87a28e8b09e43ce473184f21e52348c2790d211ac613c87308b3709e42cd459984f216622cbc2790b2d03f613c80fc89f709e427d452184f224ca143c279050d075e13c81d683ab09e40ea451b8a4a1ac4290851b18291ac63588a548e3709e46ab466f8cde2f32360c2791ae51a1621e832c849309246a7466784f2365232ecc2723ae31fc60c414b89da052a327cac7159232dc56545f784ce09da14ac5e10529175e13c924d01921ec22e5c7991acd171e5fe80051a2d167e13c87f289d7472413b415388b250120a5c4eb1cd9046e13c825f1be609dc1c383890236296a06bc1dd02a6201c40487fd0fd6035c0a5459d807200d423944b987ae2f8a227d18507f50f8e0f48324874f12e4697438f98f6266c4f9431d88aa20aa15ec1f5126e195c3d2828e84a717344cc8937113d092e34c82bc83e7381410641db8a4e0ffa089c7c3228102c6605848680c717f486290470b3900fe2e386850056092c4a893950e8e1d14437887910e21fdc1f1811303b620fc32e815911761a1407681f309e200cc1c7900501620cdc2fd88c7007e0c742eb88ce807f00fc03187ca81631b6c1b7812901da07cc019838f10b6217442c884f11fe06e44708f6725e602c42eb86670bee094c327438180aa29021bcc5c70b3d0dce0958b24863b1e2448392f285ff38dc4b484ef09ae403a12bc8411186137c276901c8497172c1d342258a3e249a100c2df1ba507f6730802b1b75022e9a9844e800328b4539800101160aac084830f024f047c72c408b964200045168a7303b600145c7808b04de0d6457e8b910c3a049c5c081190a22149c5c38b8b021604ac0fe8b5304ae48520fec7c506e61b9447282cb1d0636aa093c005171e0d645c887b30c3a00041378afd0c9607ac5398a2d0796016c2f7867111ce23b440d880b044a2d4c40b87c506e60c74489911704e6055433c8b8681172c840008a2d14e6076c0028b8f16fa0d8c8a286c10f7a21943fe808b1702049c5a9812905fe2434288851b0e362e2a093c6e51852144418a805b070205440fd812718b5022e0028b8f145a04642888527170e2e2c085812b062a256a000ca2d14e6076c0028b8f05e60e145be937710ca218c427882d10da2c8418f8b5319d60d8c4588b81000207ec0fe820115fa0de405d826d164608a45c5824b0dba46cc30a86190116225c5c340018002476c5918b8a916328b45a9812903b600145c7937710ca1ff402d88b1029124360a688b182162e1a436c38505560d7a112c30303fa089215cc1090571213687b8c089063118c958482b916221ec006800f10990ad615a800515b516062c0935c86eb040c16c869923e902fe00f80be8237071c08d419d84f206720b5c37502d50ebe02483ae80df001403748298b5230d23cfc7a116c105be006816e8c1f07d465e45339776379a296c5d11d91113e1b98a3e887b18d421e44418882113a20bc5bd082e14ca1efc9af15490f5e58b8c1a82cf059c1ef42558f3e3c6a124c2491f0a0f646ea424987ae0fbc6e641f7a16a07dc73684d71e9107de26a84ef1cc5069e9c590e504aa2f22037c06f1a7a09dc037860f0c0a34f4296920703ee098c12f8119034e31bc694890d12f60cb20d3c52d00de046416282f30c1e18145b685cf0c7234ec47b83cd1a1234f4309901b034e29e481c8248834f2f6c49492f514c62f342b881a68a5b18145b692070c1e01bc69e852d04c60464192832f0dca34a468483668c1f01bc08c8605222620ac07281eb00de20a469d929504ee3254131860f21ca24f45fe901a8c1f19043078dda9057190403791c1271609bc08c8ddb00de0464320938b238209bc94a860f8f7a0d4c6b6406f8c1e14b412f826306f201bc3af883080df14b412f8eb50a5a09bc037882b06f2097c8728bc9001a005430781f7065a0cbc3af8775121a350c57b482b8a5a0de4131825f0c1e1cd441588319a323ad2415c52d04de183c6ed875d84be3ad2307cc6f0b9e14b412f806f252a183c08f82c51d69183e137826306f2335c1b183411a3223f2296c75d0c82183c8e08c6f0b9e11ac3ae86411c2214b23aed17b0a0b0d3c13b42598df625ec297406f84b201bc1aa917a80df0964903806f0a0a1d7413187691afa40da282c25903ce18141ae83551792) (ReplayFast.packedGroup 6 0x18cc301872110da2aa44bd83f704a6472458483c087ef18cc390860310da25ec3af8aa91a350f06297811884a718cc39086030ebe2aa43ba84251706007446d420996123ad20d7c7210cfe263c1a340db97b6272c53f8b97159a1ed406d81af187507ce5ed8a7f0ae22f320b0c72103e6058410486b90c5a1d5c129420982c207cc2e680050e42082445390dd13321b7c37186030c5e029493283c10992119c9098b5507ee171c1e685251151119e0b08209114e1b8c36f80050e422664317926503e6437430180a5078213241e443c182d22f62104c00502c2119c104827103e617349098eb507f60f041068049009621e490c43c180461b3a104c1610f8607cc38487ad08ce173432188b311423ad410381f30f861c243d692130b9a190c23388b302c23ad41e983fb0e4222841048c7d0bfe1c84738866f078234d2233c1f30e120e6e345800682c307cc0b087c30e161eb438985cd0e421ae449b828a82c305840f9d2130e420e6c233862f0c6a0fec4bd800703e622cc34a83d787a613345e641f383e61c841cd862f0c6a25ec33d85e283e7001433d87c30736354c31787210c6a25ec31b83d711ca0e2c138820f102e07cc2d7807f24310f5e31787210c6a25ec003863704ee09941eb8d69257621e41b143d784ee0994390862f0c6a25ec00387c31d160fec31b85af04120f5c2548637245209dc132800507f6119c39083d703da199c25b866e87af027404a81970a4214a21e0c71f012a045a1cdc67b0f86001466183c110ea27e41cd800519860f040f98265014a4aec43c43c1873600141fd838504ee472468b901a87370014661867b0f860c5667d88751d690ae6371870f0f4e143a113c7710a0d088625b800082730bcc75a82210272079c1138c42849b1784492422784de224c40b422183ce04e411080e5017202dc85982f306b609bc0028eb517de0ebc1d885a50b5a16bc89a9063044e2b7c56682b5075a0a5436788e51709089e1fd83d312820fe456142218272080e0f38c42827304e41798eb483df24441ab8a2882730bcc08c8091012e026c070872103ce4ae40cd81a110f220543a9864502722d6c307881701fa177c13791c9156e0bd448882cd06ba0d4486587dc83a3275c26041b9912a42120b6c815121d05360ee816c81d70944000400394a20e6c546400195c6074406e8227158e1eec5528001161a294460f831518aa1874432886910c6219c3fe884b109e20b447491c917f619243128a43274e23bc5f18c1d0006076c60a4003817634245468a51062a2a941bd812b00061e4c32f865b05720bac5b78d8323b6144410d91548007294409580bb1a122a345fd831512e625dc552836b06f60014127807b010e224c001807d03f6097c8ed83ff07f62dbc28883ab029a12c40758b9d1fba00b2075c595078211f407581b8800702ec136806f1b9100061108003040607bc3de80dd03a22b8c56387bb06d60f5c5868a51151a305405d831518aa04ac432886110c6212c427882d0572006c6bf8b6f23b61b740fd826d045200041268be280031fac60c91c917f61924465872d06a6000215cca51062a0dec59f82b909621a742888d6b02310f5e0f780dd044e149c3718c09149a2c32110c1ef0f7a07445718227158e2a941bd83d70a4e1b8c44f93310442046419281d70c3e04dc8348be30802337c58683ab26990f5e30a8ac717f6192430c80dd03a22b8c1138ac70c2a164c1eb861f17c62a940f78e2b26ee218410187bd0f760dac5868a8d182a02ec35a86e1009e1c8c39a88cb00021b743a78b6f0452081c13646b587f60eac5f7892d0ce720ac1ff4619958e074406e81ef04061ef43dd87a10f36006c5868a51151a305459f804f0cb604ac1cb84b10a22321a30ac40f0cc22c321ebc1d1158e2a941eb420383a22b8c5638aa506f6080c35b8be30c3e0f5e7158ed507ae191c20743d7954a3b543248bfa84431ef429386e3266204640eb82f31521080e0f381d106f6310c04d8be3000a08820f7c1d115c62b1c552800506f6265c59581ef03ce310c04d8c1d04062f8c110c3d723922c32101c5ed10ce23a43398aa30f1507be0e8837b132e00145718ac7154a2cac43388e910ca23fc3a18c1d12de07bc288811910aa0cb20f7c1d1000a2b8c563874306f6265c5528b2b10ca23fc43388e9183a17b440d87bb1b521c149558a8d0f0e1b5436b86710c321854528897703de2324463881911e21ad48c48203044107be0f7822092df17b41bd8997154a1eec884852b1b521c1408c87870db21b5436b832f0ce225bc4b882ab0c32185484c4ac981fa131a563c00518352b0601284bd1991089e0028c1b03a22a947158226954b078c528422794a22f340e8937710ca206c02d85ef044d293635c86bf1276046452687109547187c9de4a9f9ab612ba16dc2db0fed2a5e133827c949329243bb42ff952e0bfc74c8e6c848f381c1238e5495332a646d040c3802a46e40614a9982fa370219ac1590669018e73a8e7d1cf6382c0318e76952f0bfc6318e6d09aa3a5a13cc7710169080613c820084a709e41294a7984f23782536c2791a61296e13c8e2c881b09e4206441984f21062529c2791821108e13c8422947f09e45874a3b84f2377a2ffc2790bfd259e13c8966947309e469f4a2d84f2378a1f8c27907e10f4613c83d09457)))) (q (q (ReplayFast.packedGroup 6 0x83c40b8a190835043e16a810f13e90f3e295811885eb382417a43b982564bf21cbc39705e61894704835b06ba0bd21cbc35b18d90e3e8cb84c886531534516430d92f61da217dc6390c622a7a16ec65b0cbe094406e89891ab617346aa410f8216043c50842d58216043453542b7845a4aea0bdc32f064a1b9416f886d02f504962ac81250dfe1a82152c7590a950a0e73382b31ea905ae0b58091012e0d442c78753091909f632e8b1883f3012467e41af8e3233ec372841a82e319747604141870a0aec48240c98f46236c28080c882071c841b085cb24f503ee945853311b61e8c62585010aa1039e26a84d71cd9032635081d6818f2ce459840bf8d7e1ae449d8d7c81530f3c54240638152018c1ff40a98eb602a405f87670d26018c34786bf03f224ec3148276817f02a435f86250ee61dc4031868f05824b1481a92a3240a0a948478d6312060ce400783b9017e031c40789530191031e06380c994ce27c4747864e818f1fdc4a940bf81521afc3b987710d1e0b04152800f07724814031908f2546240c19c9035258a138c46a80bf0a4a1fdc17d40bf8ee61dc405480630582423c34792a31206481435f82a5001e0ee481a84e311aa0ce4312880f05f631844e48a7d147a02040a08e068153018c16080a9240a0d3c28f8329141902a603180a909520b7408c40a98152031c3b880bf101e0324031868f05824b143b984c5024a03ec19c80e681f71a3c153801d0f160f34238892116fe271c5df8a7b165a2f040b88bbc81cf14641e689531599031e05487670d1e0b043ad80c70a0a1e84153801701f61e9c17783851b09031e160868f017636d40f5834f119d02a642a806381ce14c434780c70ece1dcc07381af03f2018c3ad85290dde12a449d8947026e0014160871318b64104423822d020602a426340e7818e018c34782c1258a1d9c3ad81f904fa1fdc07082e501f64bfc0738277199a1d541cb844e84fb1dcc031868f058207e413e82a716ce003c00e8283089d0a76137835e85071dcc3b8872d07f611bc448427d818e0d3c9c9876700c61d6c13e86930e2617dc62d427d8d1e0b0422740a981521df20d7c6bf0a61031e03180c7035e1dcc160877101920d7c34782a701f602fc40782d508e64b143b3875b05e6284c3728c5b070e09aa0d7c77305821dc406480c70d1e0a9c00e8b6724fe02fc40787670eb607e40d782430b4e182451d41af86be11cc16a83851fe2299c5018aa70ad23b0a063c0c7069e1dc405f8773101e0b54239806305821d9c3ad868f03f20c3435f86150d25031e1a783390ee202fc3b9880f05aa11cc06482c105061a740d787131fe20e3c06341af88e60b541a7833905060e3c0638ddb1fe1031e5338a03154e2af40848849056d018e13e82c1240a0d3c900868f054a031c3b88339035e3fc43b38773003a0d541988d63211e40d40fc86cd19b227c42e8912f00c509f61609205069e480434782a5018e1dc419c81af1fe200741aa83310ee6358c84790350eb61f744f8878b00c506be1609205069e0bd2063c68f05824a8c96287710fee203a05fc80f05821dcc34781f90ba202fc15382a316ce003c00e86cd11221cb423740bf8ba21a3c16081f9017e24dc2e894230d9902fe34782c10ee602fc14e80f7001e0d3c19c85d1101e1d6c06481f9018e12a4366889112621c2c30884130d6a299c653828d1c1e3e52063c68f069e17440fc8d96817f1a3c16082a50ba2203c3b9876703f202fc23780c7126e06ba063c68f069e17440fc8d970ee61a3c16082a50ba21d9c3ad81f90c1d02fe05f82c1069e0ce42e8868f258a1dcc3b3875b03f2178c3a7827d199a031c30c85bd0d26184438388dc8e9f174416087730ece1d6c34781f9126e183e3498cd91389178e1a785e2817f0d3c2e880bf0bc70b6417382e50e9d02fe1a785d10ece1d6c34781f9017e2044376860f0bc520460fc868f0ba216f43ad8767017e0b041a7877304fa24dc3498cd8817f333405f480f901e0d3c3b38af4901f1a3c16080c917120a9a3d3c22d04211cb63b3875b0d26252c53a40c98d1e0d6c3ad835d0ece0d5415382a3003a005c097872d10f2032425489ff05ce3ad2396c35b06aa49fc347835d0ee6319c0df8b67054e0074396878b21ca0a8c25482e719b51e2e34781f9253637642e889468e5b1a3c1ae8355054e0a8c00b801d0ece1d6c1ad872d19a60b744ff83f119b6032613480c918f11cb6347835d06aa0a8c153812f06b61cb425485f705dd1cb61aa868f06ba0a9c00e82a3025e1cb443c823d24ca1dcc0fc8abb0ba211a211ec26104791cb6347835d0ee618948c3835506ba1dcc3b3835b0c4a1cb23a7c68f03f212a41778937152d1cb634782a7003a003c0fc8cd91122090c490830d1fe22b5a064c65501911c1617385e10426005c3ca46df943e119c13b46d78e4224da36ac891001e496a35ac2f51fe119be2078a0a8c4b18943ad86b90d7e34ac30c8711023118963ad86b90d7e1f74695861984a2037449d46159276183e49b827c8bff1d9c3ad8611155100fe662803e8b2b33145184593998a203a26fccc51199132666288108983331440944b1998a232a254c7670eb6075a135c26b11c111f668b86371bb9119e4cf832c84af137c420825702963a821fbcbcd17c6126c4f043c1868e0fea129c67b0ebe) (ReplayFast.packedGroup 6 0x173c7ed867b07fe20ac75a464f8b9e3f6c327811b0b9e3f6c00385e10cfa19ec928887b00162f3c108885910ea09c41738279059a49ea327c67d0cf6173c31692330d810cae1db87210cf6173c5f7864f0c5a3f6c584898f1af60caa327cbef076e19f433d85cf0c861804168882b070a2c24233901a8c570e147f2440599862f3c80d43198632280a1dbcbb30b9e1c843208a8326661014616843704ee287c128862b1886079c54283b70f0a35442e7933324921904928887b0002002c08582131cb20b8443643b7880a19043908a83185a10dc2e793331766287c924872f076e2fbc4158b7510d90ede08c85cf266619044368bcf00160ffc1db462b8b9e482a202c2810c822bec13d8489080a0e142478f5c8c2b01ac9b645b1803a01ac2d84611856639aa307c57310a22112304c2af1c2517de37087d48bc744dc5108cc88bb31ef46a381d68baf047c312883a8b7f047c0f3879c8b6f29241b345598ba21a3c36b44838cae194c32a87ab26e10f064488987001a4dc41e44253878234f4129800502320b1c57a87bf0f861b2a1e0c00502a601b48d08d2d04ae0f345e6425399e6117c62093e318ee120c33e825307820f4c2ac845f090619f412983c10b570584298448398ee0fec63b93e3188233cc1e984830ab3095c5e6448388be19043af8a8311f6489c67985ab090616dc0e281bd0cce15622dbc8fb09061dac913845f00da21e405280e30f3e18ac29445ab8cde103c1ad80a4854f180c32182a70c7d03ae07582768863447c33f414d8f66053217cc6e505f103fe21880ff1ca115b66588be28ad302845b98d168aa7195c32a93068563118c52f403f856200fa270c34d108d11c64f8847089b71d9495744c9a286122a058c485016203dc49c44c788b21962257c2c10d1e018c3674437870a101475a440b8b6e16ac31f40198016006400b935f152510163e081f5080a09bc0f5835b0ebe342c5fc87a711c238fc9af8892880b0e14202840b0c6210da205c40b070a10de2478bee881709ec13381f50f8218e425785bd125a1b041c287c104f6099c348811906b61dd41a783871186258457d88fc880b17842d689da86ab1d5c2644195880a102c33d83ff06aa1e640ca440b87f6173c99c8fdd07fe0d56415852a832b0d541fd80390b9e0d1c39082c5023e324c205867b0cfa2dcc1c281950f3a0d842eb8265086d102e558838d050110161fd84051a8200e42e78721081618bc37d82c5191d102e1fd80390b9e0d1c3908c6f00f21b9c0c88ab10dde102a217c38524f5102e1628ca2880b49441fd4355870a2bfc35b8c6a8107020c0428a66821f047c72c810f14ed0afe9b28ca4824f27c409342479a3e136c67b418d831a06540ea41db848e39aa0e8cbe30d4a2fca07fc431162101a657d85db090900ae048875310f1004e07f8069006e22440cd840b03420e14009802b012209dc12880dd0c8a07440ddc1f7000100ae07f916b006e01a420581cd032e2244905802b0b5226bc1c2816b12d2076c196416ba08249c207fc069006e066c0cb840b039a482c44885a70b5216ac0158351059a305c34082a9026606ec0e68357059a0b9466d40a983ae0cf43a24069814a172c0098553002632fc07180e1000a00dc2e58891098e200c0fb84b8805702a40cd80a90026482c2d38fc10b5616a42df92130b9600dc0c7819708160734333848700d203fc0b58f5303ee1014015416b831e065c20581cd0cce3f0421781f7088e102c0e68fc1080a2f845ee816b0a6a11dc78e416b832e2a846328f35119e0cf4336874906aa0d340b582be885f13847a38f330a6a10bc5f044e181ce138207fd20b0b4a03fa270d01909de3a7207fc4e10ad901a62058fc109ba01a4932856909c23cea034c40b039a065c002809100021d4c12880ff1c9a34ac03440a9a41616a42e58013006e131c08f92b9014a34043fb8cbf015213742b4892f1e7502a600283d515da1e1405481091ccd131e90585a903a2131c281926102021fda2e5c01324d9144e6f884771bd9101695280eb248d0afe4f18c2117ce12445b98bfe8413130445e406996662cdc5a08b43080a2cf2009c0690342004a0c8c38d0f91029e5f18c250c36306a009c0a5006e01a40c88069006e41bc68080e301c216ac838866700262054012806d18e9004e03480e320e203843338037057e41bc2d58e4326be004c3cd826d041101a60348169006e482c90985a90b56029c0a980a319861a1c8a78067112a144c33340a782d2038407180910cce44dc37e8ab680d300dc9db80a5014e4d7c93380e101c601a46a186870d2a199a2c7c917156d00ae6e0802b1ccd15b676092bb163115a67268e3b100100ae0158f431eaa3d447978ed720aa3c841ca80ef0d06176403281f1192d102e205819711cd154652b832e8a4b2dac8ed8c02878f19ec33e872107f618d41d6862f114214941e38cb318d60d8c15d8e170ada46e42a5c9c51af60cb2292c3fb08ae11844a64523929a19721e3c9070d220f1a282c0d50a46472a0a9c03702a5138e1b7836b06da2d3a0a2c855028904ee827813a89931d8c0eb433995f60d1c22b82a78cfa094a11ec775068d04be19c8c1700d63d8c2da823d054e4b14467800f025e1fdc69b448d999611dc446887e88e3047c736444fa48246ea209c70b09521ae435f893a85ab)) (q (ReplayFast.packedGroup 6 0x4a42c944378642492a0b7c16f0f6110a61a8924a868b169c2da860316a90ae62cd85290a620ae467d42a188561bca0b7c2a10aa6266a075d25b1559013e0b78005009e38f489a80eb07f6118423286b5068a1adc13e434591260d1475a41c1983e237c60c404f83821c8421487bd01d618c431c816f000a351c5008a9f112e013c13b442982de294c21b87a1081d070621480eb038207ac21b90b308be37f2214c6e901d507060b781c102310e5e1d6923727c907060b7852b01d60e5c0e083d0872f1d7c3ba852b01d601bc3d08ceb07f6115c232877d2726224c287834926c603ac47e86b526b903ae075800508a50d160f5826f04e50afe17c852a81d705bc08c8005081619040b7877515060afc3de93d919f60d1430192fb085200143208a8308160d142d38ca5086e05bc15f8cfb0eea1ef49ec86031b3a0e5c07584d924264944375434582de0014320840b057e49249b28a9e857f001454182bf000a19041a2816f0eea14ac1ae875f10d614045c1855508530f5458c4345800a19041a28001086e37d21a2c0050c8205bc3ba852b24923ad421b8d21068a1bbc280821309b2002c912416f870a1b043af876b00de00140b7801b0dbe00142148a830d8205bc435801b0dda25b43ba875f0b3e20ac3718d3b0c7e180c6ce82ff01d510a6360816f10d6006c3af8429065a130e39085d888531b0400d806f000a0b8450f416f8dda25b436087750ebe1dac2cf806f065e0c941af8551155e1b9464f85270852130c34a863904ee1c844cf816f0c311a562cf80050bb61a52376c6c10b3e001437486ed06ba1dac3af832f1ada20ac2ed83fa8ddb0d6c36046e986b61ada360c0050c821b04366c3850d6d1b066a0800500de224c1c293651fba3a1a35ac0050b9e484c57d84611126343a2cfc7710b3d05d60ba87f68b3f0014163859e8d2b37d41104693999e49aa347c0f723891a2679f8e1d1da63cec7a0823110422d72241c18d023d0ace95f8ef88263362c159848281831c842e78afb0912121c242806916aa03043d08793075a32ec39089e5004a04c438c83ce8c1f183c58243a1877a1a221bfc3a106fd1a2657283bd15d2186c56941a5a2a606948a5468387561f542de4615806e185404f83488c4b01ac1f844df91fe137a0dcc625037119e601482b11d0d19be19681188cb3004c1fd464383ca272a30bc3b3142a0abc692460b8e421f0c0b086168c0b099440a88068997132c7c082fe8b4332b42d0890a8baf175c8c945cb88c6172a21bc005086d0ee628b83b88b771e443824201838a0802039c60500e50e0e30583828a1316ec28445b1801a16c2158c037056118262e8870689a707342694553800a154a20bc721082d0476510811c82df16bc414401f803e05ba2dfc7d70aad16a66268c3e8b031ef46c843d18c720f422adc93d0e3514262d4855a89e7073453c44d3837a26ba173c36705ce0d8a262c67d0cf61c6c348826510a50b9e19e82cc81532b9c17380a885670abc1598e56897326246c444839cda3bc41568d8a87371a241cd440d881a3a9c74484d31d3510367e384ed17290f0639085cd245a190c4b38ce8876f140400343b5870a3fc21d9ce150c1238a216acbf905a90dfe5fa8ad8864f454c8c6867885370a6c74f43158e963c0a147c9d31b4509fe16883fa83a32fbc09282d1073a09fc0788895062a1e4c32986571d6a1e9c147800b267e224443d85a9000a191c32a8657113607ec4e688371156120c147856d01662254288852b156a4104255832703a213cc2af914f16090c9e32b8793112a1e9c025801701e20014609858125fe15140f6826a862b0b4433f87c709d60b4413f81250cfe1f1c00980051c323ad413b825f1fe20ad2154c039081909fe09283ff1ffa1f32092c1250231061e6308ff1027e076a092c01317de04941688eb50e42061c2e888910d76002c0078c9904fe4e4c53082a904be418c15a42a9841a2dc445a839884ff259424741878e423ad45f782d1131233eca118187091e311c8e4827f10e9061e168898928463ad40098bef081e061c2d283af01ca07ac6a885090569061e168898928462fbc0c38125081e12e467d8eb50a4e004c43d911b00160b3443a84c50f7a1f141018d510b1a2c146a642158b5a182c2ae4125830e2fbc08c80130a4e0aa44498215062a103c6fe92e70f421e4c4c485d111221b5400680111162252c2c68124862b00145768785097204341878e58842b004c9c980392236474492685bf0b4a0e6405d82151d690aa65f78721062a123c15480392256446c48c898919f6169c2458485224e178c5bb42a997de0c545f18a4716be04341548e58862b061c08c852705a203c43e19425284622543268bab11221b541e0800d087215546448b1885532fbc523830f16bd061e1938b131312004c81582d107660ed42d385a9001600340078bc3062a1f0c195818710022cd20c3c2cd030e2b5c14982a886570cac2e342a9848633fa0c3c2cd0552061c67f8ad6862b262418a432b881e0282193cb130e390c6656c8ad515a60c6455e42d186560edc00287210cfa19ec2e78fdb054e001c369864f0cb20b44288801316e63ad4179838502ca2b6c05984b3196a1ee41bf886511fe1c0433781d082cb0c9c37486ed1a8a05946388ce124f519be1ae8bde8cb30edc39091570c9e) (q (ReplayFast.packedGroup 6 0x406c0bd84b50eea1c8416f838519e62c2401d8265040a06640e5885a808b173c894401f961205ec02283fb0406007c02b801323920ad403f827f07f61c843278cb5011202144d1407f82f6007c1c2804507f6015c8e482b50ada004c288827f040619f432b85cf0e420bcc3098fdb0c9e075c4158cb50da60594059808507860d744f7405787fe011200fc2030c6e01141fd8461032a115c232867d0cae0e140bd861300fe0f1c1b1836700e609943be82c7003e197405a890700ad02d631783fb08ca115c1d6872100f203ec1cb407f840618dc02283fb08c2065431784650cfa195c1c285cf0e4237dc05a879900fe03ec285869127c903ee32b85270e8e1a1203fc17b008a0fec2e78385040619f431780b50f32195c39082f301f62ea41ff851100fe12ac262869103b210f41be8865115e068c0a889df151e26f20d1ca4f151e288a03fc2030c6e05ec02283fb08ae0e1407d87210cae19f41d6846508c218bc0ca86130b9e02d41ff851117521e646fb82f31856069c0d181cb00fe08143588057153629440a8c05502a1068e2888ba905e6068c0ec92cb06fa015c4328a9b14a21ff402a91551829069e28887990e420bcc3418ec1196a1a5c54d8a511ebe034c0a8c37302a103ee02283ff008a0fec2e78385040619f431780b5034e10f439c873701f5069e02283fb0a22184c0bd85cf070a080c33e845708ca118431b862f032a02d439187990912195c39082f3034e03ec4ad8c2b036607ec25584e303821dec10c837d10ca218c45788f3180a1d343a884ef043e2a3c4df85771449087e4f3857714a908665ac86dd175d07060e08b5922422eba0e0c37d10ca218443188af109e23cc60285251a961ed420e84b109de11e423d8e8c81f7080c33e8657120e03ea0d3c35106860f8c0d140fb808a0fec101863708c206541c28361058e07da05ac6570e42152a02bc1f7175227840f281c0809b159404089e8808b1554026804508b6115c10186350c5e1c8402b853104b21c4c3e1867b000e0f5c299854d2505015e02682030c6e011422b83cd179a116c31a862f0e4219f433d8333044a02d44f68257099603e412587a30a9a0b142174045980e080c33d867d009a18d4317863702f60bcc309804517b6015c03980fb070a09dc6c681b3034e267c18f8723237a13a45e641a785e62f6c6c687b503661c84196897b1af61c8c20e8c010d3a1c5c2888bcd09de29042bb89ca81f70e1458483612496264c103810280af015c298822480af05ec02682030c6e01145ed867b0cfa18d4317872102c225ec003872300ae0c8c13b8d8d036630042af82c501f60d040d340fb8abe09b40e381bf03463f946454057809a080c31b86350e420e14584836124962c0402b40458406013431a862f0c6e1c84022838516120d84925832f1af60d0402bc33d218e35a2022c17b009a080c31b8c570cf619f431a862f0e420bcc30980570be20fbc8de816112f60c8c0038d8d03661c8c61e841d1802219434e855f10361c5c02281fb043d011665a852908d645f402283a501f5015e0bd804d040618dc62b867b0cfa18d431783850e420bcc6c681b306d61ed461e886510c21ff402b8495132a016c4808def18ba279c23c81fb05762aa44448dcb0e4626fc16984b080af1c841798a4b13b2016c4808c5d180607ec16382bb15520504444894516d6144402b4203870a05ec140404d82f6028433e817b040648b48ab80a10b8e0a2c0268529079a2e92026c17b0142171c8ab8203248248b41458721046601344bc941f0449013623883cd124e086428f8161009908ce0bd80a10b8e455c10183f70caa0f041198a5b180e0ca43e884cc851719541d7848a840705ec05085c70caa1c84316863304061444145851e840705ec05085c70caa080c205842308a714a4493440b8942253a101c6330c5a1efc3908733000e27142cd897b0cde249c1ad838b04e22fe20bdc203070a01bc002817b0816026c04881e7012e063c92482770c0a287a205c17b19e6013c5dc838500de0014205891f1fca0d9c16382c501c60e1413b80e104a22b24110440b82f6080c1c2806f000a1dac3af80e30b4e00642cf417b8406013c1c2806f000a224c6218a1f037e079c0bd82bb0816173c229876b0ebe169c91d859e88a72fdc1b1440b809e0e14101800505e6184c2c983d308a62f5c2078649178d0b6e12b80008407013c1c2806f0f360b6c1018ceb04ee2e6413388931d0e0a6c30c86390b8e406a101c38504060b6e002838505b6026c04b864108160384015835d06490b6e679804f177200143c987a110e20e1467582db04ee09441338c33064a006c162891f25d2088216dc38519d61e6c0378e870692006c16d83248b270bcc1fd83850aaa4bd453181e304ee02ec2e38d0906fa218c479806f1126164c3b5875f0c72169c675829b0c31169e13b825101ba176436f459f943e21d436f459387f64bd430984931fca3a1c3da87230ea20f4c6454555870a13aa2a9c669221514064d683031319136e55c8fb488a72f5c7bd8b96861b0d6c14081b98e4206e418686571a5506e639081b90cf6114a186d1e70c6618b418644d9823e262c72c44c98cb20ffa06dc1f301b511c624482768093083402484c888bf15945a3444f89b611c2082c2c70ee2041422744538c6618b44bd886c8253) (ReplayFast.packedGroup 6 0x120a028c29917dd010e03581a6807b2fbc0dc8f0b1b76007c0fe825120363cf412f82671da600f4155804300a63cdc02881c1070a019404d832f064a118c1b386e50f7a12a42db40538556094406e89ab1c9a261c209860880a30aac00f8f3f00a23594905842b08c6116479d8a091e51014672685d1242e3cec810843b1e51010e76981f1003e3cfc7308e1d150e0234118805f104e01440218f3680a30aac4d58e4d0daa261c30486e3095100f680d825f1da607c46dd801f1e7e39840fe8251007a07040e18e1d0462017c413808f1e6e014c02880ed06ea3b9a028c7e10fea01443ec405387223c6a028ce1d00a6014408885e7178a0c74794408f9b76010e1ca80ef0fb2010c78d408d9c3a08c482988d7104e1f8402f81f10b8233bc215907b011a023c2f280d100a203340bc817d178a1154794839311a2222c3ec872b01d203bc104853c83873b4c00f8f3f1e7a17040e1842b08b23ca447c905311ae4a3c83e41c3803e3cfc41881531e764b8c79441c184ca099c12f801f150e0e1401b8c59257a225408991e71d0e1a7c43c403da036097c7698265003e094413781c1150e038c0328459007a3ca2032c03725721fdc95d85a5241500f60328037003e3cfc2fd80dd0856118c04d80931e7600f441388f5046a0cc41af82bb058e2c1c7258f40807b01941c981f10fb6488429a8f3706ea03f4773802501da00f43ec41c184de001480d825f1da6007c79f8f3d0b82094457785ed0bde07040e190211e5223e441390530fb6235c905842b08c6026c0e7922119563cea0e1c0cb03e236ec00f8f3f1c3a310c118805f03ce209c412882314ce1f844718bc50bce3ca418e8f37072a03bc35987d31e82014c16389fa838309bc065825f1da6007c79f82510b4a174495d8f41038238743448c430462079c4138825159a1f8447183ab0bce1acc2c38f290a823cda0e0c7f700523cec27783791e52131c93341b996122fba0d3c4f904ee18341c681d683471f7408c419585961fca0c8c2c51ab1062e0c5844b08923e920c5ce33088e38ba0c4cbe5038505ee17e8f0282cb1dc43f940c980260324168801f02c22fbc0c584331b71032600f801324a205840b280c902f5059600982d103124944219818b1e6203240b2418b8b9e0a9a0c4c01f1c2a3be422484331dfe08f477b417b9e7a3d0479b8ef90f9e3982064c5cf10f6003c00880c902f6490491690e90e5e0eda0bdc0c90b9e21ec008800f0f7e18b433d8a2b11b61ccc55440c98b9e21ec008800f0c8249242ed876b0191059679a8f2b0f9e397a0b0ca331c29054638e86f905662d2a0a2c83b1332141a09dc61b14b1042601b80a2820b297402a89ee82074d84085810d14dd03ee51b852a81cf472c3fc8a8909a204241898e5881b7091c72c40afa42214ac6748c828113308c000407f850201ce0398b0d015e2b8a039c07f151a01cc60d80e7183e036c0ac87290111039e1ac807281b70d2c5c340af80fe2fb4546807313c2294426d8c1b06b2307c0c4861d1832036c057914717f5036e052860f0b1a1904728407380fe047c5288a8d167e04241c2807280ff01fc4d383571366306c507834d06b60e144f180db0a0e247c47289c1136626f415182851dbd036e1c293da80ff0d5c59f8a51141e015421b8dd100fe09ea05ac64b273902264f090c315c501fe8e480d480f3047c4bf8e5880e7283c72c40618ef21e0c33b405b803e046202bc93106a9011638a8190807701842fe813a803f080c00f901b003e00ec79c80730c6a18bc33d867d0e420e1458480451d161b2419640458d6210f40c5403b8076007c0bd8dbb008a016c02a89ca808b290402c89948077007c33e867b00fe1c8c0fd817b070a2c249658dbb0fe2007c0bd80730c6e0fec1a38f2903662dcc0ca851100ae00ec33d867d05e6184c26e80e70d22134c21e80fb00f201544f78045138501e652e8a3514aa289452587b50f1a11fc93e4073803e19ec33e8073203601fc03c80b507f501e600f867d0cf601cc80d807f00ae01e42978161011202d62e78fda81130f4c2208bc280ff075c415876f04e2119a03cc01f2036015c03c827100fe4aec16f922d065a1ccc0dc83d480ff1e64039803b0cf619f4287853102c2455c19483d3085901e600f8073203619f413b853107160c844994073803e19ec80d83ff1e7201e413b876f0716001c100850d00e501e600f8f390cfa406c1ff803b0cf605ec13891c900f2075c1168467133e21642028145001600542d193c3054101e600f8f3920360ffc33d879900e621543bf8325065a257491640738a3204144a240578076007c79d4045a0fe17cc3da84ef074d00ee33d8ca9003e406c03f805702c2007c3ba867d0e4201cc04486e3000e1eb4022803b016a202422d8079146e462c1e9854304761c4c06d84290b1102d63ba85a50c6a0ebc95d890c8113007c03f80570eea19f40bd80b50b4a12ec2e783af25760f4c06d820f04e2022206dc31f05b2324205ac07f00e6015c3ba867d016a001c06d8321063e0b6413b90c70205036e0c585290e2d02d600f817b0cfa1e6417086e10ede0adc39d83af04e20f4c044c19901b501fe02b87750cfa0fec1a385cf08c2011440486010dc601fa02bc7750cfa12d402b83fb068e173c230804510121804377807f947e0f2202bd1fb003e))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c060801f1d6a001c061846b018a1f1c046862f0c6e18d439086552392122c0248411039a02c2062c3d304ee4724046c0a1000a007c53f808d1941030e00280a10182116c5b9800700460f4c53f8ca1000a007c046c1610102272a003c01f00463ad41e980c10c6e001c2bf80c303d20d340c9816c800f030400f80231d6a18bc31a872108d6096433d8007018a3204046827106ae07a440b84e10a51023606080050142007c011846b0cf6031431b81c30e4218bc31a8259000e1c8c30981b31b1a107434e808c818b122c0e68e1b181a03e415c40c38c6e028400286130abe116c2bf8b7320d6070c6c687270c8645da011c0c10c6a007c0668181095e008a060c0a10b8e03049168655091606fc0e391c904e60702060c0a10b8e1954002856909421c841a286330f7e1ccc12c81d68163007c4e282e90d2e364c3a040a1803e2fba046c053003e033408c405380a60fea034c39d0079014e31b8347000a0e7401e801f2426058400f804d242601a402985cf10f6023425c80a1183a10ac75a811b016200ec4cb831106ae2cfa058c06900a6007c4698b1901422fb463440a180d2013404685cf00a621ec00f84b916e602846078c37018201a402988d3009a007c2e7887b011a12e40508b19242646dc2b7801f1d6a046c58c867d0cf610ac1ab8c2f176a09dc01d8509087a2f4a050c069009a02342e7805310f6007c5b9842b242602c40618eb50236028435286a915ba277459d803b01020c5c5458357174d02860508dc68187007c0b040b180d202342e7805310f6007c21592131d6a046c06080b101861bdc6d940c39bd211dc6f740b1816200ea060c5131e0a02c610e8c64814300ec10e8f58811b173c25781950045014e2e7801f075a00e406084af00a501a60268057803e18dc3b8805381920462026c053009a028423e84572271014e4b280530f361e4c3d0801f1d6a099c4f94053809a1dc402680530c62007c39085cf14020f4468d405380d2123a026c5cf1fba4ce4390804d18a61f742578053004501360da85cf1fba1904230808d229e119431e93390e42015c822841f018a386c08b803923a2013202bc61301aa2d442b18f550d5a1fe41ab8351036627ac8bb88df00ad023632084610b9e3f7499c81b5011a19748d5856a811b1904230801f163100ee6d981611e023b2c35e8ef700763bd2026c023123202343908039009a173c00f805b0192115c05887f90c5e12e402fcc9300bd0236011804f1f01008e026801f00460b34060808d0356030c074815109322cc2061c0c108ae007c061808d0356008c166804d073a00f46fe8c8c8187030404681ab1772007c01182cd009a173c39080c3020a18c46228a011696344c1ef81650bd63cf20b2c9b714e22bba082c08d22ad030e04680c10af618dc061408d811a0304011863701920ffa060c0c1003e008c166804d02320014064801f097211945f78161136a034c6e38b4d236e2cfa061c005003e008c166804d05a203a40a88b31093626d2060c1b5003e008c166804d0b9e0e7471e891f011a030417b8c8d00790306046801f00460b34026839d188a00f2046c01f00460b34026839d009e25943fc803c80af1ca45c640238ee2008c00f8c530b9e225c99c81a28047008c02787210b9e007c33d805b00ae0d1c1e0808d075a1b4433d867d0d620f0445985f703f61f7439184610c5e12143f992130a221c8434e85cf003e184c08d84f7018212ac92d8017041a09c40d980c3083a28d45ac89c317462ebc618805524fa2fbc23b8dce81872edc5bc8a5d020a1112060d213003e2c640b080c318d2030454e808113dd030e61583512195030639187210cba31a43fd86870aae2fb406181550ae229cc4fb8a691346136c83f859480af007c7d6862d00ad008e0bb80c10cf619f413c91fb0ee205948bc800b03821f7439183470d3a0e740e78271004608320e7c67b090a19f4002801f0c262284132803d1b1a2c640e1841d03b2077c0f2855b153630ac4d141c398ae2f6a0e0c01f1d6905de3b880c10cfa19ec3588721003e2c4c317899902ed06ae00f863701d20462060c5cf003e1dc444b93390346314a026c01f009a04c415581ab044d01360d582ab044e0aac48c92530356173c1ce801f1796016c064818108ae1194027803d01820ecc2df8ca701aa158c2bd804d151106ae39082ab003e19ec33e81c10d62070c0d58c7c8383073c0e082af1eb208746e341cf803e001415981cf0c6e007c09884650766494c155891908ae16fc5e582b30c7636ca0e7c01f0262494c5e582d1137611241d941c38cfa19ec155852c83833bb400f8edf043a36c20dcd1c90091069e2e485c5201100c6018828882070d7c3b0819113fa267c99d40038206000a0c8c23707e103be2c680ee82f315d45664145826e0c2c0ea4111965e307a07ac34f06a61542077c60f1d8103a658980c881a30e7c76240cd897214c2055c01f0225023e0b5832c811b173c363839b18a5019608d8ed280bf320c29540538596007c3b881450d9501462e08f3e807b00f47858bef058a492c5f7901b05be2fbc80d8051003e06441628919070a07ec01c80f5065e3cdc4b6819f031a34ac79d80ab075e16942ef942304f629b488d86ff08de3d0420184d50002306c2408acf24d2096a028cbef20360b14132805105be) (ReplayFast.packedGroup 6 0x2c641e580cb043a31947348f571e8a3bb40c98f30819700c40658dc31b8a36bc6db889d1b7101be75a811b03ea0464002806f1afe03a41b1827716e20a4c10381c52726252439e8641002625f2074c11b03ea239409f82c1017e418a037c6e51d6a046c0fa800500de07ac1c488e510e2418c03c8365017e0b9419e833b04d502fe58583990f362524207806480f31d6c0318b0a80df1b941b3827715021d6c05f403b9d6a01e4037804f02320014086818101d22bec215803a821b01e40278f71021e043403c81f5009e00c4002824d027e09dc09d82dd05f60caa09fc005049a09bc1c4820f140a0baa09dc07900923dc408681f5009e0464288836303a600c400281b914c624a424992f526962f3203cc31504923ad409d800515de00c40658079047e3c0c8318ef524ce3b2c2fa8ef6827700147b883fb17ad043675a8b7b021a013c002831515dd0436086826704a22dec027811b20c607d408c852b0e3e000472c804f07f613242318459006e024c1d58b190c8a13bc78285ff01f504365bd804f0236418c07181f5023209dc1fd83890992118c01b80930756346c3f18a391632396408683591e0602bc782874909de307a086c30b05a900be018810d005e375c7d48f6d091a3e1a017c031019619b47188f85005e30e2086cf8f0cda3e42053ca61081e1b0c4c4403d80622e741ec8c60801b04fc006858c802332d42258dc8801b05a409f8b1311220044006818b002617441ce858508ea061c384870f0a4e1c4c36a8215014e1aec5c9835703be2d5421f89830079029e58981870a4e1b54389870f027e11d42c2813b02d22244008800d0316004c2e8912b073a1b3c86886ff0d6215746bc81d925ce029c5af803c814f25d40bd844b014e0434703413b82d204fc4488011001a062c00985d1162644ac0c3870f0a4e1c4c36a858508ea07c436790d10dfe1ac42ae8d7903b24b9c50b8975184a04ec0bd41f18e121c3c2e88b130a4e1b5409f8475112200442c282150e2600340c5839d0d762e4c0ef8b550f0a00f20efc425128e06720c3c13f0d961744363868b19d24844448800d079210948e48d2682d3291c092813f0d9616341a88ce9112200340c580132256077c121818715ad04fe09f812502d207c409f81df99ba0496389812482d317448958013095e37dc4488011001a062c90886cb19d233741a88357146e0ba418c8243148e0f6c7f8413f827e33c40b4413f83fa1c4c09f81df13ed07f60fe860f11220044006818b002617449088ce91c0603fc2138ac5038a03ea0fec60f1e7505a62e8912b002637dc70d88910022003458980fb0a4e1b540b481b5163104fe0c588910022003400985d1162644ac09f860f1c3637dc07d85270daa06d40b4c1690812163a0dac5150acd03ee2e8921119d203ea0c5c00707c104fe0da818b07fa112c754813f1c0107c62c6860f1631077e0ef85730249077e2c68b188317062c7ca41d98f8610e2093c0071129022e0ec8063070a022c1ac834f108e1d6c58583ce8117001c078838506b61efc13881d90eb60d3c1ac81c10e42001c27d81d70116194c6ad812683b30d6469e827116120d6c003834f03821efc078808b0e3214ac423812794523fc409341cf800e479a0e0c7bf000e450400387bf000a225469581c124321e9c75a41c18f7e001c8a08b08837f145c74041b59c1a38bc09f8da4834f15c498641a3940e042c571412986de04a2060c51b08a5019601884c90b8d014e01880050d4d00fe15d91ec80632fbc00f803d073a00fc1fc80051c3a069c065901b07a6019464a805300623b4a032c38517dd00fe5f7803f070a030201fcbef070a09dc128803d007e1c4c0328f391cc2139c000403f807a0e741e9901b17de007c79f81a3058a0aec01f41ab82aa1fda0d1c0e103ea2fbc1c28b09249600ac826826706ce13941af40c197de0bcc06041038f7a040c524419d8fa21f720cac26f0e7d064e26b8692818300f41ce8ef9065e0b1c1e98ef91e820cbc828832d0576398416780c112a100ae04b802a809b001c0264181809e2ee2021c25f0ede010a0b7c7c7069a05ba0bbc0070b6505b63c9808c82cb1f0c0464151957e2bc45718af30752219447f86a506022aca097c00701e1044e2c180cc820b001ca1140cd8b8e0142064c7c3018b001c02890930b8d030e0039092818321bc41f88bb1dcd00fe7a08dbb1cc23b9c278803e80a3014479e40b18f7e0236002800715e901961648d5880b71c846a1914f2431014601e80511b76387402d866507d2086c22880651d7901460288e61000e00148d0803d137601b41ce819d08d1014612a805b000e01440028665011a2fbc4188f0b018610ac22e88bf1e5221cc2fc88d9106a1d0c6dd80c101623d0433f84f1007e1f1c77382bb25b9030e00292b1011b2fbc79d808d1b760306003889504363af4058867f23ce508c3e3827704be0b1c817927a8163195c584408d84aa016c00286651e8202c47858153011a3ca2058cf41020e00cc65685a10bf60aac726812f1da502362fc8cad0079016e0038f3e80af001c0894053950e046c80d4049800e1902011c27704c60b1c011875b0aa1008e163827704c62c043888cdc800f015c02480230b9a19ec0038053078233e202bc05700930fec0034023800e014c1ff80c907f5001e02d85ab0046)) (q (ReplayFast.packedGroup 6 0x257c10289350202000400b82c7058a05ac17f401b804600f400b802b065e0cb400287210c461fdc13b825101c2038c1a9801b058e0b1415d802d0eda1d842be899f094a19d4044402d802e007c1bb8220800b005c015803d065e00b41a9801b065a008c0028277007e01143fb82df05c6287c2d883f121ca3452022c02d002e00ac01e832f00360d4c01f873304ee094416382c5065a008c95c8037008a0b844cf885d04421b148d68064808b071400b832f04ee094400d82c7058a0aec196801f000a361450f814121ee151433a8053000100fe01180e31a0200fc3988174807f00ac13b8023002e00f419682df036e0192016c017005600f41968023005a162c54a803f006e4ae476082df0fed00b60158363000a00f43e48017065a00b4011403f805600f400b832f058e0b1413b825111fa0b6a01ec02b0046005c00f80e301c209dc390803d064a1b941b38413020500f600b831f005609dc12887210046038407182c5058e00f40dc8065007e118c02283530fd6230c49a80fd037501160118017063e00f401f81b900ca118c0498099005609dc1338043058e0b14128872101c2038c1b1804510560d0c39c87f7102a191420c81ba808b008c01f806508c6005c00f8031000a0ffc00c84931bfe059c6f2874907b900f6011803d24ce005c163802b003e011403582b11abe148c76040458056008c01e8017000a287c3cd801b1fca19e40b8403d802e0b1c15d802b04ee008c07080e3003e001401e85d30e2a1c343128a1f0f36006c30c80451fca1a6c2938788808b0f4c00c402b84de0102011c017070a00ac163802306cd00ae01f8017009e00ac16283850046007c0028b0906c601bc022870d03223f9432e858916d2299c0d18e6680df01bc00b802311260e1401589451d0e046c00c8031124e0fb41f58dc280df005c0118385112600ac4a28e87023603bc00b8b0900560e14621802306c6331c44989451d0e08e411b811b27260e5c4938017003e0014088896b17d23392015c02b0236005c1c28023003e3f9412e865d0b122da2015c04f0056005c027838505763472027c0170046441201ec401079a0062011c017007a046c5848023053a013c0a0852b00c72c7c493404f8046005c1c28ceb007a439408d804f10ba1b8c0608023007a005c1c28ceb21ca046c02787610ce5014e00b801f0062001447b8dc912d619b4267404f9126005c00f913308de2bda01ec0171612008c14e80bb070a33ac136803d065a0b8442e801716120b1416382510002005c00f804f16d2076c2778a14809f00145778af114ce17b4447403d802e2c24011838519d60a7416382c504a21ef48e4803d113e0ffc386882b10ba1ccc000890703ed00f600b801f0062001400c803d1cdd008e4498017003e1cd4011834f04ee310c6ed8cc725ee03d41a987a10cc2098c133865f0cb60a6c2de8c09002e007c018800513424b0c02783ab00a6076c737404f802e007c01892d50569008e39a8893002e018c1a4834f004501065848016807f0f4c1fd8019800a00645eb403b84a2037407080990c461fdc0e5833f106500b67f2817300d60fc417187f68033001401880191cde005c1c280310032171c016802f000a24a417992f514c6078c9bb8869101621943fe8957179a042c0df8bd1007601ec04c809302fe19140d5403b979a00c40028a630b8e00bc494810b002e0e144ab801f12da076c114811b007e005c1c2800511120cb419287eb06a62f52017c6cd002d00b600c801700620e142e386b7003200140188017070a4bd43dd82f314c6078c9bb886910c605e443388e9178e19243388bcd092625644aa88f31016219442787fd125207cc085934b034e0c9c40691d30c42147c03d808700fa06b40ab8b810d561ab435187810e4a4e4c0a48041191a2dc416b8b628057005c0a085d48033155400bc119002e079c00c802b097e00b4072809701220afa016c4bf039a128a015c019002e04e40f38031000a00ac0e381cd017a02ec05c80b704e60ec412485a50b5a0ba40168c4306b60d5c89a8ff115de0ad4566896312820eb434783bb005d00b604d8064805707d400c801703ce00ac0724019802e079c75a81b90032342403280e48033071c05d8816802f00ec00b8019140e0c0c55940198032005c01d804f04de0a346bf8eb5040e0d8c08d8b710526071401688770f1e0baa027c019002e3ad40fa827703d61f144728079009e0d94037939305ca02fa037c3991b260cec470404f80620a5c05382c11bf60ad200cc0171d6a07d401d8119026a0c145c2835903d614c41fd852b18d216e48208b19097a172c69c858c802f046400b8019009e14c200cceb50076046c00b906300de03a400c8195023209dc1a78359108e08aa00cc03b1d6a005c08d906300de03a40718119032a0844139800b003210ac115904120ea341c34c833b258a230c36285310a8a0f2c58c80cb0ade087418d88991cd213bc52840e9922209bc107406f83ea04642d285ad0b5e177c530806501d2129c03740e9812602642f085af040e0a5422192c50fc501be032809301c2038c48883090712346c2ad81ff146d005e01d8eb50062001408d806f037230c40f5826f0712205c5fc9143041e083416a81af0522106c0e28893190216942f09135002e006416582a508d23304373842b01d6) (q (ReplayFast.packedGroup 6 0x5941964001823200043e181c100ae049c0dd860b0ca613e401f8eb507f60ebc20d85290b7205141c38197110500fe00087c3037626242ac85d1057a3ad2000c001007e06840cd8b7b07f6000408c81c1006e054c00983ab012a346c0978127015e2c54287914f027900fe08c853107f6070401f836125ba09dc000811902a6004c3be80951a3604bc09380bd0a1e21e49ae826124f500fe00081c106ae07a40cd805b1b660f3c270816f0d9604c45a5803f1e0a1a9459f405b86ae04640f784e10a5500060e0871f018e031402d800105ce0fec0298167018646c432e8efe80030704062836306ce016c160812700020fea02dc0c504ee016c02881190e3e031c72c8db300a614440e08007016e117458c8ef307ca07ca05bc42b091211a40b88191035a02dc2af8c3d1de62194434886307ca0d9c47f880b11e629fc01582ab2756062402a81570745016e0e0803702a6030c093805b04f9031607280070189031e07280070e7e03163e3827108623ad201fca1d00aa00fa00fcc61003e36ca040c1c30101030e23180528163285437a89528127112c71a88ea80bf2bc45338abf15c61f7c503400f810e003c94983fe801f017c00782cb1925017e043840101261f32007ceb5010e037402682cb023e175c00791c521122502007c5d7249a003c07b80f901e60fec2e8805f05d2070c37f82128127030401c80dd0a22040428b818b21ba024c451896b2102042a049d0ed23de341c2bf91b10125020e02687c704e2014404181bb018610c432882b509920054120838520c5020e3e380c48103013442640618386160467d89890985016602980831c3900ce06781950162035c0198a6f0f7a031c02681c3032a29242af8fbb007a2ca4040909b10d20df417982f4806702c40678b310162033c045810f069e035c0ca8511038629bc01e8943127e2c845a481dd0102056402c85ef0fde35dc06c81070fd21f943f387ed110e206c42b880511da0fd41f9818500c200cc0a58369066e0cd4437822f01da088c02387ca81af02c455540c7821e030c06340b182120d6405840cf819e0d6407840cf8a4e1444078837b06b6022c03981a7155600f40e58a6f027202040018b45142e230406b812b06da0564067838e834f03c402683850356069c55541ab838616020d3c0f103860d6c1c288e5039e326c0d581a6839f1d840e187bd1c3a024469183fa839701340e187bd0abe1ddc399845f14dd071e59f8b1d168e313c5a241c3838e04641c281c2838f071c48441c38386013a0e3c6b90d7e186436b804481e31ef407841c38d721afc36b81ce8353001c0d441bf800e10e20dac1b51911029600380a4837b1e842dd41bb800e19fa0dcc1bd09e506de02690bc8353026c20b41878f8637aa084c359009d0136084804c81430e240be404d800e0284043804d07f505f613380a8824b001c48f4113a392021a084c007030d03c6046804e81271b8c04940df86e202b426040ab81a63882047c007148a13aa014c7c7011d003600687731122003c009804d225600a47118e071c4e3894223866d024a2f8c26b8e1f0c12496c163891306b207440d48e148053037c0068773002644ac225812517c600a40698dc11b4e2a6426b8a85015636f2014c44b0051037e006804d0ee6037c7a9844917c5037e026912b1cd600343b98f53089205f426b8125150a3d1c055c35d0c11007e1c28053003e0224584865701560cbc196835101e206cc43c82df026e05a42d890e50212037c08941b3839a09946c240fb8e4203ea000c0010c290136000804c830700040c1405b8002016a0d6c0010385017e390805e81cf0004073410980020422039c00100e506ae000850080ff000403f40af8e4202ba0d3c00109b1068e000857a832b000418641938e42178a0c8c0012379054e0008152831700042824187800225920c0c001130105fe00081f8818f000406341798e422b020bac00115e905ce0008b64822f1c8408b4171800236320b5c0010ac505a60008cda82cf00049b641638e42257a0a4c001051d04fe0008cf4827700040d9413980022ae209ac0010ad90476000811c82230004658410f80023112086c0011535042e0008d60820700045af41018002134207ec001171103d60008bde81df1c8448e40eb8e422d52074c001113502ce00080b281cb000490c40e380022072070c00116a10376000848e81ab00043fc40cb80022a22060c00101a902fe00084b2817b1c840ff40bb8002468205cc00110b502de0008ca0813f000404f40a7800234b2052c7211931028e0008ca681371c8435040998e42058a04bc00124c9024e3908ff681230004958408980023162043c0011bb901f600091ca80f31c84290406f8002189a035c7210ea5019600080a280a70004052404f80020a02022c00104f5010600081ec807f00044dc403d800226d2012c721004900ee00089a8806300044ea402f80022642016c001134900ae00089ca805300044e74023800226c200dc00113c100660008994802f00044e84005a0b2341413b40018002079c01880050032005c9e58d02800b001400bc02f00010016264800103ce039405d80408003005c015803d065a0cbc01182bb000a000401d82768003008c00280930132005c015803d065e0b1c15d832d003e09dc39082510c461fdc00d802921ee) (ReplayFast.packedGroup 6 0x4e7c30e8aaa805f2cfc378892b168a1b645a387b714de15940178b4d1182248c2c888b70cd64b92017c5650db21edc378874309fe1b2c2c4939f1b36154a00bc267002d004e034802f0026118c01b8005070a0d641ad80611ab2017a01bc01f006d003e1ac8357001e008a01bc02f000a004c0118463006e02540078b18806f3ad4009846302a6059c0f4803704ce099458c80431856453c3c7855a806f059c0f48037031e205201bc17f02ce07a401b809900f20d5c357852b07120722017d1c9000d00a65ed861d00cd003e0148571005d0006000800e80df0004089406780022f5a031c0010305017e00080e680bb0004039405b8002306a02bc00100fd014600081a2809f00041d0404580020dfa021c00102d5010600083bc807f000409f403b8002043a018c001020500be00080e08057000406a40298002032a011c0010181008600080a2803f0004044401d8002021a00dc00100f9005e0008662802b000452c401180022d22005c001002d001e0008044800b013c000c0010f7e022c046400180020e14002800b00021f1c0dd86510ca609c409383fb075622b475a82bd0836339c2ac8699052e410414f80110972007a000c00b07f6001400583ab02ca005400d858908aa00042d481c518a204bc66e82ed01f619ba000c015003600040038589003a046c315401d82ca0cb433a888900c5001e00a80050016006c00083670b1211541d68127028e0b32000c00500160eb482e8015003a0aec66b81650036157c00080070e7e3fc402f401d802a0d9a00dc27700360014000800b000e11bc1d5808f00ae4844593800b000a0eac00d8057075a049c00e91b1015e0ffa00ec0570002001c00a80228037002c00283ad024e0054047801b003a0084020873f023a341c1548db30326098432e80510002001c3328fa31c5e3e947d38f6b0b86024a010c01b003a0054020800b000a0eb40978015011e0cb4091811d275a0aa41328162803b002c00283ad002a023c02b80410239006e0b2873f003614ac00e401b80160ffc00d80050002002c003846f07560eb40978015008200ac19780290cea1f547f58021156a43940d44029801600141d6801b002a010401590410002001c237812700b6046c01480238cba008a015d041026e0014000800708de049c09782ef0b7246c4014c54f102a05e200dc05100020cb46d98e5902c22c6478280d309de006a011cb6904b9007e00a8001000e14ac02e844e802b001400f80070002005401180290cae09c44c2873f0276046428881510eba3fc2014c015024e007c13b87c71fdd008e00a8127003e1f0c02b8fee802b007c002800b002a0eac0118057020a12e405285590f49008e093801f0232007c002800b002a0eac1d6852b097e41042dc857f01de46c425e820b0049007e1c2801f058e002c96483fe803f049c00f816d0085007e0b2832d000a001c0058001003a14ac09b835106ba04bc00a83ab058a36b413b82650236081c0cc80ef003e31840ed8a1516d213bc08a810c803f0bcc55f8af115c62bcc41e86a51909007600e8007000201446df89270236254c055803a803b5084005401587f6002a008c015040a0912005c011001614c428f8de5070200aa008c00b002214c46df40118016147a006c6111eb5002e0b283850f8605941388eb5035e001c0069179001610c2006c1191d6a059413887c3000a0004003812708e611b4294888108350016008800d0a3e0012008c7c300390036a108005801a0e14008832f05764a44828832d003e0014000800700a204bc1e28b73003a1efc01481110a5619d4281811b16120ad40d981db142a24342778066803b001c006838502e9004600f800d05e61f0c01f80c9011e149c0288127020a015c088864701d200440fd841b003a0c8405f813b1b020df443090a32206008c0178843006100fe002801f000e00041e2401f80de291c0c0800d000e007c5d8832e803f003401f831f1736291c179800717e214745f5814115ae08fc00f403f807e0032037c3850019019e000800701fd003600680831d69003600681d107f6019a006c08f00a20014000800707ce40b4037805102ee04bc006864c80df038c24887a880cf001475a894f01990016047800480b701c403a80b8802300040038010800b001415a805080870cbc3e18a1b065d00160288001000e001403b90e513da06fc75a8cb51b92112c0c3835101e900160478001000e418c0038001204631841c28b09011a015c3df821b01a20994002862b19ba014400380011612015c0598385204602c450a852b026a00fc828813703b606642778b68800b001c0008b0918c2408c10d80d104ca0e1404687bf024e108413a85ad1d0e4aec0cc81b516d1000600087c300b60232000c001070a000404f806f00ce00141e6840100860b7c093812f00a2070403d8b09036621e4315808d1d0e322c3d7825302aa160c0b88cd514fd027e0008067000a100402d832f028213d2037c4b50001019e00283fb00020e1409382770cae166a00ec7c3063e106a002c001006e019c002805b00de0074009406f87fe019c02d8001000a00dc8b5801d812a04bc012803f011a09dc10281330f863612002c38502ca007401b832d000a21e409781b304ed019e01b806f0002059c04f806700b602340b487c30171016e1c28000807f)))) (q (q (ReplayFast.packedGroup 5 0xc0989083096e063c1ad81e9005a025c024814917c641b42da8434805b025404e801903d20d6c001802b026206840099083096e00b40358879005e00c61328006805f000c0158131003207a41ad81a10026420c25b802d00ba12fc1e7402d80b6017415183bf133606c409283890b323b2c78182690c3a2672015cd5906ae1c7a00cc019069a1c7a00cc34b069e00ac0268015069a006434e801f000603f4009807b1d6a046c00380a102f6393c1e9802915a22b2c0168067029a299a015c01500260fea00cc34d0696000c00f800701fa0e24098817d1d69005600f81188023050c0314009802a006424e80110011009e0018ae102f50046503800500221ecc30f8019010a0d5c001824f105e24549898a5080230d6c52e400988560162001caab0022000c0138b4d001218740268df8804f009c179802b00660462015c0270bd2285a013c01f1b66002601e8055142d000e015887d00062d2c017802b006200f424b849f082a104401b88b7117222f445788390012009c0018b4b007a127c24b802f006200ac20a8411006e22f445b88af117220e400491c910aa2be405a8b1c804f289c31481c680132d1c49f8943005600ec2888527038e2d1450b805d064204ac1dc81e1095a1e1c02191c915f2246c06f81fb0bba011c0af815d05f222140138008806f00ac0188411168e100c017803b00062d2c01b80330a4e2d345a2805d0ac20b0a01bc003169600bc015803108222d1c201837b006e1584015803108222d1c2018003169600bc1bd8037169a1c9c29c805f167d00de04088c10abe14fa017c06110d200bc42f803714de000c5a58057165200ac018840308222d1c0d28565169a14ec019805e805f00f40018b4b142e2ca4015803b005e2d14513812b145d018601b8a6f228a2ca201bc02b006e11c202fc4ab095a22945a24043968a285c51384fc806f00f4015803108222d1c59481e5155601445a68561080d00be37381cd090d000e01e8003006200ac8a38006800700ac8e48af90c960dc45a387b70de22cfc01b8b29142e2c6c001835b169a1c9c0178307163a1b6c26f9328805f2cfc37880371652000c1ad8b4d236e00bc58d8a1710aa1bbc09b85b9156a0bcc17881fb00aa1c0c40f857880071bc40178b1b142e00ac8e48af9015a2d1c53781dd02b6000c02188550dde04dc2dc8ab505e60bc40fd8055029e1ffc2bc4043860e04a458e4037806e00aa017c02b005e00de1bd84ea805f2ca45a28b47009a1edc3788b3f095a00bc8db8b4d0f820d6c1a78a6f164215942c886470cd219ac4839014805f2cfc378892b16522d1436c8b470f6e00bc1ad8b4d09fe) (ReplayFast.packedGroup 4 0xac1c283890066000c02180f70c2d003e30385df002d00364f6802b070a0e241c3819f142a0d642c4803f0a92151c00d8815131221d2005c001001227b419c83ad08aa11645b48033150e417417986170006003c0024001801227b4005833908b20004543400b80120014026802b1a2211ca004c01500220014006804d070a00f404b805302a60064053835700a222d401680271e0236cc7798eff005e11340048055001500460028d3d000a05cc00681c3000e0994133804d13da1c240ce8383070e07540dc801100662da4307835700060c3c00440118e26070c026809700a6054c0158019116a0d5c001802d02f6036c020400d803e001401e806d00ca00d40a9805306ae000c006880108020042021c03305e6000c0548616807b013401dc9ed006f419c019c3b5000900a605383fb01d600740148f3e805f17b402240098012291a016c00d06b607a401580190d96017436586ff0342063c001802d21061a340dc8667073200bc6c780130066394c10b8da680670ab42768ee0805f399c1568eea805b068400990ea801b06840c7835b0006004c01580190262420c25b802d005e00dc019804d001900de8ad8023100100ce01580030342004c00c8131210612dc016828300b60d6c096883c805f0124027800c805b004c0d0802b0032)) (q (ReplayFast.packedGroup 3 0x63c103873102ce231404d804d0ba500261668131000500060268001007600240038dbb08b2003a000c00b0001003e1fd806e800300ec0048011000e117422c8001003e39647798eff09da003a008c01f1df1002e10e82f30232001c133800900761174002845900023cf400580fd001e10341c4853280170bcc0058118801f4724011400d85e6002e1ab802c800301340008009082a00c4006818d0096002a006c009000210543cb8005070e00c41438411023e0d2c1ac88c3004a00e40db400b833e165c08b859d024100064f68001009a0074543806d01750006026800500160004007800913da00ac2398a87001a) (q (ReplayFast.packedGroup 2 0xe140268001012e014c04888b506b60d5c00680031cb23bcc77f817b09da013a000c009000a0e240268019002a003c000800b14ca1dcc1b2800704ce1ac41e9802907f61b0c298400f803e004c08c400b809a11a2004c005000e046c015801904ce099400f8389070e00240de81d70d0205f43ca82e50a6e) (ReplayFast.packedGroup 1 0xf800717de00048e48020800300141c28eb5009a046c01b8009001e00543cb80050032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33318 : (runProg 6 (evenMask 217) (s33318,get4 s33318 0) p33318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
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
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h48 h68 h76 h82 h84 h86 h88 h94 h99 h104 h106 h112 h116
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R Z7825 u104 104),(R u1 Z3 1)⟩,⟨(R u20 Z926 20),(R (R Z4942 u76 76) u86 86),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5823,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2731 113),(R Z6879 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z261,Z3647,Z261,Z261⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5157,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2001,(R (R Z6036 u18 18) u82 82),Z2001,Z2001⟩,⟨Z2912,Z7116,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),Z3861,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R (R Z5460 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2218,(R (R Z6218 u18 18) u82 82),Z2218,Z2218⟩,⟨Z3094,(R (R (R Z7235 u18 18) u82 82) u116 116),Z3094,Z3094⟩⟩,⟨⟨Z693,Z4686,Z693,Z693⟩,⟨(R Z1629 u30 30),(R (R Z5668 u48 48) u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2384,Z6660,Z2384,Z2384⟩,⟨(R u63 Z3237 63),(R (R Z7653 u99 99) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R Z4981 u76 76),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z1918,(R Z5851 u106 106),Z1918,Z1918⟩,⟨Z2773,(R (R Z6912 u18 18) u82 82),Z2773,Z2773⟩⟩,⟨⟨Z295,Z3699,Z295,Z295⟩,⟨Z1282,(R (R (R Z5323 u48 48) u86 86) u112 112),Z1282,Z1282⟩,⟨(R Z2051 u48 48),Z6096,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2968,Z7163,Z2968,Z2968⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3883,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1427,(R (R Z5528 u48 48) u112 112),Z1427,Z1427⟩,⟨Z2257,Z6311,Z2257,Z2257⟩,⟨(R Z3123 u116 116),(R (R (R Z7261 u18 18) u82 82) u99 99),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u94 Z717 94),Z4763,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1733,Z5727,Z1733,Z1733⟩,⟨(R u49 Z2518 49),(R (R (R Z6714 u18 18) u68 68) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),(R Z7679 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3559,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z5017 u48 48) u76 76) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1935,(R (R Z5887 u18 18) u82 82),Z1935,Z1935⟩,⟨(R Z2803 u86 86),Z7012,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u79 Z341 79),Z3746,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1321 94),(R Z5371 u86 86),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R Z2130 u106 106),Z6148,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3004,(R (R Z7184 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨Z580,(R (R Z4406 u48 48) u112 112),Z580,Z580⟩,⟨(R u94 Z1482 94),(R Z5569 u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2326,Z6548,Z2326,Z2326⟩,⟨Z3175,(R (R (R Z7277 u18 18) u82 82) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z745 79),(R Z4842 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1783,Z5756,Z1783,Z1783⟩,⟨(R u49 Z2542 49),(R (R (R Z6760 u18 18) u68 68) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3294 127),(R Z7752 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3614,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),(R Z5074 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1967,(R (R Z5995 u68 68) u99 99),Z1967,Z1967⟩,⟨(R u127 Z2852 127),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3820,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1376,(R (R Z5398 u86 86) u106 106),Z1376,Z1376⟩,⟨Z2148,(R (R Z6196 u18 18) u82 82),Z2148,Z2148⟩,⟨(R u127 Z3049 127),(R (R Z7217 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4593 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z5611,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2353,(R Z6604 u104 104),Z2353,Z2353⟩,⟨(R u94 Z3213 94),Z7354,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1829,(R Z5797 u106 106),Z1829,Z1829⟩,⟨(R u113 Z2635 113),(R (R Z6845 u68 68) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3378,(R (R Z7781 u99 99) u104 104),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,(R (R Z7830 u104 104) u116 116),(R u1 Z18 1)⟩,⟨Z962,(R (R Z4950 u76 76) u86 86),Z962,Z962⟩,⟨Z1893,Z5829,Z1893,Z1893⟩,⟨(R u113 Z2739 113),Z6886,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z267,Z3661,Z267,Z267⟩,⟨Z1254,(R (R Z5168 u48 48) u112 112),Z1254,Z1254⟩,⟨(R Z2027 u104 104),Z6064,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2940 113),(R Z7134 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,⟨(R u20 Z1405 20),(R Z5488 u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2237 u99 99),(R (R (R Z6223 u18 18) u82 82) u116 116),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3100,(R (R Z7249 u18 18) u82 82),Z3100,Z3100⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4718 u48 48) u112 112),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5692 u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6672,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3242 63),(R Z7660 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R Z4989 u76 76),Z1023,Z1023⟩,⟨Z1923,(R (R Z5858 u48 48) u112 112),Z1923,Z1923⟩,⟨Z2778,(R (R Z6916 u18 18) u82 82),Z2778,Z2778⟩⟩,⟨⟨(R Z299 u86 86),Z3706,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1287,(R (R Z5333 u86 86) u106 106),Z1287,Z1287⟩,⟨(R Z2056 u48 48),Z6108,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2981,Z7168,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4034 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1443 u76 76),(R (R Z5538 u48 48) u112 112),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6428,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3128 63),(R (R (R Z7265 u18 18) u82 82) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1737,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1737,Z1737⟩,⟨(R u113 Z2527 113),(R (R Z6739 u68 68) u99 99),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),(R Z7685 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1097 u18 18) u24 24) u30 30),(R Z5027 u76 76),(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,⟨Z1939,Z5939,Z1939,Z1939⟩,⟨(R u63 Z2814 63),(R (R Z7019 u104 104) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z349,Z3767,Z349,Z349⟩,⟨Z1330,(R Z5376 u86 86),Z1330,Z1330⟩,⟨Z2135,Z6164,Z2135,Z2135⟩,⟨Z3013,(R (R Z7189 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨Z586,(R (R Z4454 u48 48) u112 112),Z586,Z586⟩,⟨Z1499,(R (R Z5581 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2330,(R Z6559 u116 116),Z2330,Z2330⟩,⟨Z3194,(R (R Z7282 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z749 79),(R Z4861 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1789,Z5765,Z1789,Z1789⟩,⟨(R u49 Z2547 49),(R (R Z6784 u68 68) u99 99),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R Z3316 u112 112),Z7758,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3618,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1165 88),(R (R Z5098 u48 48) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z1971 u104 104),(R Z6007 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2862,(R (R (R Z7050 u18 18) u82 82) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z408 1),Z3829,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1388,(R (R Z5402 u86 86) u106 106),Z1388,Z1388⟩,⟨Z2152,(R (R Z6202 u18 18) u82 82),Z2152,Z2152⟩,⟨(R u127 Z3057 127),(R (R Z7222 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4634 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1553,Z5623,Z1553,Z1553⟩,⟨Z2357,Z6615,Z2357,Z2357⟩,⟨Z3217,Z7429,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4894 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1834,Z5802,Z1834,Z1834⟩,⟨Z2658,(R (R (R Z6853 u68 68) u99 99) u116 116),Z2658,Z2658⟩,⟨Z3394,(R (R Z7795 u99 99) u116 116),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R Z7837 u116 116),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R Z4969 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,(R (R Z5834 u48 48) u112 112),Z1899,Z1899⟩,⟨Z2750,(R (R Z6902 u18 18) u82 82),Z2750,Z2750⟩⟩,⟨⟨Z275,Z3668,Z275,Z275⟩,⟨Z1261,(R Z5177 u106 106),Z1261,Z1261⟩,⟨Z2034,(R Z6076 u104 104),Z2034,Z2034⟩,⟨(R u113 Z2952 113),(R Z7152 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z480,Z3875,Z480,Z480⟩,⟨(R u20 Z1409 20),(R (R Z5495 u48 48) u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2242,(R (R Z6227 u18 18) u82 82),Z2242,Z2242⟩,⟨Z3110,(R (R Z7253 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨Z706,(R Z4743 u76 76),Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5704 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6683,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),Z7665,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3533,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R Z5003 u76 76),Z1046,Z1046⟩,⟨Z1927,(R (R Z5865 u48 48) u112 112),Z1927,Z1927⟩,⟨Z2787,(R Z6979 u116 116),Z2787,Z2787⟩⟩,⟨⟨(R u15 Z315 15),Z3722,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1298,(R (R Z5345 u86 86) u106 106),Z1298,Z1298⟩,⟨Z2095,Z6131,Z2095,Z2095⟩,⟨Z2988,(R (R Z7173 u18 18) u82 82),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z551 79),(R Z4102 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,(R (R Z5547 u48 48) u112 112),Z1447,Z1447⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6472,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3152 127),(R (R (R Z7269 u18 18) u82 82) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4818,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1757,(R (R Z5743 u48 48) u112 112),Z1757,Z1757⟩,⟨(R u113 Z2532 113),(R (R (R Z6751 u18 18) u68 68) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),(R (R Z7738 u99 99) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3577,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1129,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z1129,Z1129⟩,⟨Z1943,(R Z5960 u68 68),Z1943,Z1943⟩,⟨(R u127 Z2834 127),Z7032,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z364,Z3793,Z364,Z364⟩,⟨Z1343,(R Z5381 u86 86),Z1343,Z1343⟩,⟨Z2140,(R (R Z6175 u18 18) u82 82),Z2140,Z2140⟩,⟨(R Z3017 u106 106),(R (R Z7194 u18 18) u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z590,Z4553,Z590,Z590⟩,⟨(R u94 Z1532 94),Z5589,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2340,(R Z6571 u99 99),Z2340,Z2340⟩,⟨(R Z3201 u30 30),(R (R (R Z7287 u18 18) u82 82) u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z753 79),Z4873,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1821,(R (R Z5775 u48 48) u112 112),Z1821,Z1821⟩,⟨(R u113 Z2575 113),(R (R Z6822 u68 68) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3320,(R Z7763 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3633,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1217 88),Z5112,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1975,(R Z6015 u68 68),Z1975,Z1975⟩,⟨(R Z2881 u24 24),Z7062,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3842,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1393,Z1393⟩,⟨Z2156,(R (R (R Z6206 u18 18) u82 82) u104 104),Z2156,Z2156⟩,⟨Z3071,(R (R Z7226 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z659 79),(R Z4651 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5639 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2367,Z6624,Z2367,Z2367⟩,⟨(R u94 Z3221 94),(R Z7643 u99 99),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4905 u76 76) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1838,(R (R Z5812 u48 48) u112 112),Z1838,Z1838⟩,⟨(R u20 Z2667 20),(R Z6862 u68 68),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3412,Z7810,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,Z7842,(R u65 Z26 65)⟩,⟨(R u20 Z979 20),(R Z4976 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1906,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1906,Z1906⟩,⟨Z2766,(R (R (R Z6908 u18 18) u82 82) u99 99),Z2766,Z2766⟩⟩,⟨⟨Z286,Z3690,Z286,Z286⟩,⟨Z1267,(R (R Z5187 u48 48) u112 112),Z1267,Z1267⟩,⟨Z2042,Z6087,Z2042,Z2042⟩,⟨(R u113 Z2958 113),Z7159,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z502,Z3879,Z502,Z502⟩,⟨Z1413,Z5511,Z1413,Z1413⟩,⟨Z2250,(R (R Z6232 u18 18) u82 82),Z2250,Z2250⟩,⟨(R Z3119 u116 116),(R (R (R Z7257 u18 18) u82 82) u99 99),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u94 Z713 94),Z4754,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5715,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6696,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7671 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1064,(R Z5010 u76 76),Z1064,Z1064⟩,⟨Z1931,Z5872,Z1931,Z1931⟩,⟨Z2796,Z6997,Z2796,Z2796⟩⟩,⟨⟨(R u79 Z331 79),Z3738,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1314 u18 18) u30 30),(R (R (R Z5359 u48 48) u86 86) u112 112),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨Z2109,Z6139,Z2109,Z2109⟩,⟨Z2992,(R (R (R Z7179 u18 18) u82 82) u99 99),Z2992,Z2992⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4174 u48 48) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u94 Z1478 94),(R (R Z5562 u48 48) u112 112),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2316,Z6539,Z2316,Z2316⟩,⟨(R u127 Z3163 127),(R (R (R Z7273 u18 18) u82 82) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4825,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1762 u106 106),Z5750,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2537 113),(R (R (R Z6756 u18 18) u68 68) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),Z7746,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3591,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1153 u24 24),(R (R (R Z5051 u48 48) u76 76) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1957,(R Z5984 u68 68),Z1957,Z1957⟩,⟨(R u127 Z2846 127),(R (R Z7041 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z376 u24 24),Z3813,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1369,(R Z5388 u86 86),Z1369,Z1369⟩,⟨Z2144,(R (R Z6186 u18 18) u82 82),Z2144,Z2144⟩,⟨(R u63 Z3024 63),(R (R (R Z7199 u18 18) u82 82) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4575 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1539 94),(R (R Z5604 u48 48) u112 112),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2344,(R Z6588 u99 99),Z2344,Z2344⟩,⟨Z3209,(R (R (R Z7291 u18 18) u82 82) u116 116),Z3209,Z3209⟩⟩,⟨⟨Z758,(R (R Z4879 u48 48) u112 112),Z758,Z758⟩,⟨Z1825,(R (R Z5784 u48 48) u112 112),Z1825,Z1825⟩,⟨(R u49 Z2597 49),(R (R Z6839 u68 68) u99 99),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,(R (R Z7777 u99 99) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z244,Z3641,Z244,Z244⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5146,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1980,(R Z6028 u68 68),Z1980,Z1980⟩,⟨(R Z2885 u24 24),(R Z7111 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1397,(R (R Z5427 u48 48) u112 112),Z1397,Z1397⟩,⟨Z2191,(R (R Z6211 u18 18) u82 82),Z2191,Z2191⟩,⟨Z3087,(R (R (R Z7231 u18 18) u82 82) u104 104),Z3087,Z3087⟩⟩,⟨⟨Z676,(R (R (R Z4660 u48 48) u106 106) u112 112),Z676,Z676⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5649 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2372 u48 48),(R Z6640 u104 104),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3232 63),Z7648,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4918 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),(R Z5817 u106 106),(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,⟨(R u49 Z2706 49),(R (R Z6867 u68 68) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3432,(R Z7819 u104 104),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,(R Z7826 u104 104),(R u1 Z4 1)⟩,⟨Z943,(R (R Z4943 u76 76) u86 86),Z943,Z943⟩,⟨Z1871,(R (R Z5824 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u113 Z2732 113),(R (R Z6881 u68 68) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z262,Z3649,Z262,Z262⟩,⟨Z1235,(R Z5158 u106 106),Z1235,Z1235⟩,⟨Z2019,Z6039,Z2019,Z2019⟩,⟨(R u49 Z2920 49),Z7131,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3862,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1402 20),Z5464,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2219,(R (R Z6219 u18 18) u82 82),Z2219,Z2219⟩,⟨Z3095,(R (R Z7236 u18 18) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4694 u48 48) u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5683 u48 48) u112 112),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2394,(R Z6663 u116 116),Z2394,Z2394⟩,⟨(R u63 Z3238 63),(R Z7655 u99 99),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u20 (R Z993 u18 18) 20) u24 24),(R (R Z4984 u76 76) u106 106),(R (R u20 (R Z993 u18 18) 20) u24 24),(R (R u20 (R Z993 u18 18) 20) u24 24)⟩,⟨Z1919,(R (R Z5853 u48 48) u112 112),Z1919,Z1919⟩,⟨Z2774,(R (R Z6913 u18 18) u82 82),Z2774,Z2774⟩⟩,⟨⟨(R Z296 u86 86),Z3701,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1283,(R Z5329 u86 86),Z1283,Z1283⟩,⟨(R Z2052 u48 48),(R (R Z6102 u18 18) u82 82),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2971,(R Z7164 u116 116),Z2971,Z2971⟩⟩,⟨⟨(R Z510 u106 106),Z3885,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1433,Z5532,Z1433,Z1433⟩,⟨Z2258,Z6335,Z2258,Z2258⟩,⟨Z3124,(R (R (R (R Z7262 u18 18) u82 82) u99 99) u116 116),Z3124,Z3124⟩⟩,⟨⟨Z719,(R (R Z4764 u48 48) u112 112),Z719,Z719⟩,⟨Z1734,(R (R Z5728 u48 48) u112 112),Z1734,Z1734⟩,⟨(R u49 Z2524 49),(R (R Z6722 u68 68) u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),(R Z7682 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3560,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1074 u86 86),(R Z5018 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1936,Z5903,Z1936,Z1936⟩,⟨(R Z2804 u86 86),Z7014,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u79 Z343 79),Z3756,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1324,(R Z5373 u86 86),Z1324,Z1324⟩,⟨(R Z2131 u106 106),Z6156,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3006,(R (R (R Z7185 u18 18) u82 82) u116 116),Z3006,Z3006⟩⟩,⟨⟨Z581,(R (R Z4407 u48 48) u112 112),Z581,Z581⟩,⟨(R u94 Z1483 94),(R Z5571 u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2327,Z6551,Z2327,Z2327⟩,⟨Z3177,(R (R Z7279 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4855 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1786,(R (R Z5757 u48 48) u112 112),Z1786,Z1786⟩,⟨(R u49 Z2543 49),(R (R (R (R Z6761 u18 18) u68 68) u82 82) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3295 127),Z7754,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3615,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1159 88),(R Z5078 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1968,(R Z5999 u68 68),Z1968,Z1968⟩,⟨Z2855,(R (R Z7047 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u88 Z393 88),Z3823,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1377,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1377,Z1377⟩,⟨Z2149,(R (R (R Z6198 u18 18) u82 82) u99 99),Z2149,Z2149⟩,⟨(R u127 Z3050 127),(R (R (R Z7218 u18 18) u82 82) u99 99),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4606 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5613 u48 48) u112 112),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2354,Z6607,Z2354,Z2354⟩,⟨Z3214,Z7356,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z764 15),(R Z4888 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1830,(R (R (R Z5798 u48 48) u106 106) u112 112),Z1830,Z1830⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R (R Z6849 u68 68) u99 99) u104 104),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3380,(R (R Z7788 u99 99) u116 116),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R (R Z7831 u104 104) u116 116),(R u65 Z19 65)⟩,⟨Z963,(R (R (R Z4962 u48 48) u76 76) u112 112),Z963,Z963⟩,⟨Z1894,Z5831,Z1894,Z1894⟩,⟨(R u113 Z2743 113),Z6889,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z269,Z3663,Z269,Z269⟩,⟨Z1257,Z5171,Z1257,Z1257⟩,⟨(R (R Z2028 u99 99) u104 104),(R Z6067 u99 99),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R u113 Z2943 113),Z7136,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,⟨Z1406,(R Z5489 u106 106),Z1406,Z1406⟩,⟨Z2238,(R (R (R Z6224 u18 18) u82 82) u116 116),Z2238,Z2238⟩,⟨Z3101,(R (R (R Z7250 u18 18) u82 82) u104 104),Z3101,Z3101⟩⟩,⟨⟨Z702,(R Z4733 u76 76),Z702,Z702⟩,⟨(R u88 Z1649 88),(R (R Z5694 u48 48) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2398 u112 112),Z6675,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3244 63),Z7662,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R Z4992 u76 76),Z1025,Z1025⟩,⟨Z1924,(R (R Z5859 u48 48) u112 112),Z1924,Z1924⟩,⟨Z2779,Z6974,Z2779,Z2779⟩⟩,⟨⟨Z300,Z3710,Z300,Z300⟩,⟨Z1288,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1288,Z1288⟩,⟨Z2083,Z6112,Z2083,Z2083⟩,⟨Z2982,Z7169,Z2982,Z2982⟩⟩,⟨⟨(R u15 Z519 15),(R Z4050 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5540,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6448,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3136 63),(R (R Z7266 u18 18) u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4809 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1750,(R Z5736 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2529 113),(R Z6746 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3262 127),(R Z7686 u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z5032 u48 48) u76 76) u112 112),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z1940,Z5947,Z1940,Z1940⟩,⟨(R u63 Z2815 63),(R Z7020 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z3771,Z353,Z353⟩,⟨(R u94 Z1333 94),(R Z5377 u86 86),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2137,(R (R Z6170 u18 18) u82 82),Z2137,Z2137⟩,⟨(R Z3014 u106 106),(R (R Z7190 u18 18) u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z587,Z4478,Z587,Z587⟩,⟨(R u94 Z1527 94),(R (R Z5582 u48 48) u112 112),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2331,Z6563,Z2331,Z2331⟩,⟨Z3198,(R (R (R Z7284 u18 18) u82 82) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4864 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1818,(R Z5768 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2549 49),(R (R Z6815 u68 68) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,Z7759,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3619,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1174,Z5105,Z1174,Z1174⟩,⟨(R Z1972 u104 104),(R Z6008 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2865,(R (R Z7051 u18 18) u82 82),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z411 1),Z3830,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1389,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1389,Z1389⟩,⟨Z2153,(R (R Z6203 u18 18) u82 82),Z2153,Z2153⟩,⟨(R u127 Z3061 127),(R (R Z7223 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4636 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5628 u48 48) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2358,Z6616,Z2358,Z2358⟩,⟨(R u94 Z3218 94),Z7430,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4898 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1835,(R (R Z5803 u48 48) u112 112),Z1835,Z1835⟩,⟨Z2664,(R (R Z6854 u68 68) u99 99),Z2664,Z2664⟩,⟨Z3395,(R Z7798 u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,Z7839,(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z4970 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1900,(R Z5838 u106 106),Z1900,Z1900⟩,⟨Z2753,(R (R Z6904 u18 18) u82 82),Z2753,Z2753⟩⟩,⟨⟨Z277,Z3670,Z277,Z277⟩,⟨Z1262,(R (R Z5179 u48 48) u112 112),Z1262,Z1262⟩,⟨Z2036,Z6080,Z2036,Z2036⟩,⟨(R u113 Z2953 113),(R Z7154 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z483,Z3876,Z483,Z483⟩,⟨Z1410,(R (R Z5499 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2244,(R (R Z6228 u18 18) u82 82),Z2244,Z2244⟩,⟨Z3113,(R (R (R Z7254 u18 18) u82 82) u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4744 u76 76) u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5708,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6684,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7668 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1048,(R Z5004 u76 76),Z1048,Z1048⟩,⟨Z1928,(R (R Z5869 u48 48) u112 112),Z1928,Z1928⟩,⟨Z2790,Z6980,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z318 15),Z3733,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1304,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1304,Z1304⟩,⟨Z2104,Z6132,Z2104,Z2104⟩,⟨Z2989,(R (R Z7175 u18 18) u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4106 u48 48) u76 76) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1464,(R Z5552 u106 106),Z1464,Z1464⟩,⟨Z2295,(R Z6483 u116 116),Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R (R Z7270 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4819 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1759 u106 106),(R (R Z5747 u48 48) u112 112),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2533 113),(R (R (R Z6752 u18 18) u68 68) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3266 63),(R Z7741 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3578,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1148,(R (R Z5040 u76 76) u106 106),Z1148,Z1148⟩,⟨Z1944,(R (R (R Z5962 u18 18) u68 68) u82 82),Z1944,Z1944⟩,⟨(R u127 Z2837 127),(R (R Z7037 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z366,Z3794,Z366,Z366⟩,⟨Z1356,(R (R Z5383 u86 86) u106 106),Z1356,Z1356⟩,⟨Z2141,(R (R Z6176 u18 18) u82 82),Z2141,Z2141⟩,⟨Z3018,(R (R (R Z7195 u18 18) u82 82) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z591,(R Z4562 u106 106),Z591,Z591⟩,⟨(R u94 Z1533 94),(R (R Z5594 u48 48) u112 112),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2341,(R Z6579 u99 99),Z2341,Z2341⟩,⟨(R Z3202 u30 30),(R (R Z7288 u18 18) u82 82),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4876 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1822,Z5776,Z1822,Z1822⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6824 u68 68),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3321,Z7764,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3635,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1218 88),(R (R Z5134 u48 48) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z1976 u104 104),(R Z6016 u68 68),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2882 u24 24),Z7067,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z434 65),Z3847,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1394,Z1394⟩,⟨Z2157,(R (R (R Z6207 u18 18) u82 82) u104 104),Z2157,Z2157⟩,⟨Z3073,(R (R Z7228 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4657 u48 48) u106 106) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5643 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2368,Z6628,Z2368,Z2368⟩,⟨(R u94 Z3222 94),Z7644,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4910 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1843,(R (R Z5813 u48 48) u112 112),Z1843,Z1843⟩,⟨Z2668,(R (R Z6864 u68 68) u104 104),Z2668,Z2668⟩,⟨Z3417,Z7813,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3510,(R Z7843 u116 116),(R u65 Z27 65)⟩,⟨(R u20 Z980 20),(R Z4977 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1911,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1911,Z1911⟩,⟨Z2767,(R (R Z6909 u18 18) u82 82),Z2767,Z2767⟩⟩,⟨⟨Z288,Z3691,Z288,Z288⟩,⟨Z1268,(R (R Z5188 u48 48) u112 112),Z1268,Z1268⟩,⟨Z2043,Z6088,Z2043,Z2043⟩,⟨Z2961,(R Z7160 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R Z506 u76 76),Z3880,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 Z1414 20),Z5515,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2251,Z6255,Z2251,Z2251⟩,⟨Z3120,(R (R (R (R Z7258 u18 18) u82 82) u99 99) u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u94 Z714 94),Z4757,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5721 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6697,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7672 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3542,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1065,(R Z5012 u76 76),Z1065,Z1065⟩,⟨Z1932,Z5879,Z1932,Z1932⟩,⟨Z2800,Z6999,Z2800,Z2800⟩⟩,⟨⟨(R u79 Z334 79),Z3739,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1315 94),(R Z5363 u86 86),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2121,Z6140,Z2121,Z2121⟩,⟨Z2995,(R (R Z7180 u18 18) u82 82),Z2995,Z2995⟩⟩,⟨⟨Z567,(R (R (R Z4298 u48 48) u86 86) u112 112),Z567,Z567⟩,⟨(R u94 Z1479 94),Z5565,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2317,Z6540,Z2317,Z2317⟩,⟨(R u127 Z3164 127),(R (R (R Z7274 u18 18) u82 82) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4828,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1763 u106 106),Z5753,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2538 113),(R (R (R (R Z6757 u18 18) u68 68) u82 82) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),(R Z7749 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3593,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1154 u24 24),(R (R (R Z5052 u48 48) u76 76) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1958,(R Z5991 u68 68),Z1958,Z1958⟩,⟨(R u127 Z2847 127),(R (R Z7043 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3814,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1370,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1370,Z1370⟩,⟨Z2145,(R (R Z6188 u18 18) u82 82),Z2145,Z2145⟩,⟨(R u63 Z3025 63),(R (R Z7200 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4576 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1542 94),Z5605,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2345,(R (R Z6591 u99 99) u116 116),Z2345,Z2345⟩,⟨(R u94 Z3210 94),(R (R Z7292 u18 18) u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z759 15),Z4880,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1826,(R (R Z5785 u48 48) u112 112),Z1826,Z1826⟩,⟨(R u49 Z2598 49),(R Z6840 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,(R (R Z7778 u99 99) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z247,Z3642,Z247,Z247⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5148,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1983,Z6031,Z1983,Z1983⟩,⟨(R u88 Z2889 88),Z7112,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3858,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,(R (R Z5439 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2203,(R (R Z6212 u18 18) u82 82),Z2203,Z2203⟩,⟨Z3091,(R (R Z7232 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨Z682,(R Z4670 u106 106),Z682,Z682⟩,⟨Z1606,Z5650,Z1606,Z1606⟩,⟨(R Z2374 u48 48),(R Z6648 u104 104),(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u63 Z3233 63),(R Z7649 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z917,(R (R Z4938 u76 76) u86 86),Z917,Z917⟩,⟨(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116),(R (R (R Z5819 u48 48) u106 106) u112 112),(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116)⟩,⟨(R u49 Z2707 49),(R (R Z6868 u68 68) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3433,(R Z7822 u104 104),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,(R Z7828 u104 104),(R u1 Z5 1)⟩,⟨Z960,(R (R (R Z4945 u76 76) u86 86) u106 106),Z960,Z960⟩,⟨Z1873,Z5825,Z1873,Z1873⟩,⟨(R u113 Z2733 113),(R (R Z6882 u68 68) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z263,Z3651,Z263,Z263⟩,⟨Z1236,(R (R Z5161 u48 48) u112 112),Z1236,Z1236⟩,⟨(R (R Z2024 u99 99) u104 104),Z6043,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u49 Z2921 49),Z7132,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,Z3863,Z455,Z455⟩,⟨(R u20 Z1403 20),(R (R Z5477 u48 48) u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2225,(R (R Z6220 u18 18) u82 82),Z2225,Z2225⟩,⟨Z3096,(R (R Z7237 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4710 u48 48) u112 112),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5688 u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6667,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3239 63),(R (R Z7657 u99 99) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R (R Z4987 u48 48) u76 76) u112 112),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1920,Z5854,Z1920,Z1920⟩,⟨Z2776,(R (R (R Z6914 u18 18) u82 82) u116 116),Z2776,Z2776⟩⟩,⟨⟨(R Z297 u86 86),Z3703,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1285,(R Z5330 u86 86),Z1285,Z1285⟩,⟨Z2053,(R (R Z6103 u18 18) u82 82),Z2053,Z2053⟩,⟨Z2977,Z7166,Z2977,Z2977⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3886,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5533,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2262,Z6343,Z2262,Z2262⟩,⟨(R u63 Z3126 63),(R (R (R Z7263 u18 18) u82 82) u99 99),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4789 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1735,Z5730,Z1735,Z1735⟩,⟨(R u113 Z2525 113),(R Z6727 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),Z7683,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3561,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1075,(R Z5019 u76 76),Z1075,Z1075⟩,⟨Z1937,Z5907,Z1937,Z1937⟩,⟨(R Z2805 u86 86),(R Z7017 u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u79 Z344 79),Z3763,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1326 94),(R Z5374 u86 86),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2133 u106 106),(R Z6159 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3009,(R (R Z7186 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z583,Z4426,Z583,Z583⟩,⟨Z1490,(R (R Z5573 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2328,Z6552,Z2328,Z2328⟩,⟨Z3182,(R (R (R Z7280 u18 18) u82 82) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z747 79),Z4857,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1787,(R Z5761 u106 106),Z1787,Z1787⟩,⟨(R u49 Z2544 49),(R (R (R Z6762 u18 18) u68 68) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3297 127),Z7755,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3616,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1161 88),(R (R Z5081 u86 86) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1969,(R Z6000 u68 68),Z1969,Z1969⟩,⟨Z2859,(R (R Z7048 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3826,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1381,(R (R Z5400 u86 86) u106 106),Z1381,Z1381⟩,⟨Z2150,(R (R (R Z6199 u18 18) u82 82) u99 99),Z2150,Z2150⟩,⟨(R u127 Z3051 127),(R (R Z7219 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4608 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5615,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2355,Z6608,Z2355,Z2355⟩,⟨Z3215,Z7361,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z766 15),Z4889,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1831,(R Z5799 u106 106),Z1831,Z1831⟩,⟨(R u20 Z2654 20),(R (R Z6851 u68 68) u99 99),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3392,(R Z7789 u99 99),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,Z7833,(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R Z4966 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1896,(R (R Z5832 u48 48) u112 112),Z1896,Z1896⟩,⟨(R u113 Z2744 113),Z6897,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z270,Z3665,Z270,Z270⟩,⟨Z1259,(R (R (R Z5174 u48 48) u106 106) u112 112),Z1259,Z1259⟩,⟨Z2031,Z6071,Z2031,Z2031⟩,⟨(R u113 Z2946 113),(R Z7137 u99 99),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z475,Z3873,Z475,Z475⟩,⟨Z1407,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1407,Z1407⟩,⟨(R Z2240 u99 99),(R (R Z6225 u18 18) u82 82),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3107,(R (R Z7251 u18 18) u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u94 Z703 94),(R Z4737 u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u88 Z1650 88),(R (R Z5698 u48 48) u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6676,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3247 63),Z7663,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1027,(R (R (R Z4998 u48 48) u76 76) u112 112),Z1027,Z1027⟩,⟨Z1925,(R (R Z5863 u48 48) u112 112),Z1925,Z1925⟩,⟨Z2781,(R Z6975 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z308 15),Z3716,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1291,(R Z5339 u86 86),Z1291,Z1291⟩,⟨Z2084,Z6120,Z2084,Z2084⟩,⟨Z2984,(R Z7170 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z531 15),(R Z4074 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5542,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6459 u99 99),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3140 63),(R (R Z7267 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4813,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1751,Z5738,Z1751,Z1751⟩,⟨(R u113 Z2530 113),(R (R (R Z6748 u18 18) u68 68) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),(R (R Z7734 u99 99) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3572,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5034 u76 76),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z1941,(R Z5955 u68 68),Z1941,Z1941⟩,⟨(R u63 Z2826 63),(R Z7021 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z354,Z3773,Z354,Z354⟩,⟨(R Z1338 u82 82),(R (R (R Z5378 u48 48) u86 86) u112 112),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2138,(R (R Z6172 u18 18) u82 82),Z2138,Z2138⟩,⟨(R Z3015 u106 106),(R (R Z7192 u18 18) u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z588,(R (R Z4498 u48 48) u112 112),Z588,Z588⟩,⟨(R u94 Z1529 94),(R (R Z5583 u48 48) u112 112),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2338,Z6564,Z2338,Z2338⟩,⟨(R Z3199 u30 30),(R (R Z7285 u18 18) u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z751 79),Z4868,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1819,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1819,Z1819⟩,⟨(R u113 Z2572 113),(R (R Z6820 u68 68) u99 99),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3318,(R Z7760 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,(R Z5108 u106 106),Z1181,Z1181⟩,⟨(R Z1973 u104 104),(R Z6011 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2871,(R (R Z7052 u18 18) u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z414 1),Z3831,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1390,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1390,Z1390⟩,⟨Z2154,(R (R Z6204 u18 18) u82 82),Z2154,Z2154⟩,⟨(R u127 Z3062 127),(R (R (R Z7224 u18 18) u82 82) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4637,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5632 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2365,(R Z6619 u116 116),Z2365,Z2365⟩,⟨(R u94 Z3219 94),Z7432,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4899 u48 48) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1836,(R (R Z5807 u48 48) u112 112),Z1836,Z1836⟩,⟨(R u20 Z2665 20),(R (R Z6855 u68 68) u99 99),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3397,(R Z7799 u104 104),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R Z7840 u116 116),(R u65 Z24 65)⟩,⟨Z969,(R Z4973 u76 76),Z969,Z969⟩,⟨Z1901,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1901,Z1901⟩,⟨Z2757,(R (R Z6905 u18 18) u82 82),Z2757,Z2757⟩⟩,⟨⟨Z282,Z3686,Z282,Z282⟩,⟨Z1264,(R (R Z5183 u48 48) u112 112),Z1264,Z1264⟩,⟨Z2037,Z6083,Z2037,Z2037⟩,⟨(R u113 Z2955 113),(R Z7157 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z484,Z3877,Z484,Z484⟩,⟨(R u20 Z1411 20),Z5502,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2245,(R (R Z6230 u18 18) u82 82),Z2245,Z2245⟩,⟨Z3116,(R (R Z7255 u18 18) u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u94 Z709 94),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5710 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6691 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7669 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3538,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,(R (R (R Z5008 u48 48) u76 76) u112 112),Z1049,Z1049⟩,⟨Z1929,(R (R Z5870 u48 48) u112 112),Z1929,Z1929⟩,⟨Z2791,Z6993,Z2791,Z2791⟩⟩,⟨⟨(R u15 Z320 15),Z3735,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1310 u18 18) u30 30),(R Z5350 u86 86),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2107,(R Z6135 u99 99),Z2107,Z2107⟩,⟨Z2990,(R (R Z7176 u18 18) u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z556 79),(R Z4118 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1470 u30 30),(R (R Z5555 u48 48) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2300,Z6488,Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R (R Z7271 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4822 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1760 u106 106),(R (R Z5748 u48 48) u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2534 113),(R (R (R Z6754 u18 18) u68 68) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),Z7744,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3579,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1150 u24 24),(R (R (R Z5043 u48 48) u76 76) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1955,(R (R (R Z5963 u18 18) u68 68) u82 82),Z1955,Z1955⟩,⟨(R u127 Z2840 127),(R (R Z7038 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z371,Z3795,Z371,Z371⟩,⟨Z1364,(R Z5384 u86 86),Z1364,Z1364⟩,⟨Z2142,(R (R Z6182 u18 18) u82 82),Z2142,Z2142⟩,⟨(R u63 Z3019 63),(R (R Z7197 u18 18) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z618,(R (R Z4573 u48 48) u112 112),Z618,Z618⟩,⟨(R u94 Z1536 94),Z5598,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2342,(R Z6580 u99 99),Z2342,Z2342⟩,⟨(R Z3203 u30 30),(R (R Z7289 u18 18) u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z755 79),Z4877,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1823,(R (R Z5779 u48 48) u112 112),Z1823,Z1823⟩,⟨Z2594,(R (R Z6826 u68 68) u116 116),Z2594,Z2594⟩,⟨Z3323,Z7765,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3637,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1228 88),Z5142,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1977,(R (R Z6019 u68 68) u116 116),Z1977,Z1977⟩,⟨(R Z2883 u24 24),Z7070,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3848,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1395,(R Z5415 u86 86),Z1395,Z1395⟩,⟨Z2158,(R (R (R Z6208 u18 18) u82 82) u104 104),Z2158,Z2158⟩,⟨Z3085,(R (R (R Z7229 u18 18) u82 82) u99 99),Z3085,Z3085⟩⟩,⟨⟨Z669,(R (R (R Z4658 u48 48) u106 106) u112 112),Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5647 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2369 u48 48),(R Z6632 u104 104),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u94 Z3223 94),(R Z7645 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4911 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1844,Z5814,Z1844,Z1844⟩,⟨Z2700,(R (R Z6865 u68 68) u104 104),Z2700,Z2700⟩,⟨Z3418,(R Z7815 u116 116),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3512,Z7845,(R u65 Z28 65)⟩,⟨(R u20 Z990 20),(R Z4978 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1912,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1912,Z1912⟩,⟨Z2768,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2768,Z2768⟩⟩,⟨⟨Z291,Z3692,Z291,Z291⟩,⟨Z1273,(R (R Z5189 u48 48) u112 112),Z1273,Z1273⟩,⟨Z2046,(R Z6091 u116 116),Z2046,Z2046⟩,⟨Z2965,Z7161,Z2965,Z2965⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3881,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1421,(R (R Z5517 u48 48) u112 112),Z1421,Z1421⟩,⟨Z2252,Z6275,Z2252,Z2252⟩,⟨(R Z3121 u116 116),(R (R (R Z7259 u18 18) u82 82) u99 99),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z715,Z4758,Z715,Z715⟩,⟨Z1712,Z5723,Z1712,Z1712⟩,⟨(R u49 Z2510 49),(R Z6703 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),Z7674,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z88,Z3543,Z88,Z88⟩,⟨(R Z1070 u86 86),(R (R Z5014 u76 76) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1933,Z5883,Z1933,Z1933⟩,⟨(R Z2801 u86 86),(R Z7009 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z335 79),Z3741,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1317,(R Z5364 u86 86),Z1317,Z1317⟩,⟨Z2122,(R Z6144 u104 104),Z2122,Z2122⟩,⟨Z2998,(R (R (R Z7181 u18 18) u82 82) u104 104),Z2998,Z2998⟩⟩,⟨⟨Z574,(R (R Z4354 u48 48) u112 112),Z574,Z574⟩,⟨(R u94 Z1480 94),(R Z5567 u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2318,(R Z6544 u104 104),Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R (R (R (R Z7275 u18 18) u82 82) u104 104) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4831 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1774,(R Z5754 u106 106),Z1774,Z1774⟩,⟨(R u113 Z2540 113),(R (R (R Z6758 u18 18) u68 68) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3291 127),(R Z7750 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z194,Z3595,Z194,Z194⟩,⟨Z1155,(R (R (R Z5053 u48 48) u76 76) u112 112),Z1155,Z1155⟩,⟨Z1959,(R Z5992 u68 68),Z1959,Z1959⟩,⟨(R u127 Z2849 127),(R (R (R Z7044 u18 18) u82 82) u99 99),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3816,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1371,(R Z5396 u86 86),Z1371,Z1371⟩,⟨Z2146,(R (R Z6194 u18 18) u82 82),Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R (R Z7201 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4578,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u94 Z1545 94),Z5606,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2347,(R Z6595 u99 99),Z2347,Z2347⟩,⟨Z3211,(R Z7336 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z760 15),Z4882,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1827,(R Z5789 u106 106),Z1827,Z1827⟩,⟨(R u49 Z2610 49),(R (R Z6841 u68 68) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,(R (R (R Z7779 u99 99) u104 104) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z255,Z3644,Z255,Z255⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5150 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z1984,(R (R Z6034 u18 18) u82 82),Z1984,Z1984⟩,⟨(R u88 Z2900 88),Z7114,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z447 65),Z3859,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1399 20),(R (R Z5450 u48 48) u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2211,(R (R Z6214 u18 18) u82 82),Z2211,Z2211⟩,⟨Z3092,(R (R Z7233 u18 18) u82 82),Z3092,Z3092⟩⟩,⟨⟨Z689,(R (R Z4678 u48 48) u112 112),Z689,Z689⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5659 u48 48) u112 112),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2382,(R Z6652 u104 104),Z2382,Z2382⟩,⟨(R u63 Z3234 63),Z7650,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z4939 u76 76) u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R (R Z1868 u68 68) u99 99) u116 116),(R Z5820 u106 106),(R (R (R Z1868 u68 68) u99 99) u116 116),(R (R (R Z1868 u68 68) u99 99) u116 116)⟩,⟨(R u49 Z2719 49),(R (R Z6875 u68 68) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3434,(R Z7823 u104 104),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3454,(R Z7829 u104 104),(R u1 Z9 1)⟩,⟨Z961,(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),Z961,Z961⟩,⟨Z1892,(R (R Z5828 u48 48) u112 112),Z1892,Z1892⟩,⟨(R u113 Z2738 113),(R (R Z6884 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z264,Z3654,Z264,Z264⟩,⟨Z1251,(R Z5165 u106 106),Z1251,Z1251⟩,⟨(R (R Z2025 u99 99) u104 104),Z6063,(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R u49 Z2932 49),Z7133,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,Z3864,Z459,Z459⟩,⟨Z1404,(R (R Z5484 u48 48) u112 112),Z1404,Z1404⟩,⟨(R Z2236 u99 99),(R (R (R Z6222 u18 18) u82 82) u116 116),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3097,(R (R (R Z7248 u18 18) u82 82) u99 99),Z3097,Z3097⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4714 u48 48) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6668,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3241 63),(R Z7658 u99 99),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z35,Z3524,Z35,Z35⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R Z4988 u76 76),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z1922,(R (R Z5857 u48 48) u112 112),Z1922,Z1922⟩,⟨Z2777,(R (R Z6915 u18 18) u82 82),Z2777,Z2777⟩⟩,⟨⟨(R Z298 u86 86),Z3704,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1286,(R Z5331 u86 86),Z1286,Z1286⟩,⟨(R Z2055 u48 48),(R (R Z6104 u18 18) u82 82),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2978,(R Z7167 u116 116),Z2978,Z2978⟩⟩,⟨⟨Z512,(R (R Z3959 u48 48) u112 112),Z512,Z512⟩,⟨(R Z1442 u84 84),Z5536,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2276,Z6411,Z2276,Z2276⟩,⟨(R u63 Z3127 63),(R (R (R Z7264 u18 18) u82 82) u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4792 u86 86) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1736,Z5731,Z1736,Z1736⟩,⟨(R u113 Z2526 113),(R (R (R Z6731 u18 18) u68 68) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),Z7684,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3563,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1086,(R (R (R Z5025 u48 48) u76 76) u112 112),Z1086,Z1086⟩,⟨Z1938,Z5915,Z1938,Z1938⟩,⟨Z2806,(R Z7018 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),Z3765,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1327 94),(R (R Z5375 u86 86) u106 106),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R Z2134 u106 106),Z6163,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3012 u106 106),(R (R Z7187 u18 18) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z585,Z4446,Z585,Z585⟩,⟨Z1492,(R (R Z5577 u48 48) u112 112),Z1492,Z1492⟩,⟨Z2329,Z6555,Z2329,Z2329⟩,⟨Z3188,(R (R Z7281 u18 18) u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z748 79),Z4859,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1788,(R (R Z5764 u48 48) u112 112),Z1788,Z1788⟩,⟨(R u49 Z2546 49),(R (R (R Z6763 u18 18) u68 68) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3299 127),(R Z7756 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3617,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1970,(R (R Z6004 u68 68) u104 104),Z1970,Z1970⟩,⟨Z2860,(R (R Z7049 u18 18) u82 82),Z2860,Z2860⟩⟩,⟨⟨Z406,Z3828,Z406,Z406⟩,⟨Z1382,(R (R Z5401 u86 86) u106 106),Z1382,Z1382⟩,⟨Z2151,(R (R (R Z6200 u18 18) u82 82) u99 99),Z2151,Z2151⟩,⟨(R u127 Z3056 127),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4621 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z5621 u48 48) u112 112),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2356,Z6612,Z2356,Z2356⟩,⟨(R u94 Z3216 94),Z7387,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4890 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1832,(R Z5801 u106 106),Z1832,Z1832⟩,⟨(R u20 Z2656 20),(R (R Z6852 u68 68) u99 99),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3393,(R (R Z7794 u99 99) u116 116),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,Z7836,(R u65 Z21 65)⟩,⟨(R Z965 u84 84),(R Z4968 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1897,(R (R Z5833 u48 48) u112 112),Z1897,Z1897⟩,⟨(R u113 Z2745 113),(R (R Z6901 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z272,Z3666,Z272,Z272⟩,⟨Z1260,(R Z5175 u106 106),Z1260,Z1260⟩,⟨Z2033,Z6072,Z2033,Z2033⟩,⟨(R u113 Z2947 113),(R Z7140 u99 99),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,⟨(R u20 Z1408 20),(R Z5493 u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2241 u99 99),(R (R Z6226 u18 18) u82 82),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3109,(R (R Z7252 u18 18) u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u94 Z705 94),(R Z4740 u76 76),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5702 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2401,(R Z6679 u116 116),Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R Z7664 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3531,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,(R Z5002 u76 76),Z1031,Z1031⟩,⟨Z1926,(R (R Z5864 u48 48) u112 112),Z1926,Z1926⟩,⟨Z2782,Z6978,Z2782,Z2782⟩⟩,⟨⟨(R u15 Z309 15),Z3719,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1292,(R Z5342 u86 86),Z1292,Z1292⟩,⟨Z2090,Z6123,Z2090,Z2090⟩,⟨Z2986,(R Z7171 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z550 79),(R Z4078 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5544 u106 106),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6468 u104 104),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3151 127),(R (R Z7268 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4816,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1754,(R (R Z5739 u48 48) u112 112),Z1754,Z1754⟩,⟨(R u113 Z2531 113),(R (R (R Z6749 u18 18) u68 68) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R Z7736 u99 99),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z146,Z3575,Z146,Z146⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R Z5036 u76 76) u106 106),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨Z1942,(R Z5959 u68 68),Z1942,Z1942⟩,⟨Z2829,Z7029,Z2829,Z2829⟩⟩,⟨⟨Z360,Z3774,Z360,Z360⟩,⟨Z1341,(R Z5380 u86 86),Z1341,Z1341⟩,⟨Z2139,(R (R Z6174 u18 18) u82 82),Z2139,Z2139⟩,⟨(R Z3016 u106 106),(R (R (R Z7193 u18 18) u82 82) u99 99),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z589,(R (R Z4538 u48 48) u112 112),Z589,Z589⟩,⟨(R u94 Z1530 94),Z5587,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2339,Z6568,Z2339,Z2339⟩,⟨(R Z3200 u30 30),(R (R Z7286 u18 18) u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4872 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1820,Z5774,Z1820,Z1820⟩,⟨(R u113 Z2573 113),(R Z6821 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3319,Z7762,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3632,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1216 88),(R (R Z5111 u48 48) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z1974 u104 104),(R Z6012 u68 68),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2876,Z7058,Z2876,Z2876⟩⟩,⟨⟨(R u1 Z415 1),Z3832,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1392,Z1392⟩,⟨Z2155,(R (R (R Z6205 u18 18) u82 82) u104 104),Z2155,Z2155⟩,⟨(R u127 Z3063 127),(R (R Z7225 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4649 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2366,Z6623,Z2366,Z2366⟩,⟨Z3220,(R Z7630 u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4900 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1837,(R (R Z5811 u48 48) u112 112),Z1837,Z1837⟩,⟨(R u20 Z2666 20),(R (R Z6860 u68 68) u116 116),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3399,(R Z7801 u104 104),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R Z7841 u116 116),(R u65 Z25 65)⟩,⟨(R u20 Z978 20),(R (R (R Z4975 u48 48) u76 76) u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1905,(R Z5840 u106 106),Z1905,Z1905⟩,⟨Z2761,(R (R Z6907 u18 18) u82 82),Z2761,Z2761⟩⟩,⟨⟨Z284,Z3689,Z284,Z284⟩,⟨Z1265,Z5185,Z1265,Z1265⟩,⟨Z2040,Z6084,Z2040,Z2040⟩,⟨(R u113 Z2956 113),Z7158,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z491,Z3878,Z491,Z491⟩,⟨(R u20 Z1412 20),Z5510,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2246,(R (R Z6231 u18 18) u82 82),Z2246,Z2246⟩,⟨(R Z3118 u116 116),(R (R Z7256 u18 18) u82 82),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4749 u76 76),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5713 u48 48) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6695,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z7670 u104 104) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3539,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1063,(R Z5009 u76 76),Z1063,Z1063⟩,⟨Z1930,(R (R Z5871 u48 48) u112 112),Z1930,Z1930⟩,⟨Z2793,(R Z6994 u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u79 Z328 79),Z3737,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1311 u30 30),(R (R Z5356 u86 86) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2108,(R Z6136 u99 99),Z2108,Z2108⟩,⟨Z2991,(R (R Z7178 u18 18) u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z557 79),Z4142,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1471 u30 30),(R Z5559 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2303,(R Z6535 u99 99),Z2303,Z2303⟩,⟨(R u127 Z3162 127),(R (R (R Z7272 u18 18) u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4823,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1761,(R (R Z5749 u48 48) u112 112),Z1761,Z1761⟩,⟨(R u113 Z2536 113),(R (R (R (R Z6755 u18 18) u68 68) u82 82) u99 99),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3269 63),(R Z7745 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z159,Z3589,Z159,Z159⟩,⟨(R Z1151 u24 24),(R (R (R Z5047 u48 48) u76 76) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1956,(R (R (R Z5964 u18 18) u68 68) u82 82),Z1956,Z1956⟩,⟨(R u127 Z2841 127),(R (R Z7040 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3810,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1366,(R (R (R Z5386 u48 48) u86 86) u112 112),Z1366,Z1366⟩,⟨Z2143,(R (R Z6184 u18 18) u82 82),Z2143,Z2143⟩,⟨(R u63 Z3023 63),(R (R Z7198 u18 18) u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4574 u48 48) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u94 Z1538 94),Z5599,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2343,(R Z6587 u99 99),Z2343,Z2343⟩,⟨Z3208,(R (R (R Z7290 u18 18) u82 82) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z757 79),Z4878,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1824,(R (R Z5783 u48 48) u112 112),Z1824,Z1824⟩,⟨(R u49 Z2595 49),(R Z6827 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3324,(R Z7766 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3639,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5144 u48 48) u112 112),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1978,(R Z6023 u68 68),Z1978,Z1978⟩,⟨(R Z2884 u24 24),Z7110,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z440 65),Z3849,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1396 20),(R Z5417 u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2189,(R (R Z6210 u18 18) u82 82),Z2189,Z2189⟩,⟨Z3086,(R (R Z7230 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨Z671,(R (R (R Z4659 u48 48) u106 106) u112 112),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5648 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2370 u48 48),(R Z6636 u104 104),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3224,Z7646,Z3224,Z3224⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5816,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u49 Z2701 49),(R (R (R Z6866 u68 68) u104 104) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3420,(R Z7818 u104 104),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3515,(R Z7852 u116 116),(R u65 Z29 65)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u24 24),(R Z4980 u76 76),(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨Z1913,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1913,Z1913⟩,⟨Z2769,(R (R Z6911 u18 18) u82 82),Z2769,Z2769⟩⟩,⟨⟨(R Z294 u86 86),Z3697,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1274,(R Z5317 u86 86),Z1274,Z1274⟩,⟨Z2049,Z6095,Z2049,Z2049⟩,⟨Z2966,Z7162,Z2966,Z2966⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3882,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1424,Z5519,Z1424,Z1424⟩,⟨Z2256,Z6287,Z2256,Z2256⟩,⟨(R Z3122 u116 116),(R (R (R Z7260 u18 18) u82 82) u99 99),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4761 u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1723,Z5726,Z1723,Z1723⟩,⟨(R u49 Z2511 49),Z6712,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),Z7677,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3553,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1071 u86 86),(R Z5015 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1934,(R (R Z5886 u18 18) u82 82),Z1934,Z1934⟩,⟨(R Z2802 u86 86),Z7011,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u79 Z340 79),Z3745,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1320 94),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2125,Z6147,Z2125,Z2125⟩,⟨Z3002,(R (R Z7183 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨Z579,(R (R Z4405 u48 48) u112 112),Z579,Z579⟩,⟨(R u94 Z1481 94),(R (R (R Z5568 u48 48) u106 106) u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2319,Z6547,Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R (R Z7276 u18 18) u82 82) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4834 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1775,Z5755,Z1775,Z1775⟩,⟨Z2541,(R (R (R Z6759 u18 18) u68 68) u82 82),Z2541,Z2541⟩,⟨(R u127 Z3292 127),(R (R Z7751 u104 104) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3613,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),(R Z5054 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1960,(R (R Z5994 u68 68) u99 99),Z1960,Z1960⟩,⟨(R u127 Z2850 127),(R (R Z7045 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3817,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1375,(R (R Z5397 u86 86) u106 106),Z1375,Z1375⟩,⟨Z2147,(R (R Z6195 u18 18) u82 82),Z2147,Z2147⟩,⟨(R u127 Z3045 127),(R (R Z7215 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4582,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5608,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2348,(R Z6600 u99 99),Z2348,Z2348⟩,⟨(R u94 Z3212 94),Z7338,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4883 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1828,(R (R Z5792 u48 48) u112 112),Z1828,Z1828⟩,⟨(R u113 Z2633 113),(R Z6843 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3372,(R (R Z7780 u99 99) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z256,Z3645,Z256,Z256⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5153 u48 48) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z1989,(R (R Z6035 u18 18) u82 82),Z1989,Z1989⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7115 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z3860,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,Z5454,Z1400,Z1400⟩,⟨Z2212,(R (R Z6216 u18 18) u82 82),Z2212,Z2212⟩,⟨Z3093,(R (R Z7234 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4680 u48 48) u112 112),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5663,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2383,Z6656,Z2383,Z2383⟩,⟨(R u63 Z3235 63),Z7651,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u20 Z924 20),(R (R Z4941 u76 76) u86 86),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116),(R Z5822 u106 106),(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116),(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116)⟩,⟨(R u113 Z2727 113),(R Z6876 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3436,(R (R Z7824 u104 104) u116 116),Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33318 ok33318)
