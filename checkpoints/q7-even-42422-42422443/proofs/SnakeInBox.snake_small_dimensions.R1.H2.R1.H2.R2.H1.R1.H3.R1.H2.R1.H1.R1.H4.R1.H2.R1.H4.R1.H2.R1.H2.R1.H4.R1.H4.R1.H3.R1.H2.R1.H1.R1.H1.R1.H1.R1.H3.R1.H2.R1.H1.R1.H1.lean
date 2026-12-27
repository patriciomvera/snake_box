import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s32663 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 90117) (lf 90117)) (node (lf 999887088542466190) (lf 109962840309806) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 13893198023) (lf 765686706665242632) (lf 13893198023) (lf 13893198023)) (node (lf 131957302051044) (lf 1044946171204288560) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 7379454313395251101828) (lf 3449251) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101166412513416) (lf 630578720997998600) (lf 101166412513416) (lf 101166412513416)) (node (lf 990909030104334484) (lf 990868890009763852) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641205973) (lf 9003002015344788996178) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10035244966473436872712) (lf 113260167282716) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1515577) (lf 122610311200804) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 103364025614356) (lf 139103053717661) (lf 139103053717661)) (lf 114852675792889672121417788)) (node (node (lf 3959660571) (lf 102266258800686) (lf 3959660571) (lf 3959660571)) (node (lf 12027664488512367419398) (lf 14966997074) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16040911015) (lf 15570108452) (lf 16040911015) (lf 16040911015)) (lf 3522833))) (node (node (node (lf 2483134469) (lf 3539279) (lf 2483134469) (lf 2483134469)) (node (lf 1315106069458231300) (lf 113263120072776) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 16175079569) (lf 1044909887320358920) (lf 16175079569) (lf 16175079569)) (node (lf 16040943791) (lf 107764085456946) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 990866691188293640) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 882782497342357516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712130791)) (node (node (lf 10403094675) (lf 8265123215508996046876) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393267) (lf 990885382885965866) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 9002956945263654748180) (lf 1843297) (lf 1843297)) (lf 1139548160517701820)) (node (node (lf 18143888187405) (lf 1835104) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259970569) (lf 16376389748) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 1062940778772693030) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359007))) (node (node (node (lf 2617368583) (lf 3539291) (lf 2617368583) (lf 2617368583)) (node (lf 127005875298439) (lf 123159932829786) (lf 127005875298439) (lf 127005875298439)) (node (lf 120410953392339) (lf 7453376393276635529224) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194345) (lf 8117477227315245695044) (lf 16175194345) (lf 16175194345))) (node (node (lf 79174300680324) (lf 131951059927056) (lf 79174300680324) (lf 79174300680324)) (node (lf 62125695688721) (lf 1044912086343999500) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191345281055680184474) (lf 108861046964236) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 13872528070710259417144)) (node (node (lf 85771907383428) (lf 7822203205952626606120) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980091037) (lf 909830485197799484) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 11408850980) (lf 1990887) (lf 1990887)) (lf 2023647)) (node (node (lf 88521223348365) (lf 117661166649416) (lf 88521223348365) (lf 88521223348365)) (node (lf 7181295691) (lf 9002641686692668473352) (lf 7181295691) (lf 7181295691)) (node (lf 136904835670185) (lf 8707908129171172032550) (lf 136904835670185) (lf 136904835670185)) (lf 3424553))) (node (node (node (lf 4899020807) (lf 3309929) (lf 4899020807) (lf 4899020807)) (node (lf 57727112241161) (lf 8265105228598277226574) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135158293) (lf 8707908112678497615880) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 115462009143366) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 8265123208911926280208) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 14966489108) (lf 1499191) (lf 1499191)) (node (lf 53332555767837) (lf 9003001976861882023948) (lf 53332555767837) (lf 53332555767837)) (lf 8255135803)) (node (node (lf 14429642887) (lf 8855337967672552390696) (lf 14429642887) (lf 14429642887)) (node (lf 117111478853765) (lf 945864779774967878) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 12616957988) (lf 15638241477) (lf 15638241477)) (lf 3326211)) (node (node (lf 778273) (lf 136353669906516) (lf 778273) (lf 778273)) (node (lf 7315480645) (lf 846751500763168776) (lf 7315480645) (lf 7315480645)) (node (lf 15906726059) (lf 909828284765110320) (lf 15906726059) (lf 15906726059)) (lf 3506487)))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 6509830173) (lf 123156980039726) (lf 6509830173) (lf 6509830173)) (node (lf 13893165199) (lf 8117333079141820743688) (lf 13893165199) (lf 13893165199)) (node (lf 1957999) (lf 990907372917112880) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 127555698237576) (lf 122604673597448) (lf 127555698237576) (lf 127555698237576)) (node (lf 1098999269653250196) (lf 747674507178983436) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1135043461982863572) (lf 134155183489116) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 88520417976457) (lf 131951865233436) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416639145) (lf 882796792805621798) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232520860) (lf 8117450179329202356244) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 139105067245789)) (node (node (lf 10537361547) (lf 117659421818926) (lf 10537361547) (lf 10537361547)) (node (lf 118211393167559) (lf 1062964968028889170) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266164902) (lf 1098999263142838308) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326229))) (node (node (node (lf 4630814725) (lf 3277139) (lf 4630814725) (lf 4630814725)) (node (lf 30239724216359) (lf 123158724870216) (lf 30239724216359) (lf 30239724216359)) (node (lf 131956429406352) (lf 97865662087176) (lf 131956429406352) (lf 131956429406352)) (node (lf 8855513644349823500462) (lf 108863999754296) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 92368640737296) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 1062972116733624328) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357961242) (lf 1044912086343614476) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16577880247)) (node (node (lf 14161207443) (lf 100066832859176) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 778288) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 134150351650836) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1056879)) (node (node (lf 51131384569869) (lf 109963377180726) (lf 51131384569869) (lf 51131384569869)) (node (lf 13490512069) (lf 1099008059235991647) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915977) (lf 7453367402570055188518) (lf 136904835915977) (lf 136904835915977)) (lf 3522847))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981128999046) (lf 8265123229802647207990) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 133605361344659) (lf 8117477194329896861704) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679251) (lf 9002956971651933814852) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 109960827043856) (lf 1171471) (lf 1171471)) (node (lf 11216124826914795094032) (lf 81370236092436) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810525) (lf 111060070252556) (lf 1810525) (lf 1810525)) (lf 136905775456441)) (node (node (lf 954848892909928580) (lf 116559507521576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516143) (lf 909834883244310596) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 107756703318052) (lf 7315726437) (lf 7315726437)) (lf 8658067569)) (node (node (lf 121508719763613) (lf 136352864600136) (lf 121508719763613) (lf 121508719763613)) (node (lf 58829979639883) (lf 6567707497755597504520) (lf 58829979639883) (lf 58829979639883)) (node (lf 9150634525732254580904) (lf 7453376411968333201450) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309867))) (node (node (node (lf 40134926016521) (lf 3441009) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833158153) (lf 8265123246295321624660) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327135043605) (lf 7231790286609372577804) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867123) (lf 134153707094086) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706439) (lf 7895963154052764991516) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 93464864047140) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369941) (lf 9932406804) (lf 8389369941) (lf 8389369941)) (lf 16980598971)) (node (node (lf 3825393685) (lf 8043735271623384268840) (lf 3825393685) (lf 3825393685)) (node (lf 116561655931012) (lf 1044943972181205062) (lf 116561655931012) (lf 116561655931012)) (node (lf 1099008067021611204) (lf 1044942872669356068) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3408135)) (node (node (lf 778263) (lf 136353804124246) (lf 778263) (lf 778263)) (node (lf 7315480589) (lf 9127100424) (lf 7315480589) (lf 7315480589)) (node (lf 16846250155) (lf 990895278289027120) (lf 16846250155) (lf 16846250155)) (lf 3522875)))) (node (node (node (node (lf 1204363) (lf 3342667) (lf 1204363) (lf 1204363)) (node (lf 10805813393) (lf 8265123225404600696878) (lf 10805813393) (lf 10805813393)) (node (lf 16174932169) (lf 828737101985349640) (lf 16174932169) (lf 16174932169)) (node (lf 7584210991) (lf 16375513136) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885804043) (lf 3473789) (lf 2885804043) (lf 2885804043)) (node (lf 1342130966965346314) (lf 1004400582565707784) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 135804116164807) (lf 8560036924712169029644) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 9003074078436385194076) (lf 2023543) (lf 2023543))) (node (node (lf 720655664502898824) (lf 7896134290838605381660) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136351858475176) (lf 14966636582) (lf 136351858475176) (lf 136351858475176)) (node (lf 794719) (lf 108861583835156) (lf 794719) (lf 794719)) (lf 139105067049149)) (node (node (lf 14698111123) (lf 138550143057966) (lf 14698111123) (lf 14698111123)) (node (lf 963883583378350214) (lf 14967079004) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 66528037642341) (lf 828753594659766310) (lf 66528037642341) (lf 66528037642341)) (lf 3473689))) (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192706764806) (lf 119860592590926) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 50033618231379) (lf 103363220307976) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926084186161) (lf 127555697705016) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1946263563) (lf 100065222246416) (lf 1946263563) (lf 1946263563)) (node (lf 131403384971407) (lf 122604942032908) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439131) (lf 101164465455116) (lf 121510733439131) (lf 121510733439131)) (lf 9150697582724241866934)) (node (node (lf 7748434236364146507923) (lf 116559507521576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126003273486450842) (lf 1004410480989077554) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 942181) (lf 91262686642212) (lf 942181) (lf 942181)) (lf 1007711)) (node (node (lf 85837127663781805736280076) (lf 123157516910646) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128106595147913) (lf 630578717843881992) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 7453376409769309945894) (lf 132506789388489) (lf 132506789388489)) (lf 3260709))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174565) (lf 8855392028460266979400) (lf 31338833174565) (lf 31338833174565)) (node (lf 1089990970819895442) (lf 9002956938666584981512) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 7718199347) (lf 134153572876356) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 123154966773776) (lf 5301739535) (lf 5301739535)) (node (lf 1378164162030886930) (lf 122605479002132) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 6241869909) (lf 9002920912068589207564) (lf 6241869909) (lf 6241869909)) (lf 136905708437688)) (node (node (lf 188423) (lf 131952670539816) (lf 188423) (lf 188423)) (node (lf 12617973920) (lf 14966882372) (lf 12617973920) (lf 12617973920)) (node (lf 7852630117) (lf 127550328537124) (lf 7852630117) (lf 7852630117)) (lf 8657969249)) (node (node (lf 121508719730829) (lf 119860592590926) (lf 121508719730829) (lf 121508719730829)) (node (lf 129207314800843) (lf 8117233999950018412552) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255283307) (lf 129753781469226) (lf 8255283307) (lf 8255283307)) (lf 3211569))) (node (node (node (lf 110510650499207) (lf 3539313) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728186064937) (lf 8855419057754612645974) (lf 57728186064937) (lf 57728186064937)) (node (lf 134704470319301) (lf 8117234002149041668108) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724918087124272316500) (lf 134153975529546) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 26939175854093) (lf 95667980976156) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669479) (lf 107758515421220) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218715) (lf 882786895388868628) (lf 139103322218715) (lf 139103322218715)) (lf 16846250171)) (node (node (lf 10330428900450144256008) (lf 8855401018067335692328) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 1630279) (lf 13556768842) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 1098987168514752548) (lf 7449927719) (lf 7449927719)) (lf 3293449)) (node (node (lf 1319055) (lf 136354072559706) (lf 1319055) (lf 1319055)) (node (lf 7315628045) (lf 1098953083654012936) (lf 7315628045) (lf 7315628045)) (node (lf 7584194667) (lf 1044942872669356080) (lf 7584194667) (lf 7584194667)) (lf 3195205)))) (node (node (node (node (lf 1409359877) (lf 3408207) (lf 1409359877) (lf 1409359877)) (node (lf 15100813457) (lf 123157516910646) (lf 15100813457) (lf 15100813457)) (node (lf 16174932113) (lf 909801896485978120) (lf 16174932113) (lf 16174932113)) (node (lf 16175194343) (lf 1062977062656868400) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 128655344124075) (lf 945830694914506760) (lf 128655344124075) (lf 128655344124075)) (node (lf 1108007568553951430) (lf 8560054939110678544396) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 7986896951)) (node (node (lf 5570207763) (lf 8043744272225569259548) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665754) (lf 882798991828877354) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 8707773011286746021908) (lf 1843423) (lf 1843423)) (lf 139104127525053)) (node (node (lf 8043618171440365453450) (lf 1687630) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1646665) (lf 15838576703) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 909818389160394790) (lf 62129453998121) (lf 62129453998121)) (lf 3391773))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 100616656707719) (lf 123159530176596) (lf 100616656707719) (lf 100616656707719)) (node (lf 12470404365078758055954) (lf 8117450172732132589576) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 13577380161132323209264) (lf 120958896275516) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 86321394720907) (lf 116557896908816) (lf 86321394720907) (lf 86321394720907)) (node (lf 130853629149326) (lf 909804096918732812) (lf 130853629149326) (lf 130853629149326)) (node (lf 120410684874907) (lf 107761535320076) (lf 120410684874907) (lf 120410684874907)) (lf 66528306077753)) (node (node (lf 5704491029) (lf 131952670539816) (lf 5704491029) (lf 5704491029)) (node (lf 68723570860061) (lf 882806688410271800) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 11140382756) (lf 1892581) (lf 1892581)) (lf 2056439)) (node (node (lf 103914386186389) (lf 116560715481146) (lf 103914386186389) (lf 103914386186389)) (node (lf 15638012041) (lf 76974940848136) (lf 15638012041) (lf 15638012041)) (node (lf 128108474212521) (lf 8707773021182350671910) (lf 128108474212521) (lf 128108474212521)) (lf 3211559))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786663433) (lf 8265123239698251857992) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327672045651) (lf 134149546344456) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 8707908145663846449220) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 8043744265628499492880) (lf 5301985295) (lf 5301985295)) (node (lf 133053390700723) (lf 1004411578487455764) (lf 133053390700723) (lf 133053390700723)) (node (lf 6241869853) (lf 129751768203276) (lf 6241869853) (lf 6241869853)) (lf 8389615731)) (node (node (lf 5838921751) (lf 7600959370658021179432) (lf 5838921751) (lf 5838921751)) (node (lf 5704851525) (lf 1062957271447494724) (lf 5704851525) (lf 5704851525)) (node (lf 7852564517) (lf 882806686598234148) (lf 7852564517) (lf 7852564517)) (lf 3252619)) (node (node (lf 8117414157133615890572) (lf 138552290541646) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 128656686538890) (lf 765686706262540296) (lf 128656686538890) (lf 128656686538890)) (node (lf 7181262891) (lf 11945787440) (lf 7181262891) (lf 7181262891)) (lf 3227955))) (node (node (node (lf 110512261111941) (lf 3342709) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168335497) (lf 8855446081551400173658) (lf 101716168335497) (lf 101716168335497)) (node (lf 121510330671253) (lf 76969035464716) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641320661) (lf 120960372670546) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 26940249612297) (lf 119857237147676) (lf 26940249612297) (lf 26940249612297)) (node (lf 1107986675685277862) (lf 115455096930340) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 139103053766813) (lf 1044916484390125588) (lf 139103053766813) (lf 139103053766813)) (lf 68727329366109)) (node (node (lf 1261038684136980488) (lf 9298167911833444024360) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 56630687948871) (lf 1044946171204460618) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577798375) (lf 1062960569982205988) (lf 16577798375) (lf 16577798375)) (lf 3375377)) (node (node (lf 1826971) (lf 138553498501216) (lf 1826971) (lf 1826971)) (node (lf 1695823) (lf 91268592222216) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 1062958370958917680) (lf 139104396091627) (lf 139104396091627)) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 113261375242286) (lf 1318945) (lf 1318945)) (node (lf 16040714443) (lf 7231889363602151653384) (lf 16040714443) (lf 16040714443)) (node (lf 138554573168874) (lf 1062960569982206000) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 900812293645844612) (lf 3506553) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 127555698237606) (lf 666607515869544456) (lf 127555698237606) (lf 127555698237606)) (node (lf 1098999269653364884) (lf 1044912086343516172) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664461525) (lf 8707908153360427843666) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10035244966473436856328) (lf 116558702215196) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 3825655849) (lf 127550328922148) (lf 3825655849) (lf 3825655849)) (node (lf 1135030266232520916) (lf 7453367392674450538516) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 114852565098911132447113276)) (node (node (lf 6107144219) (lf 109962840309806) (lf 6107144219) (lf 6107144219)) (node (lf 12027736546106405347334) (lf 990907373118521426) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16577781959) (lf 15838576676) (lf 16577781959) (lf 16577781959)) (lf 3178773))) (node (node (node (lf 4630618117) (lf 3162451) (lf 4630618117) (lf 4630618117)) (node (lf 1315106069458231300) (lf 116561655005256) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 131956429406408) (lf 1062924286098276360) (lf 131956429406408) (lf 131956429406408)) (node (lf 16040911055) (lf 127555295051826) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 85771570872336) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349415) (lf 1044909887320743944) (lf 26941189349415) (lf 26941189349415)) (node (lf 1794139) (lf 909804095509233676) (lf 1794139) (lf 1794139)) (lf 16712130775)) (node (node (lf 12013707411) (lf 9298140883638609985564) (lf 12013707411) (lf 12013707411)) (node (lf 103916399583387) (lf 1044928579018416170) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585337444088922204) (lf 120956211920916) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 1139544861982818492)) (node (node (lf 33537050976269) (lf 1966192) (lf 33537050976269) (lf 33537050976269)) (node (lf 1477237857281687620) (lf 1062970465587028060) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 136905372803303) (lf 1098969576328527910) (lf 136905372803303) (lf 136905372803303)) (lf 3408159))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (node (lf 819750800968704134) (lf 131956025983066) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 133605092925651) (lf 108860778528776) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175177961) (lf 8707773037675025088580) (lf 16175177961) (lf 16175177961))) (node (node (lf 85771571798154) (lf 136349106503696) (lf 85771571798154) (lf 85771571798154)) (node (lf 62125695639569) (lf 1062926485121654796) (lf 62125695639569) (lf 62125695639569)) (node (lf 9224371956933029675162) (lf 8117459182130410602508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 13872528070710125199416)) (node (node (lf 954848892909928580) (lf 102265856147496) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138551150198940) (lf 990895278490615868) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990891) (lf 97859890708516) (lf 1990891) (lf 1990891)) (lf 1958111)) (node (node (lf 103914654638229) (lf 119860189937736) (lf 103914654638229) (lf 103914654638229)) (node (lf 5302214667) (lf 666607514057605128) (lf 5302214667) (lf 5302214667)) (node (lf 9150666052579048063176) (lf 11408900138) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162411))) (node (node (node (lf 1140924421) (lf 3342697) (lf 1140924421) (lf 1140924421)) (node (lf 31339370061861) (lf 8265123242996786741326) (lf 31339370061861) (lf 31339370061861)) (node (lf 64327672045637) (lf 9003074032256896827400) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 120959567364166) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 92369446043676) (lf 11745222795) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 990873288258060308) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389402717) (lf 8707908114877520871436) (lf 8389402717) (lf 8389402717)) (lf 16980599027)) (node (node (lf 14429905047) (lf 9150485872852442087464) (lf 14429905047) (lf 14429905047)) (node (lf 125907571875973) (lf 13288333382) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 909834881834975268) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 221207) (lf 138552693194836) (lf 221207) (lf 221207)) (node (lf 5033730061) (lf 882780298319003656) (lf 5033730061) (lf 5033730061)) (node (lf 16040943819) (lf 12348489776) (lf 16040943819) (lf 16040943819)) (lf 3522871)))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 1204357) (lf 1204357)) (node (lf 270353) (lf 8265042160611307880494) (lf 270353) (lf 270353)) (node (lf 131405532717255) (lf 8560054936911655288840) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211051) (lf 14764703792) (lf 7584211051) (lf 7584211051))) (node (node (lf 1812045835) (lf 3391869) (lf 1812045835) (lf 1812045835)) (node (lf 1400875) (lf 1004396184519131144) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 7231871351402665394188) (lf 1761367) (lf 1761367)) (node (lf 1117027414004498644) (lf 129757942218856) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9731940489) (lf 7896107269240841109532) (lf 9731940489) (lf 9731940489)) (node (lf 16711622839) (lf 1004410480183771174) (lf 16711622839) (lf 16711622839)) (node (lf 1135028616763703452) (lf 8560172037099036901396) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139105067245757)) (node (node (lf 12550643867) (lf 123156980039726) (lf 12550643867) (lf 12550643867)) (node (lf 127008023060679) (lf 1062972121699680338) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1062977062656868388) (lf 1908841) (lf 1908841)) (lf 3375385))) (node (node (node (lf 9463472261) (lf 3293523) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 131954818023496) (lf 56628540203047) (lf 56628540203047)) (node (lf 1080987069697294480) (lf 8707664918298619166728) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1974385) (lf 111063023042616) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 7822176171160722800656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 1099000913752653832) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 104576584825608357357895706) (lf 1062926485121531916) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16577781975)) (node (node (lf 12013756563) (lf 102265856147496) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109979) (lf 1826864) (lf 138001260109979) (lf 138001260109979)) (node (lf 1585337444088922144) (lf 8707854076080038838292) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 1056863)) (node (node (lf 85835946946058649289785356) (lf 113261912113206) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 110514274869385) (lf 1099008066416705644) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915945) (lf 107763280150566) (lf 136904835915945) (lf 136904835915945)) (lf 3178789))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981531652230) (lf 7896134315027861192776) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1089990970954121427) (lf 8560199052099731406856) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 7852679219) (lf 120959433146436) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973579) (lf 113259361976336) (lf 1140973579) (lf 1140973579)) (node (lf 1369155862660448272) (lf 747678908379611156) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 6510321755) (lf 8117477196528920117260) (lf 6510321755) (lf 6510321755)) (lf 136905641238713)) (node (node (lf 116558702747780) (lf 117659019165736) (lf 116558702747780) (lf 116558702747780)) (node (lf 12685090977) (lf 1004413780731969604) (lf 12685090977) (lf 12685090977)) (node (lf 7852597349) (lf 111055640854564) (lf 7852597349) (lf 7852597349)) (lf 8658067553)) (node (node (lf 103914386137229) (lf 138551887888456) (lf 103914386137229) (lf 103914386137229)) (node (lf 50033081278475) (lf 7305577260705321746440) (lf 50033081278475) (lf 50033081278475)) (node (lf 9150666052579047833768) (lf 8707755008982864412714) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3326251))) (node (node (node (lf 4899282953) (lf 3457393) (lf 4899282953) (lf 4899282953)) (node (lf 57728185999397) (lf 9298167936022699835476) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510330785989) (lf 7453151215494289850380) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867109) (lf 120959835799626) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892968591) (lf 8043537106642709839900) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 6375735332) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820701) (lf 1044916484390027284) (lf 6241820701) (lf 6241820701)) (lf 16846315739)) (node (node (lf 3825393673) (lf 8265096200508301541416) (lf 3825393673) (lf 3825393673)) (node (lf 125357748953220) (lf 1062972120894373958) (lf 125357748953220) (lf 125357748953220)) (node (lf 1892455) (lf 1062957271447273508) (lf 1892455) (lf 1892455)) (lf 3457287)) (node (node (lf 86441664369572614215221262) (lf 138552827412566) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315628101) (lf 990866690986508296) (lf 7315628101) (lf 7315628101)) (node (lf 15772246187) (lf 909834881834975280) (lf 15772246187) (lf 15772246187)) (lf 3350935)))) (node (node (node (node (lf 80273610948740) (lf 3391821) (lf 80273610948740) (lf 80273610948740)) (node (lf 1319069) (lf 9298140893534214635566) (lf 1319069) (lf 1319069)) (node (lf 13893181585) (lf 846751500763267080) (lf 13893181585) (lf 13893181585)) (node (lf 7449927727) (lf 1044956066809086000) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033287691) (lf 3506557) (lf 5033287691) (lf 5033287691)) (node (lf 129205167055019) (lf 882780300131205128) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211661586583) (lf 8707610877302113878028) (lf 118211661586583) (lf 118211661586583)) (lf 8121147495)) (node (node (lf 1204243) (lf 8043735265026314502172) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 1004423674323501094) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 7748542319452104507412) (lf 778331) (lf 778331)) (lf 139104664527069)) (node (node (lf 12550627467) (lf 1490998) (lf 12550627467) (lf 12550627467)) (node (lf 1035941177416278150) (lf 15570108479) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129454227497) (lf 846767993437683750) (lf 62129454227497) (lf 62129454227497)) (lf 3490073))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 100617059377319) (lf 131955220676686) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033618214931) (lf 7305793433487435923464) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323242088) (lf 129754720993336) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944059559941) (lf 102264245534736) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403384938639) (lf 765688908842614796) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003542139083) (lf 103363488743436) (lf 138003542139083) (lf 138003542139083)) (lf 2039929)) (node (node (lf 1220629) (lf 117659019165736) (lf 1220629) (lf 1220629)) (node (lf 1126003273486385306) (lf 11946156082) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 942183) (lf 828753594659684388) (lf 942183) (lf 942183)) (lf 974959)) (node (node (lf 85837127663780156267462668) (lf 136351656640566) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15638012101) (lf 6789032397843495747592) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388457) (lf 8707755006783841157158) (lf 132506789388457) (lf 132506789388457)) (lf 3309861))) (node (node (node (lf 11208417415) (lf 3162467) (lf 11208417415) (lf 11208417415)) (node (lf 22542605918217) (lf 9150539933640156676168) (lf 22542605918217) (lf 22542605918217)) (node (lf 1089990970954113170) (lf 120955406614536) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577896691) (lf 8560280149878373056580) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723147) (lf 138548129792016) (lf 5301723147) (lf 5301723147)) (node (lf 133603213631667) (lf 828743701672427540) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605909) (lf 115458116829196) (lf 68725718605909) (lf 68725718605909)) (lf 136905708339384)) (node (node (lf 450583) (lf 138549740404776) (lf 450583) (lf 450583)) (node (lf 1540256) (lf 990899676537126980) (lf 1540256) (lf 1540256)) (node (lf 7315693637) (lf 129749620228132) (lf 7315693637) (lf 7315693637)) (lf 3162371)) (node (node (lf 6936696433977169445004) (lf 123159127523406) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 120410416439435) (lf 8559955857719852957704) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742795) (lf 134151828045866) (lf 7315742795) (lf 7315742795)) (lf 3244337))) (node (node (node (lf 110512261111943) (lf 3178869) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727649128457) (lf 9298140915524447191126) (lf 57727649128457) (lf 57727649128457)) (node (lf 117112149942421) (lf 8559955859918876213260) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101522781798484) (lf 8560280153176907939914) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 26939175854089) (lf 1277980) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802102669463) (lf 122608700391460) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709890977949) (lf 891794094777827348) (lf 123709890977949) (lf 123709890977949)) (lf 16846119099)) (node (node (lf 1261025489326342152) (lf 8265123222106065813544) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 47834058006599) (lf 14966931530) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798663) (lf 13556596772) (lf 7986798663) (lf 7986798663)) (lf 3326217)) (node (node (lf 1826977) (lf 138553095848026) (lf 1826977) (lf 1826977)) (node (lf 1495254456089526340) (lf 747672308155727880) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 7584194661) (lf 1062957271447273520) (lf 7584194661) (lf 7584194661)) (lf 3227973)))) (node (node (node (node (lf 2483101701) (lf 3440975) (lf 2483101701) (lf 2483101701)) (node (lf 1843361) (lf 131953610063926) (lf 1843361) (lf 1843361)) (node (lf 16175079625) (lf 945830694041813000) (lf 16175079625) (lf 16175079625)) (node (lf 16175194319) (lf 1099005860212703280) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 3408255) (lf 10403029131) (lf 10403029131)) (node (lf 128654538793098) (lf 1004418174752014344) (lf 128654538793098) (lf 128654538793098)) (node (lf 999917328870719638) (lf 8707628891700623392780) (lf 999917328870719638) (lf 999917328870719638)) (lf 7986798679)) (node (node (lf 5570256915) (lf 8265105201110486532124) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550600218) (lf 1004410480452206634) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 115458653700116) (lf 1827035) (lf 1827035)) (lf 1139548161054703836)) (node (node (lf 1286173) (lf 1736788) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 15838576735) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 11140464678) (lf 66527500509225) (lf 66527500509225)) (lf 3440925))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 127005875314855) (lf 131955623329876) (lf 127005875314855) (lf 127005875314855)) (node (lf 12470512451469814947858) (lf 8560172030501967134728) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 13577380161132188991536) (lf 108864805060676) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 86321394720901) (lf 117657408552976) (lf 86321394720901) (lf 86321394720901)) (node (lf 130853629116558) (lf 1004413776973873164) (lf 130853629116558) (lf 130853629116558)) (node (lf 138003407855771) (lf 8117450174931155845132) (lf 138003407855771) (lf 138003407855771)) (lf 13872528070710259515496)) (node (node (lf 10182981046450943836164) (lf 136350717116456) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685107357) (lf 12348547128) (lf 12685107357) (lf 12685107357)) (node (lf 1925349) (lf 990883183660941348) (lf 1925349) (lf 1925349)) (lf 2056431)) (node (node (lf 103914386186381) (lf 123157785346106) (lf 103914386186381) (lf 103914386186381)) (node (lf 1044945627757707400) (lf 8117197971152999383048) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803273) (lf 127554489745446) (lf 136905372803273) (lf 136905372803273)) (lf 3227943))) (node (node (node (lf 1122313) (lf 3342691) (lf 1122313) (lf 1122313)) (node (lf 57727649128487) (lf 7896161339924160348238) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132995624981) (lf 8560280116893024223240) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 9003074065242245660740) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 8265105194513416765456) (lf 9731956875) (lf 9731956875)) (node (lf 133053122240658) (lf 909808494965243924) (lf 133053122240658) (lf 133053122240658)) (node (lf 68725718605853) (lf 134149814779916) (lf 68725718605853) (lf 68725718605853)) (lf 8389615723)) (node (node (lf 12282159251) (lf 7822320299542938452008) (lf 12282159251) (lf 12282159251)) (node (lf 4899512325) (lf 1062972120760156228) (lf 4899512325) (lf 4899512325)) (node (lf 6778560549) (lf 891813885987192868) (lf 6778560549) (lf 6778560549)) (lf 3285391)) (node (node (lf 270363) (lf 119860995244116) (lf 270363) (lf 270363)) (node (lf 128657491845258) (lf 74770012209160) (lf 128657491845258) (lf 128657491845258)) (node (lf 16040960235) (lf 1062947375842476080) (lf 16040960235) (lf 16040960235)) (lf 3326259))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (node (lf 128105521160359) (lf 9150593986731289870426) (lf 128105521160359) (lf 128105521160359)) (node (lf 134705007206549) (lf 882782497342259212) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664576213) (lf 127557442535506) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10035172900632860393480) (lf 123155772080156) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1107986675685277846) (lf 778276) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 139103322218709) (lf 1062930883168043028) (lf 139103322218709) (lf 139103322218709)) (lf 68727329366077)) (node (node (lf 1261038684136964104) (lf 9150666016837537234984) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 47834057990151) (lf 1062960569982378058) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 1098989367538040868) (lf 15638257863) (lf 15638257863)) (lf 3408145)) (node (node (lf 1237135) (lf 136355548954736) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339946054) (lf 8117315064743311228936) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104396091621) (lf 1098987168514752560) (lf 139104396091621) (lf 139104396091621)) (lf 3162439))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3342663) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 270365) (lf 116559910174766) (lf 270365) (lf 270365)) (node (lf 13893197967) (lf 7453250292487068925960) (lf 13893197967) (lf 13893197967)) (node (lf 138554371817700) (lf 1098989367538040880) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 900812294115631238) (lf 3187075) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 127554691580040) (lf 666607518017028104) (lf 127554691580040) (lf 127554691580040)) (node (lf 1098995421161226388) (lf 1062926485121433612) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040563618513108) (lf 127558113624156) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9731956877) (lf 119857237147676) (lf 9731956877) (lf 9731956877)) (node (lf 8120639543) (lf 134155384815652) (lf 8120639543) (lf 8120639543)) (node (lf 1008927827197329564) (lf 7748515297854340235284) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 114852675792886373586534460)) (node (node (lf 6107389979) (lf 113261375242286) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504451858438) (lf 1004423677276291154) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16577781927) (lf 16375513124) (lf 16577781927) (lf 16577781927)) (lf 3277077))) (node (node (node (lf 2483200005) (lf 3195219) (lf 2483200005) (lf 2483200005)) (node (lf 160535408844804) (lf 117661166649416) (lf 160535408844804) (lf 160535408844804)) (node (lf 123159128375440) (lf 1098953083654111240) (lf 123159128375440) (lf 123159128375440)) (node (lf 16040911023) (lf 103366441533496) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 85771570872336) (lf 11476885643) (lf 11476885643)) (node (lf 25841409253391) (lf 1062924286098399240) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398278219) (lf 9395634188) (lf 51133398278219) (lf 51133398278219)) (lf 16712130743)) (node (node (lf 14161191059) (lf 95668786282536) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393259) (lf 107758515421232) (lf 138001394393259) (lf 138001394393259)) (node (lf 1585320401457348640) (lf 127553281785876) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 1056891)) (node (node (lf 51129237020685) (lf 2031736) (lf 51129237020685) (lf 51129237020685)) (node (lf 1477237857281687560) (lf 1062972122370768988) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 132506789404873) (lf 101166210285606) (lf 132506789404873) (lf 132506789404873)) (lf 3440927))) (node (node (node (lf 79187223900077411688054791) (lf 3375457) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1035927981531660455) (lf 131956428636256) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 118211795902611) (lf 8707754990291166740488) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507124990184) (lf 115461874925636) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 85771370446980) (lf 138548129792016) (lf 85771370446980) (lf 85771370446980)) (node (lf 1369121227842846736) (lf 1062926485121916940) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9224371956933029609626) (lf 8560181039900245147660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 136905775554793)) (node (node (lf 116558702747794) (lf 109962437656616) (lf 116558702747794) (lf 116558702747794)) (node (lf 516155) (lf 891820484734795844) (lf 516155) (lf 516155)) (node (lf 133056612319460) (lf 101158828245028) (lf 133056612319460) (lf 133056612319460)) (lf 137455464202462)) (node (node (lf 103914654638221) (lf 123158724870216) (lf 103914654638221) (lf 103914654638221)) (node (lf 7181393995) (lf 6272559592575707807752) (lf 7181393995) (lf 7181393995)) (node (lf 9150666052579048063144) (lf 101166478721066) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195179))) (node (node (node (lf 2751602697) (lf 3244397) (lf 2751602697) (lf 2751602697)) (node (lf 26940786647049) (lf 8043744303011894837332) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132995510293) (lf 666609713080860684) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056519836713138) (lf 127556637229126) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706443) (lf 92369446043676) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 1044916484390510612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 81367081975828) (lf 6510321693) (lf 6510321693)) (lf 16980599019)) (node (node (lf 963870385950048390) (lf 9298059825442386935848) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125908377182341) (lf 14966898758) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676933) (lf 13153894436) (lf 15906676933) (lf 15906676933)) (lf 3416479)) (node (node (lf 221199) (lf 123159664394326) (lf 221199) (lf 221199)) (node (lf 7315628107) (lf 891787497707962376) (lf 7315628107) (lf 7315628107)) (node (lf 16040943787) (lf 1044936275599491120) (lf 16040943787) (lf 16040943787)) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 1138823) (lf 1138823)) (node (lf 794657) (lf 9298059828740921819182) (lf 794657) (lf 794657)) (node (lf 8781650092016033906830) (lf 8707628889501600137224) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 15570108464) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 1342104577880973322) (lf 74773166424072) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 12618104422856248672278) (lf 7453232280287582666764) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135041812513980628) (lf 134155988795496) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10805715085) (lf 8043681221830785957916) (lf 10805715085) (lf 10805715085)) (node (lf 136901614297257) (lf 1004413778718703654) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135030266232471708) (lf 8707745989688981749780) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 139105067180253)) (node (node (lf 14698127515) (lf 131953073193006) (lf 14698127515) (lf 14698127515)) (node (lf 127008023109831) (lf 1099000918718709842) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 1099005860212703268) (lf 66528037642343) (lf 66528037642343)) (lf 3408153))) (node (node (node (lf 10000343173) (lf 3342675) (lf 10000343173) (lf 10000343173)) (node (lf 56628003266567) (lf 138551887888456) (lf 56628003266567) (lf 56628003266567)) (node (lf 131956429357200) (lf 101164197019656) (lf 131956429357200) (lf 131956429357200)) (node (lf 62129856913457) (lf 115461069619256) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155085) (lf 95667175669776) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 666609717040283660) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 1098955282677366796) (lf 121510733439179) (lf 121510733439179)) (lf 16577781943)) (node (node (lf 14161240211) (lf 109962437656616) (lf 14161240211) (lf 14161240211)) (node (lf 846779546229620890) (lf 122610311200816) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101304993) (lf 9003001981259928535060) (lf 15101304993) (lf 15101304993)) (lf 1007735)) (node (node (lf 85837127537679366701088780) (lf 116560447045686) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15638012103) (lf 5460866824533992112136) (lf 15638012103) (lf 15638012103)) (node (lf 128108608430249) (lf 8560172046994641551398) (lf 128108608430249) (lf 128108608430249)) (lf 3195173))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (node (lf 1384489) (lf 8043708267617806041160) (lf 1384489) (lf 1384489)) (node (lf 981902380739747986) (lf 8707773004689676255240) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8255332435) (lf 127556503011396) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140973575) (lf 116557896908816) (lf 1140973575) (lf 1140973575)) (node (lf 1466419) (lf 1004393986301149204) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 8560199054298754662412) (lf 68725987057755) (lf 68725987057755)) (lf 136905708437736)) (node (node (lf 1237015) (lf 119858042454056) (lf 1237015) (lf 1237015)) (node (lf 12617973920) (lf 1004418178778546244) (lf 12617973920) (lf 12617973920)) (node (lf 7047258181) (lf 393252) (lf 7047258181) (lf 7047258181)) (lf 8658034801)) (node (node (lf 121506572181645) (lf 116562057658446) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829979607051) (lf 7453151213295266594824) (lf 58829979607051) (lf 58829979607051)) (node (lf 9150666052578913616040) (lf 111062083518506) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359023))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 9150666041026793046100) (lf 57727112224777) (lf 57727112224777)) (node (lf 134705007206611) (lf 7748299120674179547148) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867093) (lf 127556905664586) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7600842263877932630150) (lf 8264898035527627112476) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 14965669924) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369885) (lf 747678905225494548) (lf 8389369885) (lf 8389369885)) (lf 16846315707)) (node (node (lf 2214764553) (lf 8855392010868080934952) (lf 2214764553) (lf 2214764553)) (node (lf 1026937276696404100) (lf 945866978798223434) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7047274567) (lf 1098986069003108388) (lf 7047274567) (lf 7047274567)) (lf 3178761)) (node (node (lf 1319067) (lf 123159932829786) (lf 1319067) (lf 1319067)) (node (lf 6241689613) (lf 1044909887320260616) (lf 6241689613) (lf 6241689613)) (node (lf 9224444023324234301610) (lf 13153894448) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 15100813469) (lf 109963377180726) (lf 15100813469) (lf 15100813469)) (node (lf 16175079631) (lf 882780298319101960) (lf 16175079631) (lf 16175079631)) (node (lf 7449731119) (lf 1062970465587003440) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033385995) (lf 3539325) (lf 5033385995) (lf 5033385995)) (node (lf 129204361715851) (lf 1004410478170505224) (lf 129204361715851) (lf 129204361715851)) (node (lf 135804116164759) (lf 93467883945996) (lf 135804116164759) (lf 135804116164759)) (lf 8121147479)) (node (node (lf 1812111379) (lf 8265096193911231774748) (lf 1812111379) (lf 1812111379)) (node (lf 33539064487979) (lf 1062972118746890278) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 111060607123476) (lf 778327) (lf 778327)) (lf 139104664527037)) (node (node (lf 14698111115) (lf 1523770) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575462789254) (lf 15570108511) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642313) (lf 882796790993518630) (lf 66528037642313) (lf 66528037642313)) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3473751) (lf 13221666949) (lf 13221666949)) (node (lf 96218610196615) (lf 117661971955796) (lf 96218610196615) (lf 96218610196615)) (node (lf 63227757748243) (lf 7453367386077380771848) (lf 63227757748243) (lf 63227757748243)) (node (lf 13577312605488510992432) (lf 134152767569976) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1946296333) (lf 109960827043856) (lf 1946296333) (lf 1946296333)) (node (lf 96218677297294) (lf 1004410478438940684) (lf 96218677297294) (lf 96218677297294)) (node (lf 121510733373595) (lf 7305793435686459179020) (lf 121510733373595) (lf 121510733373595)) (lf 66528440393833)) (node (node (lf 1946329107) (lf 119858042454056) (lf 1946329107) (lf 1946329107)) (node (lf 1126002723126591642) (lf 14966734898) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942187) (lf 882796790993436708) (lf 942187) (lf 942187)) (lf 974943)) (node (node (lf 85837127663781805736230924) (lf 138550679928886) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13490495625) (lf 7231754255613330292744) (lf 13490495625) (lf 13490495625)) (node (lf 136904835899593) (lf 8117477210822571278374) (lf 136904835899593) (lf 136904835899593)) (lf 3326245))) (node (node (node (lf 13355901063) (lf 3195235) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241189) (lf 8043744296414825070664) (lf 57727112241189) (lf 57727112241189)) (node (lf 1744981) (lf 127552476479496) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 8707854102468317904964) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239495) (lf 7822320286348798918672) (lf 3154239495) (lf 3154239495)) (node (lf 133603213598867) (lf 882786897200971796) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398294557) (lf 120955675049996) (lf 51133398294557) (lf 51133398294557)) (lf 136905574121656)) (node (node (lf 712727) (lf 7379517376979811090472) (lf 712727) (lf 712727)) (node (lf 1507488) (lf 1004423676336767044) (lf 1507488) (lf 1507488)) (node (lf 7315693605) (lf 134148203610148) (lf 7315693605) (lf 7315693605)) (lf 3187075)) (node (node (lf 8117288054694580748428) (lf 131955220676686) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128657491869899) (lf 8707529810309797806088) (lf 128657491869899) (lf 128657491869899)) (node (lf 7315742763) (lf 8707908131370195288106) (lf 7315742763) (lf 7315742763)) (lf 3309873))) (node (node (node (lf 92918464454789) (lf 3277173) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999369) (lf 8855446079352376918102) (lf 57728185999369) (lf 57728185999369)) (node (lf 134704470319253) (lf 8707529812508821061644) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936103172250566740) (lf 8707854105766852788298) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 26939175837705) (lf 109961632350236) (lf 26939175837705) (lf 26939175837705)) (node (lf 135801968418983) (lf 111057050353700) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766869) (lf 9932505108) (lf 139103053766869) (lf 139103053766869)) (lf 9298289549712696230074)) (node (node (lf 1261038684136980500) (lf 9298140890235679752232) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 56630151028807) (lf 990902975072010314) (lf 56630151028807) (lf 56630151028807)) (node (lf 6912794663) (lf 990902974870536228) (lf 6912794663) (lf 6912794663)) (lf 3178765)) (node (node (lf 1269911) (lf 131956428636256) (lf 1269911) (lf 1269911)) (node (lf 1495254456089526284) (lf 7231871349203642138632) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 8389533805) (lf 1098986069003108400) (lf 8389533805) (lf 8389533805)) (lf 3260741)))) (node (node (node (node (lf 4630585349) (lf 3457359) (lf 4630585349) (lf 4630585349)) (node (lf 160531382312964) (lf 138550679928886) (lf 160531382312964) (lf 160531382312964)) (node (lf 15101141137) (lf 9127198728) (lf 15101141137) (lf 15101141137)) (node (lf 16175194287) (lf 1099008059235991600) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (node (lf 128655344099466) (lf 9127583752) (lf 128655344099466) (lf 128655344099466)) (node (lf 1108007568553951382) (lf 828739301008605196) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 7986667575)) (node (node (lf 5570453523) (lf 8855401011470265925660) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648939) (lf 11409285162) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 8117513229723985657876) (lf 1827031) (lf 1827031)) (lf 1139548161054703804)) (node (node (lf 15944730714125) (lf 1753174) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 15839518828) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820872) (lf 990883183661023270) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3473693))) (node (node (node (lf 2617319431) (lf 3440987) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 138552693194836) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512453668838203410) (lf 8707745983091911983112) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 132507192107241) (lf 8560181070686570725444) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 702640716170477700) (lf 119856431841296) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941189333009) (lf 9396019212) (lf 26941189333009) (lf 26941189333009)) (node (lf 138003407790235) (lf 8560172032700990390284) (lf 138003407790235) (lf 138003407790235)) (lf 13872528070710259515448)) (node (node (lf 117108525670547) (lf 138549740404776) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980091067) (lf 12348809272) (lf 16980091067) (lf 16980091067)) (node (lf 1990885) (lf 1044926379994693668) (lf 1990885) (lf 1990885)) (lf 2056415)) (node (node (lf 121506572230797) (lf 113263120072776) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663051) (lf 8559919828922833928200) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 129753513033766) (lf 136905372803241) (lf 136905372803241)) (lf 3309863))) (node (node (node (lf 1140924423) (lf 3178857) (lf 1140924423) (lf 1140924423)) (node (lf 31338833174537) (lf 8855392031758801862734) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327135158341) (lf 8707854069482969071624) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 111063962566726) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 8855401004873196158992) (lf 9731956871) (lf 9731956871)) (node (lf 133053390676114) (lf 945837291984273428) (lf 133053390676114) (lf 133053390676114)) (node (lf 6510321749) (lf 8560280119092047478796) (lf 6510321749) (lf 6510321749)) (lf 8389615707)) (node (node (lf 14429642899) (lf 8043681228427855724584) (lf 14429642899) (lf 14429642899)) (node (lf 11953940565910847266820) (lf 1099000917779185732) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15906709733) (lf 12348489764) (lf 15906709733) (lf 15906709733)) (lf 3293443)) (node (node (lf 270359) (lf 123159530176596) (lf 270359) (lf 270359)) (node (lf 1053962173398212746) (lf 801715503818375176) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16846266603) (lf 882806686598234160) (lf 16846266603) (lf 16846266603)) (lf 3359031))) (node (node (node (lf 756683911430455428) (lf 3375481) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447402121) (lf 9298167939321234718810) (lf 128104447402121) (lf 128104447402121)) (node (lf 134704470204565) (lf 909804095509135372) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028069) (lf 129756465823826) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035244958226898321416) (lf 138548935098396) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1107986675685179542) (lf 1826852) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123709890928797) (lf 1098959680723877908) (lf 123709890928797) (lf 123709890928797)) (lf 114852675792889672658419804)) (node (node (lf 1269787) (lf 1425454) (lf 1269787) (lf 1269787)) (node (lf 56630687883271) (lf 1062972121162809418) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638257831) (lf 14093533220) (lf 15638257831) (lf 15638257831)) (lf 3440913)) (node (node (lf 1826967) (lf 138554572243056) (lf 1826967) (lf 1826967)) (node (lf 12322920488879339945998) (lf 8560036922513145774088) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135039063399416036) (lf 13556596784) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211591))))) (node (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 2214830097) (lf 119858445107246) (lf 2214830097) (lf 2214830097)) (node (lf 16040714439) (lf 93467615510536) (lf 16040714439) (lf 16040714439)) (node (lf 138554573168868) (lf 14093533232) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 900812294115631236) (lf 3219847) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1044936279962468488) (lf 74773166325768) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 9003002017000365523092) (lf 1098955282677268492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135043461982863588) (lf 129757136912476) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956873) (lf 123155772080156) (lf 9731956873) (lf 9731956873)) (node (lf 8120639529) (lf 122606686961702) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344028) (lf 107762072190996) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 139105067245805)) (node (node (lf 10537361555) (lf 116559910174766) (lf 10537361555) (lf 10537361555)) (node (lf 12027736550504854511622) (lf 1044950569250971730) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15503777959) (lf 1062970465587003428) (lf 15503777959) (lf 15503777959)) (lf 3293461))) (node (node (node (lf 4630683653) (lf 3227987) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 119860189937736) (lf 1368103) (lf 1368103)) (node (lf 131955221397648) (lf 7231925392399170682888) (lf 131955221397648) (lf 131955221397648)) (node (lf 16040714415) (lf 107764488110136) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 92368640737296) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 1062924286098661384) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 67626072629275) (lf 990868890009862156) (lf 67626072629275) (lf 67626072629275)) (lf 16577880279)) (node (node (lf 12013723795) (lf 1376296) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393243) (lf 122608700391472) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084341976450695200) (lf 129752305074196) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1056887)) (node (node (lf 51131384569877) (lf 2064508) (lf 51131384569877) (lf 51131384569877)) (node (lf 1477237857281671176) (lf 1099000919389798492) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 132506789404841) (lf 8560118003799113007142) (lf 132506789404841) (lf 132506789404841)) (lf 3490079))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 1035923583082487942) (lf 138553498501216) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120410819158163) (lf 111059801817096) (lf 120410819158163) (lf 120410819158163)) (node (lf 1990771) (lf 8117513256112264724548) (lf 1990771) (lf 1990771))) (node (node (lf 85771571798148) (lf 100065222246416) (lf 85771571798148) (lf 85771571798148)) (node (lf 1369155862660497448) (lf 1062972117002059788) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 9224371956382669815962) (lf 8707754992490189996044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 136905775554745)) (node (node (lf 116558232961156) (lf 113260972589096) (lf 116558232961156) (lf 116558232961156)) (node (lf 516151) (lf 1004411581708681284) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 103358119936036) (lf 1876069) (lf 1876069)) (lf 8658067577)) (node (node (lf 121506840682637) (lf 131954818023496) (lf 121506840682637) (lf 121506840682637)) (node (lf 6107521035) (lf 666607514862911496) (lf 6107521035) (lf 6107521035)) (node (lf 8855486620552901755048) (lf 107763548586026) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244331))) (node (node (node (lf 4899086345) (lf 3285391) (lf 4899086345) (lf 4899086345)) (node (lf 57727649128485) (lf 8265105231896812109908) (lf 57727649128485) (lf 57727649128485)) (node (lf 64327672045589) (lf 666609713886167052) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 129755660517446) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 7379454319987958022172) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 1062972117538930708) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 882786895388770324) (lf 68725987057693) (lf 68725987057693)) (lf 16980599003)) (node (node (lf 1543675913) (lf 7822347321140702724136) (lf 1543675913) (lf 1543675913)) (node (lf 125358554284229) (lf 1004423676470984774) (lf 125358554284229) (lf 125358554284229)) (node (lf 16443547845) (lf 990899676335603748) (lf 16443547845) (lf 16443547845)) (lf 3383707)) (node (node (lf 188431) (lf 131955757547606) (lf 188431) (lf 188431)) (node (lf 6241738765) (lf 909801896485879816) (lf 6241738765) (lf 6241738765)) (node (lf 16846250187) (lf 12616958000) (lf 16846250187) (lf 16846250187)) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (node (lf 6509830161) (lf 8265069182209072152622) (lf 6509830161) (lf 6509830161)) (node (lf 15101190345) (lf 801715503818473480) (lf 15101190345) (lf 15101190345)) (node (lf 7584211023) (lf 15838576688) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 3441021) (lf 5033271307) (lf 5033271307)) (node (lf 1342130966160039946) (lf 122604673695752) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 12618104422856248573974) (lf 91268860657676) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135043461982748884) (lf 134156257230956) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10805715081) (lf 8265042150715703230492) (lf 10805715081) (lf 10805715081)) (node (lf 16711622825) (lf 11140849702) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 9002893894868871446548) (lf 1826911) (lf 1826911)) (lf 139105067180221)) (node (node (lf 12550627475) (lf 136351119769646) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575865450695) (lf 14764728412) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 66527500755017) (lf 1099008059235991588) (lf 66527500755017) (lf 66527500755017)) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794660253702) (lf 116562057658446) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1728595) (lf 8560117987306438590472) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 120958627840056) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1140957195) (lf 1179664) (lf 1140957195) (lf 1140957195)) (node (lf 131403384971431) (lf 76972189581324) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139091) (lf 8707664920497642422284) (lf 138003542139091) (lf 138003542139091)) (lf 16577650871)) (node (node (lf 14161436819) (lf 113260972589096) (lf 14161436819) (lf 14161436819)) (node (lf 1126003273486450858) (lf 127550328922160) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123709958095008) (lf 9003074038853966594068) (lf 123709958095008) (lf 123709958095008)) (lf 1007727)) (node (node (lf 85837127663781805736280084) (lf 117659958689846) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13490512009) (lf 630578717038575624) (lf 13490512009) (lf 13490512009)) (node (lf 136905372803301) (lf 8707745999584586399782) (lf 136905372803301) (lf 136905372803301)) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663461) (lf 8265069196502723313736) (lf 26940786663461) (lf 26940786663461)) (node (lf 1089988771796639890) (lf 115457848393736) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8255332403) (lf 129755526299716) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154255887) (lf 119856431841296) (lf 3154255887) (lf 3154255887)) (node (lf 1378164161762451474) (lf 81370236190740) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 53332555816989) (lf 8707773006888699510796) (lf 53332555816989) (lf 53332555816989)) (lf 1121531563521933496)) (node (node (lf 188435) (lf 123156577386536) (lf 188435) (lf 188435)) (node (lf 1540280) (lf 13154115652) (lf 1540280) (lf 1540280)) (node (lf 7047258149) (lf 120952453464100) (lf 7047258149) (lf 7047258149)) (lf 8658034785)) (node (node (lf 121508719730837) (lf 117661569302606) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175328519692063694858) (lf 81372987424776) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1925227) (lf 127554758180906) (lf 1925227) (lf 1925227)) (lf 3178801))) (node (node (node (lf 92918464454791) (lf 3506545) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061833) (lf 8265123247394833252438) (lf 31339370061833) (lf 31339370061833)) (node (lf 121510330785941) (lf 81373255860236) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936103172250681428) (lf 129755928952906) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1187857) (lf 9297915703657241051164) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 103360468844580) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890978005) (lf 846758097833033748) (lf 123709890978005) (lf 123709890978005)) (lf 16846250203)) (node (node (lf 3825377289) (lf 9150539916047970631720) (lf 3825377289) (lf 3825377289)) (node (lf 125358554259588) (lf 1004418179181199434) (lf 125358554259588) (lf 125358554259588)) (node (lf 7047274535) (lf 13288128548) (lf 7047274535) (lf 7047274535)) (lf 3211529)) (node (node (lf 1319063) (lf 131956025983066) (lf 1319063) (lf 1319063)) (node (lf 7315431437) (lf 1062924286098178056) (lf 7315431437) (lf 7315431437)) (node (lf 1941613) (lf 990899676335603760) (lf 1941613) (lf 1941613)) (lf 3178821)))) (node (node (node (node (lf 872488965) (lf 3359055) (lf 872488965) (lf 872488965)) (node (lf 1319057) (lf 116560447045686) (lf 1319057) (lf 1319057)) (node (lf 15101190289) (lf 891787497708060680) (lf 15101190289) (lf 15101190289)) (node (lf 16175194347) (lf 1098999263142838320) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 3359103) (lf 5033517067) (lf 5033517067)) (node (lf 102266259726474) (lf 891787499385962504) (lf 102266259726474) (lf 102266259726474)) (node (lf 135804116066455) (lf 8117333081340843999244) (lf 135804116066455) (lf 135804116066455)) (lf 8121147447)) (node (node (lf 3422724115) (lf 9298113862040845713436) (lf 3422724115) (lf 3422724115)) (node (lf 32439015923739) (lf 122606955397162) (lf 32439015923739) (lf 32439015923739)) (node (lf 778319) (lf 8117477200926966628372) (lf 778319) (lf 778319)) (lf 139104664395965)) (node (node (lf 14698373275) (lf 1638472) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575865442438) (lf 15571083368) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66528037642281) (lf 891803990382477350) (lf 66528037642281) (lf 66528037642281)) (lf 3375389))) (node (node (node (lf 882786900221427845) (lf 3539287) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 127005338443943) (lf 119860995244116) (lf 127005338443943) (lf 127005338443943)) (node (lf 12470512453668972429395) (lf 107761266884616) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 13577380161132323242032) (lf 107764756545596) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 9887580933094851559428) (lf 113259361976336) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130853629149350) (lf 891789698409218060) (lf 130853629149350) (lf 130853629149350)) (node (lf 138003407855819) (lf 7453367388276404027404) (lf 138003407855819) (lf 138003407855819)) (lf 70926621122665)) (node (node (lf 5704425491) (lf 123156577386536) (lf 5704425491) (lf 5704425491)) (node (lf 1548349) (lf 1062972119552196658) (lf 1548349) (lf 1548349)) (node (lf 1594336947366314084) (lf 909818389160312868) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 115457138689183988937637950)) (node (node (lf 86322065875085) (lf 109963645616186) (lf 86322065875085) (lf 86322065875085)) (node (lf 128106595131529) (lf 7453115184498247565320) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899561) (lf 8560199068592405823526) (lf 136904835899561) (lf 136904835899561)) (lf 3162407))) (node (node (node (lf 13356032135) (lf 3228003) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061863) (lf 8265105225299742343240) (lf 31339370061863) (lf 31339370061863)) (node (lf 51132995625029) (lf 129751499767816) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 9003002007648207601732) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723143) (lf 7896134284241535614992) (lf 5301723143) (lf 5301723143)) (node (lf 102266796662930) (lf 891794096455729172) (lf 102266796662930) (lf 102266796662930)) (node (lf 8389369947) (lf 127552744914956) (lf 8389369947) (lf 8389369947)) (lf 2056315)) (node (node (lf 5838659591) (lf 7822257249148155150376) (lf 5838659591) (lf 5838659591)) (node (lf 1613893) (lf 1044942872669577284) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 11945787428) (lf 7852564549) (lf 7852564549)) (lf 3219847)) (node (node (lf 8117414155484147122316) (lf 136353267253326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 119860593516682) (lf 747672307484622856) (lf 119860593516682) (lf 119860593516682)) (node (lf 8255266891) (lf 882803388063301680) (lf 8255266891) (lf 8255266891)) (lf 3162419))) (node (node (node (lf 110510650499205) (lf 3309941) (lf 110510650499205) (lf 110510650499205)) (node (lf 89464347826474012186542088) (lf 9298167937122211463254) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 134705007206597) (lf 747674506507878412) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028083) (lf 8707908148962381332554) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 26940249612301) (lf 113260167282716) (lf 26940249612301) (lf 26940249612301)) (node (lf 135801968320663) (lf 122609103093796) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733455517) (lf 990873288056373268) (lf 121510733455517) (lf 121510733455517)) (lf 2072701)) (node (node (lf 1261038683465875464) (lf 8855446054063609479208) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 43435608825863) (lf 1004423676739420234) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040927463) (lf 1044946171204288548) (lf 16040927463) (lf 16040927463)) (lf 3293453)) (node (node (lf 1269903) (lf 136354475212896) (lf 1269903) (lf 1269903)) (node (lf 1495254456089477132) (lf 7453232278088559411208) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 13429788193594314408036) (lf 13288128560) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293509)))) (node (node (node (node (lf 1409392645) (lf 3490127) (lf 1409392645) (lf 1409392645)) (node (lf 160535408869413) (lf 119859250413626) (lf 160535408869413) (lf 160535408869413)) (node (lf 16174882961) (lf 990866690986606600) (lf 16174882961) (lf 16174882961)) (node (lf 16040943823) (lf 101167015591986) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 1053944579064422538) (lf 14966390792) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1108007568553853078) (lf 846753699786522636) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16712130803)) (node (node (lf 10134659219) (lf 9298122869240100470812) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648923) (lf 14966669354) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 8707809040083765051412) (lf 1827023) (lf 1827023)) (lf 1139548161054572732)) (node (node (lf 33537051025421) (lf 1785946) (lf 33537051025421) (lf 33537051025421)) (node (lf 57729259986953) (lf 16375513183) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807456308923179341512744) (lf 1044926379994775590) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522845))) (node (node (node (lf 4764803079) (lf 3490139) (lf 4764803079) (lf 4764803079)) (node (lf 127005875364007) (lf 131955757547606) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512453668972421138) (lf 9002893888271801679880) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16175194349) (lf 111063828348996) (lf 16175194349) (lf 16175194349))) (node (node (lf 702640716170477700) (lf 123154966773776) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695688745) (lf 14966423564) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956933029675210) (lf 8707745985290935238668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 13872496543863466164280)) (node (node (lf 117108525670533) (lf 95668786282536) (lf 117108525670533) (lf 117108525670533)) (node (lf 139100906021021) (lf 14966784056) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 1098969576328445988) (lf 1925351) (lf 1925351)) (lf 2023663)) (node (node (lf 121508719730843) (lf 116561655005256) (lf 121508719730843) (lf 121508719730843)) (node (lf 6107553867) (lf 8707493781512778776584) (lf 6107553867) (lf 6107553867)) (node (lf 132506789159081) (lf 134151559610406) (lf 132506789159081) (lf 132506789159081)) (lf 3326247))) (node (node (node (lf 22541129293831) (lf 3211625) (lf 22541129293831) (lf 22541129293831)) (node (lf 57728185999399) (lf 8043744299713359953998) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734814781461) (lf 9003001974662858768392) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 8707773038774536716358) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745239183) (lf 9298122862643030704144) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376620322962) (lf 9932890132) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 68725987057749) (lf 8707854071681992327180) (lf 68725987057749) (lf 68725987057749)) (lf 8389615675)) (node (node (lf 12282159239) (lf 8265042157312772997160) (lf 12282159239) (lf 12282159239)) (node (lf 125908377215173) (lf 1004413780866187334) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 1044936275599491108) (lf 16443580645) (lf 16443580645)) (lf 3318163)) (node (node (lf 270351) (lf 131955623329876) (lf 270351) (lf 270351)) (node (lf 6241738821) (lf 828737101985251336) (lf 6241738821) (lf 6241738821)) (node (lf 15906726091) (lf 891813885987192880) (lf 15906726091) (lf 15906726091)) (lf 3424567))) (node (node (node (lf 900799099506311300) (lf 3424633) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 128105521160329) (lf 1826879) (lf 128105521160329) (lf 128105521160329)) (node (lf 1098999269653364932) (lf 9395535884) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028053) (lf 134154512400466) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10035244966473436872716) (lf 109961632350236) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1107986125593821334) (lf 120952655151140) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103322218653) (lf 101165002326036) (lf 139103322218653) (lf 139103322218653)) (lf 114852675792889672658288700)) (node (node (lf 1946378251) (lf 100067235512366) (lf 1946378251) (lf 1946378251)) (node (lf 12027736550504854519879) (lf 14093639762) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16040911047) (lf 14764703780) (lf 16040911047) (lf 16040911047)) (lf 3457297)) (node (node (lf 1826959) (lf 138555109113976) (lf 1826959) (lf 1826959)) (node (lf 12322920488879339913230) (lf 8707610875103090622472) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135039063399416036) (lf 990902974870536240) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p32663 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe541b484451df53cae2a3853b1e2f3c5c1ed42c99aba3bdc67f80250a8e088c3d687570fa23ad4713802f1e563c6c71a80011aba3ad471385651c6632c477b8cff004a151c11187b10eb61e143d687570fa21eac3aa87d7005e004c6f1862f022614ec14e829b06260a8416882c91c3e04bc71680b51dfd3cae2b28e330a76030414d8de301de0a8431782c89def000478d8e351aba3ad4713802f0026044c2b28e330a8e14ec0918e1f0c963cac10f87ab0f5a1d543ab87d70fa20b441898ef71b8a0a7c150802f1bc618bc16480ef076a01fa77bcd5d1e3638d40008eb51c4e00bc00981231c3e192c08985470aca38cc795821f0f561d540928e2d1dee214c22a85d50a6e15b471483ab06d13cae7948d5c9def1eac3d887550eb6208c43a843d0ce63cc425186f70df238947178479039e142a75acf1b1c6a14ec75a87ab0eaa208c795802b005a32c467f83e307da11a47158e2f1dee0f6a795ceb50f661d7c3fb8d5d0052000478d8e350a8e14e4009810919fe11a41ae8399073638a403f839302161004785ccb11d870f8c715410982261ecc3af87f70f561d544118f1b1c6a151c09181251c3e38b4325845d08760d7424581089d6b3cac6ae41098a720e641cd83951c5100067978eb71c660004712853b167e35740108cb11d6a3714084829c9d6b3cbc6ae804b1b4a095475b8e33009a38a42b680391bc60a8c75a8ec29d6f15946ae80291c4d000601c804b1b4a0134714856d001e3cbc7858dc51aba17540008f1b1c6a151c29e8255043e1eac3aa87b70f861f5c11882911d6e0b8418982df1c3d3c2e797804b1b4a151c6ae82550052389c2b28e331e16087a797cf2f1e663572084c049008e001c0848f3b864608023f9c7f31e7321ec4324109838a042405e4f3783760802799c04b1b4a151c7994f358a8e3574799c25504453cbe6ae8039009a38a43d587550f6e012c6d2856d04aa08bc7978dc50546378a797c04d1c5215b40258da50f561d543db803904aa08bc150853b05353c2e29d804d1c5215b40258da50f561d543db803904aa08bc150829f04620b844298049008e3c6c2c58547167e3c2c1cc8f2f0a6e174c71583db032e0804087828301093cc637d86729e5f003c71a853d0c963cb616d8e1e9e171eb43ab885f009a38a42b68f0b0b3d3cae01485471e553c6e7968d5d0ace389c01485631c66151c78d8f2a9e5b159c71385631e4e38ca795c2211e53099c6f14f2787c20fbc790ce2b013e32c278dc7ab0eaa1fec2b38e270abe38c429d8f1b19fe3c841f083eb07de38ac7178cb1039a00c405f810b185a0f64792c3f9080238a42b68f23807e0e0a790c5671c4e157c7188539167e0e641cd83a11c5230b40268393005a10240098ecf021e01fa78dc7b30ebe1fdc2b38e271e363c7e1f08e2a8f1b00ac3c64f1b8ace389c29d8f1f1e360f6a78fcd5d0ace389c014855f1c62151c29c835d07320e6c1d08e29185a100478ec04d07253c6e22f84651e313c5e78b846708c23c6671784ad1c593c5e41488751dee19cc37c8e2e9e2b1abc0b182fa9e2738b4788c4ad08a13c3e61680f51bc53c361cd8e291e1310041c94ef39aba2cee01082248ecb35743b28cff0aca38cc004836908f20f9471747658aca38cc2e985671c6a151c044800916762cf40128f09196202746e2836908aa3bf43d587b10eaa1d6c3a987c30f0a21d414883e51c5e11ac7798e2d0302192408c86730df61d92785c62f1bc53c262b28f0787d238ca782c00d001201fa406c80d110a1eaa781c00906d53c0600680090f1b042c03f47678a7a0dba3b2c13b000a08140a881b10f2e1e643b387650f421e340f5803b02f13bfe230811902753bf62ac82249df71abc0b1849c9df308240f585270f4222644224ef7894612b471686491deb046421e4ef388aa11ac71681191de30894777c13b0f623bb643387848f47008422a8b3b167a06940d0819d1c5e11dc2358e351c5a192408c82250f561ec43aa875b0ea61f0c4118875000a0a3c21e867302a2035436e84ab03d620ec44687a29dd71b143a24ee980660daa773c1550d2a3b960bc8ee38d823b863c9884f11053b7e0f881ef05761cfc17e4edd8c3a0aea0a5c34702a61a5c17386c10fba226443e41458dce130a043c14b00160512042c087000e021276dc57d04f63b661778ed780a6092276acecf02813b4e2f580a907b13b46378832e9d9f048408f82009d9b125c3584ec79d8e1eda3dfc51f0c4e10323b1c7630f7d200e42188029d9722144064ec98eaa1fea75bc0031d6d3b1e442885c902b21b440a4ec5910a1f0a761c0011d8317541474ebf87ca37ba75ec75b10513aee2b683829d731d5c42f4eb38ac23aca75bc3150c960b423fec7570ff93ad63e2822e8f73221c3dc4eb387660daa758c55f0ac235b2757c56708fa0dba3e2c7b9110e1f12756cc7b0ac2320a755c8850f6d1f663ec87c790f61f1a754c84b0eff21b43bf460782ba058400946038c0e14ec3014ea782be056c0094ea580ae0922751c33b1d43084c1a9468f82460b6a344c68f0a7a1a2274fc1230cb20b6a74ec189031a0f6a74dc39b0742310a74cc04f00a6080274bc03306dd3a560188148975b3a545d68017003631925d6ce95178600845d64e958032007c0128bae9d273a4c66c83ed1d0d3a4e1f783eb19a9) (ReplayFast.packedGroup 6 0x3e062be82449eff033c1544f7d8bd602a414e434d84260d327bdc08d05193de615b8f778c4a18842a24f75811a0a4271dc3bb080e0e5a66fccdf1c9a0e7c71d4cdf87420e747324ccb996205bc6374cb7996e332c65d83e119bd332e65b8ccb07be32fa7b9c3a10a9a0d72665c3e5196f333c66583eb196d3dc639c86d29cab0f9c1f18e549edf025c1484f6d8d12195c24047f790861fda3c3c8430f0d20a62ac88291046219c44287b110e6088c18386709ed7158c38a86869ed31fe43c4c7eb0f113d9e29f85410de93d9629d853d0de93a962c38ea49ec715742be8f2a9ec3086c1a84f5f84360d4a153c61106920b0406782a69ebb0d041a945298a221d442944f5b842e0d4a7acc551003608927abc5550baa023459d828f1eab3b143d54f538fae1e0a7a8cf2b0e893d3e28f851d072d3d3636487449e97025c14747d7910a1f5a7a4cf490ab2155472d4f499ad615446b64f4784ca096469a4f459a92094c6ca4f43825e114a172c34705c90d7e1af87f09e83014407583969e7f027c1eb4f3d831a06241eb4f358a3a181c009818704011f3644c87cc9e67144429481ad1e5f211c796c88d0f313cae3728f298dc61512063c5e30c51030e0618009018d3c9e04f83d89e4b0c2c1aa4f218bce0f5437585449e37157c36585c49e2f060c2554f0d8c220afc31c4ef3813e0f6a712c55d1c3f177c300484d909e21324b1c6e1030a0c62432c6f10c2e1d1242fc51909fa14ba3fdc51b0de61d123dbc03506d51e162d486cc8edf086c1aa475f8cc604bc16d41d981be085c08841d783ae07b40ec475b88d2045c09d47598a9e088a3abc57500860e123aac2531e31163e03687ad06bf221c3b7410982160ee404040018a8e000471885611aba389c014810904490b26018814082131ecc3af87f70592042471242c98f621d6c43a80011c62157c71a85611c4e157471985470a760f8479383eb1c5638bc70f83db1e6212b43248e2c8213000471885611c4e157471983ef19620f841f58e2b1c5e074479380011c621584713855d1c660fbc6588109185a00ac08580be8213000471885611c4e3574014855f1c6a14ec3c2839d1de500062a38001185a3c346ae826d021236941648e2712c61d543db822307421eb43ab876f10be3c5a164c5651c66000461681091b4a00f42b78d5d04da3c6c78682c91c5638d42a3853d04421eac3aa87b710a608c479482e10c963cac7964109800230b46ae826d1e1a151c08485651c6608843d7875910ca1eac3aa8853059238ac2e9858b1e361b5471a8de3051218bc49d85f70cda19a44988f2906be163c49641438336128c37b850a821300046168d5d04da3c342a38223000230b471383a11e363c341648e2b1c6a151c3d9875f0fee0d741f183df08aa11a43fd8cb11c5e33fc02b8031039a04240a147fb800230b471383a11aba09b478685471c5200fc4b187550ff603bc78cc06d0ede1d5c75dc7ad0445258e3d582228ff700046168e29007e15b42c583bb1c4e0e8478d85691aba09b436a8f0d059238ac71a85470ff6214c75d83f9084e17ec144896512c60f0433485369e2f15bc130803d045e01b42cf82c11bc53c4e37487449e1b006c6ae4ef39c5210041ec42c98592000461685470a76357413683d91de6088a785c0ef01813bce3d587550ff63c94200839f1c513ade41788990f15387e234846308ba33fc7178e2d024a3bca3c2c5470a760d74231845d1e320f6a164c001185a3c6c71a85470022027c65880170592389c1d0878506ba3c347798e2e8f0b0004616809f1962005c2a387f70ebe1ecc6ae853584da0882164c001185a027c658801701523714008800d1e3638d42a385390aca3574719826d0baa08843d5875510a60fc471782c91c5a192429b856d1c520ea478442c98a7a11ac78840018002389c2b28d5d059238ca000c0010a6a3c3471745359e3638d43c286491c5a0004008853d0a6a38ac04f8ef3095a32c4229802309163c6c71a86491c5a12b429985470a760f541fc84011c520e6c1ae837f0f873b243f745359e3638d43c2864b1c3e14d400080890022151c29e83e3196202746e283e11c663adc6ae82250f561d543e182911def0c4c16e478580021e1471985651c4e3c347178ef71b8a02740548f0a9e1b0fb41ef8f209def151c3c28e331d6e35746f187a30f661d7c3fb85651c4e0004008800d1e3638d429c8ef71c563bcc1ae83991e193bde2a387851c663adc6ae8de30f461eac3aa88530aca389c000800d00120f8c2ec8cb10a6e042c2b68e29075e01fa779c53d08aa11747894eb58e32180a3d1c26704411e161648d5c8ecb14e41d78392859317bc0008f1b0b1615a416483b50ec90b260008e2b013e32c401080a91b8a17542c585ef1e3615a404480090a8e3bcc3d8875b0f0a0fc471783b506d2115423584791c5a33fc08c87a30275000678d8e350a8e14ec0008d5d1d6a389c2b2802f1c66004c77b8cff004a3cac1648da50ade3cd43d587b10eaa1d6c4298f171e53174c29b42c99e3638d40008d5d1d6a389c01780131e563ca41644f179e2e38aa795c6490c9638b40978e1e8593357477b8cff004a3c6c71a80010a8e088c3d5875510a61f0c3d8875b1d6a389c01780130aca38cc29c8b3f059237142ea8f2b1c56025c29b828f0ada0a84714824b0756)) (q (ReplayFast.packedGroup 6 0x42462208efa9fef03ac7fb508f80b6089c846c58b050d422e0198fc6a11300b47bf8012a10f3f2c7f45085805e0da2837c209027241bc7cf50838a76150c34550819066212283fc139035941f606880fea05f40bc1ae507b83e20d4a83cc82f108a14aa79ac0bb1e6941de02d8178a0eb061c0c48012a0e7054c0bc481990762062838c52b20df3f740bd506d8e721c82835cca719420f7c651506987c637ca833c6a70e8941961df90638c2a0ff2830c6ed0662197632e8744a0bf168482eceb90f59416e3d5864b0f51416682c83ed07ce37aa82ccdef07c637fa82bc44109861ce424e50558d5e1fea829c75320a31eac1124871819e1844438504f900e0e92826c4e70e963fa218dc1810dbe0c6a825c5e105312026404884aa09320cc247504780ce0402822cfff0c6d410e1078067208314ac81fcfdd02f140f60198368a077016c1138284a0730ad415d8621053940de38c9035843614ba819c181036240c679688470a4940be3da87f8a05b3aa4295502b8f9a1de2814c4f10a5d409e37083bf0955409606c83fea0471bcc2635021898e1314220850ca00f183c803501f806202fa16ac6ed031e0b5419a500d8bea1d2427681830dba0efc380900d0955407641c87968f3f1e7c44a479d8f3a03fa80dc04b048d40662be8246a02f15941b35015831a1312809c587072940460c184db201f1b74255500d9016224a394c715091118ee0cb86f3098918d631d87290c69402e06f82b889ff13fc7fe500981be3f5a803c0d107f93cbe0d88f2f1fd1401637384c4a007183c1b983fea00308642974fff9ff214aa7fec2150a5d3fee7f48ff9909a21ba3c0c78102013fde31382b89feb15841b3479d8efe1e727f9cebd0fe93fc6419848c9fdf21d442c4fed9fd21c047e5c875108d3ede7f38ea902011f2e3e587a69f631da44224fab84260d527bfc047009208027b9c75d0f493d2e2ae85c490e303fc31b87818f0221c27a3c00d00f93d162ab8fca9e670e2424f4f178dba20fa77ecd490aae355277cc4e71fd1395607182b49143019460e489f8c3a0ada44ec12f0cc60b723ccc2090f31226e2888ef891330824799475580361d5244bcfb51ca122367a38f448a4f1d3c293488b8ab23cc20a5c3050295221e28c8fb6910b146c7d848818a263eaa43dc3e91ca921b600e8f72909f0d247bf48438bb23d2a41fc5131e2d1fb60128efc8eb7009c3ad47858d421e12084c02b02111e8e2a787a285cf0d1c17342a986920aa2171c34705c50aae1a482aa8957144c25543fd8a2e0ff23d0c7ed0f411fa63f687e88fc71fb43f147958fda1e523c0c7ed0f0107ae42781ea903f213c40f480b909e20fa3f5c84f10151e4e4278792800b1fac00247b58fd61ed23b9c7eb0ee51f6e3f587da8ebb210c3ae477790861dda415c84310551d86436876090d721b4435481d90da2072404c86d101120ce4408832900f22044034875911a222a41dc88d1075204e44688128fcf22343f34855913221523b4c8990ed120e644c8838905f226441748179132205a3f2c8990fc91f7644c87dc90cf219c43a480f90f6203a3e9c87b0fa51f4644387d08f5322143d44753910a1d4a411c88510451cde44f873690b7228439b485991361cda42bc89d0e6d215644b87368a6f215c29b485390aa14da3d4c8530a6d1e9e42d85368f4b216429b41eb8f4e07aa3d0c7a903d51dae3d281ea8ed31e840f540458ed201123b0c76b008900163b080048ebb1d7400247538ea600127f5c03508f20dba18cc34506310c6e1a2831a8953144c254448d8a2a1232247c515091d0fee28b83fa87ff145c1ff4fe98a22149a291c5110a45149628885249f87146c7e141458a3605127f3c20f0a513dbe2ec8f6e9e87198c7a14fe58aaa2cea42fc21510bd1d96026876492c70d144b1476780661d9a206c51f081912fe28d84be89431474250449f8a3a127a24ec51d0939126628e84988937147424d452f8a3214ba263c51b098d130e28d84c28983146c26044c58a3613127aec2131eb93bee28e8efa9d6700cc7594eaf806a3aba7f1c55f0d0d3d4e08b82cf1ea604ea3ccc5110a4e211c4468799068a060477c81b1019202b40884fe1842e0d527efc1751fbb21243c7c8810f1d3f6e12182490b020ae27ecc12502913f5e30e82b89fab0ad407380df00f93f4e013835c9fa3157c2e28fcf8a821a1a3e0c8810f811f7e44087de9f9b18743224fcb8ce20d743fb88769f931e1c43b4fc78aca0dba7e2c5f90bf615127e1c19502893f06025805707753efe3a282b304013ef602b8587072d3eee07380e300253ee67978f9e9f6f13ec2974de999ee37a40d18ca69f6b3ed4230845d1a0d3ed668d84691c893ece06f8edc9c8f11847234fb1832a036c1004faf8e9e13847cf8fad841221440d7879f8fda1e7a7d5c1850dc210c42544fa98dd20cba295c5110a553e9e017836c9f4b15f42e44fa38c32185c2a24fa1909221fe440887e9f3f144410484e10a4d3e762be85c49d03012c016807c99a30f841f78cd09caf34b472b845f1d013e663318f989f371474355838b093d3e66097844e9f2f0eec20083969f2b17ac2a247cb8fd61f2a7c9c12508a13e467c48f8c9f1f003c03e4f8d809609227c5c51b0a3a112a7c4c5850b021d127c3c125089d3e1637483309f0721843b8c8430ee1) (ReplayFast.packedGroup 6 0x2f545e28ec50f52219c4458f571eea19cc33886130dbe1d1c34988590fce0c623e3c02f006a46ec3b0811d02322f223b0c4550ab2001c00a802f06c219242ef85eb044a1ec443386710ce61d1c2e787ab0f52208c29f843d0876144c24586dd072a1f1c603869b011a3d5c3a983490c26055c06a822d06fa1d8439b47c7981a3114046837d0ea514de29f85cf0f921f1c415875d0a6e10ec245837d072a2f9277bcef71ee9478e32185fd0a7e17742ed8f4d230547862bd8392a3bb477409d51df9dde3f928eec43d10461e0a5e5c3951795050e0a191daa2bb457421b51db805e00d45e751d98e3247520a1c14306c9475e0d18efe8287050c8dd4e718dce12fa0a1c0151ce2050c01781a518a547562f08604828700540a187eca39b178430041438ab21184324811902853bc60d18ef0a397177c1ec51bb805e2fa20a1c7ab0f661ec4411878710ce10f477f81430ce53bb614d853f048d39c677f8eed0f621fb21fcc5eb07b50d960178c5886c700cc0178035002a00242b3856506c60d942b0899b2396118462c8009002a472c2308cdb001200548e584611b0a002400a91cb07f2118474743f9801200548e584611d1a09b42a382210f563b24230853b1ce20f641fc8f23237539c61f48e70a39734945e78c6f239614ec2a38ce9239a34528e9c503031a14328e8c5030a1a473e0c684c6a39b0f6413682210f563b241fc8f23080234428e5c3e91a4d458e1369162a3930c7416e4f319df60b6a791c56d073e3c8a43bcf31034621dc3c38efea38f0e7c73351c585d209228e1c6e90e3908c62b78230a38315b41cf85a0a37f105c1c951bda34e08828ddd1b31cd146e617482daa36f20b48dac7b50fd9438635790e0a36714ec29c8401072646c600683d8a35f00a411247bb8fa61eea8d6c031029305248d5c011018946a61278220a34f1ee43d651a5895a3e4a8d1c0110181468608e86510879467e389919d8ac61a328cdc5df0c0944ee160822e8fb7158c89d409185a21f6c3d340418122010400251998a76150c34251978ec61fe28cac7530f05464e1d685c2a3230034060514f8056453a8c7c00b231b004405f51838aba460a798c4610c923cc28c5c06d1f06167a8c4c56d0b3d461e32b844ea30b072c062435f803a0d741af806ca307190c2e1518190061e923e5c5d90f963dba8bfc53f0c0945f629f85fca2f7150c2fe517982aa436c770cee102e945de315859ea2eb177c7935173895a112a8b8c5fd22df150c343516d800e003c0a3516ba05e088a8b4c5f10f51459e2f580a9053d4596317859ea2c7006c3ac516180160dba8afc53f07b1457675e8800a0bf153c82f8758a2b70c647b751598b0e015c12551578b761b328aac3d507ae14fc006824aa2a7177c77951518ac20ecc3db514f80fe453600680be86ff15b41bf514b895a3bca8a4c04d0729451e2b384771d2d45162ef85fca28700bc1b54f399e7217da8a0c65905b144fe2af868aa27b073474a513b8cae1c4c3465139813a0a5a89bc5670d9944d61cf856d007e0e12899c57b072944c623a912f824a051a896c2250ce244ae43387b0a25300bc1db836aa24f159c892c02f06dd448e32b8f92a2433aa487e511f8096090a859c611216544761a286df10a9446e2de86448cbb198432e51198dbe1c0210ec0250439445e05a8207036144562b38ee8a22719ec3418f76a0c70364831511187de341a855c20f01a242ac295510f82aa1d3c886c20d221705d43c788490a5544260cb86f30985441e33f86d09f971d2c7e55105841a019c838510381b6037400951018d5a0bfa87fc207108a212c3b4877f033a03ea87ec20f0a5543ee34e815905cd43e610b90f7861e0d5287acea3207143ce0aa8695091943c686180c4a1df1ed43d34c619c3231841328d8aa1db09a46a84c2f985e43b46af82651bc943b6139826d1a8930be6088c2f04ce2f7a875c849109621fc43586c10e6618ca3f1c52b21ca1f8c42850e98c0e127a873c2090306133c7974e75860a39d2872c30502a61a5c17350e3834e06a463750e182c6128286fc6dd1fd943761068178a1b71a5435e49af82a605544d74e7582a6432a720ccb710f639041f78e74825304b40948200a1b3111c28450d782aa432a86ace6f19b20f8c727492389c613942658922a1a70ed40178082a1a3110424c4e939d26392a867c3b5210943361dc85ca922f138c27284dd122d41be3a8906ea1971d3c820c20d20814326003800d0189431e07780c2a18b0c243b750c383160802860c18b066541ce0339072a137056484d50bf813a42f62f0829a8b9b062c7c245cb8b9614e42e650bb9d5203fa816c0e7047a0aea7d8c20f205a04023cdc441093906ae28881551f6214aa0b8c181068a081c3cd81ab01e203d43b5878f02e11e6e3cd87970f1e1da40798170a15f42bc0c882d6a173158c3434231807a08c284ec627213942be3af90af05b142de2f4829ca09b082482650b58dba1c02859c2c10c6d42c60bc87930fc142be33084c2a15b00b403f50ab87fa42a640e884aa14f137c1068fcaa14b058c24f50a3858624ea7e5cfe91f961bfa7f6c74b1fd9428615d8235047a0c4284fcfbb0575427607582baa1371a741725099908a3fa284bc00f02814126824881a90431e84410509586120d523cfc79f0361424e3088227109d))) (q (q (ReplayFast.packedGroup 6 0x9b455f8b07049a27be547810b1d01279e17482d8878b159477443c18a36147c1e283c114611dde1cd8b508eeb07cc1aa470188da1d8205bc0b715f914d62b7856d20d502de3808b9713ce27bc3bb8ae70a6a02dc5ee8b8a8a6b147428f856f0ada46ba05bc0b70a9e146c28f8acd0b9e0f5205bc08d0042153c28d851f0eea1eac1108535049a09545548b15005a3a0407780b703360f5c568c01102812b3676287a91eea19443248313166e3f945d547778eee2b345684755807a1d52566c7010eee146c28f83d50a760fc41f78b2d1fd62c9a4f7c701179a1ddc58b49e78c261c023bbc7010c262e5c8ed87ad1d72099c2a787010e86146428f86450eee2b34573862f0b3e27561cc84228eef1d0c3228b970eee275406b89e7174a0fb45ad49e787de0fc45aa49d5a3b61eac010851d0a36147c5ee83d707aa022400685cf0a7e3d3c5af862f13ce27bc4ea83f1170a456c5b34b5f8f6a153c5d28b8b16d60fb42b68b5b0f4e11f43248baa8eef1d0c3228b970e822d7c23d86cd179a02b43a18645172e476c3d9877703fe0ae413380210a3214740f9851b0a3e0f5c0448429084603bc088807b016e24ec49b8933126a24bc492874f0412060c1a480d903552d7e8ed87b30eee008428c851b0a3e0f5c2828089033602dc07784288e033fe457091e516be479c5be91c90e7a2f5438e87012369472628c851b2391479e1f48b7296bf11e45af51e597ca2d7a8efc1230281476e01087a2a393073c282459d8b3a1fc2283c19b0dee141a8ddc56f007a098411751b587c62d6a29ac54f0a6946be5b58fbd162946862f0829ca30711bc3494b5f96a22b661f18b728fd3146428d84770fd21c0242dc85b02e92b3628e851f0ade15b45668fbd15b12c3628e851f0ade15b45868fbd16bd45963c58178904320841fe485b8f2a216a8adc43306f61d4a585c51d0a3e15bc2b68b0b1f7a2d1a89dca9f227609cc595513b807e0e6c2a685190a3e1094077835ea0d7147428f8b111f7a2d9282cc04b01051f1e28e851b0f8d3f1e01a8fc69627147428f856f0ada2c4c7de8b66a0a31d845c04b3b8a9e2cea809c4a52341167675c859c9ff32e441f38b729fcb19647e4c12305b93d5e2ad91ae9def19648e44bc98a36147c79f484190fe215a41ec7130a111c068a3851903e607e428d8eaf0e011fa638b85028ce3044421244a9841a1d3c7f4831b9f421b02152c19b1791010632587890aae1d6c08b86730ce208140c182a505a20b3c26d84a90672054c41e88410fbe1fa43d090e500820c6a620c3071dcd30c639e85190a36140c28281d10e3930a6238876097df14e48bf4be78e26146428d847b0a052f962b28fea97c30ed48a14bdd8a3a146c28f83d707aa00445ecc54308a52f5628c851b0a052f3628d851f015217ac1ee4bcb8cb20b725e4c6f70a11035e28d851f07ae0f54004853b06dd034e06980d70ea52f1643f86c09507147428d8f42912b3f24339488b8fce3fa2415c41f105521e608c86491ee520ae0ff81f30aca450c77481108fcf3fe431c47c987420e7c5a88b6507220e3c003853906d51f1e09284528d27147428d86928ec3195c7c5470183a61412349c1250899193e2cf913b00d9184e28d851f0ae3177c1ea4537809a0e42293c6f3032e0cca1b2d05920d50a9632786df05a108b627186bd1f423fa20d0c0572025050e28884df0cda149c7d086bc81ab09cc8b24045805e2fa402283650c92050c22a80150ab203548ed8ef103420b34152822d0fda1eac3d987b11d8a208c3c38867087a3bfc3398671033a06943a386dd0e02224c444880b0fca456c25542a58c92115401780091fca1eac411843d09460f6c1f48c46845b068400a80d506ca15640a1845523b63bc4022802f0012301c14e831d1861068606a83650286476c00a855908aa3bc4324802f0fda1eac3d987b11d561f5c411878710ce10f421d8eff0ce619c428981550342067436e87470d2a30a416882cf068a0c1477381790f161f743f2882f0ed2215487d831b091e0a942b8825502af010c11740d5806a00bc06a4045805e00d402280d582322f3a022c14306ca055c324836108aa00bc01a8015000e01145e18bcd0ab2023c828853f0b9e208c3d487530876122c1be8bca808b46ec1b28559028601142e7864908aa00543f687ab0f661ec43eb88230f521e1c43382cf08763bfc3398671060a03540d087470ada3b9a022d1bb236a46ec2ac802f008a055c2e7864906c2115400a882d10f21e9c21d86710d6603542b6837d0fda14fc3d58753011e31348c18c4a81ab0d84003853f09160e540178c4281631e5444a40458aa2173c324804501621ea2022c045002a154443b8543005e002c3d587ed17b22f748e48be0816300540ab853f0c920d8422a802f000e208c21d848b072a02c406a87528163023c5f380b123bd03561be83e91881011600a855110ee173c324845501aa01143d440d5811a00542a885430b9e19241b08455005e002c00387ab0fda03545ee4045811a3b147ba8045051d055e2a185cf0c920d8422a802f006a005400580070bbe17ac3e3861317862fbc5ec81190aa2023406ac5371ded01164118753087a10ec0ab80d5045a0df44b187e70089184e3e382cd002a00d401784550bd6177c2e786490ab21d84112811902361eac3d88a851506) (ReplayFast.packedGroup 6 0x24bc90f892c9013202429552238646029481c522186460a7290fc373126548763a789fca4371d0c16d82d9063e049c100521981120f6290bc5f5134d48560e78086a427027415a5211867a0b72851d0a31185483e0a681789cab100c7698e54a41b26941828992a4170d5410980c2a4131d0c0e58ed4a40f085c4dac9b5240b07ec088520389f61c6a900c627085147fe46182c1131d479e4be82c1115d46360e5918d0281143e287899ca1db07440614d718252114a5f8c73f0d991bee8f38d830df60d3a4fec31b0a55228e0b1823305f91bee45186fa936b14ec29c91c902222ddc06f86289147157c6c046fb8e761c746b088a313fa1bec6c248a38e761c746b088a3060218c41878f5f06a63a841848203042e2fc44ff89f9136a43b42954bf18df63634758827f0b72030c5f8842b190e101c07a8d71073a22d28fec6970d8147ce8f98d6707ca358a8f9c3e107d635d2876c8490d2e2f1269fc1190ea5228e4d1873b23e61bec6c683531d4207b410b80c323ee321c5f880f5114e228c12c833321da34fa878c00700aa43c28fdc3b123f301348f051f39eb647ca8fbc3b9010947d67d0852aa3e724f416188c4a3e31d3434b86330d8221fc43451ef81be0ad28f6c3bf126947ae425886b0c6547a61578628a3cf454c6c151e5a3ca358c1f48c7aa3cb0fbc1f08c7ca3af027406051c983da07dc0885125882644928d7c53d0a761cec3a190c1013a0a6c06280c10562062c08691aea36b03d44574e558c5239541ec51af8662430c175916b824e0b6a860c3332182064c0625161803a0e8457bc03d23762bdc036515b821600ac06051538c5e268a89dc4031e4d44a60aa9040a24b0a843145123880e1d92876c53b0a7243b23f8c21102210b3e08b82ce8ee721f435e464f807a1fbc3fc87f11d561dcc75c864ea1db0abc123800d0535228e45188b30672231286fc2bf138d41c61069070835708340d550a181ce4282438c2c110e13bc60108ef082871d1c0a148778aa221da06ac54901a9133626690dea14f1d2c8535073841641ca5eec57717b92dbe1048b6e96bf083c5af4777899e1dda873c021044142ee0128222870b15341c25065803e475a813c0d920c906160c290268fb711b43ed423184c208c2854c47522454266617826304e22fb2760c08d1d8141e625683daa0a31abc8524ff98aee15e43a24f8b8ac244a27bac5611dd13a0627b8e809eab1a5c1724f0b813a026415c4eef9fd242a41ff4e81888230c205fc011001604340e380be986306342614c2983ea07bc0ea4be78bc60f725eec5db0aba15125eac27f01092f362bf839297931cfc28e8161093e2eae0288200974f09bc13a90ec974b084406e82009537045c54d4b8d8ade08ba5c5c46912912e1632e82dc96ef147c070820096df133c7f44b6b89c2348a26ac43109aa34725b3c61f0a892d7e16080cf21763f9a430c0d10c1e0ffa420c0a7096a0f6a3f4c09d05391e9639d871a8eef060c0d845d7841206ba0d8c209036116863a790da859f192c167450f8e9e083483c90f2870b0e6c7e940d781ae0e1455f87e917220f9c5b9861307e22e721c2c0d70066159c1b783850a9e2bf21c2c0d717922dcc6148b810eee14d41c2864d0bae1e921c2c0d708fa2b842b3906b228e2e445e48b7318522e042528be1153e00fc88a83990eee21843d9811908aa29fc33385350a1e2d7c21e8b2b104a09cc3fe85a10b3e05bc1c286950e9a1af4316884096bf14c423e8ae10ace2f8454f8b2b003209cc1118afc8eef035c6148b8108fa2b8408c856720d644541cc877100662f8454f8b2b007e0064139875d00da022478540d78b16035c8358777078202dc5a88abf173a2d565e483e116e52cb632b845281af2d4406b906b0eee1534013835d0fe23ae459685350b3e2bf41338b2a965b2d445968b91165618bc5ce83df0c262dca596cb2d16222d54595862b00961d0c0ff85190a3e18bc5ce85630e2617f4214853f0bc201ec15c824696ab18ac28c851f08452cde1618100965b41ac1b8858b07762d4406b913b20d52c5e42a9098962b19643434a9b804a3bbc111476182161092226c74f21cd04de3f68f551085035e06b813716a211a45d04137826e1154828413781ae117c5a840d7a0d604dc22a853d1f16159c58a85651862433c06b413788aa449422a906b0a3a146c3b08e9701ae458422640d781ae2a6c23087e91555035e0998bad08aa035c57e803f04da153c09b82230f561d4c5b9808f157d2c5658a8ba708c22e1258ac46708b62e32589c8030f651d8622a8b130ec22e442338ba096272e4422d8b80961b146428f8424961744ac1114b07933e268426788f2960309e47c64af79d561db2573c5430a7a1812558c02922d50f0657080b70a360f0455891531d5e2f9c57b8af307be2c02566c09d05352aa6133826d151d1a4e28e851f0a6d0f065708b9707821a4c359854f1d5e2c2c59382670b4227be43187b5043d1a4e1e086b315c202dc5cb851b157e454c349824d04ce095413689ef160d1a4e014854f04461eb475c85a1161a2f9c1ef8b1287832aa45cb854f15c21a4c2b180b70a362b3455f915316a200a411187ab0f661fdc1ae845517ce1a2c32383c107be115c5b743c18a9e2c4c5bb83c10f511a4e23a8692959b3abc5704aa995c202dc5cb826704aa)) (q (ReplayFast.packedGroup 6 0x493c7504bff981a0abc5ff4f3981863a8410981d10a5e10b275dcf390f5d3aa601491bc9bab083c2958db39d5203ea0abc57502ad36be40f83fe83bb18c44c681dd042e26d46d982671b5e0ee41da8c609b5f36bc4d14dc18f161c9c3ee82e69b5f36cc1278267042e26d402d8fe10a720afc6d78627082e100c4c5901b0ea237542e58dc119220fa46db4daf9b66093c13384230a76085c4da83531fc214e4314923300120f640178107206a36bc18585cb0ad21c5c90b8e7719c60f8c72c4daf86a61cec3a18f9120720cf490b8daf19260f8c6dc4db3842e26d402d8fe1060203bc2a389391b66492c20e82a1126e0b143a887d10f5a088401290709b6724e402d821706a63f8429e853b0a8e14e46d986292036105c49b87511d7624ec49b8301042e1cfc8659247029a0bfc5bb8f2f8256499a75dc9370ea23756180830b249136ce10b83531fc203bc1509233058a00543e88eba98c33a2c66b83ef1c99317692f811091fb1a0436641db842e0d4c05c81bb03b51e7e0c1879f216923e662b88f19c9e0e74733423d9b5e08f45ff484d9b960e7c6ea423d873a36ca0eec98d0c6214ec29c892704ce093c13281dd082e18a44d1823d042e0d4c7f0853b0a72189c426833d0fd223f479388f723de10740038009001648c41248199061613c42e58c5b18960f94630484d8c4e08f410b8353066e3f8429d8539068623f479388f1109923de062922d013a48c48f748f18c4e269c90b899917fe40349188197133d213631388f724562ffc6269231077e065c47c423d842e0d4c29d8539017206ec0ed84170c5107764d1898d042e0d4c19b8631124e099413180ad057e07741a0833d047a23c44c589810ea2082427281811e5d08f629d821706a60cf43f483411fc214e48f79231013648b4005803300620664479823d0d0613d4244423d934241bc4cd41dd924e0afc3188265049e099c4c685390c12077411e88f11322262c3a485f523d6413211ec21706a63f8429c8609109a23f411e89a691fb085c1a98fe100560314916809d24623f5211ec6270a721cec11e850924d248c490b8bfe847b14ec7938337047a23f44e9900d13d923f6273921718b9213647d88fd24561d44271863310de2134291423da4d213120eec21706a602e40dd924303b7085c7f080df246243d20d9c1b303b606d20c3c7431d4e430c1009039030e08f4009417b899240d20bbc17b03ba05da940cc730c5e31d293fc1811f5d06be0f181aea4a3403449a52318e761d0c39f8ed91f7d263692889a2918348c449c88c1057a263293ec39301ce0ad293dcbed00ae189c5e6425784e2095c69e52798ede10a25c6c043171949de2779034a4eb027c0605273913a0bfa938c02f00fd49be0c48193068535e66b58c8507c635e291fc7430e7e020c188800f1efe499c91f523381be0d2c82c92328df71bec4da51f3832e0cd26c3d1f31af235ac1ef8d8697db015c1234bd797ae096c5f6526d8066031292ad25517d13b8e34b8ee320e5484e07192129d8f15bc8dd8ec70b3d480e39d9202a4d71a5c0a14e9b98aa3a6c61b522383ee488c15a5269832e06341a15267863e0b7257bc8c711a226940a986971cea1d44106852b10921e3c3ef887f02ea4394360801915ed49963138422a4c7337c62a52618c4e10aa401c6271005497e10c8422a4bb1cfc369525ba0a20c4292cc009001a020a92bcd8104b634e2929cedb040148fe025804905fd18c631889a2a4771d3c913c20d0a551bee125800700a61bea8a6c0072299428e7e082488df748b45bb46318c62356c37d876f1fc247dc2dc842b17bf189c8f346fb8c62356c2b0876f1fc21bec2db85b905022f7c8f3823324191bee7f0876f1ab648c4313842b0b6a00048518307124d18c637d92271ab60ee46ad85b90696494c4da841d075a492c6c186310b6a16e429d831120a248fc8f7923b0fd1495612c8d38a47f0d2c39d87430e7e3b6c7df81bb066e268490b899d11e60cf40aa84e5247d494e6ad85b924a3249c16188aea49f030c926c1d12069492e29d85390c52104c918d231057e0b0c456523d910e021a8c6c0312319489e18086fb0a7614e46ad922700b609fc2e5830b17aa360c318923d0c52105c924d247057e25fc922898aa48f24a449b924582a64102921c92724830afc4be523d84fe172c5ea873b0e860c2c7c8834b01be48cc004903924770cf490b522b8bea23f2913cd5b0ac21bec1a5853b0a72489c13d923b132e48f4915523f934223cc3cc8994a47b26d408285610a761d0c31391ef0fd20c8c100922500aa2f3291dc5610a7614e44cb9235245718a42039224a44f15841a5853b0a72172c1859227136a360c91d92251d4a101c0828629179a0e3c006922b179148ee1a5853b0a7224b415f8983247647bc3f4833d139548ee39d87430e7e3b6c1248fbf2473001c91652278ac214ec29c9227244a3a94203862910072f341c7800d01ce2f2481c832305691d5e3de88030ead1eee11787bb058948de91492358c4e109a919c0830e8600347bf922ba45647ba4e5c5f5139548c645382c1124948be2038057072548b604d81bb018948ae19190389ab7360c3178d809ab325fc16088b097bf35645ef842b0c4e101c6ad839d245322d41608982a44f24b416188b4a09f413c40d522597d235941ce8d6ea43f) (q (ReplayFast.packedGroup 6 0x1574142822705120c245ff89928c6301d42ae82850512085c31883530c4e180c38c9035084532fe0f684c287ff41241ff4cbd843214bc27d8602906b0dcc6158cb5106a077c40e83fe996b05546158eb702f132be27d848883bb08340ee4c9b89fe180a64cc0112071322e0ae84508f2b054c1b9869d091e20d441b881d0f2a400c0ef8178989b341c688839b1a49312e1ff837120a130ae0aa8c2a988b078c44c4c4382a63d5261dc4c5097e06442274c338e9e1f8a615c3730d2a123a3f1c20d0fc5309e3a8852a981b1d442914c0b89e21312602c1e707fd300e66f8e9a97ff16548264b8d8b2a0772562c5951349278e9118200936b484c478d0f501891f8676781648fbb00c490446fba01a289a318c53b0a7218a410b8353061209e437d41dd8ea247ac295407580ea268a0bbc4e90e0904de27189e281f314ac42488450fbe205c1ff80f913ad03ce62a862f18ad01d607981dd00ea01ec2dc8289061e23c456281dd01e601d4318807b0b720a1414488f106120c04113841d0a7614e44fb89b1042e1d348728697029626d43f087dd0c5e104c89d879310fa18a462681770d7a0a8409b8bfe958b077407980750c6201ec2dc8289060203bc126853b0a8e14e43a89071004a08843d787d3224a0b12478c63101e6077403a807b0b720a24142839901de09342a38539003608843d987af0ee21f4c03682c500720a84184824a80eb01d44d1423d934a3b9c4ce407583ba2b14187823d03ba2b1413c827f01e601d4077824d0c6214ec2a385390e86085c478810b020e448c20b862905420b143e787d11d561eb41108029004a00845c69281219e3b3c42f814091e32b140ee8309047a2b14180805b11e22fde4d989f717bf054c5dfc751208123c64d0884d9cea264a3e2cd3f0f5508f611e89a28ec7157c2b08c3e847b265c56280f30ec603cc903853b0a7218a4201840701e623c456280ef03ba09343188547109a2b342b0827b047a2efc5fa8c33186a1f146014bbf805208843d787d3058a0f845fb82a3180923c656280f311e21d8e31380df0ec631725c6cc8b02ae32d2478c6310a8e077412680f301de14ec29c8629080e100c5c682850ac223c4566920691e323c411e4b8d81e618c40ee8ac504f621349034ac59fc203ca561cac3189a0f8c5df4ac387c2311a478c01b04421ebc3e988f1058a36ac1518dc691e3006c11087af0fa60e7416288f105460f846e448f187c236c211ec23d11e230346268c450f8b0a8c0ab87c510851e9e2ba83868ec7265c29d863103ba03cc89d810d020a213413d85610abe09342a387430542189c8f792130fd22b145c68ac317be2fd461a8c3f1866174c0ab85751d561d8c3d387ab0c9608846138015063a46ba5efc02904421eac7558c42971b077407982a101de09343188547003608843d787d305892b1629d884d04f647bc3f4828b2426189c150810d020a158412685470e862b145ff8c3d005208843d58eab02ae2b0c6224ac58a7647bc3f492130c4e043408285610e8623c4561d0f123c12a9e8de8156909b093429d8539050a21341508acd245e44ec4cb8aa70c5e31547368dcf0a8e006c11087ab012e0f841f28e4d00660da4732803f0ea63a1423c846b1a4a046473d4aa798ae471c7454aa5861a092a426c28501de093429d85470a720434917913b154a2b344c1884d0c5e2a9c6058ac318952a9e2a38ac4954b14ec89d8539245e089c2a38627055e2a943178aa7158b006c11087ab1d8a373c4218e6c954f302c62588431d8a1eac11080150052009461d8bd306d2108c23c852e954b14ec89d8547154e2a945ff8c4d1587210c76287ab043d2a9e29d913b109b151c62b801b04421eac7628aa710862132553ce77073e397a552c01b04421eac3d98ec50ee201b401f8dcb1086397a2c7c01b22c60e7c01f858e81e718c40ee8f3701e52086159822081e703cc4d1437782c60bf2159c7af0fa60b1a147cec51d8103ce5ef80f2851b414445d41eb8f6a0882079d2190b72093429d85390c520a8407981eb0c5e0a3413c9278851b151c14690e70f563aac89183b507de36b40ab8e3c851b151c6489123076a33141bb91a702ad07ae079853b0a7218a490c9279054216e4126854704f207ac0109123076a32f20f5c54719c6324c89183b5198e32fc7548b8c81e714ec29c8629054248642dc824d0a8e0a241428309061e0abc079862f199a1eac3d78ec50fa641bc64c85d5051d03ce29d85390c520a8415982270a7a151c39d87430c121cfc79c82210f561ebc76287d3058a10a47af821b134a486c07980f101ea03dc5528aa717fe30ac7bd8843062e31341ec80a703d63efa07cd0e5135503ce157822705421cec3a186090e7e2b145df8ac3193632bc07980f91086333c1ec8089014e0a347df831703d7053441081eb13561f84872522b8ede10aa90ccbdf084d310e5fc8157188541be15082af058a3b0407a8c0aa09b1d340a54fd58052088a65ec2210f563aac7338c61171a36f21bbc22121ce00a465e4375801e01fa117c37706ea08ba666c22121ce006c5de428f9d82210c147921919993ce600d8021177d3cde4d181dd1e6e479c01580c30182084c909827906a93cde79c85b90a720a2414283091e6e3f541254f378e86001c006804f00a602f475082131e6d3f5631380c30852) (ReplayFast.packedGroup 6 0x18742e2899b134a085c1a983371fc20c0431285971b02093c6dd923102fa397a777c24f1b753aa632b868a9cbf268480189a71eba07747d788f28e4f3d7404346c39a4e444463746bf8d861c9c35f4c8b8e2e1a22615c66d0bea3a3a4ffc73b0e7e110c4f9849d0cca3a940f781fb02ba0ad41a9831d05ad27e630e898c93e7110c24c49eb8a8a110c77d49bba13209bc61740ed81da0802444d11d111106d634b81b4932322e415e893091fb264449e457386e62792250c3f1197108b624f8c8b093103ee050829a80eb03ec03a842100ea1cfc320857311fa3aa403a861b01f63d6c2b9822d067a18fc39d86830e3613d426484a113a626ec4f689c9830a206640c9026894313241068525108a205c25048f5925e24ec615893289432664813899e845b3aa403a861b045a03ec20f8573145a1cec304873f13fe27e44ec874f041a14ac42488451066205c6159027204a418c4f589f306e20ef422084c703ea12822b9c0750c821cfc7778e5f00ea03ec7ad83370c82107c7778f5d067a14e430d82170ae6021c0ee88f51a4a34441cd839f1a0e433c5e748f5939226fc4e288f524fe26da777c22d134d36be10681531e710aae06c81590555316e336894897fb158c36643ffa10e4462155c3730d3a0ffa116c07501f6108411680fb055643e44d2469997d2099c62a456982a6264a155c6090a8e01d430e861b045a15a407d8fe10556085c7ad86410a721cfc2b9869917fa44dc18845739e3a0e3c1c9800700a215cc5e44bfd80ea190431f86090a8e187430d822d0ad203ec7f082ab0a721a64122892700d62ff4085925704ce31825fed225100f099c1278bfc8d330c041859051127627dc4f4806b02aa0c5a2b9d22d02210c5e3a5904085c72fac1338c5a85570c044e28983137a272449685110e960834271834901b20c2c7f48eef13522124422815304521f7c3e688170ed20b9c17182ab07fa0c5c2b986990f9508b603a80fb084201d411680fb1fc20c0418485690c36187430489970e8e26844be89991326083427180d91cea1a5c777839f13f915a607d841f00e90e9e336899a845b01d407d842101f63f8403a8f5b2092186c30e86090c82107c116856913420d5c3a384e30a4621244038927106a265c2cd83a6906b09cc396c2651b0108b618083370e8e1acc333822d126e262c4e989c501b201ac41a859b13ca1b0c92d888306e236ba116c74709c608347e5872d0459412631f8074a0731f443d64d3d84e609641328d3c82ef1d1c3368176a0631a0c9015003841a050c336872d214d3eb609c81b29ef713e480a4f5580ce32d2770cee10d7903ee07d88ae9c7b1a5c88e479188f6021a3c5c74f0a551dce05a88f4836b44743b940fb836a3aa40678e3d00ea186c304820b00ce3d544cc89a10a2e43143b7899306020c3c4d2869720e61e2c3c8877f01f602d44798ea31eba26544d3874722393d560da80671d52033c71e80751eaa084c1aa90f70612213642689a49eab019c2d988f31e6e26943a78ead816a375258bc011001e03b20dacea900ea38f4304820b036a3a8c7ae821306aa43dc1848b171d5a265a58bc3490a2226544d389a513261b7c3a584e30d2e2c5a0dace3d1d52030c4cb81b511e53cde39f8f36836b01d40da8ead883626820dac0cf00ea16cc126861b0c561cfc4cc81b51e6e26920dac4e5016a082c304874f0a4a3bbc855884710960f0c796877f01f6018c02e8ead1eaa06d2756c547027204d400287530ff2218c3d5835d231208847564f559eaa0cdc79c8301069d3d560f1903103593ce67ef85249e6f0c3c3694ea980ea18744be4e9b82c60bfa73bc0b51771397e33e86cc99d70994675428d86e20a344584e3d80ea18746e7c8af124e0af44be4991918a0af44c84dcb867a180a671c15909192426484813914752e365fb8f5e83bb23cc09c899a80eb01d430181dd1ebe40dc03a41dd9346077403a855d0ac6338c5c689a1134a1d344c98d3f207639d2318cfad1fd1077631881dd1b63479c4d141dd80ea158c2ae8db11b9607744d14dcb861208cc1414db18e7e1b3e18586ce8c6318c420e8db1134537263a782270fc536c67f0863100ea15742b18ce3171a0c2403d8285044e26946acc74d1a7f26843f1899299c701d42ae85630e7e1b340eec0750bde18244d289271342165c0ee4ccd929e435c4a549b193ee27a43a89128900749ec4014631934618c44d892351181331e2ca91f0936301d42ae85630e7e1b344d286311fc21acc188821706a601d45fb92650c6214ec29c8629198e105c4d84cc7925a0afc4c149b18a7614e43148fe10e9a1acc10b8353060218c403a85ef0a7a182439f859503ba26c402d923f2036002c319860310d20d04908878f11f60bfc102920e936315942ae840724c518c603a855d0ac626c43188b8d246a47fa5c6c73f061e1b3a318c9b1246e01d42f7855d0c6226c45c6876f061248d42ca876f060201d42f7860923e235625c6c05b171a331c4e28e751351331e304859503ba49846634b8d8c120c2414183550466080c6638b8d2451331e45f82c1131526c603a821706a626c45fbd0370c051d5e3ab815693633f8487c89b1061218c4180805b17ed33167ae860293633f84184830100ea17bc4cb86090b2a07748f889b08c6301d42ae8289061e2694318923700ea))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac4d2859193421d347518f5d0c121444106852b108a264c4d38e3d132908ae4d289b304562682172c5db0bfd08ae3a687eb042e0d4c19b8fe1060200ec30488f301220cf44c9899502a639d402d813589ca1e62048c8f3066e0d0c18989a7041a14443a684e7132625f47f48175068e054c34b8849108a04d43ef887f10aa0b9c17286c10db21b6c1158591012106d64d38511074e400c4d681b5137106be7d086be82eb08147f48849108e1e3c79681af02e9216641d885893671fac01d89af9006490a43ec5770b85215e49b82bf1315206e2ed860090070c247f046238c462d9a3f5c03b23cd1f8e1058f548fbb1d1c33686bc807700ec813422f89c204e429281879fba05ca01dc1870076129c11747cb9a0e34441ce8bce8c43349c3178d24894f086c87b43a38c5e393a117c9a50076129c0c3841d13fa1dbc180822f0c3a01d431086010c120fec8899202845f129c07782a1030e093416287cf1d5600ec3b7830113fa18743128075083a170c304822f06ce0e8c7ae83fb9326265c90b8cc68747021c0ee89970b2a0d64685422f8e9a189c1508609137e26b44e6859517fe47f41178cc711061fac40f83a307c20fea3ddc3af051116367198e2707de32c2253c58d0076061c313807513fa26947bb8f5f066e086c253885f110e40d4277899911e6269c332d00d133d129e7af83370ede0c044d78993133622bc4cc8697068e1d3410580d1133a129c323c87f1006199c86d44a78a2e1d3439d86091036223c42b876b07fa05f425383bd133e131427889a7242e05da2c6c03b030e187431086250c4e01d4304873f13fa1dbc10d8f5f206a0c045fb89a50e9a15144c986970f76217c4f98443110e13bc1b8849d06860f540fd858d0cce1af4441881f133221841fd83bf1179163618986470e9a1cec39f8665063a0ad4113814b0c5e16442c68e6f0f9637423ddd0351ebe322c4cc8f5f02a60cdc3b783010a2e22bc4cd8c2b134e3d7419e81dd11e605c44ca477188860dee24e849902c20e4a07cc6630a8900ee30e803b0c4e275201dc03b030e0c3c43e8996807726843ee8627030e27f412682a10c1214443a8803b13d2275c4d98155041a0d1c34e852b1092211441987df10aa1234247842f06f60de407c88c30f763f8418090fa81f3144439d860901a242ac3b483bd094e05f426389f080771d443ee8627030e27f412682a10c121f8c0778fe1058a0c043ea8771041a26bc820910b003201b401d803f007a03e23f1c627030e27f415089f90ea2061c4fe820d0a56212443f87e313fe264a3f1c20d0ea214ac424887f030e27f412686210c4a0a8403a830113261a5c3f186bd0eae199c401854493fb0c2484a88f584663b7a3eec627030e189439f87dd21ee0c3c0f7887d093e3c741c98235050121f639f85c10da51f764d286b31342265c47a8075030e1cfc43e824d0c3a188431382a10c121f744fc80ef00f60b143ea83ad0ee2180414282270e9a083407c8d5b01e6006c01d806c93f31d34106852b1092211443f881713f227f44ffc30511e31f8c451ce75211e47f23eec1870e7e01d47bb89f311ea1d3443e88f1042e037c03d835302221f7469f8227114602ec0ee8d1091e3061c3a6820d0a56211440b884910fe23d439f887d0c4e0a84478822713f239d402d89fd060a42348fe49fd849a0c044cc886115ed27e64588861135523d624582a1030e09343ab88f18e7e061c43e8d58914747bc03d81d9013a23c243ec309114520d60de80c4905f00ac04148038d3a056439d873f10661f7c82446998d2a0554106852b208221241398bc48ae7083409c8fdf1f3d08f671882671ab9076e49d921f13ee39920c3d027030e01d44fc8fe10c4a085c1a98399100608f40ed857300d6166430e85c7197a1a64085914318c115ce30e86250732171c39f8f77106a0c0430e8627062224ec6dd89f70e9a24cc47a8695105e21f436041db8c3a268c4fc818700ea249c2cc8fe10c4a085c1a983990c3a171c310806b03b63e9c919802b0c0231820edc21706a618940ec857303b6077211ec187047a3f2c03a861d0c4a0e642e3873f106a3dda2b9c0df042e07643ee8bd2847b409c0c3839900ea27e4312821706a6200c7f0831113fe36ec18089fd0c3a171c2cc8627047a39942b989d29b77421c87049ffa04e18944fc821706a6061c1cc88031fc20c441808e5f13fb187449c8937127616543a8820d13fa1a54828893293ef16542cd893893630e5c1dd4187830e265a41ac6790d99061e4fc841d0c3a268c83789f9124e3f840c3830b106a01d44d889a10c3a3f843128f1b06021d447bb89ff135e41024d8c73b0e861a647c888f79dde495a41ac21706a63f84312805b04b209940ec81db11ee001c1248d38830f085c1a98fe1060201d406f861d0c4a1714188883521321a6403b823d13ee27942cb874d1dce3604102824f11f636ec7ae818724de48c211ec8351fc20c043a8820d1362165c11e50999df6421e2218f76a0df3f2c4fc841d132d3f2e4fc89270c3a3f2c4d150278c3a268a7e5ce5f1f962682777c2671ddd3f2e7f0830b0ea2085c1a980df0e861cfc7e59027029a080424f8ea524453f2e1068fe1060218947e55049891a426c21782cd0cc9409e7f083010c4a08344d78fcba082442c02d81dd03b6076272fc0750c4a) (ReplayFast.packedGroup 6 0x94c8525111983a366c1298d4ca21737dc6f6839d183943ee6fb8c1d073e3832879cc1d1c1a09846cd50f18aee436e2ae85c6a18b30746a6826d1c1936966168d5d04a63692852c03d2149429e2aa85491b0142962aa8dc0881733a40b78d5c818f102c0634f9f9c9e3a3c22e8e7c9e8b009c2348f449b2f00fc01e8d968cc7198c7cf505b8aa63d226e1ce0f1b8638447068ca51bee353467a8dd90a92175400f856d20b608926fccdf31bf20e74611509b9bee37b41cd8e0ca13317943145033841240ca42dc30510b5425661385950fcd423e2ca86389a3b347422e8d08a11b32946f683e31bf9421e7058ded07be37f283fcde320ef383435c8e10a08b1d448224b6b82722daa7d4c20520fd1e667d487991f0941be0978484a093204c42350418f36142271ec1911c7916863a791f50b41390e1ce8cb89c83178c20183d4996f13d438d487b996e390443d83f107da390a813c4f31ff93be63a38ef89fdf17d488c4fe589e64052507c0d1019e283a7efc1ef06a53f2e14482ef0509220e184834e8f27054c0a591fd044e220c3c982848f17083c3c54faf90ea1bf26d9cdb31fd108ae3a7822a9f4f463c1644f9f825e11427aac4f10e351e4e3c990768f4f010c3d34f3b805601fa79bc20f24393c668a683929113231c45288cd1112234a6eac74f00ce410c0f38dd49ddf114c2424ee7824a11fa770c89d1fca1202603cc9501ea301c1518bf8992b323c1518c949dbf12fc0cc4eb7873646221ffc4e707fd20262b185fc874b20241d24e5f87c6343271ec4c7098a111c2864e3b81ba01626e8c03f1b83006c78c4dbb80a627c26acc39d1cc534fe6de82a31ba134462f2829e9a172ddc2114cc78abe21f265ec56110f905d63a88174985715fc1c74c0583de48125b3c53916cd2f3e4f88284978b38ec2bf83ba97531cec3a18ff910fa2d9e29d86288f4b1a0c3d249f18e761d0c4f849e38bc60f6204dc09b01320802157c743055e0ac44f148f19eba030a18fc74311e203ec79d42d782560c7c16b4af780a20e4a1b9c69506e630142474835813620d24ffc5e5053527e6052820093e33e2412549e98c3610924d9c5e31e4d26be24084890cae1a1a4c8c3a11771258e10c888691fb138479c489b899e060c44d48f18bca0a62451c04902c922263a38205027219b442d48598b2a3a2a2b9c4fb20690c6e09c894885a715cc0f181391f5d04d6182813484571e2c34a831a80eb0c441aa403b80ea0b4c01d85bd1e6d00ee01d822b05a610844d0403b84563f8401d82d30c32216412283010c82249c69e897d1326054c11490411b82437242cc30b00e91dc639f91568dc315fc91746bf8aee171a34cc7130c0903e61328bf880eb269407c807510be03e4169842100ea3d744d380f900ea0b4c7ae86bf1ebe0cdc751861b0076182411590c5133613a43a3897d133226544c983490a2e1b7c34b8fef0dfd06162a085430c5105c628b81850dc22162048c999077e267a03ac1710122268c07c841b0c32186c30b876f060201d439f84210a8a266445789970ee21f8c4ce417191e603e4169842101f21dbc44483091ebe1a640ee82d3067a186c19b83011332264c4ca88af0a2e054c0b8488981f200ec16984211b9d216e0a986971dc11fae75b90f285f30bec17c815f048d1e660c9829a8d331afc3448647810e077469440f9934a268407c869901223f844d186190c36185c18080ef007601d4188824d05961f3c764820d0f16211440b884910fe1d3c304897d0a8a26644c98647204a39d489a91fc8d3303e47f088030e9e0834180803b0c121cfc3c58845102e0b4c30d8999124e25f434c9025133a0dc485242d38122268a09ac20d0f163e843cc40f9934a26844578135069e0d540f781ed0406024403a82d3241a03e44d142d3845602441a783550406268c0f781ed00ea03e41698fa10f1506d619e89a681f3186430d8617066e1cfc17d82cd01f206d43a7873b0c1226644ca90ab0f160ef442284c70fca258c4cf47998e9e23c2169c74f1326228c69f41b585a6151209ac135012200ec03a822b041a0c043a786090e7e0c244c989a312fa186c7d189990f1621244228647102e2674812837113e506ce0f68352826b26940d9821306aa3a8419b8ea31eba00ec30489a10e9e0c040da8309026a400c47e41b3934a06cc4d04591810e33fa0d9c59111e61d3c1a7833706aa080c4cd84e102723e7c7d78849108e078c3c78f2d02e646d40d94591860208ac18489a1134a266c47989930e9e054c2b9422b8076373a09ac991130d024604887eb007643e49214091934a1fac01d822b0a8218ac2a18629082e1fac01d80912486200c2c840918fd600ec11585410c56150c31484170fd6085c1a98091067a0cdc4d989931342054c3a688f31cea016c09a899481231fac01d822b0a8218ac2a18629082e182401d87eb1fc2085c1a989af060202444d043fb841a050a115c9a504561fac10b8353136601d41fd8f5d1d461a1c42f80750c560b943a683370c12264c4d38995242e266c34b83a709d244645d4888887f708ac3f5821707f6221c03a862b0fd608ac1fd881b042e0d4c19e874d1fc20c044d986090d1607743d284f1132623cc4ca899f068e054c34b82050a261b8442d43fb84561fac7f083011366182420e83fa8d7f0e9c4d3422b9366)) (q (ReplayFast.packedGroup 6 0x18743b78f5f206a1084876841b082a4a3c656821d054206d41d384fb0e223fd43a28ff91e9a407488b827b05e20c4288bc61d1dba1d8e3b182b6a03b18ac29d85431bea4a24126827f061248543588bad0916445c2ac901ca22f489469c87571add4076410910b132d37d629f853b0b910e9e0da90351ebe1084876861d0ede086c20d8415251e32b410e82a10a320d0c42f81bf09e6073c7fa8d2b01c637d415b83a7053937d613d82ad222d0e9e315853f0a7617a47a68eb10b92093413f8bad244a156489641b58a3218743b78f5f206a108420a84c9195a087419b833b1bea0adc1928f4d134a06d445788f313320e9c277899f0dba0efc0c1901d107d37d67af85190ede108410d841b082a3b6c6fa8323055a08026fac57d04f64a3c180861d057237d407385af049241444d2899d115e265c3f18998a2ff197416c512d9042442a88bc57d057237d40738f6504920bc43a2501da03a445a642d1e519093ac65168d7b1445396e2ac912c9a57494c76e4d0d9a5634341ef8d189b13003407182491db935ee33689a49adb3b4c61f83d89a5f197c32d8744995b1dbc30e821b0a324a4465686cb0abe44fc4438686995b146430e92911ebe1dbc7e687150ac63dac3638745190f1774302421d9ebe108481a90ed19b60a84656821d1b0a18ac1598e8c98c715941b54c51a3963b4c61fc0e305712f0623590168567476c13382b28ec7038c14e421d88362f04656876f0c56190c210821d1b1e1d8c5ea8c628ec70a84315855b22fd08761508e5b1f1615843b187b71a5e363c13282c70fa21eb410e4bc1995a1dbc30e82a10c56106c20a84211b1230fc2aa8bc0987f1dbc7588d6d1bea3acc7698c8707d235ea5e0d17f17aa1d8e3b18c3f1d660d9c1b58bc1008a31442359034a2ff006c8bf4d898c560a846568421082a1dbc7af8d89250e4a3462c528fa3c215ec57b80571db94a3620d842117aa1dba943c553003a45fc1f78c86a2ff09944104d898aa60d5c30e862b1e1643b4060915b002a45fc6c4928704ca249a943c3eb18bd36261f58d88a2ff17bc150824d04f60b1c15b87d11da61eb41108d869c0b15f41244df5856e0ae4027827b0afa4a241858248995b32b47e6841522fe14ec2b0855f1bea387481a928709de0f541f08e04a2ff32b47e6876f0c3a086c28c8e110d964a4434388870d1532b67af876f0c3a146420a8421251a0adc15c804f03ee07ec07191cb195a384438a928f25221a1c253917f04914a4632a86530e894a3e10d851906160bc434386551f7d4a3621084151ebe3b4c9468cad8ac615947028df507be0f8c70b90ed19594a367af821b23b214ba945d1d9056d4a2613d8fa4a50f3d7c3b78fcd1c221b2c6455285827a04fc7dd4b3f967e0802941c55d0b854a06350869f0a8949fe7168e3508ba389a924c6af24913ffe35186cc9e1b3ffc786526f8b5249ba93dc06b177d49e633f86cca4e71d4487e526f8b6a3caa933c3af0101499633b86cca4c7124c02a83949aa31a8c24f48958aae1d6c32588949a6300cc2b0836c92df307470683a11bd9097e4b78d5104d6097c698496d92da256a930c5830e89423e7fc85c29b4f49842e54c2b83420aec3138c2a965b004c7dd804b057521be12782631b4d21a62448b2d090118e63a6908e86e7183c3a685950c7221a44378833103e0dca930c2810afa170a8bec5410b8544de89b8dec9bcb150457b4cfd99fa37bc70b846919ed364629c917c92df37946c88d4481030134040496d92de16544b64e099bde382422f8cf6a4bf00d41b4525b8bce0f5260ccc1f07ca306292bc73b0c89492e39d92370c8942563a69094a493058c8288efb17da49ca923c7390d99490e39c87090d9948fe2d785a31e5548de2d385b31e5548d606b8b96876315ec1d885c6a467157429f85dd1e9a1712918c26523c548be01f862f0a9209cc2b69229873e462a445c7510412222a255c3bf0c1e1d242fa84d70dba18cc437880b103e12ac677c1e507f906a60d281a919dd488e2b285fca43f11a47ab4e019be232a41f18e0090ef007c43b51c78bca471a817c63f205d46be2ad91ae9fb307347ec505b8bde416a605c6e71815310e1828c4293e71a9c4f950258c2a40928f1c55521cd3dee3738f7a86ef1abc1bb4bed8b0e2fb289dc5e32275173619f85cc9b3f15748f14d519b3e09446a8521b8b0249ea90cc407179943c631e90f09b2309546c852139c9633541f18e6aa41f0f8c7134187841a061a906c00b001e020a904c5770ac2171a903c9ad0452261a902c5e307a947fe6a68e0d04aa366a8f8c55d0c0140fe81f8524a3db15948a151eb809646aa8f4c4d909ca29a28f3c0a709720662644cca904aa322267ed1e719fa118c67851e788ce11946fa50f38b0209127fdc7511ff618da403c80721e5342e8e48c051a15471e2c091e8a37b47b44975161925224dc73a893a91fb082409c88fc8c5315fc20386289e73083479c4a6d8b3616645364fc39f86472a817c565103534f60218f7297af0a8c8b048079a7a201c5eb4f579eae156c014902ea36b156470e51af8aa615346c54e598a9e15542ad8e58a357160412351a79c3a11a467d505f84aa417a77ecefd0ab2156c6fa516184c2458289bce1108d233d27ecc03108de3f62892cc2104d62f6a891c00b235519ce3248672a14b) (q (ReplayFast.packedGroup 6 0xd4a99dc6570d194ce651d89490586233299bcf770a8a178415c53358bbe47742b1929f0cf61812999c7070e1a1222998c6a5220d4cbe93c8602a65b176c2f0900aa65342744f19328a2df14ec8b7532b874e1d12994ced3056d4c9e222932582ba4c128d7c65708a1396605080a30bd935a672c91af1ad615246b453238cee19f42a253219b021ae46c2531fa13a3b4a98ec44509094c6e35186af0621334e669845d19b54c662c186a3072d4c5e9828310a61f12b424250d9a1b2143271ece3d0a1136de23d92149b5b17849874d779aee34d412d8d689aef099c1278dac9a6f34dc133824f1b6d34de6bb825b1a6d320e12d8c8293d70e2c4f5531583e20aea6afc0e101b60f62699c86f1a66096c6af486f84ce21ba989cf0b01894c4632b929ea61f468414c80a105754c361318ab18ab62ac2985c713101109c613882631b014c2635186d2a60f037c15d436386d20d8c1b353058d461272786c5e10fd116662cc87511e194c0e01d8644a4a7494c033806b114d494e929892c9d371abc74d5301895a198a21ac03f1d921d4c21a9134a2bb457489a47738ee622d2976c46d25d94b3e00b92cea5ff179c25983daa5fb10043f152fb87f23fdc1eb52f9814610141eb52f789e6021a97ac5410a7a170a92dc4b324b54bce1248f81009e0ae28fcc40123f14bc623c925ea36746cc200836b000e00248af8392a5df0ecc7fa52ed8cae3c42438c23305751e7e10380b510e1136e26d879ea58714ec961458f84da163a7b6cf6d0d0d3b061518ec0a5d7157432185fca5d30a8c8dd52e7895a42a2147c2a3051d4b9691a9290a0cf14748334fed89c63fb216fc65d05bd4b8e22a808719f94b8629e85fca3bb122483c8484a2f711dc778c56706dd077e08c8ef10a624772081c02d22f503f607e81df02053afe1f08ebe9fdf1d247f7524b8e1e492a96fc70f0e894b7619e8352a5b700f42a683a106bd4b6629c85410d1927e614b80a113f140ae1618229019e1844427902b020149ce18586a50da51f9e16086110ea21f9c93942f98a7e150c16e82f8a5af177c1ed52d58b5616dc2a247e18fc208025c5c24f171539f67138e2d08be33fa2e2c53f0a761712693c53f0a76170a64fc5bd061a1b4a633cfa30c8918566938e4f08be39f2155c615055506a60d48c67034e327a969c08d0ea54b463218602a59f03d491747618a32147c3b04b0b8ab22c2c339518580624612966c74318c6191221ec11908c2192421e52cb884a06d421352c98a9e09b48b1905d2381134e2698880a58f07bc1aa483b8d461262418c83b10614b1634086790a8918963128744a55f15ec1c74195832a4aba943c02b250d4b0e2a1868ca583028c1ec52bf831a084c0ea52bd8b2a2e5295dc30b06994ae6375854507a2131295bc1f106a91cd62cd87348fbb223c43f87dca56b195432b8c308663065c3798330a567159c1b3529f8ac64a7a958c03506dd4abe0c88012a55b4a845c74ad180122b42771c3051dc54aae0fb84c6a047065c81152a9888213d473846eb8dd61bbc2a2473580d61cd27f9c03506d91cd618387349dcb155c7f947358e6a07840f4872b1dc94a9e2bc86a70a894a9606a8b24a5470dfc54b52a188ce2b7a94fc5df0a894a7628b8513012e17641e7529b8a7e180294cc7b522c54a5e1bf8b62875701341d58082a51b118c5c74f9388de3e4a8d2c46f23493fce22e835d1fe64a2e28985150c9210da943c09f00250dfe28b851506fd46a67f991a38a26145408c8438a2f7049400950b79d9244d2840c03f0701309e2ad91a8891f309c840848e9d33158c8bd8f6a995b19dc33e862298831a943a242e78d221cfc17382270575289e105806518810fe605483f89113106406f8edd0fc7015c85b47938b5e168c2a242b38016468a10ece99049506d610d861d0ede32b410e81b51f9a106c20a84210fc60c2418790a1250e0acc7518bef07261e4c29784fd202e300c758479396023c148d082b6856718740da903509924a1c3b787e3061e0c247e6841518a23d7c21085ef066e0c04150862b134a289c44488a51196231c46984ef040a1d1c4678793077e1e7c6b982b31bf9289e3b787e3061e269430e8f5f036a3f3420d8415214240d494584c9250e17bc656821d066e4a3451688ff1d62082c3a380b509de1e7c513528b872642dc29c928aa51b1dbc3f1830f0c3a06d47e6842101864a1c8508309049a106c150862b17de4a34580807f056e005401791d52136151c410928f18fd4a5665c8cc10736335a946c1b51f9a4a1c28c876f1ebe106c3f1903506860c3c184928d23aa1594601528d9f9a2fbc30e82b9180607ec2b28bc10c0a126c9465293915e4a3e05a88f2a51b150c3588864a50f06d47e69037a06e3d7a3f1c1b51f9a3d7c10d87e30e3214ba929c065119142de2c383928fc718740da84150ede3d7c210841b0602146485b830b205a02143f182f10e8a494c20d89a5132e166c0358c54a4a7106c4a28fcd0bba18142b2841517de0e4c210808518051f8e30e80851dba0adc40380e3074e25143a286af134a22a44a387e3129542de0da8fcd0c3a2fbc20a876f1ebe108420d821b0a32362485b8edd056e2bdc8ea8565010a201c04291ff98062512896c8f723fd42de1248ed901ce080415c832323414076355849e874f0c9485b41b58a32) (ReplayFast.packedGroup 6 0xe7c1398a0b0546035c5ae854b231221743d486490c962d345418b309417282c2718a0c894b0f7c56385e116362c9c0ff8fd70c8614fc2a18fc50c56146428e851b0732107c15980c108a600345a684a516962d7491a82a31422138c5094b4b972e14d429f85cf0a9619243d4885d0b3e0934133825b048e34d2563d36515762b1c5a58b7d07be2d6a5a5c3eb07ca2d2a563c53b0a863acc6334abb95762b1c1f38b7c95770fc41f28abaa6cb146c28f8f3f173a0fc455f536388a2195c371871ea13f1d2c8214ce39eee427a34ec69d19c53d1e0048f46a6c32fb4828535f88e63f1a9a3d34702ba126a9aec4e309ae29029adc4ed120d4d661f88df281ff083c07f4f178882126a40cc8191e2d2eae2af868c888f111c09e848080ab01545d553578b6a16a42a25355a0ea07529a9c0a90bd60a6a9a8d2fb21a94d3e1138f890afa48d29a6c2f10d614d2e0748012a69343240884fb7841e3eda9a3c49920a21a9c16d5181a3020e0a9a2c6e70e394d0e79390228f0313bc29781ef0f3518e610580670f0218e29a0c035024a11cc0a352618afa157c7759291112717a42a2480b8afa09f41dc85c689a715fc930443189a610c237ec4d70c1e17d43a486dd1016224c37e4c3f9da64bec9028c3ea5bf197c2578452a4cb009472dc64b1cb50ffe10483fe9e2f135c78b4f6f805a3dba2ccc20d0b3132de28e9290984f1b9c65b48898052309a18fc41f11110abe157831ea3d31a7c93251b3813a0e9a839c3a92365010628980409b67083c6d943ff8e960ffa117c205045d0c7e2f2831e85a71d3c1694ef989d647a2609c2051df12206182907290630c3c1a7472584a6304a382c25d1a71134e4188880865b1a7426941b383660cb2381c7050e4a1c0a677c18b19de0ccc33082db06120d3292ac1cd013e407a90dc63f252137a635085888f271bb437887929a7b15d469e41a9835237a27b9c4c709821b9c28641df8346077a651cca31bd60fbc70145fd8aba17f2429c55706b91b6e3a8910c88631a7421842fd8d4a0bf236cc6db0db2214a1fdc69707f53b8e70a8ebf1bfd1f7639c871e82ef1f740bb43fb860a0fea269c4311062134a0b8c3450e9a05c2219c74d0b2a3b8a0b8c60f02e110c62188ce286f30de42198f72a1df186c3224b6f8e9e2dba677c33b21dd21c618389a4903f037c438480b903e202c1df8cef201d3ebe7d7884685a319441685213884610b4070840ca40f01948154f17877e3c5a8fdc6a50da13f560fc874499a7334c65c4f6f88f6051a3ecc55b1fa90c5636a89a485a3047418a82d10fb23dba8f2c5570aa2393a877c18b065910fe28a8513087d414e010808f20a508962aa85d321de089286ad0d523ca38fc1f48cb8a3f3484c8fc8e3f07ce32e28f2c3e123c947e61ef83ed199147961f78cc8a37b121438b8480993f1a9464f40f9a4aa093c07c5119986e311c1f08c56a09f37b41f08dfca0831ce43684fb59f6a3944694845f1cfd097e39c871c84af095c12f502589962722810c1cf09092cde1058065166d3e1617882489ecf084c87b4dcd8e320d4a6dcc20f208936d6109834106a136a60f88fd699c30cf40d98f8498bf338462f80f51c2d35e619c91189aef39e4725845d1d111efe07587be97972f2c44e812b02893346185834e85f70c2c35282fb03de3c92649c5390a82168c6334bbf8cbe112a5c5c5bb1ffd1a4e8f28d78874b0ebc1d2804d0d26324c06f80848d271a4c1d780848d270ebc1d28ea517161f8c349921b1fee49645df4c93a13a2f3415d4c918e1a1d12646d0410a19321610b8f24977f4cac7ad43a5875e0e9404249df8802472a489cd2f08a10ec693483271ecd0e961d8803b075e0e944ef8b8b10df0c447f043a5875e244c1d88bbf007621bc02d83710c8a24b449c893b041a0e925dfc86f1aed2e2e2c186af2291277e34989df177e2e2c29c8f1d0832180a5dfc693267d2e2e30289dfa5be3d6a489c86f17da44b44898417126d244e49b83af009a0e4c2c185410a6e0ec401d920d17da1a4c7af876f0e8a0c4474d832105b918c68279024874b1d442ca83a4899f08242678630912f132c27284dd122521be1d883af0b9610648fd43b187623f8230ad0210a110ec64378c91076215842af855d0a7a14ec8fd8417075e47e4699810b020e043c026921917da1a4c02d83011e4a020c016874506a621ec3888da906861bd40df84af09ee08040a68615112e277c5df89dc8c2b18541f183e1190a334c649824f1261185630a83ef23ca33446468b8b18d5185630a8db9240e24c26d4c33b0ff61422437c3af192235dc4378fe10602043c6d4894f1e4a016c49c8bdf125136a602692190d2634cc3a2810f06a6105c1c987650a821b3481a870b0d1a13bc8de486fa68221bc9a0810b199121be6bb886f075e4964699810f009a48643498745053e0d4a699c5830d46452214fc5e9064a0a7a437cc91021e01345f690d306a634cc437893e9a6736a41f783ed1b723ad46da486f8546373212bc86f04ae34ca9a0c04d075e10041c9853f24b20f626bbcbed225934de25786f4992301341d792190d2610648fd9319072619147ad874519071c3c5f74c779aee34dc1f18c77049e320a63bcc9104ce31da99fc5db0bba1d1299ec153060a4372076c09b01d94b7615d82b703e24b746d65315a62a)))) (q (q (ReplayFast.packedGroup 6 0x4982269c04109a5284e020921a942301048bf40ed808203b2506c041267d244e02089129417010464849f980824caa3f0c0410fc127be02089f885bf010416f462580821892432c0411709218e020908e8ff30104695409b8082026a3fac0411a5d1fae0209290843b010410e47d7808248ca3e4c04118811f160208ba48eeb01047fc476180823c4a3aec0411b3d1976020865c8e8b01048614129808204a23a0c04121111cf602090608e0301047bf461380823efa2cfc0411f1115d60208f908a6f01047a6451f80823d4228ec0411dd5146e02088648a33010476a450780823b3a167c0410e890806020820083fb0c045d389bb224907ce09c885a833b312461a83ed176d05e60208d2f1ae104ee94086d0816f01040db8ed4812f010402a8392811304540ce813a808301042cf83990e7a2afc56c80410b3e0e6439e8abf0c2607f2020c59f012e07cc1d783b916ca2e5c0208b810112117c05b92350ec22bf205bc1791741022604b808917222b8405b8abf03ff042c0fcc1cd018505e62cf845d0a9a0e143fc87f50f12219c0ff404183e6025c1dc8b97075e2d9453f859f00b602245c885190a3a146c217870123062a0c5d08ae1166a009c23483850c961fbc3fc87f51e8a1f5c3c488670d720104167875b1cea054c1028a6f0fd605e20f9c77503e6167c04b873d03f22afc05b827f219a190c0fec3ef173907e62cf8027012e016c28c851b14fe07e40fe8ba108d2214c3f787f90fea1f5c3c4886703fe2e045418b350c9601041678f451cea29620ffc59f08d2009c099835701122e4428c851b085e3bfc33984850a0d07f62cf808917221c045c08afd08be3d5a0fcc59f0ab62bf20f9c5190e82147c3e2873d157e07cc0fc86d30b7a108a0fcc51f0a3a025c29b8b650d661d743658b1115fa2e5c05b8575078107ce0448b910f8a1c045c0859f0f92117c0f9875d0d962c4457e8761172d07ce595859f03fe07f40f981f9167e4c3457e47c9812e48343e2808917223dbc57047c58e821b44180859f0112146428e8ba1144a28a457e81551eae11a479c47618b3e0954558473d8ec2025a327c04b04fa40622cfcb51012e00bc28c851f076a3e2c96684228a6b150429e85c6812f025c3278a9f15fa146428f859f0e7a14d45cb84290c862e741f78b55157d14d62ad85190a3e14d413691630f5a3ae48bb84288e7b146428f8b510f8a0ecc5cb842904da458c2a7862b0ce31eb475c91888b3f025c54f8afd01de167c5a887c50766163c5cb459f81de193c54f8afd0ab61d54835803f0b3d025e3278a9f15fa025c5cb873d16ca00fc3388b510ab62c34077859f9b82099459540978a32147c29a809704da458c2a78dc10f5a03bc75c859f0c5610aa327ca9f0a3a147c1cc864f0f922e5a327c3990ce2193a267c183099d19c60ff851903e6147c75986708f7b00241eb464f87321cf43de8b6484b7096c32745d98ac61762327c3a10c9e21b2415c01105391f1e003909685270a4c19947bd953e0e745a847a3805a05023aec227246a157c36592888e8715f42e3473d8a3a147c95745d98bc21c542ff43c1804a417a18fc84b0efe03fa189c15522190a8e2a1853d0c01022604482a316e5022604485190a3e108c1ef8b5107660a8c5b983df16a2022418985190a3e108c1d48b648627022428c851f0626108c1da8a9e86272e5c044851f0a3210a4077858f15f90a8e3099364852315943004097807a00fc8354089812e147c28d808907aa2dca04bc51f0a3602241ea83e507be025c148864315763dd45ad4291812e0f7c1f387430c8a2e5c28c851f05222ad42128af3164e042c54a827301de14d4315854f00360a8c58d90bf063e2d1c01f92288547006c3d1858f0f560f0483542918a32147c4158424812f0a4420f809685230f7c1f2874316b60ecc322409787320f7c1f3862b0e861cf43a08643172e14d43de8541012e0ed41d78ab5164e1624015934f15e6475c3ae8b5d04ce2c6c2cf85d910ba218c3d487b50c921fb45a687c715c1025e5cb8abf012e2aa457682731511025e5cb85350732025c5478aed0a9e167c94c8862812f2e5c1cc874303fe1d0404b906b044e162415d83a9217e2a545798b1b0a9e0a8c76340978a822e5c29a87430e7a1d041b88589269e1d742cf885d10c63b143da89ef152a2a24555803323ae2a2c2ec80970f520a443f6864b06262b847e48a9093df2e5c29a875d0b3e218c3da8b9722c62bf23dec3e7157e190c5cb853507320f7c31587bd076a2c9c579854f04ce27bc2cf47bd87be1ef43e2cb6507522d423dec6430112132439e83710776159484585450c0a030c33d83410e3d12969ad8a4681af001c8c84089958e177c5b983e7157e2b1c2f08b1f16562b1c06b882b078a14ec5f0908b075200cc3218b650a862b1c2f08a9f0a3614741598453073218ac0448b8087833aac9744089972e09cc01f80c10112146c28e82b308a61154264873d094a2b841e0918d21820b743ae918910ba208c8098b348ebb152c2a78b04894b2e5c09980190232120c3ae92350f7a4ba206bc3df158e190c5cb81ff0bc23f5c29f85431f8a173c315851d0a362c6c593809701ae107c25282b3000e0054018802b08a63d3c5708a9515e62d345a3803f0f8a1e8a06bc3df0a6a146428e851f071e10945a3810b152a) (ReplayFast.packedGroup 6 0x2a561228539152a324a114c97d0452264a9cfcc2d04ca35729cec7eb227d4e6e8f4867f24f21ce43508fc50e394e6637382cea4c31cec390418b9faa062c93053979f6a266a5fcc6ad0b110946134825117f14e562cf8244a7273a6c5f690e09fdb3cf47f65361a6c23a6a09bc4dd026d4e460869123224923ae26584e511d53d167cc8fb4865f0ccc0c78b1b065d149e9a985270ae1368e71e82da99db33b46ca8f451b45321e2b18c871dd54e3e2448485037e12c42844c418e023102476c97309b223b29c6c1fd185d4e2e3f586849287250c4a3894f127e40944a65389804e31921d5c02f075511160ae844487171aac1c550218a1240842814449889205129c3c61d23d532266448c78a70b37046a45383911a3052130c5070252121201ec53f072d005e00b826100794e0629c85410d094dfe1798164853317a414c537d98ae09a46c1537ba3c248e404b53798ace0daa9bbc00d04854dd604192590e020c8c14b4e8b98ae3a2c6c1858f1ccd3c0e14c82970a763c0a9b9cd4d183a38342c78df6a6e3125424252dfa5be12129b7c5790d614db66c48298a6d708ec9b4507fa0fe26929b4c5f90bf63cac82f4c878e1e321a9b3c5fb25554d963518164954b2a94142535ba6462fc2860cb4d247243028c4c2172311407680e824aa69f092c6418b4ca36b15548da522183f63b6c15d40a5814a488269dc491059d34867f086c9268d1116222849a84b3099412c8d3a8f8b08440dd80bb0f8a34829a3ca0d23e13c6e3ba8f1aa67f3e94880482f8e0220ba82dc1cb1f911b063a686c08aaf155c2ad905b1b1d4cee2af870b10c54cae2af87eb0d0d4c3604f840ca5df1fac3fa84849c872ee47218cc0a5d3283430052cd8aba4a0c6c8870f10c52d562ae8b549cdf0f7c73746ed8e7e1b4228dc2cf0a361bb25b5c95f11ce2dac4ad52aba5021b32953d229059d2d46141804b16a20a0a948c04b1699499650685fe9e6b02e479a521b8bd2486a8f9c6f323e5498650686f4a46b158c509868ca2e3158c8b847718fd642e2076c617258a1dc204dc1bb013603b4919c007018148be0038b4ca453134c1ca86a71f89489e184915905093b7e2fc85fb059e1ab42cf90c11f8a092c3fa800d001e472c76f4f6597de17743028285043a0c9c9348f64a4370c9414c518b8fea113a8c4c3090439460e2698096a2ff0c24144517d87123b3a8bbc041072944f656c8242a24b422404d8198a187456460150c18b3e087285fca8b10f5425e77d8396a11f1c441675089821a041410050758076402a835c61d20c317e42fd870f20bf1ab41675013856e0ae40278f889ff3013c124407583e201d268ec00d1a392a461a58a909fdb06fc43d4fd39d4a0eea7e4d12305913efe20f87f89f671b7c7c8c20d1fd93e262cf82489f0b1d7c9a34f7f88ca2aaa7b9caab08d2395a7b7c13100252ff639c8bfd0bba1bb637685449a3b001c68e4f69a0ce1aac2a24a1d860a28727a8c3c51ed6122266dc46919b50e2e1c58588973b0eec2088fbc8de318742fd8b9c85ab0b5419a86f10a893d062698f409997332c5dc4f4f8fea397e094844e9a33397c68c4c6b98d231d41f08c6a9e9b11a42338e4a9e53134c1c942af82ca0aba356c6ad0d5215123f0c1b90fc13c4e0ca84c4945b179c1674a2189ba36ba0c3c187244d1bee47f8a2d14561bec5104f0b934a285c6198a389dd71b1c1674d6f9b0235941cd8d6e9b5b36b415b4ed58bc21512674cd6519d211946bf4ecfa06a10a2763c70f059d3ae63748bee9d4f28343024e759e5218124c8ccd7132232e26cfd25d223535c65068a0b0c0934d62c28f849a5f197417a8a0d0a8934b67de83ba9a573dcc2824d21849241d475382009a3b003c5964ba184fa2e825dbc61d1e162eda687c1c7037a0802682c019245d327e13d8f9c99233fdc2144c499ebe108a620c16504011a662b18698976f0f1420f8b90974f158c3028b478bf6284c3838b46974b15943024ba1809620ba5ced2810a3d2e5e2068428972300cc0604b858066475a5c0c8f10c052df63f5854496e709e480d4b658a72092a5aecea1018500f601e856f23152d6e01591d696ab4a6c2e14b518b7a3dc464f8b4d8b3e092a5a5c09b01812d1e2cf8544967f1b4c36a856325012cd609180129663159c238933a914b233409c88a4965738446a692651bb121de6f38ca51c22383c43b8e06964f156485d41579a7e055a1bdc6a306f52c7e962813a9637197416d4b118bce0f7225dc4bb1fa92c3637381988f271e4c16741938326063c0094b0588e24aca0adc15b02612bf62de8fcc95e74a9c8744aed87a21bbc955840c95c3159499b4ad980a6013c1004ac7874209b45584abfa202056c22948538aae3f4a3adc4690eb63da44294abb88f644f255ac02d0a312aae5558ab51a42118c6824ab588ae11646874aab9a3a34b24fcc6e9067a1c7a3fcc61d042e3d6c7f080df1f6627e410087f91db22aa63228a9f8a722a5629f859f0e1e18124fcd0091fc23d6c30e8323014a27e48d0829d1f9a1b246fa4a9185e20bbc4fc8a8f814a0802367c6a50d9d272e4e589c695170f641eb85e709852a267b185fc9507080483a851891270bec3e4865d1125102e2058be894ff1a1453f86530caa19041674a7fa2fa1a1210fc47725dd01562aa821e8083010402a4a258082)) (q (ReplayFast.packedGroup 6 0x1f603a85e10c7e062c04284111da60ed48fb83af07323d1c31590bd2342347403e8015005a095c3598b3f24e63ab46f48bfd1dd60f0463b8926878344dc70085330b3a36546a483c119e114ce299856f19d9095e0c5863f1e8e01d485e8d1d00fa00b400591a10bc202142088ed3076a095c3b885630d32284c374868b1ed218ec434425780b6062c042841b23ee0ed403a84111e8e468431f90bd1a3a3204666916104ae3e2475c8f8c999b3b4c1a785e120d61814666800104e2249a666cde120ee2692640c18b0c7e3d1c03a90bd1a3a01f4016800b2342178404284111da60ed420d83af06224144666823f05e22e9c9b482cf0ff63d9428191f88b3b15342ce48218a9e099c410459d8b3a0d7263ecc7d1902359c1f38c7a99030f7c1f18c8098fb31f46b183ed1ae901d60c5808508220ed48fb8f4700ea19144f190d480eb01d40c5808508220ed48fb841b1e8e472c81f8b3f0da61b547b885430bf21a941aa834f03da084c6d1850d23f1368e1a183350ebe368c74f8480a07f062c7a380850822472c03a83b523ee106c02d830124e63ab48968937114e24a48fc820b02a6132481f533f8d8e28349624ead80963e2469a85dd174e1b3203acead00ea062c04291f70836016c99f825722c14cfe1888ead80ea062c042841123ee106c02d8ccd0316095c49d8937114e24bc1aa874f01a2084c75688e2999b062c04283af20a210441da91f708363d1c02d830111ee42346f68ca523960fbc70748f791ee333449d4de19bc232741f18ddc953f35941f78d8280eb012c54f80751fb52a7e0259387031647dc322933f069e0d540f882b9153e091a99fc18b010a0ebc82890d78836016c18089a5133a435c4d052df876a49e61cc90dc9d9b07bc0e941f3840a07ca544c5831d991bc62fc86f081db1864076475b804e1d6a44ac5dd1511022600f8088888f13dc223466188d22252327c6610c9d2bb630f8aeca4970ed48f651eb895a11ac29d83db002214f422851ab80f201cc00950eb8e9a43aa677c5df23b931760c58c5c94d70cec67741df804a077a445c4e511151f5e2ed87d6878315bc1e04917922e29ac48a51918056464403e51899c9639442338d06a1bb37b467a8d4d243e3842860c485091213dc229506783160212824ce0f1bda0fbc652472d8e5a3152812c4c7098a11ac2864f7f87e641247f44e49a67e17226e9c45b1efe39226dfc26318392f5e11f8edc92d7374c62c8e8d1ca236fc5eb8e108fe7382c65283e71bf917de3f985f692d3159c5f049679aba2ac4713495780d630b24a0c95712d2259c4a0902512d50c9e1938fd494d713ac2768a6aa0130f9c0ce4faf8e464d142824f738b7a096272bd36f059d36767428d7f1cc6163c6294615a71e185424442599926191430b935a84a7096460f8d9d04a6353a723ce571ee6391c5554f65a5be122276fc50d095e12126fac12912251d2e3a58faf1fd1062e0c58fe0883f17ec7e28f2b20cd10665f7824487ff043c083820083170ffc0c5827b04f2107c20c8f5b042e265c7b2924b067a37d480481d91e1a3f326fac33d1eba1f8c6fa863f0e323b7a7b2c3ff031609ec20f89971eca43747e64f65883e062c1ff827b04f245fc4cb82171eb610643f18df517de3d948c490c123913da67b482cea1bb0ffc0c5827b04f2106420f87e3265a2e946014df5a60643ea6c9c7e31805351e91f853697f717ec3e244219ef627b21ffc18b061210841ff818b0b7a162c18089a1134a20d6106921d0d2e264a1ffc835050a062a19cc33907fd20d641a83090317062c493483580b6108441a884d909a268254ad28124f120d687c805b0602062c4948153084224dc106831721ba24f43c78f5d1092238c27285248e4b351c3928d928ff3187487947c5a5024aac38382ce8c9f0c8416c4229814e0f5a0c5c24d0316193c114861d0f8a46ac06e8f5b042e0d049a44229952a107c0c5824d0f8a2fec08682290c863e942be855f106a1fe41234835800e2b6441a922d0e452fee3e2841f0c9e09348e482290afa085c3fc8beb95b2091a554d39f1bc508a63e2818b045219149b4859f0e1e3d6a3e2d1110c9f042c5f5824d083e1fe47f08f5b0f8a2dcc3278aa88f8b093454a841f083249648968f8b0c8637d20c5cbfb0316187430c8229049a19048f58f5b100e1f148d551eb831619045fd861d049a085c08880dd2356201a5fdc18b17d7187412691eb0c8244b20c5d3a3031608a4126841f1eb61fe45f591110afa40643e2c7c521912fae0c5841f049a1fe410b93a30222037480c91108a1f268428789a484b309645fd824f17d5444607c9110a74f083411553a3849a062c54a8f8b0832107c321810b24b237d66fa93a48317062c32253a1841a16820fec27304ce2fa20c5d3a3083e4e84114824d03fa30bc1788bef042e1fe40c58246a747201c9d0c24d0832107c0859259225a416401793a12746406c29f93a587b243529d1d12d2742093420f9059005e106408590091da643529d0c24d083e2fbc3fc901a9f7f0c844324a95990a08a23e2c211001a03740af87c50221062e06e800d000e2b9c56c8111018a06340c54229849a21bc12684191eb63f847df8a9527421b242d785a30c8619041678f21045203e40858f8b21a908a67ad824d1f7e2a541148d9aa74309347ad8fbf225a) (q (ReplayFast.packedGroup 6 0x1032434cbf119461032221c6a310763ffc70084430d02188a258c8a308260ee40878189020e01d42588011025212146cc86ef21a912c603a8077074a228c0c4810f06a60ee42098c8518d6041c62084b10cfe36649348fed10d112c65f88489090a12c40bc4c6b8d4620ec7ff90d120d611b4041887a97b3016c42641db83b624b20c4c189147f01d48668077066308f4493418980ea43344518a3f031249641988417200213bc6f78b2d87ae4352198c3111456335c6308f8f1c3e108a0c4c07500ee1154866830106220e948288a3f0cce0e64451841d03120cc251fc31100ee0e948288075219a1154451810f020e12140948a3f24b228ac66b8bd91f1d28fe03a90cd0732095e4d289271346165c12b494b98d634641f483ef1a05228e03b8075131917fe2b18a0d0e0e17fa442cf5f191640d2198c9a5129e4e844a54189934a095c2cb8a45274228fa0aec3311b85051e1338ab080ef051c03b8fe11e8d051e03b8f4724b200340ae80110012051c3d1841321a601d44428189211922167ae86031941062627b85712091057603b8f4724b210741dc810f001a434c06d801100ea2cb463b83111b321b1c6a5815d1146310444280a703121414843415d80ee00348699259075e32240ae8ca09a9701d403b80111e8e0034869925907720ebc20e8b2d18ee0c446cc8413021e036c33f8d4b11463104442818910d1352e36390d10106322263bcc8525be4bea596c077001a434c93c9258875728349ad4083945a0f5203bc077075648343d18c77021e00b4041907f0e0125a628381468fc300b418883530a0e2ad43f081470d46434441d90a91ffd0eae63b807100ee00b408781070a0e004a03bc077075625a45f085670a7a0ed4906924b005e3e2c63b810f17e22cb46a582db1aea0d4a83cc70b0d190ffe25d83fe9a6741e42a18f1080ef4124699807718ee01d48b386249b331b1c8354bdf9472285c5ef8a3a897712ec6fa4d33a4f201dc4b480751a3a44dc3668d332136288a6a5c969190a31da03bcd4b00ee25a463b8cef8d963f8203bc07500ee352c6ca8cef23ba32226a5cd4b19de25a463b8c8919424bfc7f08eeb08061bba6a5ccef00ee48346a58c8917b3121424491dd095a2f626a5cfff12d133be03b896900ea33bc2ae8d9521e2171c940935b0912282c6c84cef92d231dc8fb8077241a25a463b807519de36647ff8d4a9b332fc40838423081a34cc8354077a09225a463b8107021e01dc0388d9923ef1a0433f807526b60b942ee8eeb1fc13666921848492d325a48678d9923ed4bee82491670d1136668248c770826472c84649699b3225a403a8c771b324b7e82490df0ac6459c4d752c38256049c10052438252004a6cccd99076a47de03a90cd223f3834515c9a513ee25142cb8a2aa1d7165c875923a9b3336648244c778a6631dc3d182130e8241fe0dc835298ef02141da8c77209140ae7c685750a721504921868c90d314244344de9a42e254225bc6810cf21b1c3778a2d0c464b147758de9223e1efc97d92ff096d38066a890d103f610346f0ca2d07b531de6f08085075e0ed403a8c771c0240ac83f930b26ae3b3a83fc5dd0bb64b0c7759374a0574d6c29f85db0bbe4cfc3b783551eae10a2700c5630622437c9ba8f6c98ef378404283b523ee14cc03a805b226e380492386cd0aea1a7c351907f1292285c4668a3b041631dc8159329140941fe244848508a613d43014e01862241fa6f0cde1010a0ed48244de1810a0ebc82891f724e60ed429980751bc2158c86f90351eda10a438a870706a607b47008e1585461a2a700c869268a13126f7d03509f645bc9854de1a5be02126ccccef2119352e24484fb0b3a01f2650cd4b19424d646f74d4b9a960fac1f68caa9a9738541f78ca699474774242854307a2114a644cde1194531de6448c771c02352c1f18d98a713178c2f385370b89229645282c312114d5e9ab8808a70f1b5483f53758e2a0d3a9abc5630cee4d5c31187c4a61f4c3c244535b8cfe20229a2ce1f19dd4ba601d906ea5c306143f54a2d8bc628b225bc4b70901387e2ef88090ac619ec383862320bd2f9e2b28e1e96232c445f387c8a53700bc8bd51678e2a3d6a312d2c31011184e3128ed90c2545863e48f889b3309546cc515f824a1e8a837cec71eb5048e091906ea1bf1c4c8b850778d4a2832835cc810d9941a624d846b200131a60148c68a07f36542fe4f8f9cda0f8c7264661834619827b8c40122be3c727abc1f108193d161d78b969a9731e46a483e31a9537866f0906919553ae61988ce11d4614226f0c3e11bc11bbe4f183d907ae1bbc7754ead99aa068c691479f8e9a1e7a6f8c9e325fe0b3a6f0c3e91941370e7fb8f7d0f7d368e7f091f69b2b14fc29d85c6853f0b3c983829e8047008c9c44c69804200946344d75a6ea370a325c3f90662459a0aec49f0932057497645d58c96045c04685d51a79359e22b8e7e9ac73d9429b4d439c2237b42318e0a9a3b15742e3853f23e11f5e3eb91f098ef31dc6f84ced9306437c496427199da238a11ec271047933b649b893d067224aa666cf77057532062b192e898ef365412a8d4897fb1d6c6a149ff8a724a6a2cec54325c114ce0058f8e80fb122424284ef08a501d60c58f4723ee01d403e86451f9a27fa1e0c4551e89095e6c08f571c99) (ReplayFast.packedGroup 6 0xbac176832b1faa080276bd33f217105c634b81709ce721c49a64e5397da090c879804f0819391675289eb1f79387e072934a8c53283431482ce9b7344ac33748ed91d623b26c2cab118f935f67e185709aef082c9034d3b9082387a69bcecd093911766be845d1b09197e386865f1a6d23be7c984af1a7623ba6b9c7751e952efe795871e865708041958580929b1b9c5df4947934a254c4a88947129a316c37e4d67801e4712477c7f51f0d13ae27584e911dd355e6ab8d76946f132c51b4d579aae118c7224d579ace394225bc897096d23564ad806511a935067298cdd07c639ca268c4d109d62482520c4dd09a2290249fc951129e22a449f86111b7104b609691e685a335f46a08d7305a2355a1d5c6c707553b3639c873f1ed1391622c8e44961b134c2a245e78bce3c9a415c2450b3e1ba41228243227a167c006800f161904d64d289a1026a264a16fc5e9065220ac16f44c78dd6131a4f1c00d13c53aee00691a091f722fc05a88fa8d771d3c8fa874f0d752a3e0208201012e039400940a181422a3a758d1f326a6408a735c00b2315110e1058442871f0e3c1c8853f2361391e7878cb09c4348dc38d4c3981ea30e2196c929127a24ac4988935065a24ca70fc4050401380e0a9909e9c034c6400691ca92cb0ca44b24df1945a3bca6f7c0992619336e66d8c6e9ba730dc07a8cb89b7f0a0412e4da59f56255a6d1c697095136662df825c93d327a43224d95850e09721e9c3d3015535d63f5870709a63f12394c7190e51352e33d86830a8934e6242849311ed34663fa844a99df413c70745f78aa617dc1ae4681a0a21a02676c5611fe5328e75d822098ef15943db4199801e0662635cf950e7a3df260dcbb1008a306a437c56710de40d2620c18b249d30be1ef8e0292cb17a437a495d92ca40344ae4be98b3e2faa5efc4951cbd2eae96182da965b106c3014aab978a1c141dd4aa98af61032541c18b0849133e1d68b9684eb1d44267426fa5a61eaa134caa904ea2aa41378268947f0f442844a3581d24062517c7750a8909461288da4922b0e54006891493ef0f8473549578316030a48ac18b24660e5247bc4850912124464648a395622f6a434c57d25e51c1616784d30d610666006819915b11a0676b849e8ceb141c74a466f8cea14c4337425d84ba1f84554892684bb249c12e938c84d330741348d4c84bb09743408aa885f30194457425d84ba16a42da86a515521b4412888690cee147c9918f7705f20cf41a7425184a21c12434c6a50b6a16ec932857526f90be680c800f05f10c0e362851f0fd62eaa12ec869124e265c4ab825d0606410437687c9132522162b3886f88ee0d9a434c7e1185a21bc43448719df63a9424c849b0b0a3b5a12ec25d24a609d66df8be884bb062c12e825104d209ac4388c5484bb2fa413a825d1b0234e4438c55f0e8521be0008c2f1f4a3692434d253127624b40c589f70b9638c2432c61120891f8643889268e0b1c145f447959d623a22095c12b06651a7e49386818606264a2c0d2c305b915d690b89a289b70fc462b44b79df22452258ce211c8a38fc1688dc688871d1c26d43ff83ea3b320e4c1c9037e080216ac195098d01d6385877480e301c40858074831f063c16a41db8dd6130a0c4c1c5037608020c2c5391f9d053616e818510c901de0c5860280eb4644038c075077201c203ac075010a4964906810f0e8241fc3d14071829a01d403b83a524e6228c083810f00e21f847f0414d947e01d4451810f020e01c403b83a50fc200b40a690510602107402d88f6829b0bbc541407580ea0ed401790591f160ffa03ac07700ea228c0878189029a107420b920d03b6433429a8da3206a321436584431f6a1144257803b0a6d110e18092591b2a0f641d2805b0886288c50b8a35145e1e5451d44438d9214d41169029207e4352198ce471556119c6e941db914605340c481db20022214642902b07fd076e0a6876f1146107492c8189021e041c03b83a500ea076c18892470d9a15d434f86a3064f397c7da8257a25a25220edd0351ebe1dbc20b841d190a414475a81db21aa44b41788df0829b228c12b814d19de0c9c0a681891146043c1a9833107ff44b44934331844e3e342c092e51f1a15d429c9078829b095c0c48077074a01d402d832706620ee429a920d1b460c045ef8fb5089e35440a683ff19da249c4d0927b13450ffe6d1807700764882198c32704ae0624451810f020e01d402d86d506021b3434f86a31cbe3ed45ef432784ae32144514257914621bc0c488a304ae1a247f08077074a414403a90cd00b60c041938f5b11ee1c2c2cf901a84af228c7f0825700ee01d48668189074a414418089a5145634947268e8d08d228e49d38a3484af01dc03a90cd06620e6403b8075219a06241d290511146043c083805b060200ec12b88f71f6a0bbc17883fe864f0c0403b83a520a201d4866810700b63d6c01d88f7152241d20c4c8a30886107403a8189021e221c81f841724b240042778b2c831312c4221818911464004277841d241a043c443885f020e01dc1d284b708da20ec3b7835318821b1c01d8327068512de2428bf11ffe05e2258c8a3190a0622221c8a31fc206244518c85020e01dc1d280750962496490684230886365436591dd00761032221c44310d21a0433c84b70c46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1154848819d1e89149e0e788ef0f8e425a0adc0710c860eec31f841103661e6c188834b066e17bc5738bef0dea056c29380c31d46279a293c6430c7e104403884e989d22fbc4038fc1048e3144293415b97de2b9c1a590ed0a1a474c751804102b649241cb46f5a71e01041cb86af1a72424450682cf1d461bd23cdc41b17ed06ce0d98f5f0c0627fc151820308523d74389929f0ac6030c8e68ff711820d920d9c63f0c8601c41dd81b31aea1dc20d9c64300e20eec1a981ef1d4218fc2088f5f07320c440d980870f8e2b444ef879b0bf217ec9b48c710d5a39144f58d71157e11fa3cdc45501862fbc1cb86af0f3632342528a4710c906ce188864300e20eec1a981f103de18fc2088f5f036617e42fd93690d5a417c2c38f9b22022f5c3b093992666201c1e0894083673a8406180710c8618fc2088f5f073232ec28681b318a2149c27441b39ebe143403880c3036532ee5f7807107760d4c0f68ea11ebe17bc69c8489173a0e5c2849315100e003465d90bd066609c25fec5632715279e4d389951f662682495c925125624bc4e4893491532ac45fe8ce48a4f04dc52344b19b9e0d920d9c31115ce42e45f789e70366201c45485271e8a115404384b09e8b18ec43241b3848e0ba4178800d0366283414d49e797de17bc1388807048e00348e5879f148d056e1a18dad037e073c76c8ad913ce00dc0e482491a6a3eec167865f02b537966f2840c9e87348c7448d7f1c963d345584e79808a313a6e9c4eb1b39298628885150a2e29826c2c1f11e89350639f82b898fb1b2c7e844b783e2221a0a3c4b7028d317e2df8b9d0509096e2a6825a828f382c7428e791c96348c6bf845f028d2f0e2528e0a90cb01c425288a906ca3614432419d8a120672514cdd31bd913ae5148e0a896313ac67e8c5f096211a4432419d833a291e1b28c7d04ce3502514cc5301ea335240ac815112113a651489a484e7099c1398bc2826f04dc51c84e9148d189638986249e6738bc65883ed1c4d3b7e2e086d4968f17e45a3425b803a096a6e4d14d1e8513b627284ec9a5b062c3004449875e3dc20c8c1910891197e2ee865e8bcb0cf48e142b18bca0ac265dc6e71dbd32662bd937a987304348924b518b7a2d425dfc1bb1fd929fe2af8a7e816f07b405b425b8ade096a510c73b1f7d2346305860d0f51220e696828690cb30e465d479f934e23cc27389a08d1f04fc09e801282570b6c09582d883e726944d388f31336264c6bd81f28c5302d445c44978bc21e64825415d82ba3b5a243c49704010b7e16f82ce8407180c1018629198a17bc0438573090d18a61018133198a27fc15186030bde021c2b98629069e0c04184868f06a633840f781f10f3e4cdc432855d07121ce438686e708523ccc1c84865960232643d1479f8ae621943cf803b18e11e7e3cf8fd3201918a62b28feb177d0e261dd8429080e0e2438242039ebe080a243c9a50fc2121a101c203069e0c044d285ef090f249c4d090eb1345080e7af8203198a220c1a78301059b266c4d0899303ba2882101c6030ae6180c66289ff054617bc10185651e561c7c26482cd20f64cda166c9a50f3e1d3c10690191fd1080e6628883134a406c101803b1342264c6e493148407331430188832036080c242875f19c210a41c48dc28407180c662888306a6080c06189ff05461ac424382cd1341121e37b8628859b26943a7852b10921f7c2f782cd05b604bc4688487208a1824505501b934a17bc3cf874f041a14ac80cc9a3109621ac45790b312f921963cf820d134621944be4a41a63e4d4a158c2b101f528de5208a37147140364d08daf132540261d6840c9ff70eec207839691df11bc47746338e9a18ca53ed24b07660a12276c4ed14f93b462ee8ed1065e0bb45064fd3899613944824fcf99ea38442338e0a972f2e5c2164e539d4a1efc7294fc3978e33e41cf8cf29f27348c74484611cf12e5e1d48b969f1f09fc0384d919d8e36420e1c1c303721c027c6c7c721590dd6005837483d700840f54f4ba67e46727a3c30f00e1294e1d7842c94a329442cb8a529e87463c943407b80f601c2773c27900e13a662699148985716546d142b5856a45621c8c47f18b6114a15acff70569039e61580e701d60e4215ac2b50fc614e493e4e378dce1dd253ec4d914f935866a19215226d33de3658e98833b33dc0ce900907be2ed267bc36504ca31f264bc70710c5316e7738488988715643aa4c099fa6201a5e7cbed100d29163978ffa9453253c4a488a912a6316c26f8c5e896312c467b4a15945226946198a148a470ad45f6431f863e148a50dcc0901ea325a225c44b1f69098613090c0920f0c245e748d1934a310c50d479f934a28244838a450f3e234249fc8c1127d1af63a786bc98e34e6427a87dc91df1fd44774bd19a46487c74444b197a203d463842d185a22ac42588e3685a30b446b04f0fa13a4c1c2134ed79fee0fe43df4abf8a823d0c55f4e099c12248e70384571bd9129649184a49bcb03a412548979bda2ac46a6459d8b3a364476b8624823f3e9c08f812121111346970868a896f225c26884b6856b3fdc3f18f791bca0ad277cc233050908c68cb82309c2726c42114dd988120eea6a7cfbb0571307e6a78e1304da307a330c0a3239518a66f38cf51bb2329470886611bd90cae31483ba85d7) (ReplayFast.packedGroup 6 0x374070803d1abd09862448d0f0c0e09824b2c65d12ca0b3a51ecc03132d28ee0c589a51346268461589929363104c4d84a13945a357a505c4910b06196c35849eba502282a4f3ca3b0bea28f24efc73b0e390a7e06d829b056214fc2a186b1053d117622e8d64939330746a68d9b214a383a4dbc4d3072926a6349826500b125b62d490990a6d25765e783ba8747315c6de8f9f25b5005e65c8c371b560e8c00b405995860162254c5550951256684787f526dd19860888ca106cb19841b244bd881a029c25e8fd492833fd41b38b65050924fe4b68a6d14a111364d289a1133e113447948ef9af6269a2abc5571e91239e2b38ff291632d9c35f44bd897a0f6a218c9b7137e26a44e084311385228e0738ed6911b471c16743a3874639323cdc57511f11d6e1f58e6e8e5b0a1484e8d2715991c164e5838a8deb12d411446d78e7241b423d871c8bff1b2c6b145518316342a25cc7390bfd0aae4cc899d13260aac4be41fda18a07f439644a98952362c2a88d8c8953153c2a585491b1d125e8e481d9227911164ac896112ba239a1e9cdf31c3a376c3ad8cfa871737cc5588d52826307ec0988e1e82f305e458b84528713030c8768ea0865f22c44618697065722fc25488c2849f12e41eb4103a70622345f1824f17e901ce1f583e11a2d016661e8c3507d22ed2028c05100b209fc08182d1065e01cc19586a320d50cae2b191710d161c54195407385a2040c028805904fe01cc351932e80e70cbc168810300a2016403c807304f245c433d87150ac60ebc222833f0026338c7508353092e030c0f681ef03e23e6c94f80aa865f040c028805904fe3ffc1c482d100a209341cc820307a60cba1c4c051061e0e24028805904fe09e4081803b07160b4486f91710e2a32dc94f90351b0a0d4a1c4c05100b209e4168838887a70164168820302060ebc75a8445091233143d14389807636c41878dad1b96080a19fd0511f090cbe6b0889685a3014402c841b02060ebc828830f17b1056e389819c82070144187805100b209fc13c83af05a2040c0ad832700a20164081827f04f20ebc168815b073206747ae80c3010e23ba0adc301083618fc36b8f5d0599040e16885730dea0b4402881030cf60c240ad410380a2016437a82d1075e01e40398203071206748c6847f18b6457c081832f067e10a46e18e1f0546412c1e983908deb435c02c46d78bf617e45fc936885a301441878603165a2b9c02c80510bde0c041cc863f08222fbc85c82d10dea0c2435882cf0dae1e6c19b8705147a3e4451c46f5861242e45f783010d620b3c37a879b8266269c80684e313411bd624484851eca197c75190d885a30b4418486f48e0b3ed4217850e8deb0c0475082cc85a30c2422a90b917de18fc13c824d0d62048c7509315059e1bd48af8ad1239642f416846f58912121475c865e8657150c32b8fdf1a6d0c9e2b18e148247048c58d415b93fe1ac46404059864e228c2b180591c2a0c3c02840598dea228c33d867f0e0e1c542b1832700a20c242b9835303de07c402c873f17ba444c195405980b23da42ef84cf02b50166167879b0e0a4dbc7e080589147014418788a30dea1c9c37a8327114606741cc8f5d018623be4cd8ce92312336c1f68bd091471154028824d0732228c44b435f9b2e0d7a454c9ff0546206c3588ec691471bd4028832704061c3c7ae819d13f20c2401d8ec709121f1c56891a108fe1fd43cd8491077616e413d8f791b611e6e9b78aaa8deb180c193c0510b7e0c9c37a863f0f3621962fc8bfa8f3716fc5738c5f233a3ffa37ac5bf0dea17e42fd8a948deb16fc5f78c5f267e3ffa346cb070a6726644be899f13922652258c8b10962230a293c8a3182913062608d4919e22a6c6eb44c1956222a46aa44b1986622fa193c0510b7e106c18482850577089c0a34271951613020a3c9a5134230cc4c94051828e01442dd87d680a301c40a3805104e247a438386c70ac60eec5068b0c84e32b9c02885630d1a051c0288bef267d01460a385ef04e20aec5f886cd0d9e1a848518051206a27e40388c091b5a24fa028c0710a4e051c15d86cd0d421b3c85186a323d20eec25884ff1ff6086c0438051064d12c61388eb5028e1b3435086cf0961149e0a382bb0d9a1a8436790a30d462fc492382710a4e27e438f848918b60d048c687c70f4636b47cb88c12119149e0a382bb0d9a1a8c8f4850109ea149c29987a31ddd149e15d8271028e1b3c2b98eb50d9a1a84258d0a317e217bc6049315127d0aee3018271828e149c03884110c7e106c0a38b8b0bde2fbc1dd924722ae1b3c5ce8c091c020e5c15d800d00a2035c85e8271069601049348179204212c2197c1b9028109c6750832f04e1149e2fc936689d33f5c7fc82b68713067424442bb9e820aea19cd05f062106ce4d389a111e60ce44ca40d9819e036445b419d8e32080a0a3c1b3028e1c5485c8a1322e1056e1518388828f06cc038815b1d6a051c8c6819d1eba1c3c5688d730776277c8fc419d82b6180a0a3c1b302b63ad43cd8071069612243018f5d0e1e35cc1dd8399054610a48be84011bb230ec72f814682b706cc3cd831100e20d2c1cc84110c7e190c1dd906117de056c8c68527033a3a8c0dc8041072e058c9248201250a13a20cecbef0a4e463403883430f8e2b44043839713be)) (q (ReplayFast.packedGroup 6 0x24cc494912f1df50a6e81a92151ebd053627f923c827f062c4b0895512be054c36d40fb853617a44b64017805a00c410b82ff002e0c2c24b911105fe249a00bc2ff027e00b40188217022200d40c580170b8a01666af90d4802f005c17f8031042e00b408880c9239230145bb81d90012001c180818b01f63bb42e288070316171429f8007005a00c40ec8035026624ec49c8925125e1d343088059126e48ec8868313108a054c4998817189624a202cc41d155647fa00bc059027e0bfc0a6802d0062472410b8c0516ee07640c58017083a28ac01a803118c1005e018808708aa0c440168111006a15441cc839108de0eec4ae8efb1f7a005a1c8c02d006a00c4004800710f64be41ec90910a7e26c20a6c087005a00c48e48217180a2ddc01a800902990bfe09f8059005a00c48e48217180a2ddc01a800921f202ec043814d88ea11ec85f413f805a062c09f90f90176459c8b8413f827e062c02c83110c06021c004802d006207648e48217180a2ddc01a800b03163d6c19e87150e1e3ad40a68be91d360bfc35491cb200a0e4209fc18b006a00b401880592392085c6028b77000e021c69083ab1ffe01dc2b989ff1c250166016818b1eba04fc349860300b11a4e87c8689017501660188035005a2b3488891c9042e04440ec8beb0a7e357c02c8c8904ca1a4a566cb27006200b401a8acd042e044400580071d42073c5b38d35142621ea5b3c18b1eba37a418891c9042e30145bb81d906020cdc19d814d05fe24ec49e869102ed2c9e018802d006a2b3410b830b06a6125c0e78927100e1b2c07c8d42959b04fc4cd45998316166249ac46f225d09d649c893511c609d449b402398d2008a2ccc927132e25f44d1859913412b0e6dc8b2694a301c4087827f06a912862508e9289a32d9c26844a194a212847274abf810a0972528c3ed07d63362523c57b075a3c2251dcefb093a35048ac40f381e63072508c12925d91e0627784410f0214bc39c8cbe94170b3c1768a1093df1efc20880e6939318fc20f499198de34541f18d0692d70e3424f49599dae4ddc1ed4941848a320c9ca465f890a197c50582ce8cbf122432f84849153494c4538925180e3072446c2f104891fa60618c9b08591ade92981fd18aa316449b892d1276229c35b91048f3728a44c8896f180603d497e83e3188d1d7663c8bb104da32a2325c40d02ba192a0d6c207016a06b2396cad91a691c16602811101be27ba347d1a71be51856178888c8a4f03749a4444d80664c4a155cbbb19ba0e7c661429fa1f202ea12dc06d1f06470205dc0bb03160aac12d827b180a0a7c2ae881b0c02180c9838d27083a0eb420983091eb63d7419e88a9010e3c5c346429f8176096c1558c05239204cc180821706122ddc10080db01ba0a7c7ae844d0d1e04dc806444da2a2062c20e8f5f1a4e073c1ec887a853f0aac12d91c9180a085c10080db16ee0c2405d915104f6021c29382170aa20eb41cc91c9180a080406d8b770b160c04077829f21aa00ec1eb83d91e2e150c9b793990899149e8a8818b083a349c9d243a389f61c8a12dc285044e0c2455f401781de25ac8f2904918c2005c1d183ef1772096c647450b859e0bc45a642ab8556416c05d444d934a26844c9879f1b450b3616690e31d590b366808cb3034a38e2155c10d06a50a7e7088d4d183a310c6cd40bb81763d6a0f9c9a503e61d1c4d340bb9586162c15585c1083a02ec1848f5d060226944d0899311e613946d140bb958602ec15583b308260eb420e85c10732301413d824d0602085c18481d9022211344f78ed3053e486c19d8615059911360ec818b0c0603bc4be89a3179e485c69f42ab958602ec60291c903160aac10b90f903b20cf4088855116ee349c06d83d9181640041afc4c90a650aae56180bb180a47243ae821721f20c240ec81110aa22ddc0c58d271abe037486a91e1180a250483482aa81772b0c13d824d060211342e0830901763d7419e83991d6610741d6835f0e520b321afceb30aae448c1668eb301de11544ac803b06bd02ee561827b089a085c2dc85c11d6604141d6850b0a4e00ec05d81d114a226bc523899a8a4f2b0c2268eb304f60c2420e85c10602142c29382cc8a17062c301839901de2722226cac304f60934180818b21f20c24693844d1eba0cf43f491ef0a16062c8918f75259a155c21182cd01de11544ac803b080e442c1af450b83163d7489182171eea105c5d48caf2052244c9cb444d831643e497a82171eea142c056818b020a108c5d5872d089a02ec05c818904c2181c72f8fb5026e28ec511444d866e0d0c8f9844c8a17085c20b8c99031643e469392cd25ea3dd419b824d020a2eac81a81d106861e6c28591f3159a4c1c01d913722161c123cdc417031613bc3cd86fa979f37dc6a68c1d007e46d46e049598912121427a908f12b24dc461c452780762f3a1afc5271b2e0d7c9c24bcf891212149778509095e110472b4bb58e6648725c5c56106d518ee1f28e3e8aff4d0c28440c78c7615fc0634b6588d60dba4f8c9f1049616146c842ab8556265a55fc9a5157e10740a34ac38612085c87b82850576089c5614b17877628f2586d137112d2b0e20e89a5157f062c4c989a317fe265a555c41d237d2a6e39d91b3201529b601f8e6494a302e479a86071c75291e7a78fb4807b) (ReplayFast.packedGroup 6 0x22bc290851100ce43f40c39043109a0c043f089fd1f5625f44798349019e43fa0d4c18b115e162c2df8a27124d04f606181231e561b9c374842d084a186c09e864505d648dc2be88a300e20a6488888a8827b048c21686430e1a4ccc23f81a922be23aa091c42d084a186c38e871f0c8617e427a8f6911461c742fc905f02461e649cd83c1132e337c09e43c1859e48a43e3865e85d710b4212861b0e723cac372896b071a07ec2068df107b63c14457899711e602d472141a9885a1c8c2448c5b0e3e190c79585410a7e04cc06180f706a64aac56887a303e20bac11381a885d733341428807217a22a20d4c3010d6e0c240a34159835223ca07bc56502b203dc02880eb171a10b207bc76f01ee0564075842c85ab26944d1899712fa09d4457419d893e126c39c84c5122503de3b782d501d6056407b84290ac6157436a819d05d610044fc8dc2874b2f7c10042eb88521efc52988ea85ab15742b180eb02b236c49c342238f4623aa0acc15901d607ce75a8f5a82ef005c28c41599fc2085c0ac85650ac6157429c8177248e2fc487c82cf00e21a8c0f98527136107ce0bb855d0ac6491c5f882cf0d4643e4038821702b2159429c81f3180607f481a80fb09122daa0f9c527072905de2ae85630aca03ac0ac8217206a05dc18480710a7223cc0f9822308260eec3018527072e1abc974422394563a140fe84e5126d07ce2ae85630aca40d40bb830900e225bc6a181f30aca158c038855d12de085c0ac84130cc23f2486e41f383fa03ec244895a82ef0c445ec829e82b303ac66240f78c0603ae05880eb01ee3eac04340f781621dbc0588fab01620d3c2ae80b111d603ac01685fb031615942b1834302821f1c568915f18b60dd481084110de6472c16a40eb81621dbc2ae8563016223ac02d86d5109a15742b180b1270e15940758489090a23ac2fd863f01ee4c748488f1520a21abc284889d074a259453540f78aba158c058856501d6121421786d50a1d03ae2ae80b10ac617ec31f856501d6266c7da83c10ebe227482a866281d71b5407580f71336265c4d383591af6394207bc41b11d61b5409a807081d723ac0758399083601c412681371e863eac28640eb9e2a062c475853d06ea113c9cb40b18316159416880eb20ce0c24075818b0aca0b4431f853b016242b4006800f008e01348b687c708de103474e82130e8102c6075855d0ac6159431f85fb03160b44180853d0a7217bc05881ef03e23c1407b8489266a14b4212840d2292084c47b40f783160dd44cd8fb502ee113c19b8fff1d4207ca058c3530aba158c2b285fb03160b4407590670a8e14e42f7833705d6122487684b1090a10bc22a824d0316265c4c988af134e02c44ce91491ade31a411187b30f0e056428a83470d3a313494a883701e203dc04487a08163062c4578997091213242428fff088226944cf8747216a02c444044b18316122487684850a7232944cb88af213602d43b29149092623cc20481c885d70cdc2ae85630aca17ec180853d0bde0bac4cd81779f6a113c7ff817685d715940c582d106ea03aa0bbc9a513261a5c4d28177134d058e1758baa81d703ac2ae81fd124d057629e85391ace46e2075c56503160b444cb855d0aca062c168828501d60c3c8bf815d082a364a0aec22703161e6c25840eb8316057487680ea82bb062c5ae40eb8a7215742b1863f0316159416882850a7a0acc8dc80c31ffa109407582270bf6072c7a8813702ba051c8288163081206220aec91518061e52075c18b01ae030c1598fff248e1b3c48a850b02ca03ac0c4815c91d70a2412e42cd83ae0b3447948e98e262ff231ec55f0e0e17e431e88e38fd628ba443c75f221242ba36dc3af03411aa632191f08ceb1f249b24639839a19d226fc39900762f3488544af895e37d2237c85f08472a0c21144458ef2205c80343ab88f640d21c8c3bf200d0cb616787611e5608dc88b432197de3d2a18bc1e71f610c4e190834285ff0194183831685371f2491f86ce84eb033c30882c10c71073e0438cf4831f3b7c12e413f80e2097209ec9a51342264c479899f267a3f745b7406f80de01c207dc017042e01c40e78111180a076406d80dd166a04f409280fb27264c5a09ec071042e440c08840fb9eb601c410b81cf0222036c07091c9031e03ec099812504e204f4290818b066e09d209ecf5b00e2085c0e7811101c204948e480db01f6062c09f8271027a0d044a3413f824a3d6c0388217039e044407080db239203ec1858271027e04f41a0833b065904fe0388217039e044407081252392036c07d830102660a6c0c78521061604fc5458271010e0bfc1d483b311d601c46e942ff8316316c1d5887a839f416c7ad418f81f640d44a740fb85363d6c19b9215039e005c10b851901c2063c49a81330602062c07d830b1df60bfc4b8897b221e25da17fc3370992253c79c817502aa23a20c7c18b083a13bc27d844481f7005c7ad81cf0282485410b812123be2b4428c87c708f236dc49a84c905360c44993807101c2037c0c5892d0f0a26c436485b501f6284c263818f12550a6e14d801705fe04f60388017042e04f4881811120b60d4a17fc18b1272085c471851901c224bc4ea90351ebe221c277833724a224f214dc7270536005c0998301031624e4498893d126e1d2426f83131b5e))) (q (q (ReplayFast.packedGroup 6 0x1d0a127c10b16b5008e1ab8022814f029c12747838eda475a3b9ca5117a91db60c586728607157c18145db8bb63b422f1c5e31ca91d9691382888eb3161473944bb83da12ea3a6c2111e691d0e0fd8bde8e830c34998471b8cfe1c6a397c6e71ea91c8e30d842287fb03440c183bf035a1e5c40b883907fa1cbc41f467ba4ae1c6c33d8c668e1f280415e88c88d6f23cc05a88a68d3b2944036467381ee4732338c0df1999160e32187d6893b127424d8583072504562b2919a811304548ca8088817b005405e8bac81ff448407f466383e243da05fd14b095a150c97c8451017e04a2330c10b0fd11936301842d09fe1dca303c0290a9e099c3ac905d1d6d034e1d980d28b1309b401f801b0442370496482ad04161eac3a69179216d140629b825c891f00ac93a447f8c863472155c40122e9088e7308c4f073e39ea0a2cbef15ce181476a85df056a3fdc6f2413d9e76453c02380491a1d048e32681230bf6450c3218285027a18fc9b5828906d6001c3db863d0316051407392ca828b062c285934f22b21b9c0eb88f3132e267c45784d9016a0aaa09ec64d024617ec8a18643050a0a241b580070e1a13ec0c5863f084a039c2854123827a140427d870d0e321c4c32685fb0316048a09ecf5d0c861934111863f031615cc2fd81451aea11fc09e41458c8618f432682230c7e062c2b984250bf61984247847f0fba0d4c0f681f1081a4b5c0a28475059911fe38a872908fe457c142448f8bf617e43b086070b12123a330cf050509088e31f82230c9a17ec2fc8ba70cc619847e246638c8609e42c38a3c8cc31fd423f42238c863eac9ba834f0e52316c111464d8316193402885f90c86198c33087071a96167c03646618316193402884c10cc1198e208818b00a2190c1dd8dbf110618fc2c3841e8cc3062c32680511f56193462d84890316014432182228c9b19345f2841b0c864d7c31e83a90822492c6be8e711ba63d74583465f9c3637ec6aa82ad18491936208865f0c9a18f44e4841b0cc1197e2fd85f90c86106c32f46618b3e08dc386870f0dce1ba40eb868c8cbf2a54262415983ae0562326c643076a0a1231ec18b11e118460fb81f103a9181e7638342891f352c24745d19e2a34bc1bb45cd806203022d0c87d1552170a0ced1592039004e00980410c0e2f240ce455d87d630ba0e5c1cb1d41151e4918e0a8a4341b4930851e8893027c224451b88fa239a210c4ff0841143e2b1863d192d13b619f8f9889cf33d42328e0a899700cc93a44878996135c4bc4453890e0b3a06ec4e700f6062c7ad850f0aca0d845f3881b245a0a8c802905b01ba120c1a08ec7053e448c98d845281bb03742764519853e0a22287c4e71eb6416c24440dd80f6143c2e080bb01ba0a02287c07b03161f5c12e40dd83160a8c2738f630e3e15f42ae807b03161514287932d13e20ecc00680dd0e5246143f887c68a1f15747b18bdd059e062c35288031f3913b603d88ea89cf085c6e641638cba058a262c9a5134200144ce431b86362392196c7390b3e22320cbc30b23f5039e2fc85fb0c7e0cb476680e71fee427445189ef1b8608dc0cb833d18d511fe23f87b70905130638c834e89632d942358e6a893f3b3424c448f88961c7c302444b8bba39d220cc6eb0fea130a1e6c7af0fa60b2a1e5c46910a5034e13d80d287930e64959426584ca3702190cfa51b7d0b8e78680c30b9a180a168c27d00e10ab62a7826d22c60e7c33841c1895a0fe205bc7c7008e001c05b81c10e0103ae03881b3007603ac18885370bba4baa11fcad91c0903ae0d983110c0600ec11f82ad01d614fc2f084e8856f264c4cb89a71342380c45740eb81d64aaa156c1b3062200ec3f58320847f06cc20c88068367180c0c58dcf0c0600ec038818b0bde06d481682b70bc208fc4038ba5055a34d417482d11522494c75088f303661fec75c84ed05c508fe2f085ef0aba1ab401d81b501f20ab411f8a910a363a840d942b7807640b43018ff7056e34d4506818b174a0b4496543c19bc20044489438b9e462c4c8b1437988020eea175c9f71d0d0ac67bb8d10835f06bc91d42998cee4b520d5c70911c506a6116844a830f061c75f8deb07d637fa0c3cdf9071505fe2aa8ca28237002c00782b326a9034e2b0874280e734340398d0907ca340a046ccfd098101b6141807080c70e9c15882ce800b08343a785210d66122c34a8155030e268c031923b0a1e123c2d0912904564434422856d0a961184324839f007e165c00c8119102e20e4046876d0f0621cc0368eff0ce6139c0698f232302201440080051d7a05fc77a83cd201d034e21785110c1e42ac88e83bd132a408c4cf83cb07920de2046c119003215b4764882311a21ea47918ef50792034c1fe4063830e268c35987e1060a264c4fe897d0c220d2418081550d2a122c106874f0a42144491d850f091e211442587cd10aa1dfc43580631fc222ba031c64d0c220d2410682c12166033c3f382a7020203fc15485d1035615240468063023634f20c3c74f0d66061c18082990fc1061e0c588af0e9e44a403289270e9e1acc0aa8187132e06a4290829906020c24894903b028d0a660c588af02aa061c4cb8411133243f442288170a42122c287842f01a23eac09a88f313fa25f41a490630356226c1de8181133e408c4ca41878316) (ReplayFast.packedGroup 6 0x1e9c0a590e5226a42c2053ca77123617d405a8a750316236a041c0a701061254100478987d21ec2092c381173e115442b8125251a4ab492f8b52824b1ec41c08b9f0f120494234cb4f012a24ca092c45508d22b7c09283e916e212b4720891292670fa45b847898f1211541b18b7e8f4f145c28a87a690cf44d45b04857973e0e0423184552542497c5a747c388e63fca1c0c04507022e6a3d8c04517350e063c483a907660ed45b1838117291e261f78b4e8d530ea41d68b568cdf2bd457f809515f10e0654e92cf165109b61f78b9a808b09b455e80450702177c49580f70c010e061c08519169d0e062b2804507022dc42ef866e87030ecc1d4839916c615945f085170a2a1aa41bf8381007e2a8a354c5650ffe203c94e8b1d0bc219be3e18b28887b2c6494e8b48808b01145a7826d087a0f8c55e45598c7e206a21ec85716e107ae3e18b24808b2e7c136804510ae07ac21e81330aca40bc5f085591606190c3548d270bba14dc20545598fda159428b85130f563b2c2ac8643165e2de43e1808f0b9e0f3a2acc7b110ce1eac765901708aa15941488603239a1bdc33786b31a4e2de494e8b22887b2b0432186a91fea4b4423f8aaf1a4e115437b824d0d662b0a0f5c1eb18ee2ab20f5c5650a2e144c3db8ae515b62b24354847f011e15642e7824d079e07ac408404598ee2b7c136885718c60024003856517c240bc022843d16e20f9c5c7443d8a2e2ae45578a8122c61eac7648ecb1e464a7455b8ab30bc2473414e86050dd24a9a022c26d10ae318c2b28be117822af42b28b9f0a2601145bf843d0f1220b494c8af48f13144c21e882d104e1e243da880f20ca458c94e8aef23b22ba242bcb290bbe03dc3e1c03b0a2e145428886010c0a1c7c3738f69139e10544f2471f8a2e144c28889d1082a27b2022c045153114661f18b7088430fb45c743298ab2098e13190e685c71f0c1bf426d85c610841948e2522ea1c7c30187670a220aac0858413082e14645468c03165e2bac136895e85c71084194871f1c4a45d417185111fee042c20b851910ae27d2210c71f0652180c3b38933084224d48d681dd15a924ce38f8105021a2e7c19486030a2e144449a8933139a105c4ee493592c6144c28a851113ca4aa44f64933912611a456f47838a2e144420e841313a51d9e84580dd07891c7e1948b808843144c28884208de70e6c1bf43298a22268420a91750c86062c5cf85170a26145406189d1139e3dec42f8fff13b2273433689d685c72e7c17187670eda02745c8824f0c861e0c5928a8d15d62cbc0188acf08d22b1a171c6f31e1a1db406182e30c0624a418e83290e3d1bce49a87670eda02745c885170a26093c20d84150c862a348ba8b25165e0e843798a4c8ecf24cc6628766926b326c3b346f39e1a1bcc3b68fe5018524ce2f08f0d0eda145c28980c3126a10548ba893313a124d601d85130a2a14444f289ed0de603dc7b449338de63f92497d25b1e5124ae28b8511083610444e949298a2614444f643879d7a468a12ac5170a2a00fc1ce8380808715b428b851504aa010c1108b13070d249631786068eb7402c28c824485e70bdc1798dbe8c771d6c31d8e4e85d70bac72541498942052486a4923877210b248ac3b30b1923de9c08a7f22ee300a473c4fd09fe1a22471d235255523461808faa8f8b17e43e248c99d2e0eea454c04123c11d363a687f091470d4c4da922d11372b647c4489392d200b40188110911b279c70748838316294414f85ca877f0efc68a446183ba1182112c2251f2634a422c8d1a814302841d3471f89f21c7a1b9c933127224bc1b9893a8d37119434d41918022420c345819107b916264c188b50582271a230cfc319ca33cc67c8bc708c2162226ac9bf138213544e1487d8416411a3b1c763199921ce7bb900a90a73c6c3858c7c907f381491c823e906f42542ca8bb48fd32b8402847e78da616dc58f403786c200da212c0f70c09038e073842480c7187476e931501c6018a3eec3010da11f4e30e8f25112636a23cbc561076617221c7c401071d1dae6758bd28ecf1db406147538abe190c389930b05ca177428e91708e47456477d8fbc8d37118c6944629873a37422b5c62911e5153e9908d5c89170ecc90444678d96331a230c5550a9e3862227c2db0ebe003c3d78bc48877187490043c78e4610b21e1c5bf1fe90f0634b86bc872b1c242cf438388e23aa21bec641265509862008f26838f071c04f84ad229602fc97c854304c1096e3178e1683a7084c0e942259f26119c22d8e7e839b46247a684651d11059e1cf803f04b505262568e410781047e177913c822f078c4238f2d1f51044e01c90731cc902568f5846b06de00240058d32807339b41f4803919ad024e0e6811f157500e673683e11c9a1f4c01980390292349201ccd810fa6451c74687ed0f5600e473d846b207a433c3b38399075231546c08e65007e39ec764802517262e5473680930ea6044c08b844f1c46414416d4093807e024c1e1809507020e0c0b681670d363fc43b540399b0239b43cb8461078e192408c80250fda08943d5856b10461d4c21d803909160df473283a907291f4e73683e51d0911e608583b50279052623c81cd02911ebe9928f308f37042c1da8799816e42b23cbd1b708791e563218b3e85c71db4171474383de)) (q (ReplayFast.packedGroup 6 0x52c5bd86430e2a488c17285dd0a3a349a0a5c013110a052a0efc0130732146c0ef888507ce2b8a0efc399002622140ef845508e20f9c5c191a3104e203c1f4929d17462c8432185d883bf0f2400941d580262d3c2b380430732146c55e888506ce2c1422a81d507ce144c56d8b4115ea077c5b641d58a262bfc5718b4303be2e0a0e9c57d0c86436c94185df053217f20dbc401009a24ba0d2c7130c05047628b8515083a103c48880b511ad023e279818d042a0752021cb4f0086004c28b85130a2a14442b3808f023a13240db81d3034a29645278a57256a063495c862303aa0e347ab41a5899230a400983a90349074e7fe808e836f023c2648c290026144c28a9073036e08540ea8f3d031a103c52a8b05093506de0479073099230a400981a58ace069424d8d510705069626485130a2a144495f8a6e823b010c04780130ace2e3c23b888522f60ea400481a5023a0ef47ae81e9036e103c27983d6836f010c00986670e621cac28a8511036e29dc19b86ff102a074a0f4c49f107646620e9c5150a2229841f984110bea29d20dbd1d303a5047600985130a2a144408e87171ef613fc1ff849b14dd047600985170a2614540db86852332195424f91d1239e04720dbc5170a26145441d81b7023a140a0dbc013031a4b6426341a5802645ec0058477235e13e45984125887a20041c38b7e811f2af404783b307522af40928afb16c62af421e88050f6a2cec5ca412587660ea4009856717c22a8c5438a9706fe20143da91db151904762078a5e811f004c2b3888506ce023c56f81a5171d023e28985150a22243c48587811219010e55e811d036e004c021808f0a2e144c288812516b2270c4e289bd09e210544e541b7957a004c021808f023a049455e8b5307e22d62092c5170a2227144de8417082a193208ecabd00862af408e8013011e0ebc54986a922c62bc208ec013011e1eac76581251692100428b8998811f0ea428d40438026010c7578b448087004c08e80430abe07a440287b5036e2d6404786431692177c8a2930b0e0e1dd4988929f1afa100c3f541e98f4e10f458482d1152506de08e81b715260ee43b98b3915e215541318b24836f0474592923115e1010e08e8b570ada0dfc764885d036e2d6402192a5152506de08e8b5706fe004c2b1808f036e2d22047c0130ffe203c28b8513011e0f3c1f385cf0d322d4a0dbc5df03d5010e5ab837f100a1ed42a48af10042010c8738b0904d63b9c59c412580264a741f483e716322d645a985630e26475208eceaf002504361bf843d15450356328811d087d029e2ef850f25d501161cd82e30709007692d82ce8027029c55e801d00663acc00984550089004e00e8eb30066004c022d0cf06d20ea428b8b95153a2bec1c58b6280270074022801308d611645cd8b8f07ca2dc406a8a9d0216123a06ac01d20e62d8c2b680451736145c791839f1d92217406a8b28802700747598013172a2e7c5bf928b105a1ed48b18afa8027004c241801d08f22a72009c01d0f36004c22a81251539004e0f4810d020a141c00e803306d20dbc8d686390826107429d80b9036e29841ec8012824b11640f4801d008a2e7c28b85130a2a2e6c594862f024a2dfc32483a122ba2d8a092c18b08e604942098a5c88b300747598b9483d300747598b95003a1e6c0f48a9d173e192402285170a2614542a583a117362d8c01f856d073e45748c084590ba62e3c92a8b708743007402283a920e64bc45b88b8f07ca2e6a0f4c01d0f363acc0f48ec9074204941cc83a908d24a8c5514469803a07a476483a1024a0ea41cc8eb3087a4a5c5b4443d8a2e145484043a1803a1e6c75980450a2a2a645c48b87226a2d841d4907325e22db41f28b8283d300743d5879b008a2e7c54e8b9b1eb22bea00ecb4f03d200745c741e9808a0fac5cd41c787d62e3a00ec01d169d027604f809d087900760f48b9f038e2a7400e866f15be11a41d08ee507962dfc3f784ad1d923cfc12a840116c50e861cc839d07422d8c2618b948cdf2a7400e804517361cbc1cc839d07422d8c5ca857b07c22dc492a8401021a19ba397cb9f1dca3f645bf4027803a009c542466f8dea025a261c401148e1bd4211852d0081071e0f4810b038e0e6409e4469808a2e6c1c0c3e116e107fe085813c838f01145cd81e9021600ac5cf81ff15be009c77283e116fe2dc40e38dc883d32af4053c7b107de1ec40538469171e0fc43d8414b87e22dd2092c47324bd029e5a78789024a1ec41c08b9f014e2db4945882d0f6a0fc45ba92f115b61fb457a40a7969e1e2409287b107022e7c83981e902961cd439784c307e22e3c28a851109ee13d405344c396fe126c24c866f03ea1ce426192f115bd1cbe3c0872e8e6b14547fa908506c62e1c4338a988e5f011439787b10a2e14544e78515082a105c813873511be17d446e47358a2a02d448f85f51239052e28b85130a2a14440a58a6f14be105420b8a7111b217d405a8a731eba24620a5d07302962dfc324928b105a1ed424d849903de1aac29792f10cde2b2456b80211052478c3d38ad3049a3b64565466fa51620b43da87ed15f507a640288010f6a3af494583f10cde2e0c3f692f115b9052e87085130a222964524883b14f61cd45b1814b100a20043da8ebd23c64a2c57c414b860a07840f4872b0a2a) (q (ReplayFast.packedGroup 6 0x47612e85c111d503568c481cd0d36348a05bc9070511029e45780a70602062c6428f5b066e268409c84e105a605d44fd40a7860226842b488fc81271d4462288fc808b18ec17540438086011431f8eeb0e0e158c3638ea6808b011403880431b7e2d1c321863f0ac6062c06b86050bba024a022c043014e492c02240a783160acc06b863f00860114015824f1a9e2d440288f3a808b190c31f828505122e9c2ee8eea8087062c31f80c30c86035c02180451ffe491c4db8f3b18063d9c8b0912d1289024e14491611b7d0116021818b0c86014436a404383160acc06b8643018618fc0198565078a1e1422586cd042619d45a540279a1e1422009c55f16f9000e05380930006010c06a8b9b0026062c1f08b7101ae291a009c0d5173602dc5c780030126004c013804508da04740a540458026000c0498027008a04cc0a5c00301260eb42bd837b255d04ce06a8b9b000604762008380808b02dc02280d5816e2e3c0498753002502de001804307be0fac5b882ab1735024e05381330086004c5ca8afb016e2dfc06a8adf158e115c04940b78086004c08e80b715bd04760098ac708aa11945c7811d07c21f6c5cd4133814e052c54e8003008600ac085926704f22c3c5948afb02662034444400380062d8a0a5cb3d153a029c5ca8afb04d604cc40887b50fb104ce021800316c611240998b70814f004c5a78567014d04362ef8d2d24e9035622f91a910d9029e001804316c62d3c04ec3a91dd1009e2af857b2325000e0018b7f0026195c06a814b038e009c264919f008b04741f08b9a804f011406a8027013a029c1b88c03021a3b243f781d30a9a0d740af8ade83a702745ca41c7808a0354013809d014e0dc4601810d1d921fbc22a835d0a9a2e520a5c013016e010a022c045008600ac001801316fe44c456f404581aa0274001804316fe2e5437980450ffe1154232880f023a04ce94e824f163902de0189130813b004c05b809d0c8604962af855913fe12e428e9282813b02745cd40b7813a2e6c02192d10f0623c204ec00316fe02dc5288043077202748a78a5100260ee40928375230d04961dc8a511e0a010c01580130abe0dc48748af31eba1a8c8cc409d816e010c1dc8ba1002611b40e38043014e2c243d387ff101e02748ad40b7814e04945a7855307d6115405b8003002604cc013835d0fde3b2412a8a9908da2a82099c01308f611d45c1412581aa0f841f5800316fe04760218b8f017e2dc206ac0a7169d02de0538b4f073a2a72053c0130ace000c0218e9708e22dfa001c043002610bc00191470ace2e3c7578ee915be2f841cc845b024a2a72001cb4f0086004c001845f08ae2b7c049c093171d000e00187ef1d92029a001c5130a2a04748d180d5087210dc001853106ba0e641ce804315be2a7459980311e0202dc59a411d904a1ff4053c2550f4e1bcc0218a9d161e2e541dc8ba08087004c55e8043023a052c0eb8b63014e2b7c22f91a3008a20945ca87fd04aa1e9c1f78a9d161e2e6c1dc81d2814f004c0a58133014e14b40ea8b7e83af004c053814b080204cc92d852d0dea0104794841b034a07aa0eac4ad25f228420afc465171d029e02185130a22057c0ea8a5906b2144c288815f14d2144c288815f03aa29640218abd07da029c0f081ea83ab144c28881d702be248428b8a63157a104c0ea40a78a26144428b815f14c6100428a8a6f03ae2af40098399171e11b441d81df014e07aa0f0c15f03ae004c41e81e082bf075c55e851102be062c47d415f8a2e14444e98abd00860fbc099801302960f440af41d784da07a408e826d03ae004c2b187150c0a177c0f0426d9252004c0f584f70c4a1c4c91a41eb808609b455e41e180862af41f183ed16e9047608e814b8086146455e411d823a04ce021842115790476009811d026610540a58b9b0e26177c4044133823a004c23d8043157a144c28a8511026629bc13883ef07a2295c208815fa6162e6a099c11d0802100c00992e708f6010c55e883b11d209b208ec133002611ec97381eb023a057c333851703c21cac41d89ab10b6275a0f5c11d24b61bd414c852d03d64be472084528533004c0218abd08460fbc5cd87130bbe24ac40441eb8dea496c0218abd0a5a13c40208f29165a09b20afc01325ce11ec0af8efb023b010c55e85170a26145452f8a6114b613cc1ac811d1495057e00992e708f6010c1ab85130a2a100487081eb04e2057c1ac8a6484e31454288835914cd057e1cc92e70802438425983d1096a100c23d852d09e2105c69d87c902be42b447b41eb802611ec0f5801300862af420881a504d907ae00992e70a2e14540f58efb149507ae00992e70a261454288840121c2295497b8a5683d3010c55e83ef07da2e8a0a5cabd07de010e0a58b4f00862af4009856707320d9c23b9143153a2e3c5ca83e7073e2dc48398b6283bf144c2888a7b124202d4470818b257a29e20eac0b511c1052e009804307322d3c0a585670a2e14541b38b051716450c23b80070012077c0ea81e90e3e0f4413889cf03ea12720f4c013169e159c0a5804307320d9c8a18b8b0012077c0ea818b07b2105428888bf00ce2a720efc6cb0d8a19e451692d504b907560218399169e004c2b38b050a2a14442e18d270af6127c43789e48297004c5a7856700860e6455e81d503be) (ReplayFast.packedGroup 6 0x489447c828f1c8501861c78a470802001c007816108461bd42968a8e80ab0a9401d85b30b7e190c0c580550fea01843e181f9234a4352030c03b00aa1fd415285bf0c8601847fa811904da43540a4828103823c448b987430d5e07547fb800f033901862d385b30b7a00ec02a87f50a8a0a94321806108d6046407a84c48233062c876834e81eb435451686af026901860c5841510be0754061826d1b7d01560c885b30b7e190c126862b039e018402a90d51f162e2c3db8ccb1cf203d4205815702de3c1c71540618b6616fc77482ab090901560e7845503220a942de803b0b7e190c126818b0c56162c02a826d090a2eb45c5800925fe0b3c3488ccb1cf203d446188b5081601840ab816f02da38b490e8119056222fa0abcd2919fe0f34194411982de04647198dc504de478a02ac2a50b6616fc321824d00aa1edc6df8a410aae16340db8157197231fc6478c9519822ac41ad8aa682af055c3d58263153d055e7628eab059236f40ab8e6685930fbc6e38ec11b55073e0c885bf0c8609347fa82c921aa073c02a8a410596334c7cf845d051f478c1f787ab1b8e0a3c6d542cb913e062c4c38fab0ad632520e7c6430b7e3fd486a818b04da3ed414088b9039e26fa164c5bf1fea0aac9cb4191854a16f401d85bf0c86169c0c5821f00260b2453f8f5d018643547ae85bf0596108c2008190859716fc0c5841509e207541eb8f051b7d0b262de82a5059213ec1be42c9831616f416480c31eba0df2164c5bf0846169c01d8013054a087c3218fab069e1c5c51f90d4855716fc0c580550f3236fa152c5bf054a3dd47c586430316265c45784eb00ce0aaa161cd8307e231fa155c4db17710a9615582a50b7a16cc321818b0c7a3db47f1916f1f4e4ad477980448557190c15584a08563105476942ab8c86062c022809f0b9a40d4244864305560114710827f0b7e108c200813705a2392a155c5b30b7e190c2d3824d031618ac16582a505861e64164818b0b7e0a9416187990b6616f415882ab1b910b0e6df8055058636fc02a82cb0b66190c2d3824d0c560b2616485451a0e392c6b28e4f1ca2173c01286f902fd0b2e2df818b059601546df879905490b2e2df82c30912035481a86431c420114250842308020b2c7d5891705a3314c6bf8d5917a10b2e0c5848e85931dbc01d82c90a8600ec2d985bf0c86169c0c5826d008a453c7798e9d08310b2624480d50a8616cc2de86430b4e36fc113804509423bcc375905f1e150b0e15285b30b7a062c15580c28563190c02242ab9eba3db2152c643094109f63248ef516163bfc25182a484e3011c0c4426d80763e2c13e827f0b66190c2d390d504da4bbc7ca889f031622bc4be8fab251e3252136c99b0b7a1154136803b273a09b401d84551f1616fc321818b21aa3ed425084ad06ea244a136cf8b0c864122135c6291c51095e3b7842283ab16fc2de85b325121dbc0ea405580aa07362df899680ab07342df827d0c86095c86a8055039f4bf40e74055a1aa0934315904925fa23e491282cb2072015212bc5bf0b661eda0e7c8f914520fbc72141cd839a062c80f8011059207362de85b30b7e4a247d5419188462bb4282412f941a47c4835412785861d3c0328307062e432a08ecf5b018f09b47ae80c70e2e1c543858659067a48445e58ee100220aac9368fe105da282c6f0803b0fe5031e38b8715039e073408e80c700f623c401d8ca0818f1964063913f023a073c0e683bb080e09b401d833d0322049c846411d8cb2031c89f870b023a23ac19e8a0a823b01c40eb8659018e44fc13682ed04d5031e38580c70f9209b2063c7150cfa19643858717039a073c7ae811d18ce188c7bb82b10076031c04387af1c1209c41dd82d11f7a04bc12b4271839a04747a3925c823b196413886cb00e20472168c2db001e1d7c8b593050776134c2a2844f1f2e17b20e7c6590e2a159c15581cf05b6002c77841cf8cb23214345412f8d161a9418682710da5049e32c82dd024e3cbc84488f0818f04bc44e84ed018e11420e6c70b0e2a1c5c0e6871b05a21f247ae81ce8563196418e8ef700220ac20e7c03b03ba073a168c1cd0cfa3d7438b870b0e2a1c6c32c8e9f22d60b6c3af8887260a002c00789b706da0b441ba88f303ba1f2c26a42d191e6077426a87cb14a231320e6c1cd04db0cf48a041cd84da075c17682f505a2157c0e642d184da075c17a82ed0e2a0b44155818b26760732168c6590d161c5c19e8ee084db1c5413682ab11e200ec824426d85a2062c99d86590e16200c17182d90d060cf431182dd001e4834136880700760dcc49642d985c6062c32c84d101c20b62171c65901be0b6610b833d0b010b4632c8efb025e48420c8c7170cb20b745e581908557196419e82d90556075c3858a0b05a20bd40e642ab8e2e159c32c82ab0c463b3a168c2ab0cb20cf416e800b0ace1c2c1d9836d0cfe218a155c659067a0b7400585670e163e8c505836b0c8a0edc6cc4299876623aa138c5c1227d09b62cf8246832300441ee8b110a760642135c2f505050956351851e849f0a0c94882888007000c87f41eb80061da20f4c0030f410786001873683bf000c42a41d78e160b3a0eac5bf0845074e3208428839b01b46ca41c7a176361a0bac87719e9057e3218b5482974e542c282491d76404a099c8d51839))))) (q (q (q (ReplayFast.packedGroup 6 0x85c0888353082601f429b8a9b1f0203e2007c22d01a61b24007821703f2073c126807102ae044450983b31351055e126822d0616003c10b835301a608ec10b883e81a7003c10b8353045a0c2c1268071225a125c108804f00a60624864400f849a01c407c81f9039e08b4185824108523d7c81a821b049a01c4007823f01a638145df86f5229a26a2007c24d039e08b418581f9048210a410d90351ebe230475280710776055c76c8ff9049208040e48007001e1f1c01d8d4f043e0c8c45284ef0331055e29c853f255611dc0ab4241849a16ec6498fcd048a44b211dc24d00e203e2116c1f9049a01c47f0876f137616ec21441f9839e07e4981822d04ad06de6c481b6845b07e40e78c93049a0c2c364822d0ff214dc43487930bd203d2116c6c903f2062c1268dcf00c7018c44f421f84e61daa108cf891536090a0fcc1cd049a01c40fc911083ff49044d141f9849a109c624834b061600ec0388497020a07541678a9b048644f40dd852683ab1ce41968d35000e228a0e7c24d00e2073c0ea8fe10ede10a432189ba83ab0c2c0ea824d13fe00ec15187d7225a09147fc816f0fd10756126818b0c8618fc02880eb0aca1f120e7c24d00e2108c10d8f5f1e4a073c32181b5128244b20e7c4231ebe109c3b6824d08fe180c4ff803b225a1c543ad41cd9fc248aa0e0c9591ca506f61bb823b0ba106de1d38500833b1c2416741918042048c32287a50cf505fe6f98ebf1bd505be3b6900a82db04e447f416180e230820abc39525b105265958cf48213008414240979fb644b203ec03b00fa05242118097080e035c528910b222224b204bc149012e04220a4c149012e035c77e86e100fa294407784230c4e1664126829f1a8a377c60886291bb9052604b873f0fba025c4418fe081db021c108889281af01f40c580d708ce4824211861f01d9035e528818b241232f439f80d68213294414f828081af0a7c368407d80fa025e0c584671fc101f67f0821906a629442bb84170432062c14f852f01ae22c406f8c5d012e1afc29a81090aae00ec39f80ef0292074482d9123226e266c818807d13961a046118d530eaa368206bc18b0432294465e920901ae1b2c14f414994a20e4c57b8c990fe2149a084c73f268d025e01d910b09be025c0de852681db15dc39f8cbd0fce3fd206bc52f043e1bb2060c5e31911010e2718972804f035c076802700862bf4010818b1926030206bc0d7004e0084021818b1926446c7b9861717e24b1409e8f3b0212106c0e8850c827b453402482708213010c013802122362fc46498617258a433c30d89b3008903fe41d8657045903b601380210086367a06bc831004d030606b8aa4804f009c0c580d7056604f40a481570b4616bc75985bb021214043758f2b0846097439c8df11bde03fc365840d018207ec0188d510bfe140c076415782c2052609e80270316185c30c864117e20f1c96280710776159c464413d8316030c6208ea081ff10343df8a3481db008468c8d57222224c2014c04f048200a420640818e9e03fa030c4e71bd9009e0c580271f4e072c013c13d0086009c1d680ed0c89009e0218c93027a062c013885f082a3c62013c043192604f40c583c7084627a488d84090b5e3acc04080610d96351c29b8489090a1bac931802680c336fc03080570e72458209ec13d03160aca09ec157029204f401085a30b5e0eb432091e1060604248998119059e105428f86eb1226140c4388d57129228dc129413d8292055c021895702da4c0c2089319027a062c75090ed210d05b60a4921902c3010c3224157875240f20a4c18b01ad02060158080827b28b413041198e721a8c4db40f5a6da0a72030c5af004236fc3688a250a450156023840c80530b3c3758de0804301542df86430042383c70583eb07e237b47ba8ca48043008401484ef00c2008402a85bf0c86383c8248415194a0fa45c587bd1bf9018601080550b6616fc3218ee919de105479f4029804201542de85bf0c86169c126818b1fea33bc824841500c23cfc0ff925509e2442c53f8b0c804301542d985bd0b7e190c2d3824d031618ac0108ee90c8233bc6f68e0f1a9a108c01483eb0802382c09e925522162c3400985cf02fe225c37b845514fd008602a85b30b7e190c1268e0f194a353482483e907e200848f187b7078637f470587ab0f6633d422a809508ee208c3c38e0704fa384202ac5bf0316015420a92cb00aa0a9408c814901ea05b427d84ef082a23cc0c58157016a02446644157918a22b445e8819116d01562df84230316073407a81490232015413d827f06020a9426485bd0b7e190c2c5909d21aa2e2c1e1846b08ee055c78190230bca142207ac1cd0232015413d827f06020a9426485bd0b7e062c2c58a41113e058420a80f517160f0c235847702ad05860b082a50b7e05b4277842282db07342df8ff501e905860e685b30b7e0f5c004836b01e905260c581cd0292046402a827b04fe0c0415284c90b7a16fc2c580f517160f0c235800908ee108c84e81571d460a5a0abc15702c2301c4c7898b00ce39e46ea416191860cbc34a8efb1175055e1958c07131e3cdc4c540f58232015413d827f054a16fc32185a7049a03d20a4c1cd0232015413d827f054a16fc32185a7049a13f47fa80f5a1aa290403080f482330a940c5838881eb) (ReplayFast.packedGroup 6 0x2061d985610f6e3acc04088850d9601942bb857903ae0b32040c0e5076615841b5800906ce035c07580650a82035c2b083b306ce0dac00480e501d6019444192891c6e020429f83db0192008421384b70b4103261d9856106ce0dac00480e501ae03ac75980650af2220c9448e3701020b3c1d1853f0dd21d8c0058a212286172c188800f24a610547248e9b183607bc0bc4081876615841b5800900ca14fc1ed8f5d228610b42118109081a0324007911112761adc4538081126d03ae29b80eb184e1b941ed40d781ca0ecc2b0836701ae480c1e340eb9a8e052a072c0eb02620ecc2b080e517ba0d9c32192d1025e441c94085df029715cc9094131876615841b580e517ba001c2bd913300ca1a8c28f92d081d70ecc0af86c901d504be2b091431b4d03a61d9856106d603945ee8643000e0d9c8a1800f17ce0a440af867313fe17743a0851f0a6e04641408b4d10e61efc21340e58c860a8a00dc01b02cd010e243804312e9018e14885dd0c060ea48178be70766028407c812f00c610a45cb87bf03ee039407490051722142c098800f1eba44b435b88ed194d04c681782910bba0ea45f387bf01d2142c53e4063825e0a8c3018673205e492c07b806310e604c48b3829e82630cb483740638546180c3398be701ee028407c841324960ecc4398a7d225a3d6c19e871500c647248028942825f492c14c412b8eea134c1dd40a183e603e430181a5014203dc339812f0d4a1a8c0988f5d025504c636a8923031d04ae30085df0ab2180c38682a31d6a10a40288b9717ca12c409581f71a560d8409840f988362e3207ad035083a190c07580a1034a1b241dc818e81d7190c9a340e1885203dc30085df103623ac95b90088143056c30140658b9200842e1406383161d9c301402980420972013c61d004e00a429b85a30042018c27485e90d921e4c07a4063861600a601385bb0042062c55f40278c3a00a47e6879501620284955802717de4b12014c61d00523f32013cfcd0c3a009c014c53f0a76150c2f09077266e198c274402781421e5405888e2804b009c190400f804a003c4934025804a18ac4c6807104ba3d6c1808063004a00ec0328029044e249c15f898b131e08342cb8c3312fe0ba41159361131100a6014892680cb4c1c80580df15220c42031c071124e3d7c3b780250c5600ec188898d03fe105c98381d920162a6c30a4025924e00944d1818b00c606d46e74063801e26940c588af0316373c0328ea311e601c40c580630b16030c05a815480c7003c01d8063067a33843b0834f262a19742c282f526361ac2031c9a7001e13143a38065060e3a8c479800f007621344d0879f0d5e304c0d782ff00c61fec42488450cd6079c0a78151044e267c3e088391b6640448298276804b003c01d80e111e63d744d1818b1f562344750831103660cdc17086450b16269445789951b9e269c032820b036a1d1c36f84c5134214ac98d81af05fe400c8388849108a018c33481e30f821f941138277063200947a940e181c2066c06180e1029603ac20880f882ab2ef41338bae81f3494c0388e77115d03ae070814b115e03ac0aa830700e2003c03281570622057407c87e320a213120aec071001e07f432185a50f2e28a45dc83ef18ad055e03880b51765055600789a481d7003c20a80eb02aa230a075c2050ede0c040da8155115a22cc45b834901b2060420d92530e1e03ac2cd8cb50c62054c1464155840a1dbc18081b5057a01944c2898101a20d140c080eb02a605544bf92491311052e070898c81d707ac8b240e18316268a069d1390e09024e09c84e10125029607b81448143219412c407d81a60384126807100fa0d2c075815701421cec7c4889b000e48b40ec843a8143055c12680e100fa0d2c05280eb00e202840a58fcd0852125c54d80df03aa0b3a0a5c0a1190e491c0a5889b0646404a050c23f014214da0abc24d01c201f41a580eb02ae003c0da852f1d6a05742ba8e0e82bb14bc7ae8ce10e2240a40cc8f88814b03ac75280a51b8503ae0758f5d105502860fb81f50e76028415c41578c9e0b5c44d414b8d9a2fc4923814a81c30d4c10b800f049a01c445088ae81a70934014c0712221003e1268071001e00a489680d3007603847298ea5271a055c1a981ed03e2085c4608ff71b8617ac39e81b70a8a057432541b7a25a0934752803b0d420b7c32541579d4a00ec1a580a51b86091489e832d0a7e07dc25e40a59ca60cf40528ff701d7091489e83b1272902962f580a5064a226a070c03b00521a94367830b05f633443e481d71f560c4a069c00f0052186c322912d049a034c29f859f0b0e2fbc5d3829b0dce0702069c029001e186c322912d049a034c18580eb0de20912069c029047901f6126813e80530934038825d007600a41d685bb0b5216d4007807d049a14dc3758ed7118100a603e800f049a01c40698213043610b41e385af0b4600a41858d470a6e1bac28484a501c23a9412940e1849a3b5c7c08252805301f4069821b085a168c2d783c7001e093403880e102ae36fc7c082470d4a00340144157869e168c2d7800f049a01c43e981b71fed03862d185af049a01c41288ea50fa62fb2069cf2506a60d5403e800f049a01c401d850101a623047fb92210141034e18084151a8e0ada03ec00f049a01c40708c851fc2)) (q (ReplayFast.packedGroup 6 0xa8412682c70f9e3b1401093030bde0c0401b8ae700a2269c07b842517de47541ab83a915c20ed45db8a0d09c6227c7bf81fb0d221ac411388430936050c785846b1435029e039800f061e029c4cb80a9934a035c45740a7801e0c241878301006e268c05389a5132601cc4d08697115e1e2c7d086bc814f269c15089a50e9219ac4c989a1109a051c1a38697247620d48dd856f108a18b43dc86d903bd00de007830f06120aec01b8073213a029c00780210851029e01d8645085100de01d92dd00e601442b28037001e00ec11382371e560b3c053871901523f1476a8c90815301442b2800f06120c3c2a1865b0c02003c0c88fc7044a3c2a053c073001e08dc01b830f0076080c20f84c4806f003c01d87eb006e1c542b18353262a07c411b9336806f00ec007830f21420c2403980a7262a09ec77388af00760d4c0f882b9001e4c5411b8f5d00e6030c947803700120a540548ad11a960774778894a806f003c01d9315046e0d4c0f781ed1eba01cc15080371a9607740438c7318ea319405e862f104100de29d86e52106052c16787210dae11b401b8f6e814f003c03980a7004209ec84e8428814f1c5c19e870b1eba01cc007830f0076191445780c3251e029c7be8c90814f21ec2b38383097e2c1c66a40738542003c126803b01de05bc98380df2016029c7ae8fe104f63b9c14f811d042e3d6c0ec817719c20b1438b8f7d0fa211343d680731ad2071a053c03b001e207c07680f5014e0e640128135001d029e00780f501da00ec9838235044e037c40f8a1500f6029c3a684c4814f00ec007881f260e089c07680f5142a01ec0ec82a101de093416287d10f5a1f543fb816f031623cc2269313002a029c13d8134814f003c12682891ad2029c110835d0aea35aa07ac76f083a0092076d0f9001d03a6010930281c3223c448887f10d61b043998632804b009405dd0f90616015603e8926804b02ec01280548177062c97a88831fc64cec7ad405581760c040fe805506120a1411380e103160522070c227142a062c56289a280ab003c02a40bb804a3d7c05d818b11064cec233932a81ab23bc4cd40bb81aa07648e48f5f042e40d4070830901760a1410e8717030903860c580e081ab062c08580d501c3003c88f40d5882e02ec14291150fc628f202ac18b126e24b449d8939041a20da026c04d00a902fe61f9154814b08c443640438086382a050c16d1445023e0ee859080b700947f0402b83c605a42eb4025804a3d1c038805b06122132012c02b011e021c03d9085004a042c0ee86c2811f00ac0128a5100e201ec0c584a71ebe0cdc4b1903509de105c2ba86fb134a21644d1402b82160864038807b020e217c0769085011e3d74253868913363ed489b81290076244a012c18b0c063d74083810f156a009403d91ed0e523d6a012c18b054601ec8f686031eba021c0388f5b042e43dc7b5871901aa266a000c001004a30b45f08001004a30b40748d5d1c4e00ac4058e31014238cc6f189251c520ebc97e8f1e814303840128c2d000200ac71380a5014201e47178f3307be043471540a5804a30b40158661196200ac71380010c02177c761402b9c4e00040128c2d01d23574315802b0c8618fc6f18e31001e181c71483af0b0e1b6c3f189c9037a0292015ce331c4e02fc0c58025185a00ac93a8f1e81d30094616869d1bc6003c14180210ede248a070c00f1bc502fe0128c2d00022f842c6402582aa03a40a78e3100b6000413480e1017e03d4010802481eb000402d814f1c6203a4134815501c202fc6d38e271c660f8471580f51c5215ec97e82810b8d03d66ae81551c4e0384719855b00b609a41ce862901de0542070c14f1c62016c3218157024a03d47f080e082af053c71886430ce60554713805b02ae0e6412e839d050238a42be88950dc20ad43e4928282af38d407481551c4e357402d82690fb21ecc3fb8ab10796118c93f8cff1fb238ba0aac0e9029e3acc718415181d2053c71883e107d638ac717809f2276495497f8cff0a3a487c71a40bf9c4e38cc1cc896708aa0f841f58fe1017e38aa074cd5d1962053c718805b04ba0934723828101d238cc2aa83e9122a00a47158e2725fa09aa074c05b029e38c412e80211bc632c471286031c5603a4907414f8b16016c47540bf9c5e02fc92a8e7c82972c548a08f2b018e0a4a0a4c993134a41344d141319db64b1a00ec40f003904be790822907ae481472c820081d714fc29d806481af03bc6d8800f134627f4219899281031dd4032402981ae02041d98561228600a206bc0810ede02041d98fe10859032604083b3025d02061d985610102032403285410aee035c9448f0f0d0e220c16a40d7819202041be80d681cb003c0ac40d78042062c1d9856106ce0dac8a187b71d6603ac2b083b3019201943ba836b00162884010818b0af64a2407280150012450c3db8eb3001e0e9c9298bdb18462f1c5d88c2517e6305c6078c01236a1752064c3b30ac20d9c22a836b002a002c8a187b71d661acc36580d703160084320800f0a0203ac5109253019103ae007815908d6494c60d40d7861e0ecc2b086cb01ca0dac005836722861edc759848b001e140406b815908d605d206bc00f0d961acc22a8a21029103265ed8c251cb6303a040c3b30ac20dac00380810af64864899825500c9) (q (ReplayFast.packedGroup 6 0x214c2d6855f0316214c13d86710d9644fc528834b06120cf406985450e2e1c2c014818b10a6093452886cb0abe013c0138051180a4724088887b01b6050c5458441025d014629384552246416c082848100a6422409680510bd9014e22a81650882125404182cf00a300ec0c3404f8d96013c47383010cce162c4d281af1341013e3658ea11eba013c1be8852809f1b2c7ae932b00761a24013804f08fa072c650404f80421b2c7ae855f0d0e195c34480c9090101367fb824a809348fc28e4047801e412201bccad03ad009e01b8f5d15ce2fbc03180490aca3e8c2258605004e01ac9258a0d02120bc42858007008e0dbc20d8411061e3a8c35889a71d024d74299404980d60c3c02880371eba2fbc013806b00c6062c18083091d42084c751804d0092132415b8415204e14ca026c18b00ee06e410e81088093018c01b8f5d15ce2fbc04280b10316084c08d8ae717de181422585df202a26bc4cd84510661009e024802700a2018c0c592ca80933fdc2f080371eba1092013c06300d6012420d80270aca187401b8f5d004218ac184877123aa2fbc5738be10c0a0ea415c8bb7141a02f40fd86b10cbe126c9a0861108d60352024c0630c3a009c85080371eba01ac010818b24e23be40da8114804f009c0314047808e018c024800d00d6001c0848235217a08e402b8053009e00dc7ae8bef004218fc6318423042a08743a2818d180611bc2978df509920474218404980d6018c0238109047200dc7ae861b01620512023c04700c601ac13c8edd009200dc0268415042a3ff4813874506bd013603180371eba10942ef804c810b3d2c85c404d8c7e01342114037806e021401b806b00c6062c180830902160ada08ac0630c7e01ac2b2924b02120514211410b80d60c240318037036a2fbc08585652496318c225922f0211042e0358f5f00c618fc0da8037132e042c01087651805042e479806b06860cdc187830900c6062c2f783751e0a2c6c85e91f3134a22bc4d392930886267a01bc06300d6106c184830f006e01440c580c30aca00841d48ae7174a0ed48ea8bef141a1ac419f810b068647cc25285091ba5042e028803700c62e942ee856523aa18fc208841b022a0d4c08581ed03e2409415c868c806f018c03580510aca048c1b780790212089c20885f900120f64005800725620c3c184841b075218fc5d38b1b19c246840998037046e0ae420f81f71e16462c6958fce8267092c5a6934f0b0a1b9c386936309321312031c60300c6021681b806b061e02140af80251eba030c0998123010e108c4cb81dd189a10044c84133804a10b2042c02500d6405c0918573085901ae007815502ba13fc0a4815b02ae34740428133202e01ac0438327226d04ce0aa857302b902160ae81550ae605240ad81571a3a003c042815502ba13fc80b808720d61b1c89b896f026501ae061808500d624fc2b58bbc82bb0524301415b81f205560a48157085a018e0318050829305240aa807d062105560388583029205540ab800f05e22834212863d1eba4a4c3ae41558b0644b40a4c155001e0524705415580e205540ab800f0b060e24493912d0eba4a4c7508213037e1cb40acca0d0849055638685fb0bf215640aa833882af00b401241558bf617e44f54151824a3c9c650406b91aa01ac03388aa814f029c6d8414f81aa191a092c1251dc504f61dc87730ede04f2092c55d02fd040e6f48e0e8103454c01c402383163a840618021001e190c0149048802704940a7855f0d963284384808107321dd47ae815111e61bdc010862b0f22008c32087eb273a0b3c009845508da0ee42e789270eb21c9408185f71956068c67d41518e2e32820a7c6cb06f904960a780dd00a20494706414f8c86383206ec0291c190146016805080ef0dd485681c30f4500b67f08f5b0316085c03b807b02a20a7c0078719005a0444209806306c900b603b8719083a00b403d8151053e003c0a780dd0ece4b8c51c89031292139460f4151a2ce062c2ce414f83163f847ad814f0e2a33da0a7cfe1031601ec14f87d6829712846f88044829305247ae84c9206a254c271894e829305240bd894e829313944724147845e079c7db407580ea061204bc24d012d050e2a1936f145902a601280a882331cb408c413d94a2248a08fc1f5023d035e0fb84ba8047008c06b40c78cfe309a037c06f027902360638b1481173bf404640898116022204dc1c5013504ee22a81a8823b28ec24d41198c262fa208bc4d907f9043e39d84ae821b157c0d5410b8bc2176a083c65b074903b627088fd022e1492071cdef085100d608c86cc8063100421186f524b614b48c1402d8316331200bc031001e00b400b828104660a240108fe11b6100c6016800f002e0a24140857d004200ec0048007049600c42db834f21ee17040f882b9074e2894167813b023217ac20681cc806300b400780170502089c3b78146802f003c0168035000e005c1878309006204240108227260601440718a15017a430a071c00f00424c0c7af81b5269d00c601a80310012038c0538f5f01da3ad490a84ef26a103b60719035014d038e00b8db0815302a42c440df8b560c0a06bcc6918f6007c67340bd934a003c0538021060201cc1849303017a035c07189a681af1bdc15b40bd934201cc0078309115e083c3a780a70c56) (ReplayFast.packedGroup 6 0x646d840bd80322d2a05dc019267102e600c8b90816300645c240ab8032475a054c0190185029600c88cc811b006446940858032231a03fc01900fd01f600c88ae80f7006445640798032232a03bc019084d01d600c842880e70064467406d8ea213847dc8fac80b7016c8a740598002191202bc18b004200044f4404b803210b2020d0ef084500fe7899015229900f605a907c80030004208803d0c86062c01385f90bf62afc073803f0e721ab4127403f804e000401e861b1d8e0d3a01ec0270002186c01e803f256e103201fc5df084900060c580410712010401f8027027e015c12b80f7004e04fc321806d00b2475431f8d710e72012c03c80f90002234471e85092356065495b80aa80b3009c2604041807e01c401f924b008247e402bc643004e0a0c31f85df1ada15c421286e726d6093a020c18b004e482a01fc02704ba008401f403d804e00f41a7403f804e0a2201ec643004e00f4016803f050e06841d48b9c807f0ebc8a48c831d3100f6016863f007a3b1c0ac403d804e190c98486ab0d5e1a9c2488a89139210942f0803d050e4adc08e403d8d56272421285e1004e190c35783af056a0a0a016c071005900e6013876e80573d9c0ee40039fd2211c79688490f1e019c015803902e603c400140399b6607940d84025948a1d2a00cc18b134600fc01c801900b603ca00ccfe1007a01d401f80390032016c0c5802507320eec7ad80410eca01dc4a8800f17da3d7402b404180b6006401f80250776104c10b8065020a2a6c09580410a4e0e5c03d833d00b246f424984412721016603980590032266c89b8c8b00c101ee02d8105004a104c00c803f0776010454d812b00e6019403d80851335010610b81bb008201f2042c21700ca016401c801901ea016c2938343072e34e48b7815108da15fa03ec0b921ea1d347de4077807a019403d807500b200fc01c801900b6062c3b28311001e2fb46f482e11be638640528da080cb072c7e4403d80ea00fc10b801901ea016c0ec8551007a0eec7f0876501f500f610b805b0222036c60291c916ee076402c803f0072006403b90d507b20f5c01e807d00ca365425084ad0e4501f68b790831eb61c5c82b4065842e016c08880db180a47245bb83d703b2016401c8019053e4c3c188936100ca3bea03bc21701ea016c03b855080f7115403a80590072006402d818b0d261a240078de90d1d01de01f8019077501d601f805b03f9016605d8fe0807f00fc87c800f007e014c7f0802500b2416c1cc8013042e3c9400c807d1619016601f8fe10d92085c02d8111142600e400c90d4807f062c01f85cb0826171402c8f27007200640078cee80b3062c01f85c5042e00e400c805b00b2044201fc05b1fc2004c14f4039804e3f82016c02704b9006e3108cf4803300a402d81fd00b600a403d802d0752006400d8039031600fc6c0854f00ea25443178d4c807f01ec01680190052016c1d4803909520e64077807718aa399401f82651c1901de03d802d003200a402d801b031601dc62c86b9000201d4079895080ef016c014807b005a0ea400c801b0072062c077858f1cd21ae4000807512a218bc6fb403981de3a2a00dc07b075200b4014805b01de3a2c03d8019005200b41d48039000201d41cc805b031603bc25481fd12a203cc03b8e0d1bee006c6a640779ab618bc536826480730c0418a4019810a1acc077805b005201ec01683a91d163abc0fe90a700ee00e47068c1d19ea37dc00c8166807303bc02d802900f600b41d48eaf08ee023423883611d1602c401c407780ee0214077805b005201ec01683a91d16104c0c58ef100121bbc0409372810b159c03d83a9005a00a402d80ef01523a5c0428c8b1eb502a6077805b005201ec01683a91d160e641b0847708e202a40588e0d183a37dc2a4803f183a07f46e08d4c816303bc02d802900f600b41d48eaf011a3a2c20983f10162335c79f809f0bce30c406240b181de016c014807b005a0ea4745818b22a502a6077805b005201ec01683a91d5e11dc0469373007300e41f28d15188e341472e408d98a6348c7428e871cc6341470540859b3a3a2c1f882c319ae2ee42c78cc081071a8c07f407b804a01de014805b11d501d603d829e80d7033c1608fb680cb128498090d480c7133c21640559f6a12144cd4053869e008c0cb804e80a30be4493404f861e0152011c34f0027008c0098f5e8047009c02780510732004c01189a30abe1b2c64f80531f1e015c7ad80a680af383c6a68c1d1b3617cc82490c70ea9014e1d9805180261b2c011855f00ca4a240c28051213a03ac2bb810d009e009c05488f31bce382c70781a707d633d428d8dec80a3108c36580eb0abe01942bb8185021a40d2009c6cb0abe004c03a80648027014c38b903500ae013c02880c30b1600a42148021001e004a02bc0530e2e013c02880c300521044429827b213a009c6d88ca080a7013c365855f011a1a1c1a186570caa194c167803b00a6189c758840f0a122f0a029c55f0d961a1c32a8653059e01440e9855f0d961a1c32a804f0ca60b3c01d818500a2030c013841b10a600a413d80c080a3013c365855f03162944429827b075a104c02886870d121fac4f992e106960c240ec91ef0a4e448c1574051882600a4013871700a2150c3f5803b02a1014620983ad0316)))) (q (q (ReplayFast.packedGroup 6 0x167c0ce87170e26199c1a78301002e0bc4580803d08c100ce00d9083005e067442087090b3e13c429683f907aa018456c82f7009900be0008403005e3902010c0272091005e0328021002e021a017c4f100e9005e23e802f004e11d423d80211942009c43d8401004e21ec00b8ad102820484545402f88ea11ec23e80210066038c3d18ad1024200bc01390bf081e00f2019c01308fa2c5a010c02703960084019803d08f611f4650403387560082017c027194100867ae8689002649cc02740158042005401980dd007e0fa46fe8e11012a41cc7038df70c9200bc0238d4c805f000404a8c1d005e0ed45f0804b0a7614b4420870100fd011e2b6854922c60ab48b487aa807f00cc014803f194900560198029007e3294019917b002a159c23b8367253600a406e854907d20ea46a681fd183a01246fe8df723c617c404a856d0b1e1eac3d48e07015e10d201fd14700ad00ce0148e0d008e015c2b3809d1bee35342f7804700ae00cc9bc83b501aa00fc0568e0b0b1e0ab41c583e50416111483e4047808e329202bc089270d011e1f88e0a807b000405340218072383a000c057000207f40108926800300a401e80210002011a008c00d0022028c9bf820080b303340804057804201c201ec0a901063692010c03d00423eaa024cc1d1a9a0ab46fb402180420064750803d8152008601e8021011500f6000809f1c1e012401e809f07d237f2024c09f194900f601e8021013e015c83990fb132e10440244057807a00843b28b16809301644f180b6807b01241da803c8093000404f9048807b015c010841b132e016430c8415007a01e403e80210836105403d80c3007a265c02c887d0ef21f34024822702123294842885f251d01ee01e841b132e10543b7898500f6034443e877d0f1e0c3c184898f110225fa04cc01b17e10226054808380323a8203cd09b1e3a25ba030c8411a764b04100405382e621e424640498c1200ec154403d813e003a01bc0d3206500ae00d80390e3a014c923401b8cfe19f4044803d005600e400d92610e42148406f86e724de15ec0078083129a151c6768d3101c9006e01586c5006e004c024801b0ede09742e080d88057006c475801b016219fc7ae830f001e07f418d8cf4803719dc33e801b1f463d1c09e925c803719fc893802b00363bac36386e7007200f40a5402b8cfe037c038401b807a022433b867f2612006c00791270a8e3e1c030401b80f23d7433f8087007200ac00d89a280f319dc33e80a4807b00f438b8f5d0cfe021c0ee8d00807b00f4039cf5d11e500f67ae867f010e19dc33e80b91f46188c0448139007a01d403c84f1240a0efc039403d840a022409c86770cfa02e47d18f770c46132404c84f1017a033c06282c1007a28c40c180b50f3a06b201ec67d0cee02e43118f77011204e427880bd1f460314384871709920b0408b803d0ef21dec3e68f2d054e06b4145817d03020ccc50f40c59466045c52140998cee19f405c8fa3134619f433b80b9011204e47ae867f010e3ddc26480c5061e33fc01d89a1040a04e42928751028e214404c816b033e01bc4be40c58cfa19dc31180891eee182438b84c9001e031409c8751016a0262062c00f1412283c4a78d77166e28643bc830b0f9a0d4442781ef044e0bf205eca07022e280a05cc7170e123bac1a740b18cfe1c9a024c6770cfa3e8c02480a4811319fc4cd402f805e0222055c0131b7d02960008c66807b081c01e409f800203a204dc20901d902260198c1a803f007c0444097805a3eba031cb2d005900e601c802d804e4adc00080f70c02177c2ac8075005a025c01380630f76103204cc89903ca0c7a04bc0010095022e0008fcc80df0d2406781e880b7010c00c84ff09f6448c27889df0e3a244c3728ef300b640f48918e951f6a288c05280672231010e38b8f5e808326845af897c8033006405481d1004e003c0749035014d006605481d1004e0064020804300de1044322861702a101be0208019132e25bc037878c808702a402180970152072c00c81d1091212040208f5d038a009c092809f0132022c1bc86ef22de054204cc44725f204a204bc0270152074400c81cb00c23d74446408b80de4a1a020c027003202a40e881cb002633f424481252276010404b8399037607140cd808b271205442028f5d0336009c0b189e707a5022e013801309120eb40928399049a16e42d6808b09da076c97c8162812f0104054804383a240d402540418152072c00c8013004e010401081d119fa06ec0e284891ffa108c0928405080220bc0c4910b026244444ad4041804202a400c81d10376071401385bb0b62049404f913b077210442f38a8b1da61fd408c82cf06223de4179809a803300a402083b50152074481a80190152071401980bd1f9602e41428041075202a40e280bd004e010c32280da808703146dd401981523d740138019020602a40dd81c5225a2b648968033017202ac05e809905de025a00cc041004e495c054841b00663d740e881c5016202e406a80bd003202647eb811f225a010a020c02701ce010402540e7a49a02a201fcc191845006600c803e80a3006402840a78032029a031c01900c5038e00c8f8c81b7006407140d9803210aa06ac0190995034e00c9292819300642b540c5803210ea04dc0190135030e00c80d88183) (ReplayFast.packedGroup 5 0x5626e89a08027002c039801308aa04da009c00b134201243a88c0d109621ac479807d009a42ca008c02b068223ca005c011001626940cd8049134200ac19b80d300d9004603e819b08aa2684104804909c214a442388130a1a269c01680b50bea0fdc1fa8357077a0112006c05f00b1002e00589a10d6613840cd800d060201241aa807d01a6264c3f088f50081003600589a1041201242708529109221fc0cd800d01a6249c05485970022003c64e4011833602a4008803d195100462c586c10e6600f4445400d833611540068309011d003602489a1010a02d4049400b93421acc02484e103361154016800b001a1a2428680110d72096c7484011801a2684104926b011a02d404d400d9342082402484e10a52212443f83050782199c0cd8455012e0cdc169400b8092268410484e10a52212443f869705c2066c22a8751005a47f435d83010cce19b450e804f0bca0cdc01b8994801300040038455029d001e10d8355061e003c00a8027001e3d7c00c9048800340d4296814d0ede002c0039035000200a401c84f10a5a15cc0098fb500121cfc12f8df500324be44a54009a06a13c42b980010052002c0098fb5000e00e4296800900521c744ef86e3021e035c09d83ad081222a2005c5731335002600c908f005e252a003c57309fe0772000d03509e215cc27f80010012028400690cf06ce0d8c1b492b30a7a001c005845104460284023803906e200d44d2859502263a0a006c573000213fc00480a1206a00e43b7805b004213c42968071005e10146fa90350ae613fc00b80311f6a032494a4009a06a00e4000876f00b600244a58031189a265a004d03509e215cc1b3836306d214ec29e800900160f6c2288d1318da0fa468f40018ede000427f8573001a00e403080a9007207744a5400d8002006c207903509e214b426485730e221c5c00c8071005e007437a8ed307ae4be40838009001a00440b18fb500ae1abc0324001881e40d401c84f10ae613fc86780551ebe00641848285002a02fc00080d30122333a00dc01b061e01560078014803715cc81a84f10132006c7ff8d1900a901c601c90d480cb01244d689cd13c226e40b889da80c340d400b802f04be007202bc1930669013e6da8f61012d01367ae804280973d744d3400180020202024c0011345011e0008908808700042ba403f80020302019c0010175008e00085ca8043000403b401780863d7400b80a9004644b44938283050a00f494d80208047000409e80aa802f1c242cf8717002e13d427d8477000201d4200804b1dae008c5b9834e8047008c1bc4017800200bc019807508023d7400d939d0e12)) (q (ReplayFast.packedGroup 4 0x268400189a5001e264c1828daf02a601f4006805d1fce2144107800b12fa010400f806e801f01244d0807d000626940938927098a004c7f388450f9a27f4184837712fa00fc849400d8092268403e8003134a049c493801300d621344fe897c800700344d380430005003600888f3134201f402480131fce211c796800b133600b4063802b133e0cdc06987768007268403e804900263f9c425886b0ea242cc4be801111e6211c43a88490fbe083c0168d79132a003441890f7061e27f419b81f11c1e264c266870300760d1c0a9899f0cce1fec76f82e70006265a006c01111e6268403e804900263f9c425886b0efe2124419878f041e1d44007892700a218dc31a8025001a2cdc07e87330c1a182c2c585930cce079c06580b31ffe014c4ce4011934201f402480131fce212c435820f0ea2066c10980170022269c87b8051008618d4012858b0cce1b3c7ff869f22522672009c01313423d7400a4017801e00f401f8f67002d004e00989a0802f27f409a401589c6269a009c4e511e5002e0098927134201f4024800b024e2692005c0150026002c47989a100921d441a692bb00a20c049228992802b268400a804900fa3f9c4238875001623cc19b8f5d0676269c7f789948027004c4be800b11e626847b38f5d13fa26944d383fb1325) (q (ReplayFast.packedGroup 3 0x40d4277885f081e00040318007134a00243a3807d120224142fa860f0dfa1b741c884ab103a1ad45cc81e0800b00144cd400b800a000c00389a500fa002c511800d04ea10cc50289fd142d00360018007134a00140058a230b2a01f40028a23129201a40018007004600cc0b0400b800649dc00485f50006001c4d287471ebe1dbc4cb899f066e0c042ca84d701c242d2004c0030002269a002c0030ede009c003800108aa1a240028d7b00863a3a002c003000e000422a868900960022001c049134201f40098fe7108a205c00189a5000a049c0068067001e264c619822700160a843ab909d10c22662005c0490026) (ReplayFast.packedGroup 1 0x490006002c2078999000200240028003206a13bc7af83370cc9000600280030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32663 : (runProg 6 (evenMask 217) (s32663,get4 s32663 0) p32663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h44 h76 h82 h86 h88 h90 h96 h102 h104 h108 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4257 u22 22) u26 26) u86 86) u90 90)
  have u81 := (R (R (R (R Z4258 u22 22) u26 26) u86 86) u90 90)
  have u33 := (R (R (R (R Z4259 u22 22) u26 26) u86 86) u90 90)
  have u97 := (R (R (R (R Z4260 u22 22) u26 26) u86 86) u90 90)
  have u12 := (R (R (R (R (R Z4938 u22 22) u26 26) u76 76) u86 86) u90 90)
  have u38 := (R (R (R (R (R Z5331 u22 22) u26 26) u86 86) u90 90) u102 102)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s32663 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z5421 u26 26) u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 Z2004 104),(R Z6779 u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7543 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z190,Z3861,Z190,Z190⟩,⟨(R (R Z1017 u82 82) u88 88),Z5955,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2184 u108 108),(R Z6913 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3005,Z7839,Z3005,Z3005⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z5107 u26 26) u90 90),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1394,(R Z6220 u82 82),Z1394,Z1394⟩,⟨Z2393,(R (R Z7123 u44 44) u108 108),Z2393,Z2393⟩,Z3201⟩,⟨⟨(R u15 Z621 15),(R (R Z5315 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1787 u33 33),(R (R Z6656 u44 44) u108 108),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2633 113),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z887 u17 17) u22 22),(R (R Z5543 u26 26) u90 90),(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨(R u104 Z2076 104),(R Z6803 u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2847 127),(R (R Z7592 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,Z6015,Z1129,Z1129⟩,⟨Z2241,(R Z6949 u88 88),Z2241,Z2241⟩,(R u127 Z3049 127)⟩,⟨⟨(R u65 Z437 65),Z5183,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1480,Z6335,Z1480,Z1480⟩,⟨Z2454,Z7162,Z2454,Z2454⟩,(R Z3227 u128 128)⟩,⟨⟨Z682,(R (R (R (R Z5336 u22 22) u26 26) u86 86) u90 90),Z682,Z682⟩,⟨Z1834,(R (R Z6688 u44 44) u108 108),Z1834,Z1834⟩,⟨Z2671,(R Z7318 u88 88),Z2671,Z2671⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z963,(R (R Z5577 u26 26) u90 90),Z963,Z963⟩,⟨Z2110,Z6848,Z2110,Z2110⟩,⟨(R u104 Z2891 104),Z7744,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4796 u22 22) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1192,Z6091,Z1192,Z1192⟩,⟨Z2343,(R (R Z7004 u44 44) u108 108),Z2343,Z2343⟩,(R Z3096 u44 44)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5215,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u96 Z1542 96),Z6503,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2531 113),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3258 127)⟩,⟨⟨Z708,(R (R Z5376 u22 22) u86 86),Z708,Z708⟩,⟨(R u38 Z1874 38),Z6730,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2693,Z7395,Z2693,Z2693⟩,Z3510⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3799,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z980,Z5824,Z980,Z980⟩,⟨Z2146,Z6881,Z2146,Z2146⟩,⟨(R u113 Z2956 113),(R (R Z7782 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4894,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,(R (R Z6152 u44 44) u108 108),Z1341,Z1341⟩,⟨Z2361,Z7033,Z2361,Z2361⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z556 79),Z5274,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1753,Z6579,Z1753,Z1753⟩,⟨(R u113 Z2570 113),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3327⟩,⟨⟨(R u15 Z730 15),(R (R Z5401 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1930 38),(R Z6753 u82 82),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2733 113),(R Z7504 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R (R Z5427 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2010 104),Z6789,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2806,(R Z7553 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z194,Z3873,Z194,Z194⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5964 u82 82),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2188 u108 108),(R Z6918 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3014 u90 90),(R (R Z7845 u44 44) u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z390,(R (R Z5112 u26 26) u90 90),Z390,Z390⟩,⟨(R u96 Z1425 96),Z6255,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2398 u102 102),Z7133,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3209⟩,⟨⟨(R u79 Z646 79),(R (R Z5321 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1796,Z6667,Z1796,Z1796⟩,⟨Z2645,(R Z7289 u82 82),Z2645,Z2645⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z922,(R (R Z5547 u26 26) u90 90),Z922,Z922⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6813 u44 44) u108 108),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2855,(R (R Z7655 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4770 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1154,Z6024,Z1154,Z1154⟩,⟨Z2318,(R Z6956 u88 88),Z2318,Z2318⟩,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5195 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1491,(R (R (R Z6383 u44 44) u88 88) u108 108),Z1491,Z1491⟩,⟨(R Z2478 u40 40),(R (R Z7166 u44 44) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3234 63)⟩,⟨⟨Z691,(R (R Z5342 u22 22) u86 86),Z691,Z691⟩,⟨(R u104 Z1845 104),Z6711,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2681,Z7354,Z2681,Z2681⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z967 u81 81),Z5643,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2128,Z6859,Z2128,Z2128⟩,⟨(R u49 Z2920 49),Z7758,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,(R (R Z4816 u26 26) u90 90),Z300,Z300⟩,⟨(R Z1205 u22 22),(R Z6103 u82 82),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2348,(R (R Z7011 u44 44) u108 108),Z2348,Z2348⟩,Z3106⟩,⟨⟨(R Z510 u90 90),(R (R Z5228 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6539,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z7205 u82 82) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3266 63)⟩,⟨⟨Z713,(R (R Z5380 u22 22) u86 86),Z713,Z713⟩,⟨Z1885,Z6735,Z1885,Z1885⟩,⟨Z2697,Z7453,Z2697,Z2697⟩,Z3524⟩⟩,⟨⟨⟨Z160,Z3828,Z160,Z160⟩,⟨Z984,Z5843,Z984,Z984⟩,⟨Z2156,Z6891,Z2156,Z2156⟩,⟨Z2966,(R (R Z7790 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z344 79),Z5067,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R Z6175 u82 82),Z1369,Z1369⟩,⟨(R u38 Z2365 38),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u12 Z568 12),Z5293,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1760 u97 97) u102 102),Z6591,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R Z2593 u82 82),(R Z7254 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3342⟩,⟨⟨(R u15 Z737 15),(R (R Z5406 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1934 38),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2744 113),(R Z7518 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3670,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),Z5499,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2062 104),(R Z6794 u88 88),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z2815 63),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3877,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5980,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2229,Z6929,Z2229,Z2229⟩,⟨Z3018,Z7851,Z3018,Z3018⟩⟩,⟨⟨(R Z400 u88 88),Z5166,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z6276 u44 44) u108 108),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7140 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3213⟩,⟨⟨(R u79 Z657 79),(R (R Z5326 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1813 u97 97),(R (R Z6676 u44 44) u108 108),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2658,(R Z7308 u88 88),Z2658,Z2658⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u17 17),(R (R Z5561 u26 26) u90 90),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2084,(R (R Z6834 u44 44) u108 108),Z2084,Z2084⟩,⟨Z2874,(R (R Z7679 u44 44) u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4786 u22 22) u86 86),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1171,(R Z6036 u82 82),Z1171,Z1171⟩,⟨Z2328,(R (R Z6977 u44 44) u108 108),Z2328,Z2328⟩,Z3068⟩,⟨⟨Z455,(R (R Z5201 u22 22) u86 86),Z455,Z455⟩,⟨(R Z1496 u95 95),Z6412,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2511 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3239 63)⟩,⟨⟨Z695,(R (R Z5348 u22 22) u86 86),Z695,Z695⟩,⟨Z1854,(R Z6717 u88 88),Z1854,Z1854⟩,⟨Z2685,Z7362,Z2685,Z2685⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z972,Z5771,Z972,Z972⟩,⟨(R Z2134 u97 97),Z6873,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u49 Z2932 49),(R (R Z7762 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4822 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z6116 u88 88),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u38 Z2353 38),Z7015,(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5232 u26 26) u90 90),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z6552 u44 44) u108 108),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u49 Z2546 49),(R (R Z7212 u82 82) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3272 63)⟩,⟨⟨Z717,(R (R Z5392 u22 22) u86 86),Z717,Z717⟩,⟨Z1911,Z6744,Z1911,Z1911⟩,⟨(R u49 Z2705 49),(R (R Z7481 u44 44) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3546⟩⟩,⟨⟨⟨Z174,Z3832,Z174,Z174⟩,⟨Z988,Z5854,Z988,Z988⟩,⟨Z2170,Z6897,Z2170,Z2170⟩,⟨(R Z2989 u26 26),(R (R Z7811 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z356,(R (R Z5073 u22 22) u86 86),Z356,Z356⟩,⟨Z1376,(R Z6195 u82 82),Z1376,Z1376⟩,⟨Z2377,(R Z7085 u88 88),Z2377,Z2377⟩,(R u127 Z3165 127)⟩,⟨⟨(R u12 Z586 12),Z5300,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1765,(R (R Z6611 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u49 Z2607 49),(R Z7264 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3357⟩,⟨⟨(R u79 Z744 79),(R (R Z5410 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1944 38),(R Z6763 u82 82),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u38 Z2756 38),(R Z7528 u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3682,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z793 79),(R (R Z5517 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2066 104),(R Z6798 u88 88),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2837 127),(R Z7564 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6007,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2236 u108 108),Z6943,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3031 63)⟩,⟨⟨(R u1 Z415 1),Z5178,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1470,Z6311,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7150,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3223⟩,⟨⟨Z669,(R (R (R (R Z5332 u22 22) u26 26) u86 86) u90 90),Z669,Z669⟩,⟨Z1818,(R (R Z6681 u44 44) u108 108),Z1818,Z1818⟩,⟨Z2666,(R Z7312 u88 88),Z2666,Z2666⟩,Z3452⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z951,(R (R Z5568 u26 26) u90 90),Z951,Z951⟩,⟨(R Z2105 u33 33),Z6844,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R Z2884 u40 40),(R (R Z7723 u44 44) u108 108),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z275,(R (R Z4792 u22 22) u86 86),Z275,Z275⟩,⟨(R (R Z1179 u88 88) u95 95),Z6071,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2339,(R (R Z6996 u44 44) u108 108),Z2339,Z2339⟩,Z3086⟩,⟨⟨(R u12 Z472 12),(R (R Z5205 u22 22) u86 86),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1510,Z6455,Z1510,Z1510⟩,⟨(R u113 Z2525 113),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3253 127)⟩,⟨⟨Z703,(R (R Z5356 u22 22) u86 86),Z703,Z703⟩,⟨(R u104 Z1863 104),(R (R Z6726 u44 44) u108 108),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2689,Z7375,Z2689,Z2689⟩,Z3500⟩⟩,⟨⟨⟨Z139,Z3773,Z139,Z139⟩,⟨Z976,Z5779,Z976,Z976⟩,⟨Z2142,(R (R Z6877 u44 44) u108 108),Z2142,Z2142⟩,⟨(R u113 Z2947 113),Z7766,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4889,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6136,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u38 Z2357 38),(R (R Z7029 u44 44) u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u15 Z531 15),Z5269,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u38 Z1723 38),Z6563,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2550 49),(R Z7228 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3322⟩,⟨⟨Z723,(R (R Z5396 u22 22) u86 86),Z723,Z723⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6749 u82 82),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u49 Z2719 49),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3557⟩⟩,⟨⟨⟨Z183,Z3849,Z183,Z183⟩,⟨Z1004,Z5863,Z1004,Z1004⟩,⟨Z2180,(R (R Z6903 u82 82) u88 88),Z2180,Z2180⟩,⟨Z2994,(R (R Z7833 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨Z370,(R (R Z5083 u22 22) u86 86),Z370,Z370⟩,⟨(R Z1389 u95 95),(R Z6211 u82 82),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2384,(R Z7092 u88 88),Z2384,Z2384⟩,Z3194⟩,⟨⟨(R (R u12 Z590 12) u44 44),Z5309,(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨Z1782,Z6619,Z1782,Z1782⟩,⟨(R u113 Z2622 113),(R Z7270 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3392⟩,⟨⟨(R u79 Z750 79),(R (R Z5414 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1977,(R (R Z6774 u44 44) u108 108),Z1977,Z1977⟩,⟨Z2781,(R Z7537 u88 88),Z2781,Z2781⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,(R (R Z5423 u26 26) u90 90),Z758,Z758⟩,⟨(R u104 Z2006 104),Z6783,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7544 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R Z191 u76 76),Z3863,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5957,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2185 u108 108),(R Z6914 u82 82),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3008,Z7840,Z3008,Z3008⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z5108 u26 26) u90 90),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u12 Z1402 12),(R Z6223 u82 82),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R Z2395 u102 102),Z7129,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3202⟩,⟨⟨(R u15 Z622 15),(R (R Z5317 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1788 u33 33),Z6659,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2634 113),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z888 u17 17) u26 26),(R (R Z5544 u26 26) u90 90),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z6804 u88 88),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u127 Z2849 127),(R (R Z7624 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4752 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1130,Z6019,Z1130,Z1130⟩,⟨Z2295,(R Z6951 u88 88),Z2295,Z2295⟩,(R u127 Z3050 127)⟩,⟨⟨(R u65 Z440 65),Z5186,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1481,Z6339,Z1481,Z1481⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z7163 u44 44) u108 108),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R Z3229 u128 128)⟩,⟨⟨Z688,(R (R (R (R Z5337 u22 22) u26 26) u86 86) u90 90),Z688,Z688⟩,⟨(R (R Z1839 u40 40) u44 44),Z6695,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2678,(R Z7319 u88 88),Z2678,Z2678⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z964 u81 81),(R (R Z5578 u26 26) u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2112,(R (R Z6851 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u104 Z2897 104),Z7746,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4797 u22 22) u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1201,Z6093,Z1201,Z1201⟩,⟨Z2344,Z7005,Z2344,Z2344⟩,(R Z3097 u44 44)⟩,⟨⟨(R Z507 u76 76),(R (R Z5223 u26 26) u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6519,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2534 113),(R (R Z7202 u82 82) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3260 127)⟩,⟨⟨Z709,(R (R Z5377 u22 22) u86 86),Z709,Z709⟩,⟨(R u38 Z1875 38),(R Z6731 u82 82),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2694,(R (R (R Z7406 u44 44) u88 88) u108 108),Z2694,Z2694⟩,Z3517⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3800,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z981,Z5828,Z981,Z981⟩,⟨Z2153,Z6883,Z2153,Z2153⟩,⟨(R u113 Z2958 113),(R (R Z7787 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5057 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1362,Z6155,Z1362,Z1362⟩,⟨(R u38 Z2362 38),Z7034,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z557 79),Z5275,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1754,(R (R Z6583 u44 44) u108 108),Z1754,Z1754⟩,⟨(R u113 Z2572 113),(R Z7249 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3328⟩,⟨⟨(R u15 Z731 15),(R (R Z5402 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1931 38),(R Z6754 u82 82),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2738 113),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 (R u12 Z763 12) 15),Z5469,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2015,Z6790,Z2015,Z2015⟩,⟨(R u63 Z2808 63),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3874,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1023,Z5972,Z1023,Z1023⟩,⟨Z2189,Z6922,Z2189,Z2189⟩,⟨(R Z3015 u90 90),(R (R Z7846 u44 44) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u104 Z392 104),Z5151,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u96 Z1427 96),Z6256,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2399 u102 102),Z7134,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3210⟩,⟨⟨(R u79 Z647 79),(R (R Z5323 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1799,Z6668,Z1799,Z1799⟩,⟨Z2647,(R Z7290 u82 82),Z2647,Z2647⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3704,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,(R (R Z5548 u26 26) u90 90),Z935,Z935⟩,⟨(R u104 Z2081 104),Z6816,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2859,(R (R Z7662 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z244,Z4777,Z244,Z244⟩,⟨Z1155,Z6028,Z1155,Z1155⟩,⟨Z2319,(R Z6957 u88 88),Z2319,Z2319⟩,(R u127 Z3061 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5196 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1492,(R (R (R Z6384 u44 44) u88 88) u108 108),Z1492,Z1492⟩,⟨(R (R Z2479 u40 40) u44 44),Z7168,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u63 Z3235 63)⟩,⟨⟨Z692,(R (R Z5344 u22 22) u86 86),Z692,Z692⟩,⟨Z1848,Z6712,Z1848,Z1848⟩,⟨Z2682,(R (R Z7357 u44 44) u108 108),Z2682,Z2682⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z969 u81 81),Z5762,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2130 u97 97),Z6860,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u49 Z2921 49),(R (R Z7759 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4818 u26 26) u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1208 u22 22) u32 32),Z6107,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u38 Z2350 38),Z7012,(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3112⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5229 u26 26) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u96 Z1644 96),Z6540,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2543 49),(R (R Z7207 u82 82) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3267 63)⟩,⟨⟨Z714,(R (R Z5381 u22 22) u86 86),Z714,Z714⟩,⟨Z1886,Z6739,Z1886,Z1886⟩,⟨Z2698,Z7459,Z2698,Z2698⟩,Z3525⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3829,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z985,Z5849,Z985,Z985⟩,⟨Z2167,Z6893,Z2167,Z2167⟩,⟨Z2976,(R (R Z7808 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z346 79),Z5068,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,(R (R Z6179 u82 82) u88 88),Z1370,Z1370⟩,⟨(R u38 Z2366 38),(R Z7050 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u12 Z573 12),Z5294,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R Z1761 u97 97) u102 102),Z6596,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2594,(R Z7255 u82 82),Z2594,Z2594⟩,Z3345⟩,⟨⟨(R u15 Z741 15),(R (R Z5407 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1941 38),(R Z6760 u82 82),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2745 113),(R Z7523 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3672,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u96 (R u79 Z787 79) 96),Z5502,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 Z2063 104),(R Z6795 u88 88),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z2824 63),(R Z7561 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3878,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1064,Z5991,Z1064,Z1064⟩,⟨Z2230,Z6930,Z2230,Z2230⟩,(R u63 Z3023 63)⟩,⟨⟨Z406,Z5173,Z406,Z406⟩,⟨Z1447,Z6280,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7146,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3220⟩,⟨⟨(R u79 Z658 79),(R (R (R (R Z5327 u22 22) u26 26) u86 86) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1814 u97 97),(R (R Z6677 u44 44) u108 108),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2660,(R Z7309 u88 88),Z2660,Z2660⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z948,(R (R Z5563 u26 26) u90 90),Z948,Z948⟩,⟨Z2096,Z6839,Z2096,Z2096⟩,⟨(R Z2880 u40 40),(R (R Z7680 u44 44) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z258,(R (R Z4787 u22 22) u86 86),Z258,Z258⟩,⟨Z1174,Z6043,Z1174,Z1174⟩,⟨Z2329,(R (R Z6987 u44 44) u108 108),Z2329,Z2329⟩,Z3071⟩,⟨⟨Z459,(R (R Z5202 u22 22) u86 86),Z459,Z459⟩,⟨(R Z1497 u95 95),(R (R Z6431 u44 44) u108 108),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2515 49),(R Z7176 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3241 63)⟩,⟨⟨Z696,(R (R Z5350 u22 22) u86 86),Z696,Z696⟩,⟨(R u104 Z1856 104),Z6719,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2686,Z7368,Z2686,Z2686⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z973,Z5772,Z973,Z973⟩,⟨(R Z2135 u97 97),(R (R Z6874 u44 44) u108 108),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u113 Z2940 113),Z7763,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4825 u26 26) u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1274,Z6123,Z1274,Z1274⟩,⟨Z2354,(R (R Z7022 u44 44) u108 108),Z2354,Z2354⟩,(R (R Z3122 u108 108) u128 128)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5234 u26 26) u90 90),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),Z6555,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨(R u49 Z2547 49),(R (R Z7213 u82 82) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3317⟩,⟨⟨Z718,(R (R Z5393 u22 22) u86 86),Z718,Z718⟩,⟨Z1912,Z6745,Z1912,Z1912⟩,⟨(R u49 Z2706 49),(R (R Z7482 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3547⟩⟩,⟨⟨⟨Z177,Z3842,Z177,Z177⟩,⟨Z989,Z5856,Z989,Z989⟩,⟨Z2171,Z6898,Z2171,Z2171⟩,⟨(R Z2990 u26 26),Z7812,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z359,(R (R (R (R Z5074 u22 22) u26 26) u86 86) u90 90),Z359,Z359⟩,⟨Z1377,(R Z6196 u82 82),Z1377,Z1377⟩,⟨Z2378,(R Z7086 u88 88),Z2378,Z2378⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z5303,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨Z1770,(R (R Z6612 u44 44) u108 108),Z1770,Z1770⟩,⟨(R u49 Z2608 49),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3359⟩,⟨⟨(R u79 Z746 79),(R (R Z5411 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z6765 u88 88),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u38 Z2765 38),(R Z7529 u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3683,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z5518 u26 26) u90 90),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 Z2073 104),(R Z6800 u88 88),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z2840 127),(R Z7565 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3882,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6008,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2237 u108 108),Z6944,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3035 63)⟩,⟨⟨(R u1 Z424 1),Z5179,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1471,Z6312,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7158 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R Z3224 u128 128)⟩,⟨⟨Z671,(R (R (R (R Z5333 u22 22) u26 26) u86 86) u90 90),Z671,Z671⟩,⟨Z1821,(R (R Z6683 u44 44) u108 108),Z1821,Z1821⟩,⟨Z2667,(R (R (R Z7315 u44 44) u88 88) u108 108),Z2667,Z2667⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z952,(R (R Z5569 u26 26) u90 90),Z952,Z952⟩,⟨(R Z2107 u33 33),Z6845,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z2885 u40 40),(R (R Z7736 u44 44) u108 108),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z284,(R (R Z4793 u22 22) u86 86),Z284,Z284⟩,⟨(R (R Z1180 u88 88) u95 95),Z6072,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2340,Z6997,Z2340,Z2340⟩,(R Z3092 u44 44)⟩,⟨⟨(R Z484 u26 26),(R (R Z5206 u22 22) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u96 Z1529 96),(R (R Z6473 u44 44) u108 108),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2526 113),(R Z7184 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3254 127)⟩,⟨⟨Z705,(R (R Z5359 u22 22) u86 86),Z705,Z705⟩,⟨(R Z1868 u108 108),Z6727,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2690,(R (R Z7389 u44 44) u108 108),Z2690,Z2690⟩,Z3501⟩⟩,⟨⟨⟨Z141,Z3774,Z141,Z141⟩,⟨Z977,Z5817,Z977,Z977⟩,⟨Z2143,Z6878,Z2143,Z2143⟩,⟨(R u113 Z2952 113),Z7768,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4890,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6139,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2358,(R (R Z7030 u44 44) u108 108),Z2358,Z2358⟩,(R u63 Z3126 63)⟩,⟨⟨(R u79 Z550 79),Z5270,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u38 Z1725 38),Z6564,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u49 Z2551 49),(R Z7229 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3324⟩,⟨⟨(R u15 Z726 15),(R (R Z5398 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1922 u97 97) u102 102),(R (R Z6750 u82 82) u88 88),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u113 Z2727 113),(R Z7499 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3561⟩⟩,⟨⟨⟨Z186,Z3854,Z186,Z186⟩,⟨Z1005,Z5864,Z1005,Z1005⟩,⟨Z2181,(R Z6907 u82 82),Z2181,Z2181⟩,⟨Z2997,(R (R Z7834 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z5084 u22 22) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1390 u95 95),(R (R (R Z6215 u44 44) u82 82) u108 108),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2386,(R Z7093 u88 88),Z2386,Z2386⟩,Z3195⟩,⟨⟨(R (R u12 Z591 12) u44 44),Z5310,(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨Z1783,Z6623,Z1783,Z1783⟩,⟨(R u113 Z2623 113),(R Z7271 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3393⟩,⟨⟨(R u79 Z751 79),(R (R Z5415 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1998 u40 40),Z6775,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2790,(R Z7538 u88 88),Z2790,Z2790⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3651,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 (R u12 Z759 12) 15),(R (R Z5424 u26 26) u90 90),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u104 Z2007 104),Z6785,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7545 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z192 u76 76),Z3866,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5959,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2186 u108 108),(R Z6915 u82 82),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3012,(R (R Z7843 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z5110 u26 26) u90 90),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u12 Z1404 12),(R Z6232 u82 82),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2396 u102 102),Z7131,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3203⟩,⟨⟨(R u15 Z634 15),(R (R Z5319 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1789 u33 33),Z6660,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2635 113),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R (R Z5545 u26 26) u90 90),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z6805 u88 88),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z2850 127),(R (R Z7638 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4754 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1141,Z6021,Z1141,Z1141⟩,⟨Z2300,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2300,Z2300⟩,(R u127 Z3051 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5193 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1482,(R Z6363 u88 88),Z1482,Z1482⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z7164 u44 44) u108 108),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u63 Z3232 63)⟩,⟨⟨Z689,(R (R (R (R Z5338 u22 22) u26 26) u86 86) u90 90),Z689,Z689⟩,⟨(R (R Z1843 u40 40) u44 44),Z6696,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2679,(R (R Z7338 u44 44) u108 108),Z2679,Z2679⟩,Z3463⟩⟩,⟨⟨⟨Z113,Z3758,Z113,Z113⟩,⟨(R Z965 u81 81),(R (R Z5581 u26 26) u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2113,Z6854,Z2113,Z2113⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R Z7754 u44 44) u108 108),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4798 u22 22) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1203 u22 22) u32 32),Z6095,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2345,Z7006,Z2345,Z2345⟩,Z3099⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5225 u26 26) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6535,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z7203 u82 82) u88 88),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨⟨Z711,(R (R Z5378 u22 22) u86 86),Z711,Z711⟩,⟨(R u38 Z1879 38),Z6733,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2695,(R (R Z7429 u44 44) u108 108),Z2695,Z2695⟩,Z3519⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3813,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z982,Z5838,Z982,Z982⟩,⟨Z2154,(R Z6884 u82 82),Z2154,Z2154⟩,⟨Z2961,(R (R Z7788 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5059 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,Z6159,Z1364,Z1364⟩,⟨(R u38 Z2363 38),(R (R Z7039 u82 82) u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z562 u76 76),Z5276,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1758,(R (R Z6584 u44 44) u108 108),Z1758,Z1758⟩,⟨(R u113 Z2573 113),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3331⟩,⟨⟨(R u15 Z732 15),(R (R Z5404 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1932 38),(R Z6755 u82 82),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2739 113),(R Z7509 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 (R u12 Z765 12) 15),Z5472,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2029,Z6791,Z2029,Z2029⟩,⟨(R u63 Z2811 63),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z5975 u88 88),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z2212 u44 44),Z6924,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3016 u90 90),(R (R Z7847 u44 44) u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u104 Z394 104),Z5152,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1429,Z6264,Z1429,Z1429⟩,⟨(R Z2400 u102 102),Z7135,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3211⟩,⟨⟨(R u79 Z648 79),(R (R Z5324 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1808,Z6672,Z1808,Z1808⟩,⟨Z2652,(R Z7291 u82 82),Z2652,Z2652⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,(R (R Z5550 u26 26) u90 90),Z936,Z936⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z6824 u44 44) u108 108),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2866,(R (R Z7673 u44 44) u108 108),Z2866,Z2866⟩⟩,⟨⟨Z247,(R (R Z4784 u22 22) u86 86),Z247,Z247⟩,⟨Z1167,Z6031,Z1167,Z1167⟩,⟨Z2326,(R Z6958 u88 88),Z2326,Z2326⟩,(R u127 Z3062 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5198 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1494 u95 95),(R Z6388 u88 88),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u104 Z2495 104),Z7169,(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u63 Z3237 63)⟩,⟨⟨Z693,(R (R Z5345 u22 22) u86 86),Z693,Z693⟩,⟨(R u104 Z1850 104),Z6713,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2683,Z7359,Z2683,Z2683⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z970,Z5763,Z970,Z970⟩,⟨(R Z2131 u97 97),Z6861,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u49 Z2929 49),(R (R Z7760 u44 44) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4819 u26 26) u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1235,Z6108,Z1235,Z1235⟩,⟨Z2351,Z7013,Z2351,Z2351⟩,(R (R Z3118 u108 108) u128 128)⟩,⟨⟨Z512,(R (R Z5230 u26 26) u90 90),Z512,Z512⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z6548,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u49 Z2544 49),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z715,(R (R Z5390 u22 22) u86 86),Z715,Z715⟩,⟨Z1891,Z6740,Z1891,Z1891⟩,⟨Z2699,(R (R Z7463 u44 44) u108 108),Z2699,Z2699⟩,Z3536⟩⟩,⟨⟨⟨Z164,Z3830,Z164,Z164⟩,⟨Z986,Z5850,Z986,Z986⟩,⟨Z2168,Z6895,Z2168,Z2168⟩,⟨Z2977,(R (R Z7809 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨Z349,Z5069,Z349,Z349⟩,⟨Z1371,(R (R Z6180 u82 82) u88 88),Z1371,Z1371⟩,⟨(R u38 Z2368 38),(R Z7054 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u12 Z576 12),Z5295,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R Z1762 u97 97),Z6607,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2597 49),(R Z7256 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3351⟩,⟨⟨(R u79 Z742 79),(R (R Z5408 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1942 38),(R Z6761 u82 82),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2750,(R (R (R Z7526 u44 44) u88 88) u108 108),Z2750,Z2750⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨(R u79 Z788 79),(R (R Z5511 u26 26) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2064 104),(R Z6796 u88 88),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2826 63),(R Z7562 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3879,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1065,Z5992,Z1065,Z1065⟩,⟨Z2231,(R (R Z6941 u44 44) u108 108),Z2231,Z2231⟩,(R u63 Z3024 63)⟩,⟨⟨(R u1 Z411 1),Z5174,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1452,Z6288,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7147 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3221⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z5328 u22 22) u26 26) u86 86) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1815 u97 97),(R (R Z6679 u44 44) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2664,(R Z7310 u88 88),Z2664,Z2664⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z949,(R (R Z5566 u26 26) u90 90),Z949,Z949⟩,⟨Z2099,Z6840,Z2099,Z2099⟩,⟨(R Z2882 u40 40),(R (R Z7681 u44 44) u108 108),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4789 u22 22) u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6064,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2330,Z6992,Z2330,Z2330⟩,Z3073⟩,⟨⟨(R u12 Z460 12),(R (R Z5203 u22 22) u86 86),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1499 u95 95),(R (R Z6432 u44 44) u108 108),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2518 49),(R Z7178 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3242 63)⟩,⟨⟨Z697,(R (R Z5351 u22 22) u86 86),Z697,Z697⟩,⟨(R u104 Z1857 104),Z6721,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2687,Z7373,Z2687,Z2687⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z974,Z5774,Z974,Z974⟩,⟨Z2136,(R (R Z6875 u44 44) u108 108),Z2136,Z2136⟩,⟨(R u113 Z2943 113),Z7764,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4861,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1280,Z6131,Z1280,Z1280⟩,⟨Z2355,(R (R Z7027 u44 44) u108 108),Z2355,Z2355⟩,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5237,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z6556,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u49 Z2548 49),(R (R Z7214 u82 82) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3318⟩,⟨⟨Z719,(R (R Z5394 u22 22) u86 86),Z719,Z719⟩,⟨(R (R Z1918 u97 97) u102 102),Z6746,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u49 Z2707 49),Z7486,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3550⟩⟩,⟨⟨⟨Z179,Z3847,Z179,Z179⟩,⟨Z990,Z5857,Z990,Z990⟩,⟨Z2172,Z6899,Z2172,Z2172⟩,⟨(R Z2991 u26 26),Z7813,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z365,(R (R Z5078 u22 22) u86 86),Z365,Z365⟩,⟨Z1382,(R Z6203 u82 82),Z1382,Z1382⟩,⟨Z2380,(R (R (R Z7090 u44 44) u88 88) u108 108),Z2380,Z2380⟩,Z3175⟩,⟨⟨(R (R u12 Z588 12) u44 44),Z5306,(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨Z1771,Z6615,Z1771,Z1771⟩,⟨(R u49 Z2610 49),(R Z7268 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3372⟩,⟨⟨(R u79 Z747 79),(R (R Z5412 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6769,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u38 Z2767 38),(R Z7530 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3684,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z885 u17 17) u22 22) u26 26),(R (R Z5520 u26 26) u90 90),(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,⟨(R u104 Z2074 104),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z2841 127),(R Z7566 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z6011 u44 44) u108 108),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2238 u108 108),(R Z6947 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u1 Z426 1),Z5180,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1478,(R (R Z6331 u44 44) u108 108),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7159,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R Z3225 u128 128)⟩,⟨⟨Z676,(R (R (R (R Z5334 u22 22) u26 26) u86 86) u90 90),Z676,Z676⟩,⟨Z1822,(R (R Z6684 u44 44) u108 108),Z1822,Z1822⟩,⟨Z2668,(R Z7316 u88 88),Z2668,Z2668⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z960,(R (R Z5571 u26 26) u90 90),Z960,Z960⟩,⟨(R Z2108 u33 33),Z6846,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2886,Z7738,Z2886,Z2886⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4794 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1188,(R (R Z6083 u44 44) u108 108),Z1188,Z1188⟩,⟨Z2341,Z6998,Z2341,Z2341⟩,(R Z3094 u44 44)⟩,⟨⟨Z492,(R (R Z5207 u22 22) u86 86),Z492,Z492⟩,⟨(R u96 Z1530 96),(R (R Z6475 u44 44) u108 108),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2527 113),(R Z7185 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3255 127)⟩,⟨⟨Z706,(R (R Z5374 u22 22) u86 86),Z706,Z706⟩,⟨Z1871,Z6728,Z1871,Z1871⟩,⟨Z2691,(R (R Z7390 u44 44) u108 108),Z2691,Z2691⟩,Z3505⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3793,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z978,Z5820,Z978,Z978⟩,⟨Z2144,Z6879,Z2144,Z2144⟩,⟨(R u113 Z2953 113),(R (R Z7771 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4891,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6147,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u38 Z2359 38),Z7031,(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z551 79),Z5272,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1736 u33 33),Z6568,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2568 113),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3325⟩,⟨⟨(R u15 Z727 15),(R (R Z5399 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1923 u97 97),(R Z6751 u82 82),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2731 113),(R Z7502 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3572⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3858,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1006,Z5865,Z1006,Z1006⟩,⟨Z2182,(R Z6909 u82 82),Z2182,Z2182⟩,⟨Z3002,(R (R Z7835 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z5087 u22 22) u86 86),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R Z1392 u95 95),(R (R (R Z6216 u44 44) u82 82) u108 108),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2387,(R Z7094 u88 88),Z2387,Z2387⟩,Z3198⟩,⟨⟨Z618,(R (R (R (R Z5313 u22 22) u26 26) u86 86) u90 90),Z618,Z618⟩,⟨Z1785,Z6624,Z1785,Z1785⟩,⟨(R u113 Z2624 113),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3394⟩,⟨⟨(R u79 Z753 79),(R (R Z5416 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2001 u40 40),Z6776,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2800 u102 102),(R (R (R Z7541 u44 44) u88 88) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R (R Z5426 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2009 104),(R (R Z6788 u44 44) u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R (R Z7552 u44 44) u88 88) u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z193 u76 76),Z3868,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1021 u88 88),(R Z5963 u82 82),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2187,(R Z6916 u82 82),Z2187,Z2187⟩,⟨(R Z3013 u90 90),(R (R Z7844 u44 44) u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z5111 u26 26) u90 90),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u12 Z1414 12),(R Z6240 u88 88),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2397,(R (R Z7132 u44 44) u108 108),Z2397,Z2397⟩,Z3208⟩,⟨⟨(R u79 Z645 79),(R (R Z5320 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1791 u33 33),Z6663,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2636 113),(R Z7288 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R (R Z5546 u26 26) u90 90),Z917,Z917⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6808,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z2852 127),(R (R Z7647 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4768 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1153,Z6023,Z1153,Z1153⟩,⟨Z2315,(R Z6955 u88 88),Z2315,Z2315⟩,(R u127 Z3056 127)⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5194 u22 22) u26 26) u86 86) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1483,(R Z6364 u88 88),Z1483,Z1483⟩,⟨(R Z2477 u44 44),(R (R Z7165 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3233 63)⟩,⟨⟨Z690,(R (R (R (R Z5339 u22 22) u26 26) u86 86) u90 90),Z690,Z690⟩,⟨(R (R Z1844 u40 40) u44 44),Z6700,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2680,Z7340,Z2680,Z2680⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z966 u81 81),(R (R Z5583 u26 26) u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2116,(R (R Z6858 u44 44) u108 108),Z2116,Z2116⟩,⟨Z2912,Z7755,Z2912,Z2912⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4813 u26 26) u90 90),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R Z1204 u22 22) u32 32),Z6096,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2347,Z7007,Z2347,Z2347⟩,Z3101⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5227 u26 26) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6536,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R (R Z7204 u82 82) u88 88),Z2541,Z2541⟩,(R u63 Z3265 63)⟩,⟨⟨Z712,(R (R Z5379 u22 22) u86 86),Z712,Z712⟩,⟨(R u38 Z1880 38),(R Z6734 u88 88),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2696,(R (R Z7448 u44 44) u108 108),Z2696,Z2696⟩,Z3521⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3823,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z983,Z5839,Z983,Z983⟩,⟨Z2155,(R Z6887 u88 88),Z2155,Z2155⟩,⟨Z2965,(R (R Z7789 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),Z5063,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,Z6164,Z1366,Z1366⟩,⟨Z2364,(R Z7043 u82 82),Z2364,Z2364⟩,(R u127 Z3153 127)⟩,⟨⟨(R u12 Z567 12),Z5285,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1759 u97 97) u102 102),Z6588,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u113 Z2575 113),(R Z7253 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3341⟩,⟨⟨(R u15 Z735 15),(R (R Z5405 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1933 38),(R Z6756 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2743 113),(R (R (R Z7517 u44 44) u88 88) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),Z5484,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2061 104),(R Z6793 u88 88),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z2814 63),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3876,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5976 u88 88),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2214 u44 44),(R (R Z6927 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3017 u90 90),(R (R Z7848 u44 44) u108 108),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u104 Z397 104),Z5153,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u96 Z1438 96),(R (R Z6275 u44 44) u108 108),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2401,Z7136,Z2401,Z2401⟩,Z3212⟩,⟨⟨(R u79 Z656 79),(R (R Z5325 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1812 u97 97),(R (R Z6675 u44 44) u108 108),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2655,(R Z7292 u82 82),Z2655,Z2655⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u17 17),(R (R Z5559 u26 26) u90 90),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2083,Z6826,Z2083,Z2083⟩,⟨Z2872,(R (R Z7678 u44 44) u108 108),Z2872,Z2872⟩⟩,⟨⟨(R u38 Z251 38),(R (R (R (R Z4785 u22 22) u26 26) u86 86) u90 90),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1168,(R Z6035 u82 82),Z1168,Z1168⟩,⟨Z2327,Z6969,Z2327,Z2327⟩,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5200 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1495 u95 95),(R Z6391 u88 88),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2503 u108 108) u128 128),Z7172,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,(R u63 Z3238 63)⟩,⟨⟨Z694,(R (R Z5346 u22 22) u86 86),Z694,Z694⟩,⟨(R u104 Z1851 104),(R Z6714 u82 82),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2684,Z7360,Z2684,Z2684⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z971,Z5764,Z971,Z971⟩,⟨(R Z2133 u97 97),(R (R Z6869 u44 44) u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u49 Z2930 49),(R (R Z7761 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4821 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z6115 u88 88),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2352,Z7014,Z2352,Z2352⟩,(R Z3119 u128 128)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z5231 u26 26) u90 90),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R Z6551 u44 44) u108 108),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R u49 Z2545 49),(R (R Z7211 u82 82) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3270 63)⟩,⟨⟨Z716,(R (R Z5391 u22 22) u86 86),Z716,Z716⟩,⟨(R Z1897 u33 33),(R (R Z6743 u44 44) u108 108),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2700,(R (R Z7480 u44 44) u108 108),Z2700,Z2700⟩,Z3545⟩⟩,⟨⟨⟨Z173,Z3831,Z173,Z173⟩,⟨Z987,Z5853,Z987,Z987⟩,⟨Z2169,(R (R Z6896 u44 44) u108 108),Z2169,Z2169⟩,⟨(R Z2988 u26 26),(R (R Z7810 u44 44) u108 108),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z353,Z5072,Z353,Z353⟩,⟨Z1375,(R Z6191 u82 82),Z1375,Z1375⟩,⟨Z2375,(R Z7084 u88 88),Z2375,Z2375⟩,(R u127 Z3164 127)⟩,⟨⟨(R u12 Z579 12),Z5296,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6608,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u49 Z2598 49),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3352⟩,⟨⟨(R u79 Z743 79),(R (R Z5409 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1943 38),(R Z6762 u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2753,(R Z7527 u88 88),Z2753,Z2753⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3680,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z5514 u26 26) u90 90),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 Z2065 104),(R Z6797 u88 88),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2834 127),(R Z7563 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3880,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5995,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2235,Z6942,Z2235,Z2235⟩,(R u63 Z3025 63)⟩,⟨⟨(R u1 Z414 1),Z5177,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1464,(R Z6296 u88 88),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7148,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3222⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z5330 u22 22) u26 26) u86 86) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1817 u97 97),(R (R Z6680 u44 44) u108 108),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2665,(R Z7311 u88 88),Z2665,Z2665⟩,Z3451⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3724,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z950,(R (R Z5567 u26 26) u90 90),Z950,Z950⟩,⟨(R Z2104 u33 33),(R (R Z6843 u44 44) u108 108),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2883 u40 40),(R (R Z7692 u44 44) u108 108),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4791 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1177 u88 88) u95 95),Z6067,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2338,Z6993,Z2338,Z2338⟩,Z3082⟩,⟨⟨(R u12 Z463 12),(R (R Z5204 u22 22) u86 86),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1500,Z6444,Z1500,Z1500⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7180 u82 82),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u63 Z3247 63)⟩,⟨⟨Z702,(R (R Z5353 u22 22) u86 86),Z702,Z702⟩,⟨Z1860,Z6723,Z1860,Z1860⟩,⟨Z2688,Z7374,Z2688,Z2688⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z975,Z5775,Z975,Z975⟩,⟨Z2141,(R (R Z6876 u44 44) u108 108),Z2141,Z2141⟩,⟨(R u113 Z2946 113),Z7765,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4877,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6135,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u38 Z2356 38),(R (R Z7028 u44 44) u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3124⟩,⟨⟨(R u15 Z530 15),Z5251,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1712,Z6559,Z1712,Z1712⟩,⟨(R u49 Z2549 49),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3320⟩,⟨⟨Z722,(R (R Z5395 u22 22) u86 86),Z722,Z722⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6748 u82 82),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u49 Z2717 49),(R Z7491 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3553⟩⟩,⟨⟨⟨Z180,Z3848,Z180,Z180⟩,⟨Z994,Z5859,Z994,Z994⟩,⟨Z2179,(R Z6901 u82 82),Z2179,Z2179⟩,⟨Z2992,Z7815,Z2992,Z2992⟩⟩,⟨⟨Z367,(R (R Z5080 u22 22) u86 86),Z367,Z367⟩,⟨Z1387,(R Z6204 u82 82),Z1387,Z1387⟩,⟨Z2381,(R Z7091 u88 88),Z2381,Z2381⟩,Z3177⟩,⟨⟨(R (R u12 Z589 12) u44 44),Z5307,(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨Z1772,Z6616,Z1772,Z1772⟩,⟨(R u113 Z2621 113),(R Z7269 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3378⟩,⟨⟨(R u79 Z748 79),(R (R Z5413 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u38 Z1950 38) u40 40),Z6771,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R Z2775 u22 22),(R (R (R Z7534 u44 44) u88 88) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3686,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z886 u17 17) u22 22) u26 26),(R (R Z5527 u26 26) u90 90),(R (R (R Z886 u17 17) u22 22) u26 26),(R (R (R Z886 u17 17) u22 22) u26 26)⟩,⟨(R u104 Z2075 104),(R Z6802 u88 88),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z2846 127),(R (R Z7573 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1075 u81 81),(R (R Z6012 u44 44) u108 108),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2240 u108 108),(R Z6948 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u65 Z434 65),Z5182,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1479,(R (R Z6332 u44 44) u108 108),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7161,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R Z3226 u128 128)⟩,⟨⟨Z679,(R (R (R (R Z5335 u22 22) u26 26) u86 86) u90 90),Z679,Z679⟩,⟨Z1828,(R (R Z6687 u44 44) u108 108),Z1828,Z1828⟩,⟨Z2670,(R Z7317 u88 88),Z2670,Z2670⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z961,(R (R Z5574 u26 26) u90 90),Z961,Z961⟩,⟨(R Z2109 u33 33),Z6847,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u104 Z2888 104),(R (R Z7743 u44 44) u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4795 u22 22) u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1189,(R (R Z6084 u44 44) u108 108),Z1189,Z1189⟩,⟨Z2342,Z6999,Z2342,Z2342⟩,(R Z3095 u44 44)⟩,⟨⟨Z503,(R (R Z5208 u26 26) u90 90),Z503,Z503⟩,⟨Z1536,(R (R Z6476 u44 44) u108 108),Z1536,Z1536⟩,⟨(R u113 Z2530 113),(R Z7187 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3257 127)⟩,⟨⟨Z707,(R (R Z5375 u22 22) u86 86),Z707,Z707⟩,⟨(R u38 Z1873 38),Z6729,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2692,(R (R Z7391 u44 44) u108 108),Z2692,Z2692⟩,Z3506⟩⟩,⟨⟨⟨Z147,Z3794,Z147,Z147⟩,⟨Z979,Z5823,Z979,Z979⟩,⟨Z2145,Z6880,Z2145,Z2145⟩,⟨(R u113 Z2955 113),Z7774,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4893,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1287 u81 81),(R (R Z6151 u44 44) u108 108),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2360,Z7032,Z2360,Z2360⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z555 79),Z5273,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1752,Z6572,Z1752,Z1752⟩,⟨(R u113 Z2569 113),(R Z7235 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3326⟩,⟨⟨(R u15 Z728 15),(R (R Z5400 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1929 38),(R Z6752 u82 82),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2732 113),(R Z7503 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3575⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3860,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1016,(R (R Z5934 u44 44) u108 108),Z1016,Z1016⟩,⟨(R Z2183 u108 108),(R (R (R Z6912 u44 44) u82 82) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3003,(R (R Z7836 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z5105 u26 26) u90 90),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1393 u95 95),(R Z6219 u82 82),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2390,(R (R Z7113 u44 44) u108 108),Z2390,Z2390⟩,Z3200⟩,⟨⟨(R u15 Z620 15),(R (R Z5314 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1786 u33 33),(R (R Z6655 u44 44) u108 108),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2632 113),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3395⟩,⟨⟨(R u79 Z755 79),(R (R Z5417 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2002 u40 40),Z6777,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2801 u86 86),(R Z7542 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32663 ok32663)
