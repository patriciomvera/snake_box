import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26037 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 107214866645050) (lf 90119) (lf 90119)) (node (lf 819750800901554310) (lf 136353133035596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1761367) (lf 7969876246530466807864) (lf 1761367) (lf 1761367)) (lf 2105583)) (node (node (lf 13624500363) (lf 1080987068958376032) (lf 13624500363) (lf 13624500363)) (node (lf 11363464596172608782356) (lf 1135009369000771642) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 68725987057741) (lf 127558113624156) (lf 68725987057741) (lf 68725987057741)) (lf 3506479)) (node (node (lf 10182981046450943836164) (lf 85767544700956) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723570860085) (lf 91268592222216) (lf 68723570860085) (lf 68723570860085)) (lf 16577781959) (lf 3178861)) (node (node (lf 85837127537679366701088780) (lf 131948912214056) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 50033081294923) (lf 7969840197942238478356) (lf 50033081294923) (lf 50033081294923)) (lf 16712130803) (lf 10939269160))) (node (node (node (lf 7158066364012550996100) (lf 113262784528456) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 138553095848026) (lf 102816082649227) (lf 102816082649227)) (node (lf 1777753) (lf 7453367414664683094076) (lf 1777753) (lf 1777753)) (lf 17249050865)) (node (node (lf 7526974222789667537028) (lf 119856431841296) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135802102669491) (lf 119852807913536) (lf 135802102669491) (lf 135802102669491)) (lf 1135030266232520908) (lf 3375425)) (node (node (lf 1761431) (lf 12482723880) (lf 1761431) (lf 1761431)) (node (lf 1441222253865304120) (lf 7305793433487435923464) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 1925227) (lf 3539321)) (node (node (lf 121506572181645) (lf 12080185396) (lf 121506572181645) (lf 121506572181645)) (node (lf 6241755205) (lf 103365233573926) (lf 6241755205) (lf 6241755205)) (lf 113643749955258445145505848) (lf 13087719478))) (node (node (node (lf 882786900221427845) (lf 981896882039767116) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 131403384971407) (lf 98961684168756) (lf 131403384971407) (lf 131403384971407)) (node (lf 136354476007638) (lf 7453376426261984362564) (lf 136354476007638) (lf 136354476007638)) (lf 3244301)) (node (node (lf 13892706439) (lf 1116971880478834704) (lf 13892706439) (lf 13892706439)) (node (lf 35737953542185) (lf 1008923970718318664) (lf 35737953542185) (lf 35737953542185)) (lf 140752589652128) (lf 3359055)) (node (node (lf 14563844233) (lf 1008905279020367912) (lf 14563844233) (lf 14563844233)) (node (lf 11953868501719538221060) (lf 91268860657676) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 7584211023) (lf 10939924496)) (node (node (lf 1319067) (lf 12482773050) (lf 1319067) (lf 1319067)) (node (lf 131405532717255) (lf 6936804527508742930474) (lf 131405532717255) (lf 131405532717255)) (lf 8389615707) (lf 15033720928))) (node (node (node (lf 9740061023700435124228) (lf 123158389325908) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 133603213598867) (lf 1008905279020630068) (lf 133603213598867) (lf 133603213598867)) (node (lf 1126020867820175514) (lf 115462009143366) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3522845)) (node (node (lf 720655664502898824) (lf 10469670940) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001394393259) (lf 1135024762163740756) (lf 138001394393259) (lf 138001394393259)) (lf 1925283) (lf 3440987)) (node (node (lf 3959644171) (lf 138546787123240) (lf 3959644171) (lf 3959644171)) (node (lf 1035945575395639430) (lf 7969885229540465754124) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175194345) (lf 89620667170844)) (node (node (lf 15100813469) (lf 16912449600) (lf 15100813469) (lf 15100813469)) (node (lf 981902380672499858) (lf 101167015591986) (lf 981902380672499858) (lf 981902380672499858)) (lf 14020102025499227422780) (lf 98966985769012)))) (node (node (node (node (lf 1204357) (lf 1080971125435793466) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 138552290541646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12618104419557713690646) (lf 111063023042616) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 140754267586798)) (node (node (lf 42333143965709) (lf 1135039058432458864) (lf 42333143965709) (lf 42333143965709)) (node (lf 103916265447573) (lf 112155286896704) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718556701) (lf 118761349382226) (lf 68725718556701) (lf 68725718556701)) (lf 3359031)) (node (node (lf 99516339626131) (lf 8043699236229295472668) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723839311901) (lf 93467615510536) (lf 68723839311901) (lf 68723839311901)) (lf 66528037642313) (lf 3375473)) (node (node (lf 103914386186389) (lf 1117010363385823272) (lf 103914386186389) (lf 103914386186389)) (node (lf 120410282221707) (lf 118757188632596) (lf 120410282221707) (lf 120410282221707)) (lf 16577880279) (lf 113260637044776))) (node (node (node (lf 4630585349) (lf 117660831105096) (lf 4630585349) (lf 4630585349)) (node (lf 1053944579064422562) (lf 136355548954736) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53332287348809) (lf 7969885255928744820796) (lf 53332287348809) (lf 53332287348809)) (lf 17248952545)) (node (node (lf 918820095555379332) (lf 810727102059282448) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 828762948696850582) (lf 112155823800392) (lf 828762948696850582) (lf 828762948696850582)) (lf 1135030266232406172) (lf 3506497)) (node (node (lf 14429642887) (lf 13825065000) (lf 14429642887) (lf 14429642887)) (node (lf 1597507) (lf 111059801817096) (lf 1597507) (lf 1597507)) (lf 876587) (lf 3391869)) (node (node (lf 8117288054694580748428) (lf 119858847760436) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 121509793849485) (lf 107763280150566) (lf 121509793849485) (lf 121509793849485)) (lf 136905775325369) (lf 1597504))) (node (node (node (lf 9597689991) (lf 1135019269370642508) (lf 9597689991) (lf 9597689991)) (node (lf 1966254) (lf 98961684234292) (lf 1966254) (lf 1966254)) (node (lf 121510733439179) (lf 7969903274725300846660) (lf 121510733439179) (lf 121510733439179)) (lf 3440913)) (node (node (lf 10035172900632860393480) (lf 85766202261532) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12416639157) (lf 1135030259721961544) (lf 12416639157) (lf 12416639157)) (lf 1594336947366314050) (lf 3490127)) (node (node (lf 14564139169) (lf 918834384642424872) (lf 14564139169) (lf 14564139169)) (node (lf 112163408068740) (lf 101164465455116) (lf 112163408068740) (lf 112163408068740)) (lf 16175194343) (lf 918841536031588368)) (node (node (lf 1269903) (lf 123157785346106) (lf 1269903) (lf 1269903)) (node (lf 130855776895118) (lf 8117414162626811232298) (lf 130855776895118) (lf 130855776895118)) (lf 16980599027) (lf 16107724912))) (node (node (node (lf 9731907717) (lf 138551552344148) (lf 9731907717) (lf 9731907717)) (node (lf 8929061900174174208146) (lf 9298140896832749518900) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332555817037) (lf 1622086) (lf 53332555817037) (lf 53332555817037)) (lf 3178789)) (node (node (lf 10403094675) (lf 131951865233436) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109979) (lf 1117024657037197396) (lf 138001260109979) (lf 138001260109979)) (lf 15638241477) (lf 3375457)) (node (node (lf 12550643867) (lf 117653516124200) (lf 12550643867) (lf 12550643867)) (node (lf 40136939708425) (lf 118756651761676) (lf 40136939708425) (lf 40136939708425)) (lf 13651140118578511626290) (lf 107212853379100)) (node (node (lf 1368227) (lf 14362001480) (lf 1368227) (lf 1368227)) (node (lf 51133264076883) (lf 111062620389426) (lf 51133264076883) (lf 51133264076883)) (lf 140754468946108) (lf 927848737836482614)))) (node (node (node (node (lf 1204359) (lf 113260637044800) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 16107044948) (lf 31338833174537) (lf 31338833174537)) (node (lf 135804250415303) (lf 120958627840056) (lf 135804250415303) (lf 135804250415303)) (lf 8658067521)) (node (node (lf 86321394720907) (lf 79169669365776) (lf 86321394720907) (lf 86321394720907)) (node (lf 103366442524820) (lf 131948912115776) (lf 103366442524820) (lf 103366442524820)) (node (lf 123709890977949) (lf 127557845188696) (lf 123709890977949) (lf 123709890977949)) (lf 3506487)) (node (node (lf 99516339626117) (lf 1008892084881096732) (lf 99516339626117) (lf 99516339626117)) (node (lf 139100906021021) (lf 7969822176946659196936) (lf 139100906021021) (lf 139100906021021)) (lf 13282160193960348811304) (lf 3506545)) (node (node (lf 121508719730843) (lf 112161863598126) (lf 121508719730843) (lf 121508719730843)) (node (lf 8043708269824413548682) (lf 8117540251321749930004) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16577650871) (lf 123156241842216))) (node (node (node (lf 172037) (lf 123158389325896) (lf 172037) (lf 172037)) (node (lf 61026049810471) (lf 7527091336166825705524) (lf 61026049810471) (lf 61026049810471)) (node (lf 66526963769429) (lf 115461338054716) (lf 66526963769429) (lf 66526963769429)) (lf 3219847)) (node (node (lf 5301985295) (lf 8264952072126085890064) (lf 5301985295) (lf 5301985295)) (node (lf 1107986125593821334) (lf 113255335444552) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 12987084341976316444704) (lf 3227973)) (node (node (lf 14563860629) (lf 15033172008) (lf 14563860629) (lf 14563860629)) (node (lf 680003) (lf 127552476479496) (lf 680003) (lf 680003)) (lf 16846250155) (lf 3539325)) (node (node (lf 8117414157133615890572) (lf 12214337590) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 112713499443340) (lf 118758396592166) (lf 112713499443340) (lf 112713499443340)) (lf 136904835801273) (lf 13691805772))) (node (node (node (lf 11208351879) (lf 1008919579315667022) (lf 11208351879) (lf 11208351879)) (node (lf 1966224) (lf 7600977391653600460852) (lf 1966224) (lf 1966224)) (node (lf 121510733373595) (lf 120959433146436) (lf 121510733373595) (lf 121510733373595)) (lf 3178773)) (node (node (lf 1224996691971768328) (lf 95667980976156) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 136351858475188) (lf 981896874993287244) (lf 136351858475188) (lf 136351858475188)) (lf 1876163) (lf 3359063)) (node (node (lf 972878685320429716) (lf 102259413696552) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1630279) (lf 103363488743436) (lf 1630279) (lf 1630279)) (lf 16040943791) (lf 981891930814890000)) (node (node (lf 2214830097) (lf 13690830912) (lf 2214830097) (lf 2214830097)) (node (lf 47834460741651) (lf 108863060230186) (lf 47834460741651) (lf 47834460741651)) (lf 16846315739) (lf 16913031292))) (node (node (node (lf 9597722763) (lf 1117010368419266646) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579221) (lf 1116992771199598646) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718605909) (lf 127556905664586) (lf 68725718605909) (lf 68725718605909)) (lf 3309861)) (node (node (lf 14161207443) (lf 6862999529118679597084) (lf 14161207443) (lf 14161207443)) (node (lf 1126003273486450842) (lf 6789032397843495747592) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 7047274535) (lf 3490145)) (node (node (lf 12550627467) (lf 136347495497768) (lf 12550627467) (lf 12550627467)) (node (lf 57730333745221) (lf 127552744914956) (lf 57730333745221) (lf 57730333745221)) (lf 16846315699) (lf 1008913529384468508)) (node (node (lf 160532187643908) (lf 16643981384) (lf 160532187643908) (lf 160532187643908)) (node (lf 51132995624981) (lf 127555295051826) (lf 51132995624981) (lf 51132995624981)) (lf 1056887) (lf 1008906383028650038)))) (node (node (node (node (lf 1335435) (lf 131952334995520) (lf 1335435) (lf 1335435)) (node (lf 7046766601) (lf 136353804124246) (lf 7046766601) (lf 7046766601)) (node (lf 972895731106496662) (lf 8560262128882793775160) (lf 972895731106496662) (lf 972895731106496662)) (lf 8657969249)) (node (node (lf 112709673787525) (lf 9664200720) (lf 112709673787525) (lf 112709673787525)) (node (lf 11437512781245968695318) (lf 1135019264605519936) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 139103322218701) (lf 3440955)) (node (node (lf 5838921751) (lf 9298167905236374257692) (lf 5838921751) (lf 5838921751)) (node (lf 1135011022429913244) (lf 7231970428395444469768) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 131957033582820) (lf 3408249)) (node (node (lf 103914654638221) (lf 138550143057966) (lf 103914654638221) (lf 103914654638221)) (node (lf 1679437) (lf 6936804525309719674918) (lf 1679437) (lf 1679437)) (lf 13872528070710259417176) (lf 11678277678))) (node (node (node (lf 13221568645) (lf 927853684363739212) (lf 13221568645) (lf 13221568645)) (node (lf 11745452175) (lf 837768492375031860) (lf 11745452175) (lf 11745452175)) (node (lf 136904298930391) (lf 8560262131081817030716) (lf 136904298930391) (lf 136904298930391)) (lf 3457287)) (node (node (lf 13892722831) (lf 918813493921644560) (lf 13892722831) (lf 13892722831)) (node (lf 66524279136309) (lf 123151745450056) (lf 66524279136309) (lf 66524279136309)) (lf 123709890961569) (lf 3375433)) (node (node (lf 10805747849) (lf 98960341893160) (lf 10805747849) (lf 10805747849)) (node (lf 1728707) (lf 118756383326216) (lf 1728707) (lf 1728707)) (lf 200118633316428) (lf 3441023)) (node (node (lf 221207) (lf 117659958689846) (lf 221207) (lf 221207)) (node (lf 1695823) (lf 115459861659686) (lf 1695823) (lf 1695823)) (lf 1121531562716496056) (lf 1597524))) (node (node (node (lf 13356032135) (lf 117660831105108) (lf 13356032135) (lf 13356032135)) (node (lf 100617462112403) (lf 8265060178308352278580) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003407790235) (lf 118760409858116) (lf 138003407790235) (lf 138003407790235)) (lf 3293461)) (node (node (lf 88520417976457) (lf 10469507100) (lf 88520417976457) (lf 88520417976457)) (node (lf 103916399648939) (lf 1135019264605585484) (lf 103916399648939) (lf 103916399648939)) (lf 1892547) (lf 3490135)) (node (node (lf 1269787) (lf 5637668904) (lf 1269787) (lf 1269787)) (node (lf 118211393151111) (lf 7453367388276404027404) (lf 118211393151111) (lf 118211393151111)) (lf 8855513644349823500462) (lf 13087506460)) (node (node (lf 6509830161) (lf 14630469696) (lf 6509830161) (lf 6509830161)) (node (lf 102158438020456222074355730) (lf 8560262121186212380714) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16846119099) (lf 963877534318641198))) (node (node (node (lf 11476787339) (lf 1080983768276009050) (lf 11476787339) (lf 11476787339)) (node (lf 4094107701) (lf 8855401025763917086774) (lf 4094107701) (lf 4094107701)) (node (lf 68725718605853) (lf 1720402) (lf 68725718605853) (lf 68725718605853)) (lf 3162411)) (node (node (lf 7748434236364146507923) (lf 837755296893321244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026805) (lf 81372987424776) (lf 35738222026805) (lf 35738222026805)) (lf 15638257863) (lf 3195235)) (node (node (lf 1286173) (lf 963882476215304232) (lf 1286173) (lf 1286173)) (node (lf 12101460469257547055112) (lf 97866467393556) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 8121147495) (lf 1597480)) (node (node (lf 10847144907794660253702) (lf 117661435084876) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 48933972254741) (lf 8560136028093227171896) (lf 48933972254741) (lf 48933972254741)) (lf 974959) (lf 102265520717882))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 963877535123947578) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1035927981531652258) (lf 138552156323916) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48934106587207) (lf 107764488110136) (lf 48934106587207) (lf 48934106587207)) (lf 2056439)) (node (node (lf 7453250302387237781643) (lf 1117015865977405536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447603) (lf 1080966172667084858) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332555702301) (lf 1802332) (lf 53332555702301) (lf 53332555702301)) (lf 3522863)) (node (node (lf 10182981059645083369476) (lf 1008892084880998428) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723570860061) (lf 7969741112153366380552) (lf 68723570860061) (lf 68723570860061)) (lf 16577781927) (lf 3244397)) (node (node (lf 85837127663781805736280084) (lf 136347495596072) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291179273090748661770) (lf 103364025614356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16712130791) (lf 10939334696))) (node (node (node (lf 1089541) (lf 10939433032) (lf 1089541) (lf 1089541)) (node (lf 129205167055019) (lf 131956428636256) (lf 129205167055019) (lf 129205167055019)) (node (lf 53332287348821) (lf 107764756545596) (lf 53332287348821) (lf 53332287348821)) (lf 17249050849)) (node (node (lf 918813498284261508) (lf 123154966773776) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101717107859607) (lf 138546787287104) (lf 101717107859607) (lf 101717107859607)) (lf 1008927827197264028) (lf 3408193)) (node (node (lf 12282159251) (lf 524328) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664571351072) (lf 107761266884616) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 909419) (lf 3187075)) (node (node (lf 121508719730837) (lf 112162266251316) (lf 121508719730837) (lf 121508719730837)) (node (lf 5167947789) (lf 7969840207837843128358) (lf 5167947789) (lf 5167947789)) (lf 13872528070709319761976) (lf 12483584058))) (node (node (node (lf 2617319431) (lf 1008918479804039244) (lf 2617319431) (lf 2617319431)) (node (lf 1071952929991475342) (lf 1008905279020466228) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1794139) (lf 108864805060676) (lf 1794139) (lf 1794139)) (lf 3293453)) (node (node (lf 13892968591) (lf 1134986279256752144) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023605) (lf 1080983764853276744) (lf 66524816023605) (lf 66524816023605)) (lf 140752589619360) (lf 3408207)) (node (node (lf 14564139157) (lf 1080962874132037672) (lf 14564139157) (lf 14564139157)) (node (lf 11953868503918561476612) (lf 6789167508031340363788) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 7584210991) (lf 878297594512916496)) (node (node (lf 1319063) (lf 12482838586) (lf 1319063) (lf 1319063)) (node (lf 113813078204559) (lf 7231952432688632627242) (lf 113813078204559) (lf 113813078204559)) (lf 8389615675) (lf 15033172035))) (node (node (node (lf 79791760605864921497911300) (lf 131954482479188) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6863008549520194945170) (lf 1135006070466052148) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1126020317460381850) (lf 118760544075846) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3359007)) (node (node (lf 5570207763) (lf 117658213859356) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393243) (lf 1008926169741606996) (lf 138001394393243) (lf 138001394393243)) (lf 1990851) (lf 3473755)) (node (node (lf 6107389979) (lf 112155286896680) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489704943750) (lf 111060070252556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17248952553) (lf 85766403784732)) (node (node (lf 1319057) (lf 13690830920) (lf 1319057) (lf 1319057)) (node (lf 1089988771729391762) (lf 103366038880306) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 139105067049149) (lf 918841538447507508)))) (node (node (node (node (lf 1335429) (lf 1135009371618508858) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 14362001492) (lf 3825541159) (lf 3825541159)) (node (lf 119311441748167) (lf 111063023042616) (lf 119311441748167) (lf 119311441748167)) (lf 2105473)) (node (node (lf 9887580933094851559428) (lf 85771570872336) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103366442524850) (lf 5637734464) (lf 103366442524850) (lf 103366442524850)) (node (lf 68725718491165) (lf 120960372670546) (lf 68725718491165) (lf 68725718491165)) (lf 3408183)) (node (node (lf 10537312389) (lf 8265060165114212745244) (lf 10537312389) (lf 10537312389)) (node (lf 68723570810909) (lf 97865662087176) (lf 68723570810909) (lf 68723570810909)) (lf 66528037642281) (lf 3441009)) (node (node (lf 121506572230805) (lf 1117015860944044072) (lf 121506572230805) (lf 121506572230805)) (node (lf 129206375243915) (lf 127553281785876) (lf 129206375243915) (lf 129206375243915)) (lf 16577880247) (lf 10939433000))) (node (node (node (lf 1409392645) (lf 119857706909768) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981793255562) (lf 138555109113976) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 66526963769431) (lf 108864268189756) (lf 66526963769431) (lf 66526963769431)) (lf 1157563659344281824)) (node (node (lf 1171471) (lf 7527082309176361648144) (lf 1171471) (lf 1171471)) (node (lf 1107986675685277862) (lf 963882476215304264) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1843297) (lf 3522881)) (node (node (lf 14429905047) (lf 688168) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 115457848393736) (lf 565315) (lf 565315)) (lf 16040943819) (lf 3416479)) (node (node (lf 8117414157133615939732) (lf 123157382692916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 121509793800333) (lf 108862791794726) (lf 121509793800333) (lf 121509793800333)) (lf 141303956185305) (lf 1335368))) (node (node (node (lf 10134560903) (lf 113262784577614) (lf 10134560903) (lf 10134560903)) (node (lf 16107552912) (lf 963869282075738164) (lf 16107552912) (lf 16107552912)) (node (lf 138003542139091) (lf 8117477227315245695044) (lf 138003542139091) (lf 138003542139091)) (lf 3457297)) (node (node (lf 1224988445433233416) (lf 85766739132444) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 136901614297269) (lf 1117024657037197384) (lf 136901614297269) (lf 136901614297269)) (lf 1892581) (lf 3539279)) (node (node (lf 14564139145) (lf 100061195714600) (lf 14564139145) (lf 14564139145)) (node (lf 1026932878448541828) (lf 101164465455116) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16175194319) (lf 927848735286345744)) (node (node (lf 1237135) (lf 136351925076026) (lf 1237135) (lf 1237135)) (node (lf 130855776862350) (lf 107763548586026) (lf 130855776862350) (lf 130855776862350)) (lf 16980599019) (lf 16644333688))) (node (node (node (lf 79174032212100) (lf 981902379597906006) (lf 79174032212100) (lf 79174032212100)) (node (lf 8929061901273685835922) (lf 9298167918430513791028) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 127556637229126) (lf 68725987057755) (lf 68725987057755)) (lf 3195173)) (node (node (lf 12013707411) (lf 136349911810076) (lf 12013707411) (lf 12013707411)) (node (lf 138001260044443) (lf 9298167939321234718810) (lf 138001260044443) (lf 138001260044443)) (lf 15571132612) (lf 3408225)) (node (node (lf 14698127515) (lf 119852807815208) (lf 14698127515) (lf 14698127515)) (node (lf 57730333745223) (lf 120955675049996) (lf 57730333745223) (lf 57730333745223)) (lf 16577880275) (lf 963877533110681628)) (node (node (lf 1400995) (lf 14630469704) (lf 1400995) (lf 1400995)) (node (lf 48933972369477) (lf 1458226) (lf 48933972369477) (lf 48933972369477)) (lf 1153060609606779068) (lf 107214598209590)))) (node (node (node (node (lf 1335431) (lf 10939433024) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 16643981396) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311441649815) (lf 127555697705016) (lf 119311441649815) (lf 119311441649815)) (lf 8658034801)) (node (node (lf 112709673787531) (lf 918813493921382416) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 136347495497792) (lf 1499191) (lf 1499191)) (node (lf 139103053766861) (lf 127558113624156) (lf 139103053766861) (lf 139103053766861)) (lf 3522871)) (node (node (lf 810733704834072708) (lf 1134992876326518812) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 139100905971869) (lf 8117396129536604045320) (lf 139100905971869) (lf 139100905971869)) (lf 136905372803303) (lf 3539315)) (node (node (lf 88521223348365) (lf 11677630510) (lf 88521223348365) (lf 88521223348365)) (node (lf 8634004080183119200394) (lf 118757188632596) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9150697582724241866934) (lf 123158389325864))) (node (node (node (lf 565253) (lf 131954482479176) (lf 565253) (lf 565253)) (node (lf 1360147563759878158) (lf 819754093865517108) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 66526426865737) (lf 118759872987196) (lf 66526426865737) (lf 66526426865737)) (lf 3293443)) (node (node (lf 9731956875) (lf 819734302656217104) (lf 9731956875) (lf 9731956875)) (node (lf 1515577) (lf 1080977167783411784) (lf 1515577) (lf 1515577)) (lf 1585337444088905760) (lf 3342661)) (node (node (lf 12416376969) (lf 16107044904) (lf 12416376969) (lf 12416376969)) (node (lf 1614019) (lf 1114120) (lf 1614019) (lf 1614019)) (lf 15772246187) (lf 3359103)) (node (node (lf 270363) (lf 12214403126) (lf 270363) (lf 270363)) (node (lf 120960038027404) (lf 120957419880486) (lf 120960038027404) (lf 120960038027404)) (lf 1153058410315186392) (lf 13825761358))) (node (node (node (lf 13355835527) (lf 1080977173353726030) (lf 13355835527) (lf 13355835527)) (node (lf 32439284441139) (lf 918833285667848244) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139035) (lf 127556503011396) (lf 138003542139035) (lf 138003542139035)) (lf 3195157)) (node (node (lf 79724190736521) (lf 98966515908636) (lf 79724190736521) (lf 79724190736521)) (node (lf 1531963) (lf 1008918473160163404) (lf 1531963) (lf 1531963)) (lf 1876131) (lf 3408215)) (node (node (lf 972878684649324680) (lf 1135009369000722472) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 47834058006599) (lf 7969840193544191967244) (lf 47834058006599) (lf 47834058006599)) (lf 16040911055) (lf 89620666974236)) (node (node (lf 4362346525) (lf 13825065024) (lf 4362346525) (lf 4362346525)) (node (lf 63228026200147) (lf 118758665027626) (lf 63228026200147) (lf 63228026200147)) (lf 16846315707) (lf 878301994572759086))) (node (node (node (lf 10403029131) (lf 1135024766928781398) (lf 10403029131) (lf 10403029131)) (node (lf 4094074931) (lf 918834384642572342) (lf 4094074931) (lf 4094074931)) (node (lf 51133398294557) (lf 1654858) (lf 51133398294557) (lf 51133398294557)) (lf 3326245)) (node (node (lf 12013756563) (lf 810733699129049116) (lf 12013756563) (lf 12013756563)) (node (lf 1126003273486385306) (lf 76974940848136) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 6912794663) (lf 3514795)) (node (node (lf 14698111115) (lf 138546787188776) (lf 14698111115) (lf 14698111115)) (node (lf 48933166948361) (lf 6936723450620822208532) (lf 48933166948361) (lf 48933166948361)) (lf 16309182643) (lf 1080953531236483100)) (node (node (lf 19596214276) (lf 16912449608) (lf 19596214276) (lf 19596214276)) (node (lf 46734814781461) (lf 103366441533496) (lf 46734814781461) (lf 46734814781461)) (lf 1056879) (lf 1008913531129298998)))) (node (node (node (node (lf 1597579) (lf 131948912074816) (lf 1597579) (lf 1597579)) (node (lf 57728185999369) (lf 138552827412566) (lf 57728185999369) (lf 57728185999369)) (node (lf 1108004270019068054) (lf 118759604551736) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 8657969217)) (node (node (lf 112710479126669) (lf 9664266256) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512781245968597014) (lf 981897974504865856) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 123709890863261) (lf 3506491)) (node (node (lf 1237139) (lf 11677319208) (lf 1237139) (lf 1237139)) (node (lf 138551150198940) (lf 103363220307976) (lf 138551150198940) (lf 138551150198940)) (lf 136355080093924) (lf 3424633)) (node (node (lf 121506840682637) (lf 100067638165556) (lf 121506840682637) (lf 121506840682637)) (node (lf 5167996997) (lf 101166210285606) (lf 5167996997) (lf 5167996997)) (lf 13872528070710259417144) (lf 12080930868))) (node (node (node (lf 10000375941) (lf 927853686511222860) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 9297996781644673400884) (lf 16040452267) (lf 16040452267)) (node (lf 15101272279) (lf 118759872987196) (lf 15101272279) (lf 15101272279)) (lf 3211529)) (node (node (lf 11745222795) (lf 79170474934288) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558569) (lf 131948912214088) (lf 35737953558569) (lf 35737953558569)) (lf 140752589652184) (lf 3424585)) (node (node (lf 12416458901) (lf 98960878764072) (lf 12416458901) (lf 12416458901)) (node (lf 1613893) (lf 8560280116893024223240) (lf 1613893) (lf 1613893)) (lf 200119438622796) (lf 3473791)) (node (node (lf 221199) (lf 123157516910646) (lf 221199) (lf 221199)) (node (lf 61028197556295) (lf 8560262118987189125158) (lf 61028197556295) (lf 61028197556295)) (lf 9445854497302006923448) (lf 14362632278))) (node (node (node (lf 7305658333200028598407) (lf 119857706909780) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133602945179827) (lf 9298077846437966217268) (lf 133602945179827) (lf 133602945179827)) (node (lf 1126020867820241098) (lf 120959433146436) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3326229)) (node (node (lf 9731940489) (lf 10469572636) (lf 9731940489) (lf 9731940489)) (node (lf 103916399648923) (lf 8265123241897275113548) (lf 103916399648923) (lf 103916399648923)) (lf 1892515) (lf 3211609)) (node (node (lf 3959660571) (lf 123151745286184) (lf 3959660571) (lf 3959660571)) (node (lf 1035945575865442498) (lf 107761535320076) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1974385) (lf 878300893853155356)) (node (node (lf 6510092321) (lf 15033172032) (lf 6510092321) (lf 6510092321)) (node (lf 133605361377491) (lf 127554758180906) (lf 133605361377491) (lf 133605361377491)) (lf 9298289549712696230074) (lf 981891932828155950))) (node (node (node (lf 13624270987) (lf 1080983770423492698) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286613) (lf 102259413745722) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555767885) (lf 120960775323736) (lf 53332555767885) (lf 53332555767885)) (lf 3359023)) (node (node (lf 1220629) (lf 9297996768450533867548) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 81372987424776) (lf 35738222026781) (lf 35738222026781)) (lf 15638257831) (lf 3309923)) (node (node (lf 33537050976269) (lf 1008918473160097832) (lf 33537050976269) (lf 33537050976269)) (node (lf 12101532535098123534344) (lf 101165002326036) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 8121147479) (lf 100066497314856)) (node (node (lf 10847144912192706764806) (lf 119860458373196) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 51132995510293) (lf 103366441533496) (lf 51132995510293) (lf 51132995510293)) (lf 1720445434587955310) (lf 107214866546746))))) (node (node (node (node (node (lf 1106053) (lf 981891933633462330) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 13825114190) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12618104419557713788998) (lf 108863999754296) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2056431)) (node (node (lf 1155085) (lf 1135030264486920288) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 9298077849736501100602) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725987057693) (lf 1900648) (lf 68725987057693) (lf 68725987057693)) (lf 3162419)) (node (node (lf 10537312403) (lf 1134992876326420508) (lf 10537312403) (lf 10537312403)) (node (lf 35738221977629) (lf 8117315064743311228936) (lf 35738221977629) (lf 35738221977629)) (lf 15503777959) (lf 3342701)) (node (node (lf 85837127663781805736280076) (lf 138546787287080) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 120410416455883) (lf 107762072190996) (lf 120410416455883) (lf 120410416455883)) (lf 16712130775) (lf 13086818344))) (node (node (node (lf 872488965) (lf 13086916680) (lf 872488965) (lf 872488965)) (node (lf 129205167022219) (lf 136354475212896) (lf 129205167022219) (lf 129205167022219)) (node (lf 48934106603593) (lf 107764756545596) (lf 48934106603593) (lf 48934106603593)) (lf 17249018097)) (node (node (lf 918820095555379338) (lf 136349106503696) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135802102669479) (lf 1117010363385823296) (lf 135802102669479) (lf 135802102669479)) (lf 1135030266232520860) (lf 3440961)) (node (node (lf 14429642899) (lf 589864) (lf 14429642899) (lf 14429642899)) (node (lf 1441222253865304096) (lf 107761266884616) (lf 1441222253865304096) (lf 1441222253865304096)) (lf 1007723) (lf 3219847)) (node (node (lf 121508719730829) (lf 12080283700) (lf 121508719730829) (lf 121508719730829)) (node (lf 6241755149) (lf 8560136018197622521894) (lf 6241755149) (lf 6241755149)) (lf 136905775456473) (lf 13087752250))) (node (node (node (lf 4764803079) (lf 1080976071694614604) (lf 4764803079) (lf 4764803079)) (node (lf 16174669969) (lf 1135006070465888308) (lf 16174669969) (lf 16174669969)) (node (lf 12765696388745191374874) (lf 111063828348996) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3326221)) (node (node (lf 7600842263877932630150) (lf 10469310492) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279119913) (lf 1080987063388209224) (lf 66524279119913) (lf 66524279119913)) (lf 942183) (lf 3440975)) (node (node (lf 12416458889) (lf 100059853537320) (lf 12416458889) (lf 12416458889)) (node (lf 125907840311429) (lf 6936804511016068513804) (lf 125907840311429) (lf 125907840311429)) (lf 7449731119) (lf 878301992559493136)) (node (node (lf 1319055) (lf 112162668904506) (lf 1319055) (lf 1319055)) (node (lf 130855776895174) (lf 101166478721066) (lf 130855776895174) (lf 130855776895174)) (lf 8255332411) (lf 15033983072))) (node (node (node (lf 9740205152082650513412) (lf 136350381572180) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8929061901273753084066) (lf 8265105214304626065460) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1810525) (lf 120959567364166) (lf 1810525) (lf 1810525)) (lf 3490079)) (node (node (lf 5570453523) (lf 119857237147676) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 1135026961187029076) (lf 102816351084699) (lf 102816351084699)) (lf 1990819) (lf 3490139)) (node (node (lf 10537361555) (lf 113254932742184) (lf 10537361555) (lf 10537361555)) (node (lf 48933166964805) (lf 7969903243938975268876) (lf 48933166964805) (lf 48933166964805)) (lf 140753663541480) (lf 107212853280796)) (node (node (lf 1843361) (lf 13825065032) (lf 1843361) (lf 1843361)) (node (lf 1089990970752647314) (lf 107764085456946) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 141304224522429) (lf 963877534721294388)))) (node (node (node (node (lf 1597573) (lf 1135014320964337722) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 14630469716) (lf 2751782921) (lf 2751782921)) (node (lf 135804250415315) (lf 115461069619256) (lf 135804250415315) (lf 135804250415315)) (lf 8658067577)) (node (node (lf 9887797105876965343236) (lf 702640712344371216) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101167217918100) (lf 117653516124224) (lf 101167217918100) (lf 101167217918100)) (node (lf 123709890977997) (lf 127557442535506) (lf 123709890977997) (lf 123709890977997)) (lf 3424567)) (node (node (lf 12147990677) (lf 9298077833243826683932) (lf 12147990677) (lf 12147990677)) (node (lf 103916399665309) (lf 6936804508817045258248) (lf 103916399665309) (lf 103916399665309)) (lf 62129453998121) (lf 3457393)) (node (node (lf 103914386186381) (lf 11677466670) (lf 103914386186381) (lf 103914386186381)) (node (lf 120410416439435) (lf 1212436) (lf 120410416439435) (lf 120410416439435)) (lf 16577781975) (lf 117658683621416))) (node (node (node (lf 106501) (lf 119859854393416) (lf 106501) (lf 106501)) (node (lf 1053944578863022218) (lf 810743596075876398) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 66526426882121) (lf 7748542341442337062972) (lf 66526426882121) (lf 66526426882121)) (lf 3162371)) (node (node (lf 3154255887) (lf 810727103401459728) (lf 3154255887) (lf 3154255887)) (node (lf 1107986675685277846) (lf 1080976068271767624) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1585337444088905816) (lf 3547567)) (node (node (lf 10134659209) (lf 14362001448) (lf 10134659209) (lf 10134659209)) (node (lf 581699) (lf 118756383326216) (lf 581699) (lf 581699)) (lf 16040943787) (lf 3441021)) (node (node (lf 8117414157133615939724) (lf 136351522422836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 120960038027460) (lf 111061815083046) (lf 120960038027460) (lf 120960038027460)) (lf 141303956185273) (lf 1597512))) (node (node (node (lf 11208302727) (lf 963883583041880142) (lf 11208302727) (lf 11208302727)) (node (lf 16107552912) (lf 1008905279020531764) (lf 16107552912) (lf 16107552912)) (node (lf 121510733439131) (lf 115461874925636) (lf 121510733439131) (lf 121510733439131)) (lf 3490065)) (node (node (lf 1224996691971784716) (lf 85767544438812) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16711622839) (lf 927853679062138956) (lf 16711622839) (lf 16711622839)) (lf 1925349) (lf 3162451)) (node (node (lf 828750302433935496) (lf 1116992771199516712) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 125357547602052) (lf 7231970430594467725324) (lf 125357547602052) (lf 125357547602052)) (lf 16175194287) (lf 107212048072720)) (node (node (lf 87971266216078) (lf 138550948364346) (lf 87971266216078) (lf 87971266216078)) (node (lf 1071970524325265550) (lf 108863060230186) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16980599003) (lf 16644595832))) (node (node (node (lf 2885787659) (lf 1008923977362178134) (lf 2885787659) (lf 2885787659)) (node (lf 1482805) (lf 100060390490166) (lf 1482805) (lf 1482805)) (node (lf 53332555816989) (lf 118760812511306) (lf 53332555816989) (lf 53332555816989)) (lf 3227941)) (node (node (lf 14161191059) (lf 138548935098396) (lf 14161191059) (lf 14161191059)) (node (lf 846779546229620890) (lf 9150666047623862812768) (lf 846779546229620890) (lf 846779546229620890)) (lf 7449944167) (lf 3440993)) (node (node (lf 12550627475) (lf 123151745351720) (lf 12550627475) (lf 12550627475)) (node (lf 48933166964745) (lf 1146892) (lf 48933166964745) (lf 48933166964745)) (lf 16577880243) (lf 981874339434151964)) (node (node (lf 1466531) (lf 15033172040) (lf 1466531) (lf 1466531)) (node (lf 48933972369429) (lf 118759201898546) (lf 48933972369429) (lf 48933972369429)) (lf 139104999932092) (lf 963877534855512118)))) (node (node (node (node (lf 1597575) (lf 119857706909760) (lf 1597575) (lf 1597575)) (node (lf 3825541129) (lf 16912449620) (lf 3825541129) (lf 3825541129)) (node (lf 135804116066455) (lf 1507384) (lf 135804116066455) (lf 135804116066455)) (lf 8658034785)) (node (node (lf 112710479093899) (lf 98965710602256) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772796967) (lf 112155823800384) (lf 31339772796967) (lf 31339772796967)) (lf 121510733389981) (lf 3359035)) (node (node (lf 1237015) (lf 8265123215508996046876) (lf 1237015) (lf 1237015)) (node (lf 103916332548252) (lf 8560117987306438590472) (lf 103916332548252) (lf 103916332548252)) (lf 136905372803301) (lf 3252619)) (node (node (lf 103914654638229) (lf 123156980039726) (lf 103914654638229) (lf 103914654638229)) (node (lf 8634058123378647646346) (lf 120956211920916) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2039929) (lf 136350381572136))) (node (node (node (lf 9463472261) (lf 136350381572168) (lf 9463472261) (lf 9463472261)) (node (lf 1360147563759845390) (lf 837768491032854580) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 66526963769417) (lf 127555966140476) (lf 66526963769417) (lf 66526963769417)) (lf 3482023)) (node (node (lf 9731956871) (lf 837748701165731856) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558581) (lf 117653516222536) (lf 35737953558581) (lf 35737953558581)) (lf 1585337444088872992) (lf 3162439)) (node (node (lf 14563860617) (lf 16643981352) (lf 14563860617) (lf 14563860617)) (node (lf 1630403) (lf 115457848393736) (lf 1630403) (lf 1630403)) (lf 1126030764498567338) (lf 3383707)) (node (node (lf 270359) (lf 112162400469046) (lf 270359) (lf 270359)) (node (lf 990904631520952460) (lf 127554489745446) (lf 990904631520952460) (lf 990904631520952460)) (lf 1153058410315186360) (lf 13826023502))) (node (node (node (lf 11208417415) (lf 1135020368882270286) (lf 11208417415) (lf 11208417415)) (node (lf 11289920813158069854226) (lf 7896125296833490157620) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 138003407855819) (lf 1605700) (lf 138003407855819) (lf 138003407855819)) (lf 3227925)) (node (node (lf 9731956877) (lf 100066027552796) (lf 9731956877) (lf 9731956877)) (node (lf 11585104750433446281258) (lf 1080976068271833164) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 1925351) (lf 3424599)) (node (node (lf 972878685320429704) (lf 4832362536) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 98531217785703672605851654) (lf 8117414146134136815628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911023) (lf 107212853018652)) (node (node (lf 6509830173) (lf 688192) (lf 6509830173) (lf 6509830173)) (node (lf 102157552558725185994768402) (lf 127554758180906) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16846250203) (lf 918841538044854318))) (node (node (node (lf 11476770955) (lf 1008926174237950042) (lf 11476770955) (lf 11476770955)) (node (lf 33538661834773) (lf 1116992771199664182) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718605901) (lf 127556905664586) (lf 68725718605901) (lf 68725718605901)) (lf 3162407)) (node (node (lf 14161240211) (lf 9297969746852769595420) (lf 14161240211) (lf 14161240211)) (node (lf 1126002723126591642) (lf 7969624018563054534664) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16040927463) (lf 3539297)) (node (node (lf 14698373275) (lf 927853678659469352) (lf 14698373275) (lf 14698373275)) (node (lf 57729259970569) (lf 91269397528596) (lf 57729259970569) (lf 57729259970569)) (lf 1126035163082014898) (lf 1134996726765027356)) (node (node (lf 1368103) (lf 113263388508236) (lf 1368103) (lf 1368103)) (node (lf 51133264076869) (lf 7969840217733447778360) (lf 51133264076869) (lf 51133264076869)) (lf 1007735) (lf 1135014320695902262)))) (node (node (node (node (lf 1335443) (lf 138549404860480) (lf 1335443) (lf 1335443)) (node (lf 10920940896786378440712) (lf 123159932829786) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1108004270018969750) (lf 8560280143281303289912) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 8657838145)) (node (node (lf 112710479093893) (lf 112159850332176) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957927) (lf 1117005965339246656) (lf 101717107957927) (lf 101717107957927)) (lf 139103322218653) (lf 3522875)) (node (node (lf 1237127) (lf 12080021544) (lf 1237127) (lf 1237127)) (node (lf 138551150149788) (lf 7969840191345168711688) (lf 138551150149788) (lf 138551150149788)) (lf 136355549880550) (lf 3449251)) (node (node (lf 121508719763613) (lf 102266661453876) (lf 121508719763613) (lf 121508719763613)) (node (lf 6241755211) (lf 7969822193439333613606) (lf 6241755211) (lf 6241755211)) (lf 13872528070710259286072) (lf 13087703092))) (node (node (node (lf 13221601413) (lf 112163272949836) (lf 13221601413) (lf 13221601413)) (node (lf 11745419407) (lf 98960878862388) (lf 11745419407) (lf 11745419407)) (node (lf 16711885015) (lf 120958896275516) (lf 16711885015) (lf 16711885015)) (lf 3293449)) (node (node (lf 13892706443) (lf 918813494458548240) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023607) (lf 136347495596104) (lf 66524816023607) (lf 66524816023607)) (lf 123709823844512) (lf 3457353)) (node (node (lf 14563942549) (lf 918833285130780712) (lf 14563942549) (lf 14563942549)) (node (lf 46734412161093) (lf 127552476479496) (lf 46734412161093) (lf 46734412161093)) (lf 200119438671948) (lf 3506559)) (node (node (lf 188431) (lf 136351656640566) (lf 188431) (lf 188431)) (node (lf 1504262753983479822) (lf 8560280133385698639910) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 1153058409375531192) (lf 14631067738))) (node (node (node (lf 1122313) (lf 119859854393428) (lf 1122313) (lf 1122313)) (node (lf 102816619585683) (lf 927840484922605620) (lf 102816619585683) (lf 102816619585683)) (node (lf 990912328639266970) (lf 127556503011396) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391773)) (node (node (lf 10805715085) (lf 112160655638556) (lf 10805715085) (lf 10805715085)) (node (lf 138001394393267) (lf 9298140910026889052236) (lf 138001394393267) (lf 138001394393267)) (lf 1990891) (lf 3359067)) (node (node (lf 6107144219) (lf 131948912050216) (lf 6107144219) (lf 6107144219)) (node (lf 963883583311200390) (lf 7969876222341210996748) (lf 963883583311200390) (lf 963883583311200390)) (lf 7584211049) (lf 878301993364799516)) (node (node (lf 1319069) (lf 16107044928) (lf 1319069) (lf 1319069)) (node (lf 133605092909203) (lf 7231952437086679138354) (lf 133605092909203) (lf 133605092909203)) (lf 2072701) (lf 1008913530592428078))) (node (node (node (lf 11476885643) (lf 1135026963804553306) (lf 11476885643) (lf 11476885643)) (node (lf 3825639445) (lf 918836583665762362) (lf 3825639445) (lf 3825639445)) (node (lf 68725987057749) (lf 127557845188696) (lf 68725987057749) (lf 68725987057749)) (lf 3440943)) (node (node (lf 46732801187861) (lf 1134992876326354972) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311931) (lf 6789149491433807593480) (lf 68723839311931) (lf 68723839311931)) (lf 16040911047) (lf 3211625)) (node (node (lf 51129237020685) (lf 1117004865827602472) (lf 51129237020685) (lf 51129237020685)) (node (lf 12101532535098123517960) (lf 101165002326036) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 8121147447) (lf 107214597963816)) (node (node (lf 100617059360903) (lf 123158993305676) (lf 100617059360903) (lf 100617059360903)) (node (lf 12544200349672429731908) (lf 107764488110136) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2105595) (lf 918841538850160698))))) (node (node (node (node (node (lf 1138821) (lf 1008913531397734458) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 123159127523406) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12618104419557713788950) (lf 108863999754296) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2023663)) (node (node (lf 42332338626571) (lf 1117024662070427760) (lf 42332338626571) (lf 42332338626571)) (node (lf 103915996995733) (lf 1135009369000935482) (lf 103915996995733) (lf 103915996995733)) (node (lf 51132995575837) (lf 8117540285406610391122) (lf 51132995575837) (lf 51132995575837)) (lf 3375413)) (node (node (lf 12147925139) (lf 918820091528314908) (lf 12147925139) (lf 12147925139)) (node (lf 68723839311925) (lf 8560036922513145774088) (lf 68723839311925) (lf 68723839311925)) (lf 1908841) (lf 3285391)) (node (node (lf 86322065875085) (lf 1008923970718318632) (lf 86322065875085) (lf 86322065875085)) (node (lf 113813212455051) (lf 108861583835156) (lf 113813212455051) (lf 113813212455051)) (lf 16712130743) (lf 112163272884264))) (node (node (node (lf 73733) (lf 117658683621448) (lf 73733) (lf 73733)) (node (lf 837765199679471754) (lf 138553498501216) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 66526426882133) (lf 108864268189756) (lf 66526426882133) (lf 66526426882133)) (lf 17249018081)) (node (node (lf 918820095354028164) (lf 138548129792016) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135801968418983) (lf 1117024657037197376) (lf 135801968418983) (lf 135801968418983)) (lf 1135028616763637916) (lf 3473729)) (node (node (lf 12282159239) (lf 13690830888) (lf 12282159239) (lf 12282159239)) (node (lf 1441222253865271328) (lf 108860778528776) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 876619) (lf 3375485)) (node (node (lf 6936696433977169445004) (lf 117659824472116) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 112713566560397) (lf 107763280150566) (lf 112713566560397) (lf 112713566560397)) (lf 136905775456441) (lf 1335360))) (node (node (node (lf 79187223900077411688054791) (lf 1080976073842098252) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1425552) (lf 918833285130944564) (lf 1425552) (lf 1425552)) (node (lf 12765696388745191309338) (lf 7748542345840383574084) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3375377)) (node (node (lf 1187857) (lf 837755296490520604) (lf 1187857) (lf 1187857)) (node (lf 66524816023593) (lf 1117015860944044104) (lf 66524816023593) (lf 66524816023593)) (lf 942187) (lf 3457359)) (node (node (lf 14563942537) (lf 100060390408232) (lf 14563942537) (lf 14563942537)) (node (lf 125358017388738) (lf 7231952416195958210572) (lf 125358017388738) (lf 125358017388738)) (lf 16175194347) (lf 107212047974416)) (node (node (lf 1269911) (lf 12482936890) (lf 1269911) (lf 1269911)) (node (lf 113813011087502) (lf 101166478721066) (lf 113813011087502) (lf 113813011087502)) (lf 8255135803) (lf 16107462768))) (node (node (node (lf 9731907719) (lf 136352529055828) (lf 9731907719) (lf 9731907719)) (node (lf 8929043885775664726162) (lf 8265123228703135580212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332555817045) (lf 127556637229126) (lf 53332555817045) (lf 53332555817045)) (lf 3522847)) (node (node (lf 10134659219) (lf 123155772080156) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 1135030259721961556) (lf 138001260109995) (lf 138001260109995)) (lf 8929278100447367282850) (lf 3318163)) (node (node (lf 10537361547) (lf 5637734440) (lf 10537361547) (lf 10537361547)) (node (lf 57729259987013) (lf 8117477196528920117260) (lf 57729259987013) (lf 57729259987013)) (lf 7718199347) (lf 89620667334684)) (node (node (lf 15100813457) (lf 688200) (lf 15100813457) (lf 15100813457)) (node (lf 8929206034056095482002) (lf 108863597101106) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 140754468946140) (lf 918841538581725238)))) (node (node (node (node (lf 1138823) (lf 112161125400640) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 15033172052) (lf 7046766631) (lf 7046766631)) (node (lf 119311441748119) (lf 118759604551736) (lf 119311441748119) (lf 119311441748119)) (lf 8658067553)) (node (node (lf 9887797112474035109892) (lf 9664004112) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103366241173652) (lf 119852807815232) (lf 103366241173652) (lf 103366241173652)) (node (lf 139103322218715) (lf 120960775323736) (lf 139103322218715) (lf 139103322218715)) (lf 3473719)) (node (node (lf 12147925125) (lf 981870486714220572) (lf 12147925125) (lf 12147925125)) (node (lf 139100906021045) (lf 101164197019656) (lf 139100906021045) (lf 139100906021045)) (lf 66527500509225) (lf 3482023)) (node (node (lf 121506572230797) (lf 11677532206) (lf 121506572230797) (lf 121506572230797)) (node (lf 8634058124478226456770) (lf 115458653700116) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16577781943) (lf 117660831105064))) (node (node (node (lf 4630618117) (lf 123156241842248) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 1116988373153087534) (lf 1433647) (lf 1433647)) (node (lf 53332287332425) (lf 8560199080687033729084) (lf 53332287332425) (lf 53332287332425)) (lf 3187075)) (node (node (lf 5301739535) (lf 7896017190651223769104) (lf 5301739535) (lf 5301739535)) (node (lf 1107986675685179542) (lf 1117004865827602504) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1585320401323098144) (lf 3195205)) (node (node (lf 12416376981) (lf 14630469672) (lf 12416376981) (lf 12416376981)) (node (lf 614467) (lf 120955406614536) (lf 614467) (lf 614467)) (lf 16846250187) (lf 3506557)) (node (node (lf 8117414155484147122316) (lf 138550545711156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 990904631520952460) (lf 111061815083046) (lf 990904631520952460) (lf 990904631520952460)) (lf 141303956054201) (lf 13691543628))) (node (node (node (lf 13355786375) (lf 981897981551394894) (lf 13355786375) (lf 13355786375)) (node (lf 16107552912) (lf 1080962874132201524) (lf 16107552912) (lf 16107552912)) (node (lf 138003542139083) (lf 118760409858116) (lf 138003542139083) (lf 138003542139083)) (lf 3522833)) (node (node (lf 1224996691971784712) (lf 1134992876326158364) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16711622837) (lf 963882476215369804) (lf 16711622837) (lf 16711622837)) (lf 1990885) (lf 3391829)) (node (node (lf 972865490509791368) (lf 102258876825640) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1026932878448541828) (lf 7453331359479384997900) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16040943823) (lf 963877532305375248)) (node (node (lf 1318945) (lf 589888) (lf 1318945) (lf 1318945)) (node (lf 50033618231379) (lf 7969885246033140170794) (lf 50033618231379) (lf 50033618231379)) (lf 16980598971) (lf 16912769148))) (node (node (node (lf 5033271307) (lf 1080981571400237142) (lf 5033271307) (lf 5033271307)) (node (lf 3825639475) (lf 100061195796534) (lf 3825639475) (lf 3825639475)) (node (lf 51133398294605) (lf 120959835799626) (lf 51133398294605) (lf 51133398294605)) (lf 3260709)) (node (node (lf 12013723795) (lf 783712101901647900) (lf 12013723795) (lf 12013723795)) (node (lf 1126003273486450858) (lf 5460866824533992112136) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 7047274567) (lf 3473761)) (node (node (lf 14698111123) (lf 131948912115752) (lf 14698111123) (lf 14698111123)) (node (lf 57729259986953) (lf 8560262104693537964044) (lf 57729259986953) (lf 57729259986953)) (lf 16846315731) (lf 1008895937198424092)) (node (node (lf 19596115972) (lf 16107044936) (lf 19596115972) (lf 19596115972)) (node (lf 51132995625029) (lf 120958225186866) (lf 51132995625029) (lf 51132995625029)) (lf 140754468700348) (lf 981891933365026870)))) (node (node (node (node (lf 1204363) (lf 123156241842240) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 123159664394326) (lf 7046897705) (lf 7046897705)) (node (lf 1108004270019068102) (lf 115461069619256) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 8658034753)) (node (node (lf 86321394720901) (lf 100065222246416) (lf 86321394720901) (lf 86321394720901)) (node (lf 11437512781245968695334) (lf 1117004865827602496) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 139103053766813) (lf 3391803)) (node (node (lf 3691175955) (lf 9298140883638609985564) (lf 3691175955) (lf 3691175955)) (node (lf 138551150198964) (lf 101164197019656) (lf 138551150198964) (lf 138551150198964)) (lf 1117024664621465828) (lf 3375481)) (node (node (lf 121506840682645) (lf 136351119769646) (lf 121506840682645) (lf 121506840682645)) (node (lf 8634058124478159274122) (lf 127553281785876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 66528440295513) (lf 138551552344104))) (node (node (node (lf 10000343173) (lf 136352529055816) (lf 10000343173) (lf 10000343173)) (node (lf 11745452199) (lf 7527109350565335220276) (lf 11745452199) (lf 11745452199)) (node (lf 12691792317210438565960) (lf 1540156) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3383707)) (node (node (lf 11745239183) (lf 79170474868752) (lf 11745239183) (lf 11745239183)) (node (lf 31339772813353) (lf 119852807913544) (lf 31339772813353) (lf 31339772813353)) (lf 141302345474265) (lf 3211591)) (node (node (lf 14564139159) (lf 16912449576) (lf 14564139159) (lf 14564139159)) (node (lf 1663171) (lf 8560262102494514708488) (lf 1663171) (lf 1663171)) (lf 8389533773) (lf 3408255)) (node (node (lf 270351) (lf 12214501430) (lf 270351) (lf 270351)) (node (lf 120960037978252) (lf 1359910) (lf 120960037978252) (lf 120960037978252)) (lf 1153058410315055288) (lf 1335380))) (node (node (node (lf 13355901063) (lf 117658683621460) (lf 13355901063) (lf 13355901063)) (node (lf 102816619602099) (lf 8043699249423435006004) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410684874907) (lf 115461874925636) (lf 120410684874907) (lf 120410684874907)) (lf 3277077)) (node (node (lf 9731956873) (lf 102265050841116) (lf 9731956873) (lf 9731956873)) (node (lf 11585104750433446281242) (lf 1117004865827668044) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 1990887) (lf 3473751)) (node (node (lf 972878685320413320) (lf 112155286831144) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 98531217821732469624815622) (lf 8560136003903971360780) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040714415) (lf 10940022812)) (node (node (lf 4362346513) (lf 14362001472) (lf 4362346513) (lf 4362346513)) (node (lf 102158438002440724053245970) (lf 1392682) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846250171) (lf 107214061338670))) (node (node (node (lf 13624254603) (lf 1008926176385433690) (lf 13624254603) (lf 13624254603)) (node (lf 3557187605) (lf 1135007169977679926) (lf 3557187605) (lf 3557187605)) (node (lf 51133398229021) (lf 127557442535506) (lf 51133398229021) (lf 51133398229021)) (lf 3424553)) (node (node (lf 14161436819) (lf 819740898920677404) (lf 14161436819) (lf 14161436819)) (node (lf 1548349) (lf 6936642379230459625480) (lf 1548349) (lf 1548349)) (lf 16577798375) (lf 3162467)) (node (node (lf 8043618171440365453450) (lf 112155823800360) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57730333745161) (lf 97866467393556) (lf 57730333745161) (lf 57730333745161)) (lf 2023543) (lf 1335336)) (node (node (lf 30239724216359) (lf 13690896460) (lf 30239724216359) (lf 30239724216359)) (node (lf 51133264076821) (lf 8117414170323392626744) (lf 51133264076821) (lf 51133264076821)) (lf 1007727) (lf 102265520652346)))) (node (node (node (node (lf 1597587) (lf 112163272884296) (lf 1597587) (lf 1597587)) (node (lf 1342130966160039946) (lf 136354072559706) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1108003719927611542) (lf 127555697705016) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17249050873)) (node (node (lf 702640716170477700) (lf 9664364560) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101717107957911) (lf 117653516222528) (lf 101717107957911) (lf 101717107957911)) (lf 139103053652125) (lf 3350935)) (node (node (lf 1499287) (lf 12214255656) (lf 1499287) (lf 1499287)) (node (lf 1441187618913452064) (lf 8560136001704948105224) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 136355549880548) (lf 3506553)) (node (node (lf 103914386137229) (lf 12080119860) (lf 103914386137229) (lf 103914386137229)) (node (lf 5167996941) (lf 7453331373773036159014) (lf 5167996941) (lf 5167996941)) (lf 13872496543862660726840) (lf 12215148598))) (node (node (node (lf 13221666949) (lf 963882483530252364) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 918833285130879028) (lf 16040452263) (lf 16040452263)) (node (lf 16711950553) (lf 127555966140476) (lf 16711950553) (lf 16711950553)) (lf 3178765)) (node (node (lf 11745222791) (lf 1008885487811330064) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136297) (lf 138546787287112) (lf 66524279136297) (lf 66524279136297)) (lf 1153045214430691488) (lf 3162443)) (node (node (lf 12416360585) (lf 98961684070440) (lf 12416360585) (lf 12416360585)) (node (lf 11953832472922519257092) (lf 7231790286609372577804) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1957999) (lf 3539327)) (node (node (lf 1288047087359016974) (lf 138550679928886) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 1504262753983447054) (lf 127554489745446) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 2056315) (lf 14631329882))) (node (node (node (lf 40134926016521) (lf 123156241842260) (lf 40134926016521) (lf 40134926016521)) (node (lf 133603213631667) (lf 963869282075836468) (lf 133603213631667) (lf 133603213631667)) (node (lf 1126020867820241050) (lf 111063962566726) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3490077)) (node (node (lf 10805715081) (lf 113260167282716) (lf 10805715081) (lf 10805715081)) (node (lf 103916399583387) (lf 9298167931624653324364) (lf 103916399583387) (lf 103916399583387)) (lf 1925315) (lf 3391835)) (node (node (lf 3959644179) (lf 136347495432232) (lf 3959644179) (lf 3959644179)) (node (lf 1035941177349128326) (lf 8117450174931155845132) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1657395039200723048) (lf 837759151358033948)) (node (node (lf 10805813393) (lf 16643981376) (lf 10805813393) (lf 10805813393)) (node (lf 1089990970954113218) (lf 101167015591986) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8389369917) (lf 878301994975412276))) (node (node (node (lf 13624369291) (lf 1135026965952036954) (lf 13624369291) (lf 13624369291)) (node (lf 4094074901) (lf 102260219052090) (lf 4094074901) (lf 4094074901)) (node (lf 53332555767837) (lf 1769560) (lf 53332555767837) (lf 53332555767837)) (lf 3457327)) (node (node (lf 10182836931262867980292) (lf 918820090991411228) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33539064504349) (lf 6936723444023752441864) (lf 33539064504349) (lf 33539064504349)) (lf 16040911015) (lf 3342697)) (node (node (lf 85835946946058649289785356) (lf 123151745450024) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663051) (lf 103364025614356) (lf 1663051) (lf 1663051)) (lf 7986667575) (lf 102265520603176)) (node (node (lf 127005875298439) (lf 131955086458956) (lf 127005875298439) (lf 127005875298439)) (node (lf 12544200349672429731860) (lf 7748515317645549535288) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 2105591) (lf 927848738104918074))))))
set_option maxRecDepth 524288 in
private def p26037 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cd431946dd8e6a1b72368c7350da11b0639a86c08d2b1cd434a46898e6a1a22320c7150c811b6e39286da8ccb1c8c332462d8e4618b2366c7230d9917ee39d85fa8e271cfc2fd46fb8e6e17ea37cc73d0bf51bde39c85fa8ccf1ccc2fd45698e2615a2264c6f90991199637b84c88cc71bec26441bf8cca06fa31cc667037d18ce33181be808f18e402340038c66000a316c62d000536860f58da09b2f076c6cb434d86660d326b1c1e91ac535ae0f58d6a9a97026c6a540ed867203b2690c5051a4134c60ec8d3099f3187467c4d07866e341a383c1ed0e0d344e19b8d1286970ccc1a54da789d232d2654c4971951089e0f58226845707ac115422983d608a21a3c333068d0e5e19b839687230cdc1c8438f866e0e3a4a6c1ed12990f7e19c83de840f07a4103420383d2080a104c1e9041108b60f5822c84c707b4131426783da099a1f3c33907cd0f8619c83e0840307a41004361866a0d82135c1ed04d509960f6826484d307b41344363866a0d8a1afc33506bd0d6e19a835a86bb0cd41ae4393866e0e4a1cac33707290f9619c83e499430cdc6504d9b859a366a6a4c1eb1a9106c60f681b08cef1c7433b4da58d221b6637986d88d1b1c743464da382d2069a6d0c23900f208aa6cfc50309f616d22e4c1ed0b9e17241354d9d817e02ec010434186560d026cdc5871b33047c1564d978c3a12c26cac2fb1b250f8e19c83e29b2711fc6b64d9182e602cc0e64d8f8c2a36241e786dd0dbe1cd439586e90da634d40da84069b1b1854218847f1ae607546c5c6f50306198635686609adb076c6b64d8982c6171c6c3c3cf088936160f1814c9b07173c1774d818862109c4c3434d80720d326bfc4fb0a3535f62a4854709cd35ee08f82a89af305940104d7783aa11fc30a8d350b3235d6376871b8e3a1c6a6b9c1d508fe12c26b8c23f0ac209226b7cb8518b20fb462b4bb9972a316c1f98c8a975317fc30185e687c715cc1f149cb939623aa5bacb7517720fcc5d443e381ee0f8a6b6c61d096233f41924d6b866e14cc27349cb93be0bec4e54cc78076331a6b4c1c1038e0532076c0ed07c9359e6b08d629acb09ac010822102e20bca6b1c04d040d358628184ff0c11357e0ee814c9abb28641e78a1e9ab70ce407683e29ab3173c1784cf18c4233c26abc33907c518f6373863c9aab078c0aa4d53823e0aba6a8c33509f20d7a384c1e909f6080a33dc7090cf5353e05682349a97077c188849f1a9535362e782f29a9705a40d64d498a6602041164b678c1a17825afc5550aa2139a5acc629098519e633c8b5907362d7a5acc39d0cf32d9c1d08b588c7f19e431f4d478c0617f42dd4d458242106a6a1c1c1038e053a6a0c1c1038e055269fc6570205196637386589a7b158c2b086088cb71a7c32d4d3b89aa135c2ed4d39899a133c2ed46378a0a18da69bc0fd030534d621884b09a6718441914d318c3212ca697c52900da337c10f86790cd134b668a861f0c1134ae2d385ad0c1134a6121807b01860e4a342c7230d09349e4fe8537144d34960f18157817203820a9c1530386055a691c029067d348614e86369a3f313c1d18b689a3b1a8468dc7350cf5060625981811a331bac32ec72b0cb9345e09081549a2b172c2e484e6815311b44fd40a5814a001c054420583d20812689c077072518de0f486369a1334446848c449a230e6c1d18b6296532c8c1cd8b289a1f06ec0664d0d8b9a125c2f54d0b82ba111a684c39f07362d6a2f7c0c30bdd341e03b83949a0b2c8c1d18af29a070e841d28b5a96d72dac1d18c509a03076c67c8cff896633f635486f18de61bc267dc2bb19f3076c1934cf78076039c0104cf58b8e058c16b4cf38bae33c62a3860899df176430441b18ae603dc13341af835e07040d84ce18992338429d4ced83c60382335c0630c7719ac392863a99d700ec0cf811299d3011403245bd8b9e18222dcc5bd0bfe16e2673c6210bcd3396381866c99c717342f34ce18e021c8c37b4cdf805a07ca66ec03501b6028a66dc5290a71336604f8cd7830e064c0e64cd585be0732669c6b10e071c543814cd18332036404f4ccf8b2204ac1564ccd801e001c0354ccb827204b40e647078ae21764134466f8b2204ac20d46578cde1c1c32b46bf8d7e1c8c31f434b807a0d2a664c5a10d121cd438b4cc780ea027a662c5a50b56182265ec3371979330e09d8cc1825e073265fc527073a14ea65ec53301020e4a074c075046e08aa073c0e901ce07322f7c55707910d2619983488bdb17b42fe85ee9977047c164814c997317ec2af87330e131cd438446b58e461afa1a7c333069d18be31786b48cf31c8c33c4cb78242073237ec4ef06a918c631886fc8d6f18c435b4cb586660d32659c0eb022519d6391867499631bbc325c70f0c9532be0928129004132b60938123004132ae08e811b004132a62e6816b08bd329e05680ce8c6f016410346358c3202b40ec84b30dd21bbc31b86350dba192c223839f0199253614280eb04cd25164a282c3056a0b044a64945928a29c415b895e928b0ae41628944994b0e845974ca383ba047c0aa4ca182ce05ac1ca4c21874630820cbc18b032e073264fc1c5039206b264dcc9b04f209bc5f14c9d879e20fa64dcbdf04e62fca64cc05100aa073264bc03b02252bbe0138031005a2bba64ac1db0645) (q (ReplayFast.packedGroup 6 0x30fc60f829d04d22efc16c820d00862f6c75c81ee9dc3038c0118d3f19bd3b7e136827704ce2fc276ec12108313b6e30185ff0bd139962c88e649db300ec0898ed7802e029a76ac44901d93b4e30e84b29da300cc0f94e2183a63882767c1d30c36388229dc5dd0a751c0617e899e8d0b1aac39045678c2e0c9a12ac309139903962b380e50e021a1412a4ecd8cea07e2765c009002e028a764c00f01453b1e26b84cf0a353b161a18cd30a713b0e672853899d30dbc6744ec18aca093a75fc0eb04d53ae60368eb89d7b01b40464ebb800a0d3a75cc0030ce1040e018827d020532fe0f98ce5197d3ade01f83489d6b013c1b04eb386062702758c4e9068d3abe07b857304d53ab601c834e869713a41a54eab8c8202326d2c6830e2528ee17d8a3a811f01b404746418c8219b247ac1a1192d23ce6d28e6c91e323cc47882fd11e93aa603a822686af0dbc277804506ad195e01881038206195c0f84ea788163a9627c83609d4713a4750c03f19693a7e49f82bb14813a76274834c9d3701341004e99860e34ca74bc5c30ccd376e0eb8dda9d2b1acc0f743dd89ae0d7c1ee841e9c1715c47054e9385863052748c6291b1d3a3e2bd842d0b313a360f38b589c1f02c47074e8b8242053a744c07b00e20ec2727c1d9015e393c25a4e878136077c0d6463b815e1b5c36886c70dd20efc2f98e6e80cb019431d81f09d0b05d42ec845e9bbf183c6ef4e838c4e16da740c0b3016a008273fc16702ca39f60348067004139ee0f28e278c46389a73ccdb3064d39de0ad85c305ad39d6307846b096539ce0f384c29ce318747374e1f83b2387a737c1d9096939b62bf8119053539ae34686989a4f32b40108259055933de03a81eb19ed288e6938a229cd311e42398ae69a3307540ae846d1a3212c2733ce67144211b44764e6788d612144724e658256107a731c57b0b3939860b281a6989719e41cf83a3189503c607a80f10399397e6cc811f050e054272ec481090611ec4894e5b82d20c340d34e5982d2073272bc16905e538ce115854f1c6538fe2ab80c30795020e05e80829c33046471f4dd9862238626d8c1db1b6134de0b48d588a3f05742398d3687130e240ba8dd905e5147628e84cb0a3d343e0e8864d0cbe343a72accb10199394e01a809e9ca314c41164e4f877a393636386ee9c97094c67a4e4981d6098a723c12b08393916090841c9bbf377c2584e438d261c4a720c339066e117271fc57f05310e261c4817308c138ee1c28e3a9bef37dc3624e3d82de073271dc5fd0c0211840e483c88d5f00ec04f46318c621aba71cc1e11bf938de01b873f004138d601c83489c6714cc1e44e318a020d82717c6291b7538b608f81509bb308ac11385331bb138ae598820f160138a66a483ac9c4f12642604e258dbe1baa711c1e1093637f2710c325030a197c3544e1f815e03321a0c6b3068135de3118d769c3b048420f4e1b82ca059c01046c38dbe1b0a70cc1691a9918d60b185c70c69385e2ff86030bd5385629d86458c8a1c12360c6c10779384e2c486089c230e04707c545077938362e982f11c1715b43044e098a8a08ca703c6a90de212d2702c5cd091e17aa6e4c3091b9137861818de09c07181c1214e01890a37fe30784b29bfb18a42604dfb867a31126fcc7150d45375e0858dd69bef1b542044df58876345a6d7c1db1b5d37ce01e83489be3188c24c8d8e8d6719cc3594def996212d26f6c1cb029937ae2e38381088d37a605883be9bcf17642314de588520d4c6f1c57f023210226f0c5c3090a183c6efc6eb1bbb1c542f040a1807602826edc3251b660332130c5d302da098417a4dd982ea1182330c6610e61375e08280209bab07140e5814e9ba713ec6e8c04d0409373e0e581509a1f343c0c24dcd8a9a15926e5c4fb0409372630883249b8f05ac2304dc58a0a0d826e1c1a91b8307240704dbf82ba11e42e084469b7b337c672853a9b7707942604083870e020a6dcc1e1093613026dbc1750bb211826dac491098136ce32686a89aef12746bb4db18c3a0c9268ccd19030936be30e8cff064936b632580ce9b571c342af4da980ee029a6c7c1e7098135de0f084c09acf06942604d658e7e01aa69ac15d0b82361a694c6f10e21348e2a282349a0713ec6b14cfb89d213e428d4cf18b82111266cc1cb02a933460f284c2994f026c0d44b6b80f202041e4473f8092012c0e6473d8a960f2a39dc54b0ac91ce605780ce8e6f183c24284b08e6b03dc2b982688e67001400881128e5707b46b247298076336231ac4690c691c962bd8d8e8e4707a46b3418183aa060238ec3371a511c3e2188d768dfb185469a46f39a062daa373c5cb19e10cae1958d22865b0cb437e46e58c3a33ea356c03519a103a60f580e88707075c6534357865a0d5a197c32f07050cfe195833e86870cac1a143d786620f5a1aac32d06a90f6619883d887ab0cc41ea46398d5a18e2355c6ad0d551a76356869c8d271ab434946838d5a1a0a327c6ad0c9d06fe37981be8cbf1bcc32f46c98de61b2234fc6f30dc91936379864c8ce71a7c33946458d3e1912001c6e70005190e3738642808f1c3c023470d8e1e1c32363c70f0d8d1af638786bc8cff1c3c33f46d58e3a1b5235dc71d0d751c5639587288dbf1cac36f46cf8e561b3a34bc72b0d2d199e39a86668c67) (ReplayFast.packedGroup 6 0x1a2414d4f7381e63d327b8c1d3061234ca75ec6df0d4519060168ebd0c8207ba7b7c5b109d53db62d8851c96172bec13b8b0a9ed703f44ea4f6985b20a327b3c6050c0217a27b2c465076d3d8e18680a69ec301541034f5f87560d227a4c0731e913d7639a82b09eb718545d74f598926179a7abc17505e93d5602c82049ea70c8c7a8c6850b413d3e2be84c48827015c20983609e9b0b6c1344d8d81fa05746c64f4b8c1a1672366c0050d993d260c6809e8687334c1a14f47829604cc20e4f2d83b63cb27a2c073031a029a7a1c6a50d1a39b27a0c43b1c893cfe08f8d99050e053279ec4090da21ae279bc9291e6e249279dc7170e421a24355829b036a0c8a79cc2df04593cde1a9892c9e6b0d4c2044f3381d6099a798c1a501493cbe6cb8cfd10393cb630e8e0710393cae00b809e975f10d45d784b49e5315f42d04f27809e3542792c2c317f53c8e791830705f22732791c9c1060227825a7c923126e0bf44904b4d969e0e6c5a64f2180ea028a76cc1a11db13c7e0ef81a69e3b013c1af43d987b20cfa78dc937118a0c244914f19801e08aa0c0c0fd0301021e26784cb053a021c008826a9bf3119c6fc44c58c1a13121eec01107b9397e1648e5e871317641c44d6783c2359a392c42b0e493c5e0798eec9dd307547744ee783b23b9a73bc02d03dd39a62368e689c2302c47084deb82c637aa69ac4731a6938061818e769b6b07846da4dc983a637226fac1d51c0132560f28df4903b187464a473d81721cf2405c033067d1d7e40e875f10160bec3ba475f85fa0c243af481d8fee207418187609e2b0c5c18e816905e936a601e83a71b512dc61fd8b709e27039c0894e478b22391a788c4f509ee1822030c4fb00c13ab62748eac898b10c42624f0f8afa0a62786c4911c713c2e2598e4d077d3c260f084bc9e0f181c30285751af93c1626c84d10a2d3c0e02b835c9e03071c0e181a89dff004409283dc9dfb14ac1cb4efb892a0f9277cc4fd06bd3bde3038129083a3bce02981cc9de3077c05a81cc96432c847788ef306de314a778cef116452c8677b8ef116413bde7798c429deb31a41b38c8495e72c246978af297cf2e3413b8bea970f2f9c13b8b869de70dd41b48c669de32cc41b38b269ddf358464c82069ddb382c1344eeb81720732774c46d096137be2158dee8503094c140454f8a9e139a71dc48d070a38ec26081c1038a118430283c89dcf02b472a8d309a0318746804ee5815e15041df4ee380fe11441ca4b7180662dc2770c07504593b7e30086050bcd3ae630f85b29c7b078c6c88e3d1cf93a7e2e78257061e0bc40e382a89d2b077c04d81569c1315043214df98846362471284ae9bdf18547314dc5833e331a29dc53b1221346630a8d189a5300d40268d289b833a7c5194dab833e1aba69fc0351a53036c0354ce980ea08aa63ac19f17e10196021806498d700f465a4c3f84ce0bd2615c48515c5302e11780c7049d301e2be866697e30a2418e4be983b618741938cfd1b2d2f6e05781d917a337bc0674bbf81d609a237bc5990e361bda5d7cd750b412eae0d285e896e30d0c3598ed0967b068c2514913810214cc1cb46cd801e027a35ac2d9062d1a5e16c83148ceb00cc74a83428cdb02c4704465983aa18f425946318c620c9a321c6191a6218f6694855e8c6336ac353462f9bf217822dec04f06b914ee489846b121d13ce2ec817505e5131e02c8dc4898b11f437e8d750b39110e1878d58880318842de43d98c6214421ebc1c11b810f5634b82d68773137411643558cb204021a2c001068d07e631285b30207181c2b240ff8b9a116a045c22b09aa0812031c5330729000601e8039007e0d142748063166600045b64061846e0812000c023171a07e410c84cb03de19c431e800119d2086401181ef0cd21ad40028c7303f631a41dc835e8003086401181ef0cda1c0c33886430c7a196433486cd0c5e0fb41f884cd0996001c002839507260ee408180010886038c6418c7f18d211441b083c30802104c1ec81cd098e12e403080ff04fa052460a406182f2022429d84a8800313340038393072a038c1f683f10996008c002800101fe05e40bd8c8318fe31a461b8451089e0d841e183c1082610440e6860909721794254400181fa0184000808a83f3038c26784cd09960cc45b88b3d17e207e2197c06f073e02320fcc00506aa337c33486cd0cea038c011800706620cbc5df80430c5a01b40378bdb18ea0e5422183d5045e07e426284f307b231ac200836087ab001c115432f800a0cba1aac20d177e0cbe102822f046e34bc5ed432d829204dc0e64063987e018c5c641fb80de149c196410389de0dbc0228354810f0a74103406396da2ccc26784cd0996038c0118009000e001410c81ef020619a433886b50d9a18f469f826d04ee09fc031800100860114043835f06c20ee420083d707aa131c221839503f60cb61cf832e810f301c5f38087175507ee6058be9175e021e14e826680c71b3433a862f004600240038005066218b4036806f065a099c134829300c60dbc043836108020f5c1ea84c5088607ec1ca8baf053a302a043cbd105b230aa031caa9010e018a196c007000a2fa41ca839308860ee41ea840106c22f9c1b7832c987f133c1988b8b01c62dc459e8ee117e3008c004826d04ee09fc13e8edf17e2))) (q (q (ReplayFast.packedGroup 6 0x14fc7e98e73098237cc2108465091e40b412485510aae08fc68390451f763d9c17b830f124a385421d843f209214748028d85023e29e447f8b290423084c10d82111769084e6098213173523fe5578a7311fe2a242859050a00b3d9c141900496030854580505b973608345875005a08213ac5af4a7994f22a424b5c96312e225544b28951128e25ac30b9004a05b180406e84c11ce637cc06a82490aaa155c65f8b21203f10fc28e4b0184162c0277bcbfd161e0dd460943db92aa259c4b68d93119504a62ab8555066a0d6c77c81290026004477b8b5f1ece0f6c1878176a03b259c4b6847f1195401e16790349fc715547f14faf847e0922715cbcb1c5538560a18131021a40b265fc4131df23ebc0e64bcb843208345da4b0997962c22565cb1b186a0dd4611466b8c02181c2db41f1804e19ac0f848659956055242bc86510be10ac42b4ac383da407a559c02f011915ce2b9901c811b14a40368e1501192ab60188cbe95070af46804a79959629e45598aad1586401c541505985f6201a82bc2872081415682a89ce9fb3078c07081c31fb1415646d82fb1385414e30280e107ae02cc7fc904c82b7185c0ad8e20a0a3074c80a4f97996e11347cb504f829a054c0908440a09b0c3c179504b85f62712824c0f107c1411e2bd8f52937315ec4dc5045801600640534f819f02142431e50438a12157a7e9c6050c023f4a094c60709fa04a45f050418c0a181c2ba503f8c360c9a81ece0719f140ee68d8234a073076c30e84b5206f33f46d8417f8cbe05fa818d03111cd40d630086070b6940ce1c283c6a0630bec4e4502f812602646564fcb9b063f2c6ac41c38386072c070502d829a400c08780a6a05715ec20250299eee09aa813c1e50c0210ec2614713839a00440bb43d587aa3c3a34ec57d0572094c38986930d3a377e7878c4b83720b5a53ec28d099e09aa47ec43108fa377a33cc679074a312a345c30114f90f561ea868a8dff0bfc18088fc8cb7196c37f46618616198237dc46f0df53a6630681d705863a64731c6851cc5409621d8150a04709fc5c6502183b612d280fcf77004133fe30e8cfe81930324259501d81ee0f9280dcc5518d20da45995019821a357a7f7c2571fde0bc280bc309202b15f415e8f529eb707647ad5013838213025b0cb6106de2dba808c2e505153e5e30286071f2d403e0e98f529e9b181c15881cd1e9a3dde0778f76a01b09cc5f5500b89fa0d8a804c0b9078d3d4e30b8f5298c702d402d4b2d965a318c1b78c7c94f315ec2be8a78989f2cb4627836918c53c965968c4f06ea31f25f0c4fd06b51566265855884eb09d45f048fb85f20c1418388fa954b3c945529009085620a2792cf251105402621a8aa49e4b21c42148836954b21b421688308ab313342ac4a9d860e3c92538c52b072528be5178a93154a2a741df8a70a00f185c37d50058afa1bea801c07300e20732800c03d013d3ffe7f58f9d19a93ff607982db04c53fee029835e9ef715ec1a98f7b08113fe6296822a9317094c70c4989931610a44c44f479e3a3d1a7fbc07d03993f5e6558fd700413fd60c380a69e9f07547a74ff389ca0f927f8c25708863fbe0e382ac9f7b001400780a69dff152c3038d7d195e3bfc7de4fed893a3a42330c5c108f205743304a57890211ac52b4feb8a5a08a27f4c6d90d513f9e0f682b08a3f0c1428f4fe5887e3a327f1c7ad0f56139a7f0c1f71cd93f7e17c89209c9b0d4c72684b49fbb13d428c4e4d9c9a37a27edc01306bd3f660a68107021e3a02191c1d3060a0c8a7ebc1070299096e164825a9fab074c1848d330d0a3d2a7e9c49d062617aa37dcdeb0b8e1bea330c1830cc22d9a7e8c49f1dbd3f3e7e788d305f626727e7c30505f2235a7e6c2ad0556049c1024fcb82e208aa7e3c6050c0e097c7e382b09f933bf41d84fc7838e0bd27e2c169061a095c1784fc383d207b41554d759aea167a7e0c6050c020c4c2f44fbf8e4e178237dc6df0df53ef674081cc8a9f154c2a74fbb801a006c0534fb98936363a7dbc30b11b13ed62f889e913e2109c4f34fb3851217a2094c41b082e04a41af4fb186720cd420b47cd8f961f3427347c58f821f142734faf800a003c0c780a69f5b0af47944fab823e0b346aa425b84b636627d4cfa9144a10a450c4fa9886a10b450b45f18be210b42128a128be3282c2198a188b47142428789328b3f168c2f8859e9f4f05ac1f24fa5824210f420e4fa382d606a2375c6150dd533fe0ed830519fd3e860fb8b749f3f11ec23e8a028dd712b437686eb0e361c542ce85f516cd12be21781d508fe12ba7cec07904553e6e6ab84629f3331f4627836718c51b0e6f586c31c213e5e23181c7083d0efe058811906a615fc1df4f958612239a7c9c3cf18f13e4624b8dc69b17185425a40898112236a257cd8b095d2f5612b8cce97972f541ba8bca9f1f04ac1584f8d8232101a7c5c26b0519390e2bf8e431cd937de307847d09610efe6fb83be9f1312141848f2e9deb3bd462a4f8787c6118a7c2c1c7056133fe2418cfe9f07187467fccff10393e0630c84b49af301cc26984d1012e35e27bfc48f08c13df646a8309137d3dee0de83be9ef310d47964f7781e60732766c12b055d19a67668668819332c40644cc9999239b27bacbfd161e0da46024bcd97962f341b48b088537) (ReplayFast.packedGroup 6 0x181430085e9051a0c3c81484e31585251e4a38a2f057e0b1c53643db87b632fa517ca7505762a4a42bc4cf05220a341879028906b085c1058bba8ea7304c1078b9a8be32d245e28ab317f915565a483a317f913d630a84b0843705ac743412984162ed2046c2cf0c0a18042f4830f05ee086c2a68ac11dbe11942a480010a960acc2ee80c70a7e181c094814b05923d1c7468d3d09ea0e64249808d09d717c40adc15b13e1023641a84eb0aaa143c0464555945e27b227ac0010c0a04cc0f180d7039a086c3038d3d02963a342a585491e8e3f042a68edf08ca1d4c4b582b30aaa01a41a48857094513ae5128f2f13bd086e10d8001177a3b7c30286010c0e17a417b84eb0072052c16782c91c8a1c8c27a8df1069113d627a80008aab2ec441a44f589ea00e423280c706920e641d58afb160e17c459a415b8aaa10c40ad44f589ea13a428c44eb89d609222aacab9157a10ac55a44eb8c0a18042f482831f82000476f8753018e181c2aa80db01be3ebc57d814b02660b3c7a3851d09d62a9405b81cd0c0239cc42b8b6e954b347c5834857954a215a5b7c6050c0e128c824857518cd215e71e844d15c6215a4dbc9b703ee264a046cb6f17b200b40464d19843a19de33b86a49a2721bc43d83cf10c533b6295838e98fb274482588dc98cf124c1d883371dfa00645af436b98ce310c1b58c5298cf0dc41b28c6697a703cc0bb4bbd809e3be25d8cbb1041e31f2595c13303992c1e5d88b6917a631f4107864095c735bc1fc83eb171d2a3e61c820f17452a365d0820f186925ae02687f8905711dc2418ae288af01fc22b81768253036c000c0010252070c6aa8129038600043a981e3029d1d4e30286011f650006094882b0ac215342a585490a7e181c54690350ea6079c6f88e91091e038423281c3016a3fec3fc9053055e10ec000821112d51d4e094882b0ac22a3481a854d0a96152430381c303c640640709053016a3fec1ee87f9067208443a98fd8951b04a441585610a9a152c2a4853f1dbe119454681e71be2123c0709053016a3fec3fc8fe508760b240008e2b12d500065838349068e002426780011aae31dc630836f16552a36415854d0ac20acc76f82c909fe10847158465106929ee0f38156945f2fa45178a8b14f62a343928a8e905f20bc10c820d177913fe27f8202982f2e8c1068b1c928f25544b882bd128d2cde12b8d82966b27b46d789ce960f03840ab8b0716412c964e78d0113d92c564aa8d0112d92c1e05a8ef883e30dbc02281f0960b274415d89b49607248c49a82bd123d2bf64be8957057a252257dc23b04912ba659b820f16052b0630286011fd60c3c2f44989838635524c3d03113b525460ed81d5119123fe4918f2d126123de287850d15d123be4ea88e105f6271a41ac92317d224c2417cb05041e2cea415c129049202dc6764827995636121a0ced100660d02411c2c7057e26c2359ced10d66202a3c0c291053a0a3a108c2110f02085c1058b068f031e0458a47f989fe08123cac4ff047e08123c0c20f15f91c4e60183f3182d151e57d8b2507e62cd2221c0091dad10e621c8b1f041e2bfa21cc20d04322e92109c1750885056e2138ac0825304a430286071a7a401c30286010bce035406e82131be2026c09486050c0e34f41228f67061e0bdc2a485470132024c042846509260eac27587131642056c3c08e5f1c8a080c82484390ff2219441b88310f2a1d923fcc2f705120a0c477904109ce20dc4188795954a346441647818c0e11041ee8cb701e205da389c54b066a2f8477c8013002205dc77f4439904620d441787f910561c9441343dd9c3a1102094c0dd04263ebc04c80930136035430286010c0e086c094851d09ea146426884d31ece179c187843882531c4c10d80dd0426024c04d8df101aa3d9c12490070aa20c3c30286010c0e179c24983ab09d60f7409487811c8a054c82490571fc51e062a886070506391482490411fc50f763038441196e04840bb801f003a0f745af47138436084c04c80930136037406a86050c02181c7b3830f0492155411f87130a3a146426884d30bce10e624989870b6210e47eb8cab00b510e621c8d508e270c3c10980930136037406a85550c0a18042f38493075613ac59081291df210e620987128437155c1244213842618143038d3d0872152c2a38d130a92037406a8781206a086c75c4781842618143038d3d048a15243c08f6706263ef4102808505ee0c3c30085e708ca38ac0ad44398f02084c12286050c0e34f406e80d51d1a3fb474890451f7611942478df31ece1e5421c903520920a0c7b78f068f2b3d9c18786050c0e34f43ca48ef920223bc7d088f68f2b021417b815b0a923ef41028e2a82b725c44aa88cb02b625423c0c2130a9618143038d3d1ece0c4c7de8ef90eff37cc59047538f161e443ca84310f161e443c087531b2a1dfa109c6010c0e23fc1098987859e16da1edc989085a10d44c34213849208fc47f82131f820f6a6c0ce2b12490f6e6f9851d0aae181c7de8ef91ece2c8472282f707b638ac65fc9711b02259a1edce2b07b523fe10982490aa215542ab8d1311fd29e6580905a94e724c46b6892291ff037406a86050c02086c70a814d1ad204847e085e709463e1c146421b9dbe32fc1678137088207347cb818f0945084e06e80d50c02)) (q (ReplayFast.packedGroup 6 0x23e21dece0b04d506de1c085c702c637ac22386e3036e1b1c1de40d1847a0812065c0cb036e03422afc6130d4a1a9c38d870d0abe168232dc1c705e11956308815d08f23882329c4690702111e2598e25088d1946101820109aa3c62023c301008d1916113862d80f23fda2cdc2c719f116562a186190c7a2eaa225c44b07bd15a63898b7c8a2f145c5b6455d8666342228bc3a318a91446303896b055d13b607a8ff31c3510de5f282771709100e636839f16d10efe26a84cd0a2d0d560f58f0685af391c2f8872285ab161c15642b984b20aa214dce1b034d0a667618e76852f00dc78982818316332a0ddc11f0c1206ec6a941e1823e1644391860903770ac416482e91e2d06ce2a283be82c310d430a850f057e07dc7948baf0e2e06d414d415f920e2b642428ad2822f191404741018cd207ba023c2b904a615f42e1860d05321a540d986870e2e1c9c69982811e96166c2f0803108420fdc08b86991c020b5c16a81bb0372057c0b085291e1e1a7434786930aba13b414b850f0432083c08086510caa194c38186db0a72120421b81e10cca18b42b48403008d07863e18763103607845ac4297806207bc1aa8670822f170c306825305721a5439385e10afa1c5c2cd868705023d2c210803101f60a640d98d3304da0a4c2ca868d052e3c3c10784f1022a045c34e855d0a22256c16881e502a114461fb8485086a040432d851083670ae412981b28d2b1a2434a8dde99fb2eac67e903e8dbf11c46c446d38dbe1b4a0b9c4f906b505be0b9816ea0f307740a744bd83ce12f282ed05d079541de2478dba9fab0af47ea5075869e3422839c1750bb20bc2838c6ab064941be27c8eb4a0db0ea4683416f82de0082835c2cf02a541a62a58fdca0cf146c2b250658832105c0e586070795418e0f28b589ef73dec27350618626128a82fc3c5078e181c82ec1cb083d379e0ba8de6a0270d341d84a2f8c46123c8098a2e8ba317442ea84e6a0b7152c1e4505781720f2a2c4c4f70b12139a313c2370be112ee31384baa0a7188c73950518a9618942b2504d807a3d7a821c6290ac941061e18ffaa07b01dc051503183421aba816c07100ee0f2280fc03900d5401e31484baa00b13e475a851b0b0a35127f5c44d07ca0f842c48e449fc7019c6aa4fdb8a8211fc32c4fd9887a3d52559c0b115653e0e0ed8f829fa7161c30440638102018a7d7c0591f5d3f060f284bc9f73145428984e69f67002c00c80a2841332641044faf8a0a0d7a20ec58d083939461708e509f431354266851a9f2f382c1324f918ade15ac3044acd95522b341a98ace9f0f13ec1034e6383ae185c73183269f03173c17a4d238162348a32ec65d0d460c7a7bfc61b1ebb076c81e4e838b0616042734e6f83ae39ba73cc587059a3a0a35fc2cf0a390cbe1668d5283f70cbc35f81fa9cdf39e40674bab8c3239ba2fcc61f0bcd157e2fc855e8b9718842a58bab1eba172c24f85651ecf3a741db45cb8a9618842b280b91eba1cf45d583350a960f2431084f91d6a3d9c2e54f7b80320e527b3cccb1cfe138465045cb83be3dec7b381a90b96179a7bdcf1f0bd2172e2e58ca09ecf178c0c88609082a07327aec0db175702e42a583c903be038474a8bab0a963d725d5c6030c422eac2f34f5d8c421b9c30485cd1a0d3d562c2841c9ea300f46d34981939e0b1c4f849679302259a77fc35b17c23be628086089bd310b46f44e99821604146ce81cd02ce375a4a1c5091285319e633849b03c23a6477c80b71f72038469b8601097a050409a81a91cb2059c73f8eff1e0f07a41214eff9a9208b4266834d07693bf6005801300d53be671182509c07380c1584891912225ca76bc4cb19693b36029835c9d730c041838a7e9d33388c1244e5f83ae0c9233dc543046a19ec707c61320852ace2a28e0f156608d270ec471079e322a6d2c5451b4a08d26f4c5410c2614242af870b0e221b546f44e159cf20332703c11f029937a63648f7a9a6f0cdc19983ac938f27544d282f9138d32fe28485a092e3136c7ed4891912224ea4b4c06b0092013c1e5489192d225c44488e9912a9319e711809b04a1312e1ad836100a60f22380c99d0e0226ba4c1c04f00d526064c1850913012f662bd8b6f9ea20c9a1eac52f071d06ce0da81b307a90a6635286a10d1a1a546258298966b18142fe8564960f141c2b24afd8c263e0257dc12b1c8e19bc2f88f5c9587185c0ed8cf9086a381a560c5150a26345255ac00f07292ace364868092c3079421f86578c4e130a071c3f301c6195a32cc6190cb1231e17e88c6929f23244b08303129d2a960f1810d1cfe069a392c4670e4929d62e7904c945f17347bf48578a8a37a212dc58b04b51e562e68f908e47164476645f18a0a3d52046c3111a6d000604686050c0e17c433580011a7a1472000c6050002180404685f103c6215c391866b0c0e39cc3ca8bbd1c8a20d62758c0f106a2c0a42bc6050c02181c72f85e88f2b155c2a582488be3215c2f88561203d17c630380c70002023406d80d701be215c6f880670f2a354c09a81cd028201a481a8e350bba28bc03f807d1a1229b42f848578c0e023400080df00ce1e546a9814101ae215c1a6808d0002035c06f860701b6019c3ca8d53028204d40e680690c0a18047e085e7145e01fc0b983b1094529b65828afc945f) (ReplayFast.packedGroup 6 0x1c9423387450afa08cc33386e9110d08ce2a085430e960f343a141b782c6171c85e883703b22eac37481b70af637e411941b7906e2eac37490bd066a0ce40db88591cca1fac2be82338cce15042a190a7109506de41b8bab0dd21b740ec83990bba119c223844507a606dc119857d0cce15042a1884d079a1f62119c83717561ba419485c50cce15e42938ce0836f20dc5d586f50dd2076419a8339036e17143338577083e045431c80ad015e08ca2e2c5410a8608ce3f483cd0f1d06de41b81d90f520af467e4003910642f419a83390ca6000c41e8843108e1f5442087490e4a119c2e38d310df620fa001d0bd066a0cdc19c81b710a2000c431888110f61c9482f886e800706dc42883cd110642f400185c7046616563f987dd0bf61c3470788308467171c1e68883217a20dc19a833708d212b43788233215a1be2119c57b0afa1e3c31a8744800742f441b8333066a0cdc19c885d10ee1f6c37e875108f612b405685950a86076477386e90dde346c333864b073e0e8c11985c5019e31040018c46836f1ea444188370bee06dc42e88770ea211ec2568e4f0dde192c70f47ef9b2a1ea237ec335067215ec2be87ee8ca7220c85e833506721ea4329883d1086211c3ea88410e4a076c23385c7107e1bf437dce650dd2301c3f346538f5234dc42888830bee1efc0dbc65308d206da329d0bd0fe61bec43045f78bee1504440887b03b6058c3294851a17a212c428884f0e4a119c3f48a830f5139561e68e549c3f0e7c70f50bd89c6134426f84d90f9942ee0d083b0a1730d4c63050b7803600346bb8df1013d42d61638ac2a14b143c15f8f5a8fbf0cd419c857b0afa1f7a726c5451c99427615e8ac28fdb15f43f6508b858e3e226f7c2c70f511fce19a83390af615f43f947e9866a0ce43f48e6510991d1619a83390e891f4e30a8837066a0ce42ce8def0afa42723c7c33506721f4c73287d88efb0cd419c878f1cca1df2842c335067215ec2be908a90d720dc5ae47ef90d639943f7486d856e3f8241bd0a510da421441b486786660cd406d8b20906f20dc43350b38612195282cd0590ee142c60ee81a7215f071c0a850ad8a7e0f12855c6111cdd219e4338830a10b10a4211882490e30d4c42b4867a10a21823eec5410a8621441e687dc906f21c441b8425085a219a41bc825084e258441b487188421f94436d0ab10da2164414843312c221c2855c859085e20a2854c771093e210a853c3cd0fad219e4b08866a14b10843f250a39006379c43547e5866a0ce476e47df8fbe39943f242ab8b0e0aaa848c16905d92d763d680150666003419b806b01b60ec45ae87b0989301ac3d64b65801a0e648484a3b84fe2e4a47dca3b11f52d765b28c49073e2d725b2c39b16c907be0138ec303dd2d961d18b648f5b0ccc19a8c4f0f59196e12b82ab0552180c32d4bbb841a2eea3eac5430a821f541e6883a9f6315dc2bd8fb1107d0cae29c8cd30655428630185fd0b6d427e5c983f3191142763fa8e6510e5395600d84df04563762712c4690d8534de19a833720112b8e2108ae29a6b076472a84b28937126c69b482d824220b2258c48503aa183c2118d351c4a12c284dc333066e3eec6845099866a0cdc83f5097891e422284ac09b0761424e19983370136127c1da50918036028a847c2a5040d20b619a8339087610623fdc33706721fec6f3882c8fe71fcc732886c8e9f39943f3455d866e15723a2c7451cca1d3a846c50b0cb1221e30a84ad086a1d1a31ec63d0959220e84688830c32221a846c6130c2a2202637c39b18dd422e3ae8e650ed5422619b833901fd37d66f08df48ed31da4244848510c11da63b4847d0ee1421e00d8333001a0cdc04f83aea10312448404afd886a2bf2704c64d019537962858e08879b155c1e6463b86a63794214863a879b0cd419b80c30799421619c842f0866109444184ef10d9420e27184d109be13643e2508182d6390283fc54b078941f60ee810d03550b5612b82d4a0f71fac73288589f7f170469a860d0dba3efa7fbcdf31d6e06a27f9c2cd1c593da67b48290953b248c49b8935153a24727d1c1dd1cb128ee184866491f7199447d8a3a9f1f07747d14f1985fa23f278bcc1504f230da787c009000e06440bb4f0989de1cd46cd44558c1211543634f07886a298273bceb51cd710ec5ac4e4b9c020aba70ccf891195380628085911d6905862be81609bbf332c0d446b78d6e3422487c469090611ec4874db389260e5a6c5c07f072d32fe28085851d692ef62a58bbc8caf079c32b4c0984f230ea5f2c44909492ebe0d08f0896f301145b4c0f70cdd2a061cd8c0892b7181c30085ba91f3077474c815091e330ec5c183f91849206e03f81cc8f870c2c5404125824a106a3b1c58508351ade05c80b307250d161a283488cc702e482d44ef8242161421e841a899313ec12943d1842a2c6a1abc49f076d0cc60ec8d8a8603131c71f4253823e3d82022c5911f1d009618082531c9639ac70c4003808a13bc198802500da14a426486630d6e000c1e883568113022444d47138a5e113c1ca46e38a2a3a0a36dc0810a6608aa363cf9107c91a7622483e48d331a6413b827f17c51a665c1827316f10cbe2c3832e8d2b109c2d046939b66032a343c2571b3519c62bd842d197d19a62a583590795199647888fb0dfe)))) (q (q (ReplayFast.packedGroup 6 0x7a006c01b001a0c8c3b28329011a20ca194cd371042150485e81631062000c3fd882508e642343c24323801a02347828333066e219c1d8401f803e173c2f3408d82c60cd419c808d0c0e0f74435408d803e1884194401b801a007c849800d03be058c00f81b7000642f441b801b09be1ff44218543103e37640b48e5505a620ec25686ed0daa08ac05b8cb7088220fc1918fb106a61012006c163036e42f441b8335067200345ae844107ba39942bb808d1086207c3a487e7214a1e1a046c01f0006127c04687a4801b00340db87b0802b058c41b833908820c8c643400d82c620dc00a800d075e110462443af8fca421c23283af1e0a058c85e80150666003419a806b164215e44188747106637943c243af866a0ce4090841f0c0e17fc194c4d109b2419a0b1c82d003e06dc19a833902c620fc1918329107642e440f4329803e058c0db83232132211c40f90bd067214247828c76864706dc41e8c9d0a85007e00f8339066e000c4068de710fe0ca41918873079e149c19a90b907990c8e00f855d105a221200fc3370666007c232832908e20eb42a1401f893642f41d784450a4e17141dd860d105a0c8c2e085e1003e1c9c333857b0fd90c8e293800306460d4c1e64323866e0ce4851401f875e20b485e84450a4e17141dd860d036e178439387310d56199c2bd801f107e0acc1648c670f521f7c1919084803f20b419481b7000642f400f800d0aee15ec6cc8803107e095c63387df0226421407e8b8c8b8b0cd463443afa17a18342ae8003106e0cdc19c88070fe6379c43b85c10bc21cb438d8f4b075e1ea224dc49b0aba420a24dc7a9105a0c24194852706660cd419c849b18aa31a463c83cd07e62e341a9810d0ed5126e0db830706121f8c24d875a8abb0cd419c855d1cca12ac220886a8b2b11f45f4455d906e42f4194855d08fa12b4376871b0f4215f47a582bd0f51157685e883706520ce419b8003101a379c43f8467095a1bb438d87d3066a15743fa8e651f2621ca2aec2bf0f2d150e0db8003066e0ce43fe8de71081101e1e781b9880e06e467845278a4e0ca40018333066e0ce42a18c5518f20fbc1f98c83171a16543ff8de70ab916562a18333066a0cdc19c83c7078a072430284630abb42ec2524543865206dc001833706721ff442488431bce11f42508c828a4f150c19983350a4e42647828ef48a4f0ca4001833706721ffc6f3852718f1150e41683cd8652000c19c855d18f10ca600190bd066e0ce4194880110d2379c306885d0b82165442583cd21321f5c4318543197214244124595904a165419b84d109b20cd42e28c5f06ce146c63845c58b2a42f4434860d06720cdc00188011bce21742e08329106e0cd463483bb06ce1bda2cac59506660cd4621882506a620b442c4595888a218441b90bd10d20ce419b80031002379c42e846b095a183437485c10652199c19a83bb18d115e619a83370672110482f88208abb20a41e787fa8a4f213c1e7882d109912b630a84ac836f06dc222c33718e506de0db800306720cdc6f387a4836f06dc84c84450f69111e2be82bd0b3911161c087be811b05a4271801f0622023483e8266836f0ce419b8003036e20246f384451a2631e2222c1b7088e11144294447836e0ce419b80031012379c43d87b907020ccc19b8dfb1065111619a83370672417a0dbc55d0732006c00680a7106e000c0db844716ca036c3d68335066e402419c8795093a069422285cf0bd217fc1ee4445900a11143ff44478a6e0e64001801b001a0cd419b8339101a379c43f855d088a215480480a2888b0cdc1c08c72836f06dc29b87d0836f06dc1cc8333066e19e42f683111f7506de3d2800380060ccc0db8c54875f0b1c3c941b7866e0e6c6394003a17a000c30685c3106e0cd419c8445075e4204223883d1082149c732883f0af638741e786df19121b8434f84b70e3606dc37c8599108e14fc5834527888e20f40018445075e42f441b908110821f9c2be83d3105a20fa223c44509360ebe1d78758888b420c3dc90bd00061ea42e181db1e310f4e11986d30dbd000e00187d0875f000c3e88179066e0ce41d784650ed211e4244885d1c82116c0e085fd09810ebe1d781d30f510ebe18190bd0c1a1ea48388303217a18342e187310bc1000e0019097211211941d7883709c6134426f84d90f520bec6b687c4875f000c8448465067232a484b90bd0ee21d5430a9085106e12b4376871b0eca143c6f785a08007000c0b187b10006058c6bb909a865342f419a833907a506de309833506721f5437c857b0afa1d3c41f416386660cdc24c90b7075d000e3df800302c6420c3d482d3106e365c37486dd065237ac84c81b686530b4c85e8837066a0ce441e8725107e399422287e685a7119c234883c836f42f441b884b0e4a111a0b1d0bd036e0e640b182d306660cdc1d683b108ca42a424f80850f52185c82c8e20836f1ee41998337036e127c1d641b788ce42f43928837066a0ce40db876b1cca1d7422287a8836f20dc3f740038f92000c3df85c7036e220c2ca90bc84670f3c7c641b7910642f441b81b7046634dc194854110961c9423387a9088f1fa4222c2bd17d10ca619487b887a715ec2be907a8653220c2e390bd106e1c9423384ad0dd2199c2be83290a161df2194c8370c7908ce2e390bd0e9a) (q (ReplayFast.packedGroup 6 0x185c15982ab0f95175e3118e048b8b171417d87a68b8b07b40f5801d1b061b4c3fb45c3981604a211acdb11a3a08d2118c23103da07ac00e8d830dbd08c63e0875703aa08c40f48ba088db11b46854231825208c40f681e9008a1eec3d387770416083c30c87cb0856411a118c5fb0f3d05e619787cc803b1ddc32a85d7003a05e43af87cf0bee1e9c3d1861b0c2237242e18e910d4611946ee401d8f9e175c31a85e10caa00741bf85d7025208bc3d387a304921d5c30886631c4617143d986a10a8a02c4118903a8c6b18d43d34655825208bc12345e18f4e00742eb8129045e1f3c3bb87a3048e1ebc17e81e917420e7c1068b5101b62c6a00ec6550bc2175c3d387cf0eae1e8c17e81ed03d204a43bb866d03ee1e7c02287bb045e092400184e5003a134c27084db0c52388c6da87b707ca3dec3de83cf185919b60018129045e139426984e103d2136c5cf82491c463c347bd46558bae04a411781e90f4e1f3c3bb87a30f82184417e8db10d4217dc1238231174118f600984db06c108c668d812903da004c0f484db03ee1e7c02282310cda1ecc1b0873c846307b40f4812903ee1e7c1188e970aee18be08f82b08b8b07b40f483211b620acc2e287908bc3175c0bc875f0f9e178430dc7a70f461f043088dc90b86121431745e18f9e175c0bc875f025208bc3d387a30c2237242e186a30e2a17dc1238e9108ca178230cc12903d207dc197879e8bef04a411782488baf1f3c0f681eb05da05a43ab85d706121e9a2ebc5f70bad17ee0fb87768bef07b40f582ed02d20bbc2df83370f4e1ddc3de8757057611e41f445d78f3e07b40f481eb05de0bb43018f848b8b0aec6bd87f089670b240f681e91af506de0908fd882531ddc2fb87c10bae07a40f587990252153412180ab03b21e9c30e81b71a0212cc58086ef00ba36b20dbc1b70eae11fc3db41b788ca07a40f5854d048618742e281b70f9e0e9623e87b6836f02ac0e481ed09a6006427081eb00163e043d185fb1bb602141d28393036d0e96269800b196a0e922fdc2f705f241f43cd45d78f3204a41228740874b006427083b11b660eda1aacf81062906063108564825317dc3cc8181025217ec3e082f709c2171400c839304a202dc1aa83a5208a069476f85d6874b1e9c6d7839d074a2d8a2fdc1810f5d04a63cc84e10b8a00640c0839309a607a40058251025238ac06d81b7a0ea1eba094c18109c21e642e280190726094409482b3016e0d5430286010bee141c2f48a230bae20e40db8844825307a453c812901b63ab468487ae825317ec0f4875303d204a22fdc1e90a0e085c3a9421b815e39ba0dbc1b7101d060612881810c321e6410d85f70bf61e9c3ab87cf0f8212146d745fb8f3202dc2fd421b85ee18f424a821a8bf7026c0ef84950bf518660c084930f3202dc1aa8001066e181430085eb062a026c0ef85fb82d6377c07041818f3217dc2e281e90caa021406d809b0c7a06042fd882f0c32141c40888190ec2205c7ed88128bf7186c43a85fb0edd186e30d876d08ce1d9a30dc46d08fe216a0c0c7990c7a02dc1aa85f708ca129400081810c331f1c2fb861b1b5e21d437c876e830317dc40c8761102a205c40987e102ba18640c04655803213843cc85c5072e0ec4269800b196918d617e87a28bf711cc42f45f78f321714269801909c217dc2fd86351be2079c05b83550c02363c6dc8465091a18f41cb86e101c202143d386f70ee6222432a88788def186c37b877510fa1be60ae8e208def1d5c32a87bc8dc3036c809463d85ee18f436fc7a70da71d5c17d87a28ca7075c81f463d83da07ac17682ef039218141aa46358f3217dc2fd84d309b6146431a4639891a0e5a31ac5c512e2134c0f4800b196a3bf45908e2b0f0517ee2e284d3003213840f481eb001609142a686291c46090c04f81c5098212341cb8cb5076117de3cc87af0bee17142fd463185fa397a2fdc4e109a63ecc00c8393001641d22fbc4e10b8a00641c98245016e174c8228d770baf1f1c29b87ce8ba7079c0708e351a111716061855706a90f4e2bf83d2866f05d419b45518aa2090a2d9c6171cdd15e600181e30216375c740809101c1157628581b68a87000c5608d3c8a4f097417a44e38c2a3ca226fc00301b62a9226cc2f105da14c467441b783b615040db44d1846e0922050c077014112b62a685108937181c30085b288f735bc571909e87d318443178320879b313c1f483cd06ca2c9a22ec4851a01111600185d30bae3ee21f4cb23079b0db41b98c4287770fd41f48c56875f11cc244847f15d50ce61818a44866f07b40f585d905e90cd606180b9048d0cce231845d0b9a12a20dbc61b0c61000e26884d90006138c26f81b70f89000e00187a8865307dc5cd4003800620dc16a432388f6340216ac61d1eb90b4e21f8e78846715fc119400385a6000c41b84e309a2137c26c8b5d087e1f12169c7a90566000c41b82d505a60bdc3bc87b905820aec3ce87a10b0e0a447f8810d0f4a36543ac42d58f520acc00188370ef21ee43e882c1057611f43ce87a11ada047c16a82fd0f490b4e3d48837207106de4b0800282c71b24708408d8c3e16d200fd0371ce1006e312824c802b161c157400d8586398a001c163036e000c19a83370672006c00687fd1086150c6f382d309460054090841f0bfe) (ReplayFast.packedGroup 6 0x14bc1cb47e1865e1efc28d84f703751f7e68c8326843b0aec0fb821c8fb7286c4f98a091332289c0d989be8f9b1f344d04797888a1822037c06f0f2d1e4e3ed87928fbb26bc469899f1356422c48e47db886a10b45324277972609dc5f647d988020c723ebc7d704fa09bc5bb47d796f609dc5ef47d59682082c5a447d382e21f460b680208f9f16dc2c082668f9b26ac21489a6882b105471847cb80fe0e521b5c36b1f3113b60b584ec8247048c07c42bf83ee0afc66447c9821604143e3c63301c11f160ef814f0e8206940e147c1838a37b23dfc11f03991ef6083810f055519de0f180b70399087610e867719f11eee82b89688f730b2480c47b79ad60ec225fc623091e12fa3dac48916cd1ece0f2812120491ec615582428f5f08dc36d47ad9af61c8c1f147ab9e26061c0e647a9856a20723d3cb95171e0fbc5c2465d93de278c29b89f2825716440958afb16f200843198171039904660e983050cba04623d2c2c708622fa23d1c6df0b6d1e862f78e328f3f1d3c1af479d8db636da3cdc1f715651e660a582908f2f337c0168eaa8f2b135c26785188f2729342158a4a8f1f267c79789aa8f170eac1a54065804e08340324787802e08b23c2c03702251df627c83628ef326a44d5846b135d08d60708250816302c42a282348eef28542358a0c8eeb11f42338a208ee700d4764806a8ee31dc456d8adf08e22b4a3b8c77108fa119c56e477195b211ac568476f88ea296a054c0a91212119c483476d800a3b223b5c4311ae51da61668587065e16ec27d8dd1040a054c65187328ecf0abc15882c904d11d961a48347000a132c1af472f89023402396c48f1b1d101e397869f0e5a1b5420347618c3e338a3afc14516551d762408f8289e70ea479841b182ea176427982f10db606c46f3447594ae296423a8a668eb717347ac47598b0a16da330c1d10cc11d5e005878a8eab002c3bb475188da053a3a6c49502d61d323a7c0571de51b060ba85d91d0a0f8c17845f38dee06a2066c0cd0be61b04323474d83be329a3a5c26919351d2606080208e8f0b247164745862605ac24b907c8e87076447e474183ba071c0d387318122025c236472b82ba33c475e8f708e4f17c42f78fae8e4b145422285d102ed1c662e685e88e2b1a0c390470d8c2e045415e857d1e751bfe0398ff48af304142bc46fd884640e237dc09301c113f627e8ef887ff167c1ff86cf8d9e1c62001c00311f11b8e00186e289db000c27646f980063dea2e8c0030ba11626001858882df000c0b7429b80060a6a37bc0031c351b860018ac08dbf000c74146d380063a62361c0031f711a8e00188648d37000c4134671800640ba336c0031fad153e001854e8cd3000c71e4655800639f231ac0031cfd18ce0018e808c63000c693461b8006375a30cc00319ed184e0018b5e8bf7000c71b44e7800635f2272c0030e5513860018d2c8967000c68a4479800632b2236c00319550cde0018cae8043000c01041fb8006139a005c6550966002c15d87a68307161421e85b6801717ec30980c703061e8c259801905ee04a411784d303d2136c12487a70016186c3ab86210002074c18f86a50d521a84346869f1a3639b469187bb0f66198c3d581fb0b9a18242c287cb0a36143c5da41fb80060dfc27284d309c2136c3de8f7b0b8e37c423687c08307006417b8129061a0c3c19b87570f9e1ef43d381d31b9211e4859815d0d521a8432f869f1a36060c6df8d23005607ea309c4b300320bdc094822f0f360adc12487a700160c543ab833703a61ef418f86130d5112ce0f681e90f3e12cc30c461b8032002c18d45fb8bf604a40fb81ed03d21e7c30ccd7b0f36006417b8129045e0acc16682490f4e1f2c0058617062a1d5c19083370d521ef4309c65f02321eda2fdc12903ee12ce259879e8bef134c26d85188bc300040c0401d803a0ec22ebc6110c611576163855c8ba715f485245c58c2619c20d9c4290365149e0b685268b871874810444b8ade112a28fc0c10cd111de08e8fe28573048c15c43a5861e2cda1a7c0751ca10aae001822f02523672064c1d901910a562968ffe846310a472641f1890e20aa0dfc21903e105e617c86fe8233074c28f41158c2e3eb200ec3b7092a0e5a005c01d00320bdc3e7800b0f4e0e946d7400b8006006427284d309c2136c00587c11c4638e478687af034a0d3c14a401d80320bdc09486551fda172c3d387c10f66076c6d8861d0a8a02c435482350de207dc3cf84b503da07a402287bb0f82139426984e109b610ac0bc4019803a04542fb80190b96195200cc01d022a1384118801907261e5408c81290f5e1ecc3de8e25037d08c632a801d0bee188408a8d0d093e006427085cb01360e5c1d941bf9aee1f0208ac7570462007408a8df1208a06fa14acf7b1a1106fe001801d1be21ebc27284d309c2136c0df85d70f663dec05c85d2837f1ebc0f681eb003a360c3d181290bae1ef423b86c2822b04543a0411983da07ac00e8d830f4504560f681eb003a360c3d185c30bc21e9c2e2823102ba04a40e880ad022a18cc0df82ab0d421a0434d879f1cbe0c7c67a85f3052a353a08ac1ed03d2045408c879f05520acc18f86a90592197c3db851f0f35046608c87bb03ca39aa2f0c231003a188c83b87bc855704a405681ed03d218cc3508e5f063e))) (q (q (ReplayFast.packedGroup 6 0x6445f680e110b623fc7d08eb10d6d321e63a84410f9131d63e4814b0842078c15982450b620b34167831702d2216c47f47c98eaa31e40f187c518ea1f223e2c1e3029e1f143988f0098f3078c06b86351655311e4eb8c4713610e064fe8995126226ec5038381143931ce0f181211d163bc42bc4c71988207e25a0c1e301ae2d02630c1e716422d341eb80e1166a36844374c5f939e2fa44f64c4f93e6273c46d90b313d5048e1eb80e10082048c3194c499c563cdc63049c393e6270c4f589b313d20f4c4f348ff9c5623fa623c98d0366274a610cb21184119fe4c689d503ee19fa620c6250ac2169c3cb4c2d93c627445008f7913f92ef65de8564984334244f14c1d944e276c5128a171376239c2bd8fd498172fa44d889df13c227547a788d8972b026c1eb81c31de22e52603c3d708061b6c17a4b6382e22d8a602c47114392f7e0e58bdf038529de4fb8a0f13aa29dc6b64bed93fa35b44e84aeb9f3a2baa4b9c97312da12144654b9983ce03823e9cb99041e2fe20d7c7d30ff506b600c81ad035e00dc37b4be58af23c7a5efc091012e11e25d6c3e308f52e9e5b3881697430ba4079826a973f17647cd447988f200840e680f305611f2e0b787ca8503006403380690c6a0a6c14081ac97370a3c72d826a920312144804b138136070c80c4a9b90f2070c6c2468f9626086460e467f9cda1a4434786d90cfe08cc6918a9a95c3026c1eb885894ef36c424086a514ee2b8436a8de2972b078c6aa814f0af22fc25b1cb6300412b4e54a903915a52e4e18e831b15b7095c422490f8dfe32ea485c0a915b62b4c239890a8153243c0544b8f8a1e0afa5bcc00516d21d3a5bbc4211a2e0f6a338c671038521f6102800516d23262093c005024e2da41548ef110f90d8e0f383d714f60d8a5b4cf4507ad2d9e37f83d696cb0e1c3314b638dee05b418d40b183ee02c25b0c54d12d52d7e59387be8dbf1b7c3cb4b5d80763c4a06ec0dd01aa1fd465b8f0290c3067c430831c922f119c48b41038bfe040a5a6c03d1ebe3a421ecc03309e20f625a0c1331cb10f6610783d8966f00fc3194861850e2182593c0670c6a2c2e3e9831a96033b5c6e84afb872e11441db4af580fe05bc1cb4aeb845601f43fd487f90fe1a8a406c5130c4a1c246e5880d00263f4a56fc09915bd0e6e5d3839b17592b7e049846c95bb0c7418d828310d52b661b0835b1f7a2b461d4866287172b041c586e38dc616da560c46d0042039c0a847eb8c2e1faa559c85f0c1107ee0fd858b1c163f32552ca5917d228fa541c5310c11138e67c868509c521ce4aa903912d914d64aa82d512d9029e312803b0512067c85085b7208a029c29a86e28f3733a42988ea910e600ec525438187021e6a522ca451699299e0f5812f01ce00fc0e6805b14cb01f40104a5792f640e44ab4a4b85b234ac1464a45873e3082511c4a30e3212a2510c2030402132c75d4a0d823626a61de828c928b3f1c7a6490989ee164a483c1fd004123f631085e891f318cc72c48c19c160a3a45ac571051522ce4d68f07149122b613e8b8c911309dc21b837316150ab62c582ac817f07140e580bf02aa054401b806a910f01f479c4885876e123448942099ad2381c104486f863a21bc18d488380fa08b2440c6c7083d21fe01d815290fb21d418e487b8a261e5c270831a90f30264049869a90ef0fdc5ca420989f60822336c10f0cd91bfe01d86fe90eb095c18d453580ee14d2439c0751ec63aa241bcb69199d107627c841c81b3034c06c80350c6a024441b464599aa1912229c2e308a63c3a437c28305e903be07787e890d717647ab486990a23f4a433d003014d0d8e3a7836290cb3e446ab48638292050c0d4486185ea0c6a42fc0570786073242ec74f06c1216e64c820090b3077c0d448558c060b7415848538afa3f522f2c5e30bc9214630182dd0559213e18d8001062921363a7835c90970f6c4aa89731c3225b2424c22f0252063404b88248597161c165808c908f187c7e9484585923662421cd61040d1d0e15286088beb0fec3d3458d9c2616340fd44c583b21d0c2fa84c490832d8457a4047918622b446088b3008e22d2130c26105ea17641ef482f89aa20ba41fc0f11aad17962f28608907b0b7c0c6831a907712a45f283b087ef0fe41fb8c5a86df2c3c609836f1809162e2c7858b03f520e6117812904420b7c41bc46d039911860b78460906708b426e826a906314bc304482f89ba164a416c1dd1bbd20ae705894c90530b7c18a48278b5216bc304482588da19da410c1c503961ef40a64415803212cc404405780ae105240fc079018920660ee81a686cf308c61a8367184d205658d88151869205e098813d039920561b78c26902732f468444d99012180c046422780ea1364113481180e6027a407c503211d0cce19984a2901b073423c82089013187c2f448079f4208b20cdc19b031e0732402c1dd196d200e6138b1b06d2308a400c6df09c11ffe6a8879f02d23ef23fec1450266400a3fdc135028e0732051d00301451fde07580208feb037406a81cc8fe707240e580f88fe312cc2f347ef8ba21f8a3f6c9451336267c15e89ac8c27391427545758aea184a3c9c79313591fae2be82be8fd3382c13347259aa60cbc27b851a80270044009800f0a261c923f3c4590fc51f962b08fdc8fc7) (ReplayFast.packedGroup 6 0x3f9414e86250ac21d5420185a50f2e0c6c0ef8113021a1bf4386c14d0e62070a37ec75501ae01a4375cb270ff5100e14e81130eaa100c2bfc52707173a741c5452788ee078c6aa81530386024c336438b88ee078c312875501b6035c034838b076108764e78925131e27b410e89b28807044c14e80a70c4a078c0c1856108063ac429384a90de5029e2b0824501b61e6c05381528a4f27444fe89f90dfa27da201c30d021a28340a8429d82260a5631290350ac9048e2c88440823338944e84113853a048c201829502321584089831505a2164420041138232141c08982950876100c21082b3048a0b240b084068233044c14a843b0806052c0f18421053a048c31082b3048a1bac2b285491dbe11943c7811910fa23fa14ac4030226050c09b814b08420a7409182b30afe0c5416885cf052a141c69e857705422f9c4cf89ad201e234a158c9cf13e2403c46d4295862a173c0f18621048a159439d81030a920a545f08527088239ec396887d07c233b41588fc71ee61fd46108345189104663ad81190f6a3cbc4ea88d91b1a27622bfc4030246000416486eb1d8e24242bf85e51d2115fe20184410225101e4ed8995126226ec51281f70e19100e089814b08420a7409182b3048a3f9416782cd0b6216a418a840109fe23fa089ce8d053a048c15987550afe101c18a82d10b9e100c08985071a7a15dc2c88ba908ca124c3a6878f0f6a1c3c4ed900f11cd1c3e79789d50e1e23623a6c74d0f6a1f2408cc9db11ce287408c8a0e8f9310c42158a0a8f6b277c4758a130232287a3a6c9a7135a109c4d24113823e1d5418a85cf03c6188412285650e760a54293874d029e044c64b85c181c22cdc1db41138926325c0898007007e3f22201c75502460a742bf840705a2047c18a85cf03c63a3431082b3048a1ed469e8f110b220a847d0851b09d613a42f3846518be2fb420185c1079a1ffc6034403823e1d5406d80d71c0219a4201873d071d1ed63aa8123053a15fc20382d1023e0c540f18e8d0c420acc12285650e76040c2a482950e9a053c43e8b6711fe1e7c309474d81ae25ac4a244078eaa048c14e857f03c61884000828905921bac3a684070eb61ed43e2814f15be070a3e2c0db1ecd1ed67d08ec703c618842f185e51e22242428d81211d1613a406d80d70762362c0e644078e9a1d54091829d0afe1bac159800105120b247d0826d03c63a3431085dd048a1ed45d48ce70b9a101c27581211d1610747a347b588ca178c7d08ec703c61d543048f111212146c0908e8b09d2036c06b8669071e0e046848f8313a11d363aa8123053a15fc37582891f42078c331873d19f61d3467385cd0f6a2d941db80db01321d423dac1e31a0e0e54692807f02663baa3a6c75502460a742bf86eb0e7a33ec33180b9056600041448fa103c63a3431084650bc61d345b283a91a4a19543da80f108f6283c79789d48f6b1e740788ae28f3b279c5098435141d1d367718ab28dd71784091457f859e31c418a4407871e2e2463d8aad18d90a7609182b30eaa0c4c20382d1023e31e414e8143193610847f685cb03be18841228dc307ae0384232849f092e3bc40598bed0722342475885650ff223fa203c29d087a0b342d881231fda172c12284071fa20602203c143029610840ef82b307d2101c6e1854581aa0634196440788ca125c130838087d3273c79689ec853b1d5463c87c5031215e40978ef0824715fc09b875502460c6c14e831d05920b3c0f182450dd63a44314843b08ca1d34253879d0f921f6c1f487f501320b8c5b18eff18c61c2463043e982460c6c18e82cf05921bac314857f08761f6c748846503c604dc3a68755053a129c3ce8421056609141eb80e1016608ac43785bf10c60fa450d8a09133228ac4df89e1126e15140fb86171c850fa61f489d713be27544ec857b080e1ed24e1cd5d1425218e47683e911b11f6e26a84dd0b2633ca3e4c9f313e2236c4f489e71f7e27aa3cece9115a229ea3a6c24515ba36447fc822b1f421592375c57f0842048c18e82c9059e0c6c15982450d6e302c2328e670f3a2b7235bca2713b626ec4738853144917060f186630e7a34947758b7906c205d426a8d068aff078c0918bf10eaa0a7418e82cf1d1a3a2c12282c909d60acc0b08c1c853b078c06b8069164e2caa091c2b3048a048c711829d0f9210840a581430e9a2b84232857f144e276c50e85c107d115fe79789df0dd6278214ec09b03c60acc3aa82cd059e0c5c0b48b41172a3a540708421028610f443187db01561d342328c5f04c2276c4ca89311376285c5038a1d0c2207dc2bf85c11b4909867978c468247078c122829d1d223a343148fe5087636d46b381a3032210840a581371a4a3bc41ae86b705a20c5c3aa824502460d1c7588349068a132c267800910fa31d2091c0e101660104319825d02460f7c1308ff91f211ade164830d10b6270c35b8b21068e0d241a284cf001231d66ab8c488d6f3b1c7d089090bb634f22ecc16113da276c4ca8931137628940fb850f0e19058616a89b1139e277c491816113190a7663a87c9028604dc0a5842103c60acc1228c870d6e0c5c16881691cb2164477887f5016606a425085d91a7a23fc14e808b05e91ade3e48c75028604dc0a5842105660b240f186b71b86326e0c687f48d6f078c1228465034a)) (q (ReplayFast.packedGroup 6 0x1a94350871b1a36079c13082930a0e3ca42d0891f0aee354a149c1130072097c49a82611246005448e82c30c2e0c843508d1b03ce0a4c48f81031aa50a4e49182c30c2e0c84352871b088d09862108e8d126210d4492425f802a00e448e89231fca24c46d886a11a36079c197891f056a249416a8201885e24aa0ffc62512b615920f3c24507b2246a0bfce8d1261015606d8ead0aa900e600a81130eaa091402a803903c6079c54d817f040207fc070420183c6035404c8f1283cf078c0898055007209140f3811f1c0e35545d381ff816a372c53c41e7822601541f4803980aa00e400a81130eaa091406f80db01ae3a746e9806700d23b1c0ff87ed03ce1f1423282011be2127c1308315024206bc78981508403044c06f80d7048a374c76381ff0fda01a40338755063a0e347118cb704c107fe3df8f731af5079e3f6836e80ab00540898755048a078c0f3821103fe015454d811f0402060430387f902fe366464c884f04be3dca100c31d062e0a4c2bc41ff8422078c3aa82450a4e21f408f8e070996135426b85490b1e07fc2bc82ad0fb22efa0f3c1130402035c0f18755048a047c0f385110301080600a8039022609143f68e9b0ea50156122820109fe01540c0831d062e0a4e0b48ef0844b0d5418e4039802a044c122829d0a2600e40f1822510fa29e2112c5150ac218943aa8a9b02fe0c7443d85a51752355408d88f5038505fe0f1809b034604142e04039853a0054089817f0ac21d5401c86e1198a0e2a0bfc29d0226005475682451ba60cbc034806701ae037c28985150ac218943aa80390dc220042708cc509ba16145d48ac1002e1fa414b8d5717ce039623d89a4807309146e9832f00d2019c06b80df0a2a15843128755164e0c5c3fd81cd088a1b7c56080ef044a3c5200ac1130eaa00e414980e50226005401c850703c624d449186170eaa0ae42018407057a247c08f87b91c0e231407d810f020e074c319832501c21efc354808502b205fa203c61706421a9438d85a1022a15dc79f891e8807078c2108e8d16ed0f660fa85f11a461cf449442b9926a248c3aa824501be036c06b8dd307b20af448f82b90afe34241d8892687b309146e980d701b6037c3aa8555124e1f141d88613124624d430b83210d4a1c6c283891f0806108479440e58072044c3aa80e505273a747588ea31535039620380e5042a2cca072c40707b20e6400a80391d8e09b40898755048a156c35b82930ce2078c54d810f050e041c3198ccf0c8a356c5e280e519b61c143398ed08d6f101c01c811307d309141f4440787b200e40898755048a037c06d80d71ba60ec42038613857215fe3df807f0ca9101e00a8407095f208c4ef82bb1379101e00a803907b21f1406d83b100d2019c12280d702261d542018421035e176473d8e230635100e23280df1d8e1d547468261024205440838ed50caa10645b28f2684c30914283805d043a41bc275873d04c2101a1ecc03902261d5412281e307b20fa408f8e071aaa043c0838633174d0fa63848a7887b3078c00a80391f42141c0898755048a036c06b8dd300ce01a41ec8d7b0f7e354c14386350f9615dc3a38d090842274450088dd058e403a1ecc06900ce09146e980d701b6078c7d0875506de29b468487cb0ff632dc74684eb1a3d0dbe2aa8991065226d2072cbc317ba2ffc0728cda814f17c472540398072029c01c85e10eaa037c06b81e780d22d7a053c5e10206047c3dc8b92807300540898755048a029c21081e700720dbc2f081e316262a6c18d80fb021e041c65a8633102e132c070815902ea080c0428b4d0422313c35b892b095e23121b7c113002a029c0f38039084209145108211124624d4492891f08060af45a68a7b0eca0dba01cc75501ae00e41f441e7802a044c3aa824507b2184c0f381e30bc22c4c18d8a9b021e041c10886330be2216c0708b2102ea021462741e7822600541ec8613048a15fc0f385268c27248c49a8925123e0af477b457f87b2029c2108113048a100c0f185278422080442d800516d1100e498892714e612042418937062623121f4c5e10dd50f66053813500d2019c06b80df0eaa07340d78b270c6a213c0c0438d8dee2c2a053c01502261d54053838d0a4e17847468755048a037c06b8e9b00722c9c65b8834871b029c74680150226091471a8a2103f70844093c931124624d4492909d123d029e00a81130eaa029c29382451d36035c06f85e107323a343aa855b08ee01a45938cb709d62b045b285bd06d6251c60c8b9d07b23002053c5e1014d03760008564814f3a3400a811301ba152c09381e308ee345c80584eb014d049e2a585490c0e3a3478e8613014d0376746801502261d5409381e308ee35546a081531a2e070c33684eb014e40b406e412781ae037c746801502261d5423b8069164e2b0465b8ccb002e13ac05385bd06a23ad4331838d09ae0f9c23d8a76814f3a341b5894707d100560898755048a189414e85610a2a144c0538fd30b0e07ec3708fcd10f614bc14381df002a3a747034015a12a077c2c38755080621f400a812717bd100e6e8832e814f0a742b081130eaa100c37080a7198a1d542bf40a788060a743aa86e10ac2044c66287550dc217e4189830f0ac2189474680a7131211dc0f180d700d22b0400b83bd051a04b433484a28807) (ReplayFast.packedGroup 6 0x29c05880f3126a03dc28381e304c2249406f89311d1a10ec495892d02fa0af448f8e0703c23a8c401417d8af6185c19086850d29044e3b5892a81ef004c0798935014e00540f18261124a037c4988e8d08762b2c07b881481e7004c4928fe51262080406fc0132072248a058c01312460acc05885070ac2158c07989350c2e100c35286a10e36346c0f381e3124a037c2d081150aee15ec48f81bb125a047c3df8eeb016a35447bc8f41126103ce0588013002a16c44928e8d1262080461d40b1802602c449a81e30566029c00a89251596205406f8c3301e624c421d80f7969a0f5c0ab884c81e7004c561892281bf108421a817e81630b3c16680131fca24c4491891d123e1ea435286d5014e0054492881506a208046198de3087a24b2053c0131246005412280c701b6029c05880df126a3a747d08261057224741618b450aaa2fd457586411781037e0588013124a248c00a8fe50a2a144c4988db103b61aa43788415125624dc2178df68163004c0538923002a1d5405889350c2e2fcc16182bd123a247c26f811f118a074c19286a11a36079c08182ae8163029c06b80db01be004c491801505023f94462893103fe10846c9892a814f036c06f8013124600543aa814b027e019c0348e8d0536249449888c512a236c435486f10162004c491814b1d1a24c46d886a50d1a09140538dd305661d5419782cf0b4e310448f891d07b224840db898b1259029e06d80df0026248c00a8755029604fc03380691d1a0a6c4928931118a25446d886a90de2029c058c935086a13d45c0817d16a5029e00989231d1a24c430e8925048a246c1b7873d036e24a4118892c80270054122801301ee029c0f180b1071612bc1b18e07023e17c46e58d55000a02d475180e1174e200c1cc87ab04da08543598b188163044c053c0f7002600543aa824501be035c0338069016215842b18dd31d3a0e2c2578981023e1efc6bd80a701e60a740a081af05223bb2058c06901ee004c00a8245071612bc08f8981014e0d9c58080b081ef004c00a8755048a189407b8561043a078c1c583630e12372c10485871b3600140078011016a1e5c776810d10190d8e10a83628717004c00a8bf286c7082c57f421d81ee3a74122805d01ee141c7f280131ba61454392821d01ae036c2898561002a1d545f9838b0e7a0a741b18cc50ff60ec403f87ee8717004c07b906f197e10f41744363960a0d665a883a318450ba631285b685631fbc7e940f781ee044e00a8013017103de3128013002a0914058896b0ac902e605c8217042a2c7a05ccbf904322c32058c7d3042e082c5d2401380260acc00a824501720e2c223801307163e842b185610a0e078c05c82b3002a1d54058811f0592044c2108143080e03dc748843b08ca07841748d3d037616fc3fa81a70562200c7588df1091a218c28883591ed6267a1acc4030d4a1c6c2cf42e98542162c27488030d3226820f0ce9109f20d8c174885c81ef047c0f084410b22011420f8d3d0ae603dc38342b193e20ac42bd89e883c3047c2b1856103c613e428d84410b2201140f08d3d0e9e13fa174c18f15b1044e08f81e31d1a305c2758e4703c21074775879e8163004c168838b0ac2141c05c8015048a0d642108143026e02c469e85bf05d21cf4089843b0a02200c12282b300260e2c28381131d2211947588df11c46123443185110a4e275c33f89b08a4f074c7a99015137114464ef8a1f1456270c395450193e2273c4c789b30fd627a2174cec703c613e428d828f09fe00443a782e904d513fe0f18d510cc63494775902d08b235e41748bd281633e8476380150eaa091427b85930822162421d873d09d2200c0584359802a078c3aa82451d1a305c27581211d16043c08386330f3a0384801802118c60d640588433085e28921c5c0b900260acc00a824509fe07d42f8873d102a0e2a27fc0b9002a10e2223c1f50be235fc39e84e910060e2a203caf7041a2dca201c61706410fa60878107004104ae3ee89ac8173004c05c812b0e7a052c7d08e9d01ae036c06f82b30eaa3a340998669039a362c68483b1185904ae0a580b900260914027906f1d3a374c06f80150eaa3a3403483e902560b421f4c13f11e2374c164879d136e2e8a05cc14b01710e2e4f889cf131e279430b8d231a3a0c8205cc0b9002600541228e8d0716391c2758c3287173a6c54640b982963a3412285f101ae037c00980150eaa2a3c2758133196e19a405c8f1d09ae14046a282ad81e20f9205cc66300fe195407a81031a8902664fe903913a1004e00a8245059a3f9400985b102960fa2009cfe5059a00543aa82450716100c2b080130e7a0d5405840139a56144c0f1809906b60d7c7fd879f1d1603840c380128133349481686630172144c28a82cf03c634ac1568e9501323c4c3a84403802a09141f4c4390be21cf440a80b087173f941668015048a01741c585070b4e08741ec8e9d05390f6628a80d703c63c9c80286630ac2189407884548717091474d801515190dbe3128bbc86db05b432a4355963630cc1b68c268163273c4c789b313da02c44f242ad8ba214bc37c83951a0e15bc00781c30ec60d8214ecc33184e0d9461142939a3a348a12fc99f135e3e244694113895e176201cc4211a2e13aa00ac113002a00e4491891d04be24d430b82c30642))))) (q (q (q (ReplayFast.packedGroup 6 0x2702045c2450026005404580a713b6277c30a816103c2267c162898d05ee26c40fb82610cfa1bb469189d30b96236417f8ee9138206c44ec42618afa1c6c2ce42598c2a35d43b541e1933e078c17b875513c23c8c18588d902d20784104c1e3023e1efc77887f501ae2f920f0c9df133e0b144c689b105a2216c1944161802a029c04589db00260bdc122816113c2188400081e10502082408f82c908821644667872304b234f2104c1e10a0e00540b089e113b6029c4ef8615011609144c689b1041207dc38f87170de2346c1308d2311b2172c4e942818a0e277c30a87550402236413086ed0e36082416484771b963b6c6a942618c2a35cc4ea425984b217c42e68880843b047c26f87b883c300540b085e113c1058600a80a70116004c12281e113b608740b0811f05921ee446c844106062f544e04161895e058210ec2f70eaa035c033806909be06bc75988d883c300544ed80a713be1854045801305ee1d54122820111b2075439b86ed0e36273c28781e113ae082416482d68413277c2578f29136107864ef850f1d1d029e00982f70eaa07841b7801513b6273c3128245131a029c21e89d7043a06cc1a989b110ae0cbc36581f50d06348a053c01513b6029c4e78625048a26343b490511362274c0fb81b31a46275c34081b70d920d4442b41e1802a276c04580a7133e189400982f70eaa091479189d503c2158422287971fa6161410489d683c300543aa801305ee276c04580a7133e278418588d913aa3c8c0b481e3048a0a040f0843d13ae0824166832f1c0e1efc64c80b30c3508264cf898d136206c443689d90d221b6411941e180260bdc00a89db0116029c4cf89e10616236431282811e4605a412281e30ed2216c0be40a780260bdc3aa80a713c20dbc1c040a78eaa273c00982f7014e23640ea82cf0c4a09144c6860f0606270410485610a2611143cb8cc50b0a11dc0f0420980261d5417b80a711b2183c4e781d50c4a09144c68209087a275c118821d8e76274a104c755139e004c17b80a711b207541678625048a263423b85bb0b0a160c0f0c9d706c208c40f0408b802a276c4ea842f139d005600980150716022c201821d0412173c16a89ab05f22722104c2f711f9022e1c5808b0ac2141c00a81e300260bdc3aa82451f42087410485cb021a137c65d84af05aa265451289bb083a281a104c2f7084a082425782c71396097612b8fca84132fa423283628117005400982f7043a0e2c20a840304c2005420a8403071608740f1801305ee091412e8209023e26ac17c89c91bb205a472c8ef10166035c0458e2a884b27b44c388e7144a10040e982c70c2e143c2bb8b6e883b07dc08a87151a4509861048260882b178410e438b802a0e263ce838913da10cc5124389885e10c44f8421d802a004c0bf821d0712077c14981db058e0c9c352871b01be143c2cf4389802a004c122838b0712100e16082c713590e2e00a81e300260bdc3aa84df021a1d0465d84af05aa289c17e89c902d20a563fa8e5a843b0054009821d03be0a4c21a80de852723ac1848a2a84ab0bec12a421d8842004c17b8755082a08060f184df021a1d040a7401580260bdc3aa801506de00542b080130eaa08740ef80b1052613fc0f182cf088e0aec5f482011cce10f40908d1701ae19a2149c0df0c4a10a421781110b0a1e5c477421d802a1584312801305ee1d54122838b014e0e241608293135e161c17e87971339029e26f841c802b00541598294802b004c00a82f7014e0e04130820908060874201830511c2101e21788da8807100c4d04381859e136200ac0a700260bdc3aa8281083a005412e82cd052909762e5801305ee091412e820905270b0415d899a84bb0bdc4d582f91392352c0d88380802b1d5400982f70502107405385cb03c609142108fab002a0acc1608d170f990056210825d08060be400a8a0f139210940b48c73142d00562178cf91a3a005212ec9ed131e26cc4f28cf903ee0a4a053c62500261d54122825d03be037c20380b1014e10f410082bb088e13fe4d784f58612234a223c44711da26fc17d8d9b04ae2732223c30905fa235c34388d48403076c10040a7814e0acc15d85bb0b0e3df2053c1df03b618741c48be919f20b3c35485bb0de2161405344078026077c3128421085204442c285bb059e101a12ec1e305ee0a041c5841d07120acc16082bb135e266c17e8d9b1c0e047c4ce825d021623e220ec2cf021a1d0480c438985ee10745138a15135e2fa47cf8f2308ca0e243ba441d860e26ac2ca89a487170bdc210838b082b101c1ec428183c6036c06b8280880f100c1838a27085e2852201c9ab085e26921ecc9f3060e26821c5c4df021a41aa1b7c6e111f90d9e2e788fc86c70bdc2f6432585aa289215cc3510e7908265f484650c420822157c8e311a23f8446a42619356087618288e684132cd42f542018c3a33e45f486a90de2029a0f3c1f50be2348c0f0c73d13a5077e7ca8a2683770bf44e4411191c60c2450d41098376070c1eb80e1034e3bc40598109022200820ddc091012e063c23687f481bb18a406e417f8c2e1844515417d95d208645dd40f783be026c07040f39d0e026c1eb40df93e60c2446d40b1860e0c1447640a788ca0bdc73386c111de35cc6fb88ec802b264c50289b71a45004e00a80131246) (q (ReplayFast.packedGroup 6 0x88c123463184763fe2309c92b118a3f6c49445f58c6e3d847aa45eb898e10663378637082e10642818f608bc3189412845d99eee09a22e5c2ef05e208843e845c1875e11f448b43078d162a62124c2f9060e2a12123c249048d0ce619c83368b7f35242f7444f876e0ec422787e28b432a4c2858a90884f0074213459f910a0ec22cec5650e7629c21f6cc8d07da2e5a2a8c2ab0aa1083e640820f176507c60f889108b2b2edc1078c848b1f27546808a0e8b1b091c6e682508493004c12444e59eee13922c5ca1513aa0c24470458980c617ba2c2ca650399160e0ce8191039914060b78462857306640c681cc84ef2ee415c87a681bb037413b441d883a14022bfc92513e2142c4f745798a4e0e3a2a7ca4d05aa28f22a4c9ad0a9224ec2858a4e8a93143c4a1452f8a4e0e52295c52b0a5e34ac1df44ff89fe3172293c52b106114665308be91481112e22580f88a233f4c421448389061b6a018c03300611076287841d154d140620e895c89ff2e5c1fd8c9289eb037c4e742579c7e0d8a109c2570425137e3898608893b135426684dd0f6d122e26a84cd0a31120e71f8cbc888f0a4443a828c83c314c472881e1045910be23f847d120900c60168031167d109e41d83b686530ca41db43ef87de3222212c54f07951076286850912bd1056312879687ff047c3b3400d884e0032195c3a306550a6e00c829a87fb077436943f7812221221f8c0190e810f6605986fa80ab15c402a41d583aa1cda1ebc11f0f710e7e311872c873715c45d0432b8a520caa1c5c4830cb10e0607a8fea84033f0c31841b183620804488427f84fe2df21b2c29313bd0d8e1cc881286730fd443b433798b20fdc5c243298c720ec2185c2c91aa50c0e4568c1485af2bec1d842c5935a04ac4d5843513410afe15f82c50586100c4be42c592ae0b1454b42bf927a100c51f42b987e217d462b42af80b2354214acbfd07423042122c87f1a2e091409442818c4a1b8a130c0190c65097e00b8171187d097631285b4843b24ec465896d19fe2552104c21d041109163c887830ef61e240d9878c846708341cd421d929e0c2417d89528413233c46388c88403121c2458ae6837f30e458e81bf185107de2f687190945079e19c8a3483c30b9c147417982f21f0a037c39f00dd06c62558e5d0361077e19b840b00b506c60af847d08fe24320b1c307126d04262c68608816302c408441618dc234aa08cc803022702c44d784f5133d04467918700816302c47db89e08213097c4d540fd84a6078c64c8677040903de0ef89da81e727b416a89ce81bb2e1c1b28436814f0a34187826a81170b1420189de80ab0b74132401580fe0e42009c01305ee0054491808b00aa24dc05388c505f60d9c49040a785ee1d5410e8209123a05a47ef408b802a248c009891f00aa24dc310808b12623a447468fe50e5a1274210843b126a24ac49788c5125a185c15e81d304663fa4193408b802a004c4918055126e247c17b808b118a0bec49085cf101224d415e861d19f21aa4378811281170054009892300aa24dc48f824512360bdc2e589290116247417c82b5124233e46a581b10d52249c0b1892e81171d5408684df04021d143a08d5f084224bc1598be908ca11a4079892680ab078c17b8755060e0c2417e891d118a248408681690e820a5200ac01305ee1d5412280151d223a343148fe508ca108421d8055131a273c4ef89d513ae143c04580a711b203dc4f0872d13b20f3c06e899f058a03f41ff40dd802a3a3402a89d5139e03dc4f08df113a20cf421d89d70c521cb44ec83cf1fca1084122898d13be143c045825b01ba0f7c7588c4c81ef01543aa801305ee00547488e8d0c523f942108245131a275421d89d7139e277c287808b014e23642bd830b0c1a0c0c4cf859913820b2438b865b1a36079a045c9df0af612bc4d881f7057e39b4306869113c21b64396823313b1015600a8e8d0876108474884651fca18a400982f70eaa022c05380f70e5a37c402a84030212044430b850f02320c140e98bd9134d046647088e311ca23741e7833d0b3e1b3c1fe41118f6a26b2084c8db060a268202ac01501ee37c4314872d0eaa004c17b8e911d1a022c053843b1fca091412d80dd07be3ac47d0825d20aa23bc02a82c713950156164811f03c60424825855500aa243c3fa410991c6239446e83cf067a2ffa07bc75500260bdc00a8e911d1a022c053843b08423f940bf82930222037c163857b0a1e168438f87210db21aac19381b503a63cd420482b911bd029e1048109031e0f5a045c0151d1a10ec2108fe50c52004c17b8755048a12bc0538fed01160f6416880f70e1229e4084c1e301b6019c0348141053503de12280151fca3a34210843b095e18a46da80f70a1e0b44609408b802a091400986291d1a3f94210843b095e022c053c0a70e5a03dc30b810903a60c9c35286d50e36046428781151372168208cc9e7136627a411989ea8213234446a88db11c615f45c740f7932e284c50c89bd143e07dc4798232814f05fc149811101be15ec28785a10e2e1c8434486ab055e074c193408b802a3a440f1801305ee1d5426f8108802b004c17b8245002a276c0538161133e078404580f711b20bfc1b389c081ef1884122898d00260bdc3aa85cb041234344e981c90c6a05a44ec80f70232) (ReplayFast.packedGroup 6 0x1a44135408b868614f201ccbc50a5229e40934027812a022c009803902aa03f482784410e461fb401389e3140227f456189d081fb022c12c803902aa02542b080fd08821c8c2c287550532147c5b5866c85330d8c4f18a0113fa274484e89b484b302540458013014a00e412c904f021604c4051425982a6328c08687ed181d03f6045904e812b022c2b1856100720964827810d0216041404a83b7076205540d1849f0262110439187ed17e6044472c87e905561b6c848409580261d54827810d0732156c04a81a110fe0eb422085db0e461fb453c8b0f01fa2f1212cc299011600e40aa84410e461fb428382588533022c2b082990d2e16120aac1551a82345c607811f0d160f344a3469787621d5404086db0a6608e400f904f088219b440b851f05ad176e34482390db50a6604585610532161612382c59042090a14cc013198e413a093c5550532176a071c0091e5502c65bf8c2301c630c2045c1dd038a158400f82471d8e108409e82430b0a022c18a831d0d2e0b842008ce71af6242423287ed081a15a45f38518811716140ee80b10fda354c30188fd058a022c54e40b1803e108405888fd0c06354c09340b181622fca2c2c561038a091c121801f027a3e842c282f70dc6007c2108f691a920ec468480988dc73da47704585827a0a42093ca79024d016e3de8107021e016c2c28242813b027404a846c8da704c4367d0030d5d1b060758eec811302244f146b786c2217400781768d4b2cd439d8eff16411a5602f8d048d23242416e8d3c87a7247c49b8921125624bc1e9892c8d1b1894343c0130b19058e48e816312450af617382bc8d0b18943aa84151dd9198e45a80a0852b14a414a45f595063b822edcaf1168e2d0c01485108aa3226416a88a28a2314a476244f180f60e5219fccd3067d11de491903912610cae5e38c03162e0cac5a5425994f224d4498892b04b22312053c0a705210c8e0e4805a824b09ac7578124852b3b0c0f941ff9f220f7a050c28b1d7e0a42013c399004e15540d08294804f009c050855481fb14a40f7402795022ff200fc027003e054c07e8eb6803f091c0ff801f02020942122c0110cc5009e122801f04a2195c3428d41003e07943df802701bf12bc5814027848a07fc128868502a635043aa801f1ce60c8c8298ef7175e17f401388610afe273c06f8bf881fb1a143aa801f01fa0c8a215c50d145107fe3aa81fe87b735ac7068d4887b320e418b4323a0c62e6412842bd8a62176a122d063003d08d60d080a483ff091c6a0801f03ca1a140e6811d0f7e3e1c0ff8243004e2d6411a41ff8c023342095c247020318a46e640fd83c60f6201fc03f1e2502fe49882d51245020e4a58959056a24fa00fc0bf0b72007c07e82511aaa047c0908931126a24cc491891f125a0af42158f7e808720e418a40278d0a054c344807503c621fa00fc0bf008641440a9801f021a07743aa810b0d4635046518043048a03f401380830645007e02180bf20a2004c07e810105ee24c449a888f1246249421a801e8203040405f80fd1a8224c423b88c48203010c05f90510255010e28880bf03fd009e0a9810d01fa1a146a0880507b6328c05f8651048e1fb41178b1118322e7401384f100860402288c2470a9a1a140958243045e3ebc2884541926224d44918925086a40e2288c245017e03f40938931126a248c4928e471f522b0c4208f37179e0b0c697447780262cd42c682f30c4224846fa89368717152c009902d0d5d091605f85b902a61d5407e824519460774086887f012a0c8e3f689271262248c191892a848b004c0a986af00ee1a1434480bf01fa35040818b35048e16342a686210486218417982090e4e391440a83db12da25544b98d6c817f02fc12282511aaa04840f186870d0a3504335868b07950916288868503c603842888d5502a609141a5c19f00321cc2122c51108ee3554090877d03c61a1c7d580bf0a0e03f4122809306960f344b2896d12de232c4b185410715108e4bd8979084625da288c251017f1a1c2b080bf065e14440fe8246817f054c07e86850d0e15442b080130bea02fc31b83cb1262247c496888f124a18ec49445f58a2617d405f45518ac2004c3aa85150c4a0a0434485310a66154475081831fa634241e4896312f22524449897b0c7625d2344c1eb007601d423687288d0f147434280fd0ac204ac12382431afe13a4344868d098e1a1a346c5610ac620dc2c8866f1c8e115439346899afe13a431b8687879a2492095c67302551a160e28cd88257054c07e86891946354c3918d7b0c060f6c607868711fa3024342865b02551a2607e8931126a248c492891f086a0af460740fd8d1216e412386891a8229e40fa84fb1ae203f412982510a2a1444002805903fa3d543468cb507991a364e789ed136627a415d8f430dc9144631290a10a2102fe05f80130cd6196205fc24704a202fc2b082428d1713e442e46898712303c10a8b388d0f0a1c34b44038806022c4cf43d987b221fa342c931118a24dc49081d59bc20752341c61f0a221962309c9310c2624ca340c3cb0182372a33fc19f014919f62ab80c3048519ce11b82468ce30eb403b87e28aa33a841d8422384461542328c2370ca1198e0078177193119661238251016e090a32ac3f916f9191603b83ac8c83304c10c8b0e8c73))) (q (q (ReplayFast.packedGroup 6 0x4c2158c848c2729e4309472d8d2226944d588d31b26267a395cb210c822492390c6410e2d1566009851c890b15647ee441d80fa0b7c0bb84850635077e03e81eb05be20a418d81770cda124c0ef841c8dbf01fc1c9468f8dbe1a3a258c937125624c4462892d096224ba22cc45907291c5e495892912622314499842b1fb51c56391832f0881196616082b7136115d613b85748003004c00086588e1f283c81c89d482e3078c0e68d9102e201fc25283b50cf231f207ec5e501fa1292079c94701e501be00980c700dd05b6117812902d90b8e18e831505c6179a384c07d1eee0b94419470783c61402382c23f0e850ee603e82e5077217622bac67915a5107e82485748213042420f42ff85fe18d223ccfe708f10fae1f58c3486830d0429a45d583ce3a941e645a3a0aa356427a45a18c8221ca2bfc0d70ff502061e38081065510ae382857f0b4610aa2afc315048e0db417fc22f02510056228801485b7270417f88d882db05b41684265898e090c33e8be082db0c5416f816d02e20b6c4838e02844b16e463f83030f25010e1238043044906ae7d18265035605942ec82c904d50996141818d0f7e099222dc05906b62f8426a822d0db510767428d49045a175422d434186820b5420e450b8a12157a280c70701c1107620e85a08683142c28083408a17143c2858ac48e0f02dc1234705926a168c492406f8d3215240374701926a24c421a847686db05c41b6406f985e01bc5ab45018a1a2b1a231c167194220bc297432388c60c8c280430799de0a84839424984920c1a37ec5630a4d12d630784b488d724bc498846b126d075650188dd138a07544fe40f98eaa008407c809e8df7267c5f489aa8df322a45f488b08ddb248c48f88c5126e214c49a44758cfa091a234cc7d0131100e2348402819302bc06444698ede11d42348a688dd705043cc46e3947e3e0c52c46418c82085410b8b308dbf085410b8b3a8db7090c3f987b081f31bdc07c45c18a2a170219cc421067114b60f28e76848314b412046b380fe1f9a0f6c1ed0fed1a9609f8a6683bf00140ef463f82822e9a2e0c6250dbd14ee01d87aa890b124c3b0421f82ea2e7a0d8c53b0b8206c2047c485141d01b6036808f0c7e087a34bc6310c11098e075826287df1acc5fe42639e660fbc13145899cc22e6a161c2c30c110f7e2c4867c849b030c126406580ca151a078c57307be0f94022823d01e11a467e7899e848309047ce434195da0b54553427f94b628fc17e8a3684f309e413f8bfa84fb0d0462a427984fa09e45c14127824e2fea337cf7704c5199651d8c3a878f0f241e3855306c11986026901e818317bc2f880c08017002c3c14195832a062439f462f81ea00822edcabb0a162af22cfc297034d0816122820489bf07f416844a7896e137a22bc4a7157d0dde0a1828e843b077430d875083e308744b140a98152115c0f840c1878e0f1406087f883cf3c940f3837106ee2c8a0f3cc5306e62cc20bcc1e70cca23ec0bc41e791f6079c33240bd817a1d221bacc8518aa0dd459945859eee0ef22b8c62f05a1153e0cb814e8a73403461b44b38d32153a032c06516e9121e2438c3c87df15c472b43eb84322c6a1ddc3bb07d50be675c8aa305f22a1a1ddc3bb07de31620f8c0a903e2242a253c46b156d121e61d83f5184911c6277866f05a111be090841b021317fc08443eb991e316c1f58c8a88af242c23784871229100e23a8a6a83632464238891482bf06c40af43d38d6631521b1c94d04ce046c0a7427384e630f21a1c0f508ad09ce1398bee8213180c3038108867f3ddc133432b9c7e18dc33e42e78ae60a3a14cd023186d0256201809482ab0cfc29c40278532009c312801f087a1a940aa42c38a620b9c3c383bc8533009c00f85150b4a10f42108513065e1d542b085431a7a10542e88a7907a509c62b0841484b30aac12341fb8882007a0b9c40d0881009e0098027020616346a9862903f505561088924824f2e0c1388be2823301e440b4095924624d4161891c80b712cc2f4403988fe236a006c9a3140222744fc89d1001a27da013c0390ac6009c6dd805b012a3b6460a8517057d03ee5448aa911722abc555800d148d025602d802703ca381c3f68c1480b715842c280270ac636ec07d848f192a079466880950262158401c875500c6091c02d85ef02e503f618d828710d503ee2b08027192a07942b18cd11b76025401c810d094e16147d08da1102e01f40ba822c812b381c0a6811b012900e601385631b76123473d8e23192a004c01c80fb01fa1ccc7528127063a0462093c8db13e627ac4d0889b0cc227c207ec561004e32540aa80390b0a0ec40f28259024d00e601c802703ca3254703814d023603f20aac0271c46158c66881e500261b4c0138c950026388c071803903ca381c07ec0950fd900e607e80271c4632542ad803902aa1ccc75282991eea0caa14cc3b10b3e38fc36d415581fa00e41d8802703ca15840aa858504b3043c36d8d490f7a20e20aac0fd004e079464a85610b0a049e1d8859f0db6352471f90110d1500e61d880270ac636ec24681e5192a15842ad8d690f821a2c1e59049122615a401c40fd804e388c2b18cd103ca004c3698e07004e32542b18dbb091a004c71180e307c215842b480950fd22f9c4d240958ac61584148828d1c16) (ReplayFast.packedGroup 6 0x19dc1b680b7007204fc03480670162078c049836b1c7e0d3426684cf15ea176418a8be70d2201ba049c22f025204cc33b836d016e02c401f85ef1a920d0c23882648073279c058803b00ce01a409f80930266091c33b822f02520b241b680ff016e078c0b780c7056611ec1a684cf0072414c18d8d3909ca0a3a063c13303c603f482484d70ad63d1a049c0930162195c1598038812700ec09982470cee08bc094836d00d202dc058816d20aa279c099813f03c6004c478834d099e03f42ec8c3b0d3215241f6403f9e3a132c2de8f1d12e2135426b80fd08dd00ee058801f0162078c00982b3007e0b3c1648501012600ec6f98da9075612f42f682470bde031c38b8e2b0c6e0e2459640c783be13d41f5403b812600640f1803f0a02021416482cf04da0acc058801303ce05f4097803b020e0a1480188670c6607340ac80c720a639cc7e0848d09ea17f4232817701d2134417740c7848e02c40f38013018e077c71584d10c6e0cac10f8737037e121c0ad8381083105f605881e7012600640f1803f0a020b3c15980131d16053c6ea8d4315be08440ad853507d605f482a84f509a229d2049c1e3007e140416782b30162004c1448e8b029e3754123822f02522b7c6f981e70422056c1a08c90807f02c40f182cb003207c4383803d1be6024c01f41f18162079c38381e305821c1c1658019056602c40f1814f1a86046c08f8adf05a2195c0f883eb0b46044c2e482b6859702c40f185010596079c01e8df318d6024c269803f8ea2035401f42cb83c6140418a831d0b9e0b0415bc0b120a6078c159814f1a86047c168861f1dde0ada160c0d516b90ade71581de855b048407e876281cb3a2c444883f01c900e64f68b250072279a145ce8b1baa20fc23d89e6842302c40f18e8b0026279c23d9049097e1972104c4fd06c107865458d011571077e80e8b1480ff01fc22c8608835f370416082b714dd02c605880d703be10f4058806900ce004c3aa87fb035e078474e848b20de02c43aa80db03be10fc03480670842091c71f8af504210786058806900ce1d540d787fb03be10fc0a0814b03c20822108c3b11a1211a2104c1410296108437582790e5907860348067071a187c0f1855f109e0a34165858483bf004c215851d1909005600a8d0882eb259c47b85da81ff16fc19540fd83c619a415640b982ea11fc23e88ec816302e407e80b10026134453c892481fb02e4058801309a23db46c040e9887225544658ecf12dd02c638380b901aa078c05881310c3203a43398c6281d3078c38380b901aa02c440b80e700ea00ec100814301d21c8c3848b5d0c7e077c14540e98e0e03540f180b90162039c03a803b04022d7440b863f028603a41978709083a0a2a074c70701aa078c05c80b101ce01d401d820116ba205c0a18559088203f406a80750c6203a441e8acb1dee0844104865b01bd03a66d48c6b0792132c1ad40b18e0e02e403a863103d603540f180e901fe053443c811b023a04841728b2100c215642d285ab198a21942fa834f03c2173c1818a79022602c2172c121023a046c03a84c71e06104c02b84b10f420f7c26b8d491aae3a1467784a70882187c25440ff8e0e02e403a863101aa0cb417580e900263db4590839f0876104407f862b05ca182207fc0e90e0e004c7b68b21073e102c20880b900ea18c406a832d05d6189c0f1846d0886107c65d870906ee0b7c2f28d4901fe05da258c07519d238cc26a835e88db03a438380131eda2c841cf8411017201d431880d5065a078c2368cbb0e120ddc16f85e51c5111b6074870700263db4590839f082202e403a863101aa0cb4175862703c6107e1dc8570873f1c1c05c80750c62035419682eb01d2004c7b68b2103c6110407e883d1596044c65d8709051d0bae2d485af104e0b9617585f481fb389c1cf8fbd00c6107a074c707017201d431881eb01aa36a401e8c6b0e420f2423684cb099a0cb47708ce901d2221c17582e50b96209c1478c6305a215c42c8835a8173004c05c843f0a3a03f220fc3c706b90e6e4a3828d07c615a44f340fd817210fc39840b983c61c1c06a80b91ea2107c0a184b1087a2d742d281310076091c4338817200608bc1328e3f025219b46318d7103fa33141cd86b3051603f41d644b18ab202e220fc1e3083e053408e8e070172141c0098f87048e19f4309441f81720b8e0098f6c843f2a2c55c8abd15761574558420183d201640104175944e122447340b98e0e078c0ba8201048e02e408f8e071b360cbc0fe82e28173080420f82470e0e10f406a826502ea10840f185a1026214ec08384d9017213d407b8b211b523a8482684cf0142087c2588e670d1d16861328d690e421cac5908d4d20aa1682395c721002608bc1328129164221e432e47219be631ac2698878840305d438380d503c6004c8278441007604c429d81070c7e205c801872b0e4616445ea820100b205dc81987208e5705d4210872b0c821bb2395c41f0e0e05d40f1904f0262035429d80010c6e1cac82685ec817302e440a8924883f05d417b84210c8211da171d003007607b20bac70701aa078c0a181370e6210f416682cf048e1fd4132817505c60a644d042e39642205482685ed022505d611781290b5e16a41718ffd063a0c5482685e50bc605d47b7841e8e6f13d46c190548e63)) (q (ReplayFast.packedGroup 6 0xaec16a40e99b36037442385cf0b9a238446b88e50ae6119c6c484ef11c5039646c8001111623b408985d715b6235a06ec0dd11d6236c0728435085a239c81388e281cb0394474854d11a2152c46f80131116037447588db0232239c81388e30af60d4c43886c50d961b543278409036a03a439c411981ca23a42a588df0026222c06e88eb11b618540748bda81cb037447588db0a7e181c70787110de21b24000888b01ca37a477288e306a239147a084211756239a06ec0dd12c2239a08ac8db01d3017c46240dd8956037423280e90c0a17e2074c0b911c10376000888b11b614fc07488e901ba190a074c0e90c3a2362074c0011116152c46f80af0a9a23440ec88db0a7e181c1188f0b11c60d447d240e591be155c46880ad01d2039447340e98aae23442a588e90a7e181c81388db11c610b470785090cf61c2c0fa871b0b8a0acc6a988d5022a2362072c8df0a9623a429f81d915fa236a06ec50d11890246048860881b3394434b40d7988a0e7462840d5874231ba069ccb1019502de1438cb2816b042c08281eb00421bdc08c40b380020942058c009002201aa04dc2a50405025e29888828127127c2f640918a6208aa040c8e72072236203ec29f07720732037c32513bd01a67e782db0d21019e207883e80ab382c15e860880873acc4f0403f93a23e0c4fe40398eb61f8c2f340018072078c01f8097000204340ad400180aa00e401f8091012e010c000801901b21a6a000c03f0072063400080d30ff5000601c803f00aa00040488097002617dc34d4055807e000401c81e300261afc0338069027e04141a58ceb0a76006402a406980ce010e01c803f0122025c0f18043003203643a8406785c60002021c039016200fe000803903c6004c2fb87950e0e019c31a807d0086020466581cd0f7e046c01f8e5b1f1500fe01c87070002004c2fb863500ce01f40218081199620640f187bf1a061e5465b883f20de20b474e80690a3a258419f80930cd611ec121806f007e037424f825714a5020601c81e3039602cc30d8150808700e400980010bee1c1c31a80690a3a078c09f81330d7e0b3440c8859039a19dc7758633090a3c9c69581b7008501f601c8013000217dc38386350afd01ce0c48cc080ab00e405980b50c36375201fc3d9048d00ee6d78a3e8017108c52b40018002036c000806900ce00e40f1800b025a041407281ad0312035c665400b8016000403480670072078c01d8e5b01ae091c11781290c6a20943fd87bf196e005c04085b9007e29f41a6403b8002078c01c800b00760d3471a84d318ce18d406b87fb196e089201dc00101ae019c0f1803900d20a6c005801300aa054408f81210b72091c3f6822f02522b040408f0306d600ea02ac00100d2019c01c81350ff6160c31a84ed04ee1d5a005c001026600e40f180d7048e0bfc0e64001807201cc086800120320154589800b0efe070a000c01300e600e408683d70e0e025c04d80911be6078c05b815900fa04dc06a819b0fea05ac31b828f05ce1c2413b800101d102de0f18073007204341eb82cf0e0e026c6f98091012e004c590807d00321d4421080f31aee197203ec03901621c1a039c03903c602dc03980550216041403e815680ab00e46af815300aa136c2094073816e00e40f1816f02160414097807302af055c4b887c682df05bc00c81e300721c1c04b80b70122056409b80d50fea3e8c0cd816502d61bdc0b8843d059a0f84123866f01fe116a0b8c039012e02440b28201013637cc00982990a9213fc715893e82df078c01c8707012e02dc048854502b102de01c81e30e0e025c04d8df3164202dc005815b820a01f2005c00b00a902de01c87070122026c04b80b7020a0d2c37f8ceb02863bc400c821c816f02dc09b842105661c1c01c809b1be62c840f1815b02de10fc16680d51f4619bc259416f82b6006401c8707026e025c3fa86f718c605b626f824682b700e42a2870682b31d44745863c81fb10cc4d640e5834609840cb40e18d321bea05bc03903c6053c1f881c301630fdc123407d869601ce29d8ceb04c1015601c81e30e19010e02a844a8073091c05b81e301c201a403380b1045e04a4021813f1582332c0398f1304da01f401c80130a3a1e54156906f1c7e122c57a836d025a195c74e866b21421a0c18d81711a120a741e94043848e00e407080b1016e08bc09480130a3a1e54156906f03c620fc74e806900ce3fcc68180e5158205440e380171fe619ac23d8243044209ac146806f0086271c14e40e58072038405880130a3a078c7f98247016e08bc0948795055a20fc74e81330d7e19dc19f847b06da0c5434c89a481c3091c1178129016e00e405881e30026038400f87950a3a1afc7d5836316ba053c56f8eb101ca0a2a074c9f7142214dc50a4093a0de1e5441f851d1d3a0cfc335847b0f7601bc06e8a5f146628b453081b314b901be3eb8a48807302c401c85b90e6100fe2de836b073500ee0a8812100762eb44f3403b983e15240ba8c1b0caa10da01cc03b0162078c09f8133007201bc1648247045e02dc33b812906da03fc01f836b069a132c26684cf1ac6220c1219029109e0a3a037c039007604cc0588247045e02dc33b812906da01bc166809306d60d3426584cd1ac6126c063c883048501be01d80db0076091c11781290266) (ReplayFast.packedGroup 6 0x37477680b11c0d034604d82cd0b0e06d406885b70c3e055a0dac09b059a161c0da81579726006c18b40d1865e026c08f8d9b059a161c00085ab01a203ac06e8229047e092a06ec8690d8103462d5832f1ae2026c6cd858700023f4c16e8317062a3bb42f281dd02ad026e068809b0f020cba068c587059a02cc312809b15b6096c169832f0eaa04342da85b71b3e14543618ea3084206cc27386e70a4e182405d8a450ba212941da81d48137366c14382f70b0e2b6c12d82d3023e0cbc16680010eaa094431282e904ba150c3618d9f0306091c210831b0a4e01442638e3f07c60f5c2c182b91d3a026c2ba40bb8102010e12a8042812f077415b88c10b1101f621f84a080ab04e42fd400d848e08e40f58001027604bc12881cd001a34ac6208096801b00041288563048e08e409d812f04be08dc0a1813f00c201541688045017601f472c854f1a920ecc33c800c817733ec124407d85a201140a1906302760acc3f08fa109d202ec1b3811300fa212c2758c1680fb1ccc2ea406185120884030813b05a201cc41487be80c30a2406e80b280ab03ac14280d100fa16b411d8061058634ac3608055053e215211dc23b048d01562d682851a561b042e7828501d6034441586c1060e015203ec28501d6034409d807d050a0b4203ec29f00fa18b46d082390482158c1df42298ac21a1205dc22d0452220c05d8cc2856f079465d42b187f22e3204dc6250a2614540008ccd0e4a047c2568d2901360ec2156ce3f048d0a962a58e3f0d01026e28a82b081230e9c81e406180c208dc007809b01210a761b38806853710042fa4089800202220f8c50f03e10906120809085333524145c637048e03141958ffa84eb075c2be81f084e300044c183811ac909be0e9856684d70cdc19c83fb191d09960a581450985098e26b825b040d09861d58f30819f11cc067425f80021a220fbc62320ed034630381f680a3014406842578652109a124c13b0d4908c61708a4a80b7006402d422b849209fa05cc93d115628c42e98a58811f020405c808f1429027e011809f15dd00ee3bc803a844b13a46bf42118dfa14aa0fcccc51a56007a0e5c0352079054e1378bea82a3072465083c6829f131c33e8ecd04c903be23e84810ce9031612882470a9a090a04ec775180a289a03cc1dd02a2054c04e90b0807700ec52c401b83ba00040b4821100f207e400d814f1f46054439f85a701661d5420a854b0a9a3334062401b83f2084403c87550036054c62080b28037084411281f900f2072c0ee8ff302d200040998d03214219ac11582f50486006c077422b842204cc33581f900021d5412886390b81089603c830d059e0a4204ec0010eaa00d404e8f20844308e412341f98002094410881f880f304140858079025e039612c8fa280f3042c082821102d207740008755044a003c11580e500f20cbc2c38dd3003616ea03cc1690456332c11081dd04220414085822500e2327c0008755001e039403c8dd9021a428412f8f150ada006c2db422b8422007a03cc1dd02d20844082810b044a088403a8079105a007a112c7550bf61a8a110c10d020a08440b48755034608ac1128231035e06840d1810b021a04140b481dd0eaa0aac110859f0d4508c60b4826305d908ae0858105042205a40ee80010eaa0cbc65187bf19320aac05e881f1ba6351c72b42258c4a08943e782f0844b11146a3421f84ba094210ec16903ba0c3483e83a91cb508463aa80b30c4a1a1c101c5a504e1080618883668137180c2ff8d61013507de2ff82a10fd107c630b82c716dd07a630f81f683c7185421a805f17a107860d081b283bf18946e641c7838a373a0e1d06309d506fe28e8d7f004d06f61648d62837300044c141b789d2146a0d9c13d036503e602681e9006a036c09f8133028a1ff407c862f039906d62c3808c8367000436941af8002092a035c00100d506b601a8f49199a1ab46b2419f833e05f609d812f0d9d05d61688e650e6a01120b8c5ff0ae105be13a8b7c82b7065c2f64083835e020a0acc547041a2dd20abc7550012004476585f2823722544d0805f123904666ab83ba822b078422b8ab8818f07240b480c681cb04b41fe40dd8eaa169c0b08415062d033e0ae8d868103238404088e7022a238404088e7023223a446d862901ca037421980cf11be046c46e90631b7610ec24688e311ca15ec1a983cf080a1b5c2b286bd0a0e0dea08dc8e10102239c08c88e911b60cf41cc80cf11be10cc07290630876238c1a983790d721b448158345164616f462140cf8236033c46e411b91c20204473811911d207945ac843b11c615ec3148dbb08ca236c21980dd1c76389c47288ed079e18342b285070b321c7c36c869f0371033e470808111ce046447481e516b210ec471857b11b610cc46c80dd01ca238408c88e90102239c31488db02360cf40f28b590876238c000888b03ae0e0c06788d1037a38fc1a88f3d06f1046e19e86490d762c1c1be41198ab602ca08ac96111d503a6285865281cb000408a888a8103101c46c808111aa000444581d901d223b425a86f50d561b9446240818002222c0ec80e911da12d437a86ab09560464475858701ca020208cc8d90002222c0ec80e911da12d437a86ab0b362312074c8d9023223142e182d50dd20b1c36e80e911d5046646288d511b2)))) (q (q (q (ReplayFast.packedGroup 6 0x8605e802110360f2203bc8b10df210a44574057802606b400984f3012201dc6d5811d00ae158c0f389e680af004c04880771b5613cc08e837f05ee021402b81e70e76026a02bc077002636ac2798091031a0474803837f05ee02142b0801f048e033408a8ba900ad0456820824700ee0364121814f05160a8c20d82b901c61152066ce3f079a026e55888bb019a2a2a02bc01f0566024403b8dab09e60474820805705721b346a88385013607540e9811500be2cba0c6c01300ee3b2c052876d0b3a06340cc8561003e091c1088603101e08ec38e839310be120a108c2470422036422a83930cfa17ac71f42279d12206a0f6c9dd002622620c9c9ff002622720c3c9f313da11744e740e780121b1a00cc019198e01d40c3819303da0084113823901cd0a1e61a821717e509ee1b284f5086a03da135c4f908163a9c1ad80111aae133c2b78ec720d23312134c5b10449097e27c841284bb19f47fd425b84f62e3212acbe7051a26b2127c0111f0d03360eb80af019a376a126ccc5012d03d607a8fa68497182416e8eec848b09b43a5409d813a1ddc5074091807a0242120d069078908ce12282068417082c5db4117822e336a06dc0db0359088613b8221023908ae3e08ea3004d0886753840b002221942d5844083df13640dfc75506dd06be3708cc4835724e45f4894083530704857407180e2332a069c0d3066103f607e88b282e718242e8852e81af05cc30440d581aa035a0d1c441100a12920c7c1771ac9059e03a8e5282cb3b6c47e83670616198a0a8c2a70a06081c00883bc8263127c66e412f825e04b4098801e829b249c4fb8a0113a21e944fe412b825e0ff204ac0950256006c32c8923056a247a095c91d133e025415d801b1335047619c833704d602345c840fb8002228a074c0e91592240c2448ab881d310bc4808abe816b04bc09d853a815b001439940a3887612ea04bcf110a35012e025804919ad019e2e989da80cb05040df405386c20f0c65b402585f2290451c82fd14c50016059812b18ce088421f80051c723c343148025016a35dc0ee80011d623e841c7805300ca052c09a818f1f46160c6848291057e08ac5fd4065844210fc7d0856118ce3ac4314800100ca03140138137065a3e8c4414065844210fc6338eb1016a07743aa84fb04a607342c1819b029a05940b38097008205b401040539e1a319c110843f000a18a40128fa1071e10ec2b081ff1aee3ac42ad80b5000202ac123823d0472019403387c1056605644f3805300be0902029c0531179019e0a587731a1227dc50089d1058e15a2032c43f1f420e3c21d8421000224ac03287731a12249a032c00100ce2244136806480cf151c5eb8c550a520cf40f7405384662ca2012c54b20fe1cec1e58fa109e10016110843b1aee07740028491096e0094029868b10ba154c821822118ce077421d8005096e35dc24884c7004a0f7c0d740538442001421d84c70922319c0ee8d77096e00941ef843f000207240298ee308c60f0426687e11d81014e0ee8221000a12dc21d8d770922319c263802507be072482d81ae808f181438983c8804b21341ad8eff02d234ea002c2210876319c0ee8047004a1d947fb8349068e07240b3816b000a13341ca83c6808f02d4110843b18ce07740008067026a013c75a85bd09aa05440d480350145009671c80b5044210ec63381dd056600940d48f8f0de60724824827701d1009611081370566077426086010bfe182c21d84c7016a10fc6bb8c670002021407d80110e9e014c0b4816b031a412408e83c907be328426e81ab07fe09dc1478025008e264c0568248823b088407d8053087607743a7818d026e13042ff84c7016a10fc1ad84d703560a3c2b840fb844210ec633835d06c213540a8822108760d7409b81dd1c72000412681cc81d310ec21f800101d1019e0ee84c10bfa02d4110843b18ce05343e08d69023a104c7808f0309aa135c1e3806708be341a05acd7718ce043475b80b50316061c0b481890de608ac61b40b598ce088475b810b020a0504086843b087e35dc0ee80010eaa205c05e824b0922068c0d0884d049e095430d80b500f6395c68480fb0456200a12ac84d001e0e44684901b01f5093e110814304960684082810b0eaa205c05e8c671d6e10fc21d810d028212441ea80011a1203ec15f8f748497000411081050216205c1558e39049d09260eb8e148483227c50a90ab13a908ee6958fa0831f00d40c78d6484430004831825081d32b3c5548a9515ae2b5445e842d01d100965208aa3153e2a8453f802514dd087e3ca858105d107c60eb81f083d718242e6857883ab230c45f88b708ba22320e9c8cd12fe256422e8984836b02040e981d1113106c63f1800f002e0d7c44041578ea6082c10b8bb481bb18a42468dba81a3013c69f409b836239a41d78c2b15c902361fd8b8c8037026c1668587011a1d5404d801b06de02ca04dc2cd0b0e000410f809b003603440888f09065e366c1668587000203742d584c702ae09446b882290a2a1b040048279134232d44014157816209a47768b610f290376166858700020ba412840d1859a161c000821f065e161c00087551ae21054128401b81a2047c19782cd0b0e037400d88511726211c6b881b481bb026c08f8d9b059a000418b83150c3e127c0ee85f90c0a) (ReplayFast.packedGroup 6 0x347c4fb40458ac21d540b086210bc6025c27485e509ee3e840b6813f051203b41e684710276312c771868a80731d540b0862102de2ea4758811d02b60a242b84023800e3ac40a580070ac21d540b08fa102da188401180390e323b6c1b380451006050c0308d0918fa001407a8818808b00e41b386210e32008c003814b0ac21d540b08fa10286052402284a31032031c123404589f235dc097816b1d4900e6011814b000e15843aa816102da18842f28143007207dc7d0812f03fe242416482a117ce011468480619dc613c41964045927a05644fb40398046050c0a585610eaa05842f280410bc6001c01c8313025a0a0c12384a3088204dc1648411081a03fc1918cbd0db500e62b080130eaa05842f2814308ca052c21082b305a216441508be7154a06ac34a80768047001c3108dbb02861bcc2b08023044227da011c14b2035001e2b080070089002639a8570800f1d540b0862109d2025c2e6860319f63a7473d839902da156c2ee8da71d46001c00480230d8e0f7420b811900a617941d980391baa1092029c6650a7a33940f940458ac2004c3aa81610c420edc1d8849f092601ec1c380450162052c363805320ca046463f4053802605140a580b109f241bc0298471025a05da022ce7b076e0ec400985610eaa0584249807b070e0ab40b884650ac2004c3aa816109f241047d082b30c42141c062829d045a221c17b80d900c20c3c16c80530aee0b4444481cf008a26b403b80fd1ea63d6c52141718ac2004c3aa816109f24104220825f0a3e10440a181490802010423c829880f73e841cb8d8b001e01ec6668d51065a0f32099c1230bc904b61878366816f16442634075999a04cc0968037027202dc0278271055201d20b6c4d709ba133c4008ec682d7004435b411d823a1bcc4fb415b850a1b0209ac2b118fd01be006806e8227013c104406980d2173c089405b8eaa1a3430f85430a2614542d285a700b6002c00f40a39c7e131c0518e2f0a3904be0f2843b1d1503a60748b2480a71d3c029412b93aa284c163892a824f158422281f8802b005437941158be20a92086c7fd1ca5042e4cf89ad13562b0c4d04105801a41e2072c00d0d5d02d609a812680e701cc040893108ca248c6d78d0105f60bdc78d80951242124c10981e901bd01ce49584a5126211944918daf1246020417b830505f6247449085cf101224d42188be90566037c1238e9f046e0e92037c00102f9016e02d81a50fe1019e16482cf056600140008073017e01bc03380b5114622942718896816b0b5451282751375019e44c89b100ce277a039c2cf00e50276330863706d501ce002838880df02fc287806e801b0414085812f01ca04bc0ee81050216003412c81cc801b05ac0c4818b00e6003408680050222025404e8bf680e704bc082810b03ba091c15581cd032e06242f6400d821a041408580010eaa091c12882ab02561534661807302da031408a800d02e23732039c1050216091c1558073025e056c09781dd020a042c12382ab1cb2043400d8e49198605ac0cb80b500e608bc002811102e6194404e8b5504e634bc5e44173821a0414085824705560004128854d0bc203140068dcc81eb03d41ee416f97521002098c1311ca505a6310829a82bf02bc0ec81e282a317fc0a84153821a087209ac25b02dd01fe293807e802f001c00b411583920452099c75507d1046621081c280e704ec039411583820ee2066c7e9054e092a05ec217171502b663b82171819028675a84c7004d01f6756801e80eb3b742c940559baa0312025c135028e08e43fd8e5911061334298824c802f005c03a87b080773d440134019806a059c6e2804b003100963aa80b1199a0152005c625000202c4012843d0a2a1f9443287550406144c75a85b10016333474e803b054a0cbc1de8303051a012648e820b182900ee28985150b4a34f42e88543087a10fc3f7844f1a1201f43b88277159a3192012c00b000233340588e9d0a2a144c3aa80250566169c16787e5188234f42a1822912c200ec34c80490b4e189415680a120de115427740498ba21fbc2278d09080609fc371403b8a2614540008755004a169c69e85d112c20b3c05882290a8631043f281330016333474e862505ee0c6402481731a122f9c01d40a1866a416a024c3b7089e0cd42c140258002002c0e3801b1a060314000801b0a2a1f940588625004a1fa44b0800b1d3a1d542db87a30eb232fc299849d048234243eb8a4714a2296452a88ab0c7628c2012c5150fca000400d80490016071c0588625004a08c44d4402580020092024c049001606a474e85150a2618943f283db1a1209e414883b113450126000800b038e009600d8d030189002e00085150c4a1d5401b813f02821e8c10f8025001601ac026832f0162028411182468017000474e80b1199a04fc0a08139006e260c035873f025a3d5402680bd0a2a1d5431287a3004a043410f800b12c212a408c815f1905002e17b826d0a420ba42ee8ba9061e05dc25f84511a12002c6de87d4804b04fc0a0821f05d2000405e8e9d006e01ac026832f0092260c0968f5502721cfc0588733052e02b40b481951c2e04641228a6114c629040418a53004a1d7205ec001027e00dc03580bd009a01240a08755050214cc06240bd9d3a0ec204dc153182900b6019802d16b5)) (q (ReplayFast.packedGroup 6 0x12641d483e50e4e0f741e64015800e004c00480110d9a372c31080a509f6081c6bf84e90ac234a417b8015054a17bc1c583a900ae028c21082210e1d00563ad8faf079a005433885e6802b126409940118c42001c6bf84e90ac23e8427d8013002239ec1db83b10eb61ebc00a85e5002e3ebc1cb800f199a081c09183cc802f045415280b70655005600386211afe13a42b083b10f5e0edc232875b1cf63b1c27d80130eaa17a476d83670712005400b82a5070e0cac26380590062106434e80ed106e1e0433282b30df500c61c480310566021c164814301c100c6667803107d21b02018c78104f2025437d40178762113c03d81b1199a07ea00acdcb022a003c2274011802207340e780170bda188438c8edb0bd2001c6bf84e90ac20024008801500720a9401881eb1a1100e66bf84e91d8e07d40098507098e18dc7d78047199a00e41ac80690f0203b420c843b144500e644e8a01124e274463e805f07a2185c3ef4017800e18846bf84e90ac2002412380170c1217942e686f300623ebc05180a9029900c600982a5113a27d4500892713a2017c05782c70b65005e00380091afe13a42b086210022005418a824705ee180c0a88ba9002e1c142c8828d1f6a079404c88171a3d005e6bf84e91d8e3e8427d8d031f0e18dc07f8593079a003c20684b907260cca00ac6210b9e100409683670ce60bd4153824f0199004631080071afe13a42b08fa10012004c0e0801508020d9c0b782df0aee3b8c00b8d090022130c44e8a01124e274421081f0802b070431080071afe13a42b08ec71f42002427d80131106005c7d780150dbe00440408a2f138a22744fa892703a208cc10289fb13ee03c402f87391cca171c32389f90dba033a00bc115054a17bc19584c70b2201fa008c015010222744fa8a01124e27f40e880af03c5002600384fb0026016c6bb8fa11afe014427484c9001207740e6801106ae3284060889d13ea2804493815f13f900461cc8ca11a11002615c819b0bd9001e00480130022052c00385610eaa06bc7d08621048e005c07280250062038c0529001013e1d6c3638441007610440b480388077004c05283990ab63994168826d025a3b8414a8bcc8063004c00380090ac21d540d78fa10022009410080671dc200e40ba8440804b35dc73d80a48023001c00980250076001a004c561000e00c401d8621008a18240188007002600242f6834f033e0152004c621008a18242e68401006200447638fa1000e1e2c2f283cd09f200248368c4a8013351400480ed061600fa022c031000e004c27b8ba91db61e2c0d28057079a091c36685ef1aa100fe092828e807313e4009824704ba0312018c0070026009666681ad026217b2008c0070026009400881ad037d009628a87e480231d5437081f8800f1d542b080070dc2002c0fc40078ac2004400380130eaa05b43108fa10062132c2748027199a02c401f804520c600940248ca90b9a18242f3846500a606a419980390725014e05880750f0901261ca8d0913ee11ec59e83ba804b001c018804520c61584009875502da13a401380b10c420f943d685cd0bce11340128303014e03f463f40458026001c01884e9004e02c42b08621008a1b1c2e681f701ad0116003803109d2009c0a085610eaa05b40088fa1007e0114379827713ed0116003803109d2009c210856100261d540b680111f4200fc66685e50aee0114096822d048e1c7468489d1113a28040f88926808b158400885e5000e00c427480270282004c3aa816d1f4200fc666804503ee0e5468482bf0ad227da022c007006213a401381410ac21d540b680111f4200fc28383030aee004c4d680950aaa22ac7ad8a58807f004c01380b1199a188473d875b076e0ec423285e507ca0e5c4b4803700721c5405382670fae012201cc1c708f60f2c70080a704ce1f5c04188b30a3100c600380110c42025c01885e3076e0ecc2e78d491d3a15841158243048d00c60088621012e178c2e685cf0c06158400380130eaa05b40188eb1004e1bcc03280b11b76354c2e480a7060602e412a403180fa004c013811d199a02c401b8139001a063a008c0070ac2188400981bf0e3217a476d8367002239ec04980310072009c1d88ccd1a9211d422740399d3a007a018cfa10eaa1104090803109d233ec6d380e7021100c6009802707623334058844f02ee115482e87fb09f24102008c1bf1f423b6c31085e90e32001c009801108423ac40138ccd016205041ca8d531a12172405a828f127a28c445589ad147e008e2be81f0802306fc7d083671db6188438c800700261d542b0816d1d62009c66680b1048a0e546a9906302ca342449e8a31115629642e989ac800f001c75880130eaa15840b080070046188400887191db600e47d0855b0bba00c401f8d0900a6280421989f6807f018c27880c4807315843aa81611f4205b409f80ed079a13e46a28c4b156a1752008c023000e15843aa81610c4200e42f285e3012e13a40088497007e04fc144873305a216442ea403f891e15843aa81610c42178c04b84e9007e11ec4fb83891a3d00fe24785610eaa058431085e3012e13a423284491a120bdc159803e802315843aa81610c42001c01180390bc6025c27485e502da0114008859105a2418c8304011802601841f3801101621752030c47b0232) (ReplayFast.packedGroup 6 0x4c2ad82f7001e315401980110432085c01184f3005e00b400a820f00762cbc71f80c31a4203e2017c9db11461a4c190402d8742156c01689df03da278426289d4805b004c2ad881d20721aa435083710c9a055406585250a4622942cb86668047141c12381010a9a060417b8013166a000c0078c550022085c10c8dcd0c1602142ad85ef003a005423283a1075a27440c9821b13e900764ed88a30436281a00acdaf03da03244e94011924624c449b80ef1b5d003e17b833b007a02441308001001e248c498846b1b5d003e3aa84611b8e1b32005c247000715340098755002a000c00585130c4a145402a833b024e07e400086e10ba22d3c00782b3008a223c4918937125e075c69986a90de239d46688930801f000c2a68015001607e430182e90842015419d80010eaa049c3708b4f12c211da001c003002a00b449a80110a0e15342b189231d26247400784e9044a06dc751828d0e4a0b1427b82c2800700b40118927002a00b400180071249000e00a8e9d076e004c666802d1f4200bc0018e3f0039000e00a906300223a74016875509f202840278121000601ca017c0151d3a0ec41db8563002633340168fa10a9a05040a3801d1c7e0e14061896909f2012c29687fb0a3634e42298da3094900761db8329003a01ca016c015002600bc6668001067600440118037182a014c04a84af007e001c2238005005900fe1db8fa100a6025425780070522047c223801d0186160a01bc01301623334000833b1f4215343aa8037028204e42fd81b90f76418c16b802c805f000419d8011002a141c2a6801314f2158c028800f02362cca008c02f00020cec02083b708ca00fc1598049027e00442c74049805e000419d8041076e119401f82b300262c94599804380be0dcc2a84041807e00bc011802c807f00bc01f862904ca2db4000833b00463344002843b028602244fb8049098e406a01fc629002a0994017800106763e842a68e7b1b720edc1d8848d19a2079401f81370876050c2c5822700820e5c61b8e3f01860c6c41c814e807f33440f281370876050c11381ff072e0c040ac402f924a00bc3148015000e001478d8cd1084230dc18e82c90dd900be01f8934802b077c0808015126a00bc01fc2b3124a248c5618930805f077c00a89350a9a06040808103166a00bc49289231262150421a82d5169e058c7f780de805f077c00a810105ee150200ac54d030204040ef8103004608bc0098b6d00020cec017802d076e010c0ab8641047a08dc058804d00d600dc00a803f063a2e4c13680df00b100fe24a819d03220e240d187bf013a03ca00ac03f02ae1904026800106760edc5b68287002a05ec04a808104c63bec09583f30159010e000833b0046077c080802d076215340c0805700861ebc6a48a8d1c56052c09f81451762368c13d404380ae000419d802303be040401683b708ca0acc592854d03022cd40098b6d00862a340628e2b0392071409f82f3034e02ea021c00106763bd41598b350a0a34841778043027e06f434c810a80870004017833b0ab60fac5848043022d015e000833b0046077c080802d076e11941598b251dea15340c08103166a015c02d86371a42211478a405b80020cec01181df020200b41db846505662c9477a801300ae053c1d8854d0302040c062867d1c563a24820814b1a8a135412b405780020cec3398239093a38ac443875e805b278c4e88a01216a27f2011c54d005a008c0ef818102062cd402d892500ae1c04159809501be0bdc7f78b4e80b72db41d1800080470e640114057924624c43978936805b0e6408080239d62145a007cb330ac601547d08c55002600b415982c9001e145c01183b70762119402b80ff1a92031474487bd003a0e5c19484490b1e05640394057802604b40a981b50102015c0c389cf09ea26cc4f88cd10876046480a40578102004c0da837300ae017c491891f126a3c6c80a40578026156c45381ed114a405c44b4023913a278c02f8926801f3e8462a8637047a3e1c71f800f00460e641c98d1080470acc0119063079a278c7b28b248047004c210832d05ae26d444e89e3124e27440118a00805b09b402a802d18aa009c00f84fb046e094c80c80570042155402c402183fa13ec129854d0eaa014c0038369088e043c09e810700420abc63440598ab60a545e2405781be18dc2aa8f7507dd015600987550016144c3128247045e153409381f90dc20154013823700a22bcc08d801b04a6198c80c831a80ab006c312854d059e004c7cb8111062e2c6c29c811a80a72604492405184da0c0c04d8f1701d60332025c6090822044a008c14b002101260a5815906ea09ac80d40478376289a022c5b103bd00e62ef8c828003315401c80010cc23a742ca403f817a2dea01dcc81042e304201cc03100722ccc10c8c84807331541238039176e08345994039816609a426484fb047e13a41178129044a169c09384e10566041416682cf12c205e418d863706aa03a2018cb330057085460a40198ac21894009800b01b6059c00c8247009601e200bc05f13e500565a48bc516f600ac294817b00d9004609a8c548013075c0ed88a2800f001c27d801100a2094c0044011800e1d5437080110ac207e2008cd290015002600480070c42004c7638d7f09d2004469480e3014a1d6c00a8edb0bda))) (q (q (ReplayFast.packedGroup 5 0x36c005401b803612ac00e80050002004c2ad8029048e000c01582b300de010c641848108fa177419d851104fa2f5c13686b517cd007601c8c368037003c00480050002158c2ee8dbb011e283c006808c803336ec07d805f13d900160028c55001e091c7a88002800b0cec009800f111e158c12389230006021400c8513124a001c49b8611003a0acc00289310036060c48f892d014218ec71f8928803b2494447892303ae0c9c354864d01960dcc4b080be8033003c2b082470006004c4478923010a24d430b8019049202bc494902d067602ac0eb83270d521934065801d01ca007c09a892a803f248c2108149017e0b546fe84650011007602e800f0ac2091c001902d1c7e004c00f80270842097c26380bf0e521eca00cc923126a185c1238003010a004c44782b3012a037c08f80190196192c3538e5f05ee0a4400681b30f7a1ca4666801e8033003c06f80950566091c19d805d003e009c1eb8020801f003c64240118c42004c2c682470ac21d540018011003207bc0d780db003d006600880070032014c60840198022000c003801300320e6479882351e2e0a444d04019801212ac00c849f0299006600385dd0ab601cc000880b0d621c0c29e4011800e002425582b31649002600486210026091c2c68003004a001c4f64009848e000c00480110032001449882c70576289400d89ba800b158c00980048033004400485630006004c4ed8005800a1b34159896120c636ec0f28d3f01be07847034011800600444ed80051246156c0f6801300322ccc0868c148033017c4e74011800602140098011003224c451380010c2200bc0218b248033000c0428013000a029404081b5063e1aa432f8d0f030a057406e88a080230024001801112623c6c7a88e2318aa249c495833d1249004617b80090eaa0074008896101ee011c5998c41088a006472b401d802200560bf8003010a004c00a8005003a2ccc0688e3e802b0204149826f06121aa470488a68023004c00888a3114e0c2400280808023017c592800509e900260018085001e004c59a8c8103be3734080860b144a276c49888a300120b1c1248327015e1aa4503864d0bde032c27983a9179630d405282371cae011a007c0130ab6141c59a82470a9a000c0ef8dcd02020604042860b001e0054011801113b624c44518009064e086434940119a020042011c217012a037c78d8fc5169d00560078507048e000c042854d030204040ef80130ab6177c5158937144e229c000821901a600cc1d083f50115003e0078c368023248c0f689e10432032c0ec8cb11bfd003e28382471b9a182c00180850a9a060408081df166a) (ReplayFast.packedGroup 3 0xe2a001c00108ca002417b8daf0022004c2ad824713c207b4001860f010a13cc69a85ef015e274a000c005001e158c000800d0022339c00385cd003227ac23389e6801b000400d80050026005c453400180360004159801f0bda002c0428013114e032c32586a7048e27840eb8cf9063e289c4b0801480030014000800b00360cec009800d003a008418180a50046280c18989a280470cec00980d503963292006c00f0016021400d8563002617b478b88a7135e2784065829103ae192c3778dbb001a289c0478ed280430014000833b003a0c0c1cc80db165e2dc457c401d802636ac322867e8037007400d801f9666)) (q (ReplayFast.packedGroup 2 0x2c042800700123c5c0188895006a0a440d09031102201c2004c00b010a001c00084650012004c1598d011131001e0008465000e00240ec8dff0dde192c00280cb00ba017c01882b30002119400484ab1649001e001800108ca00440048013114e002c04289e10c3a340469a82b3012a02bc1488a090342) (ReplayFast.packedGroup 0 0x166004c00280010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26037 : (runProg 6 (evenMask 217) (s26037,get4 s26037 0) p26037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h40 h58 h76 h82 h84 h86 h88 h96 h100 h104 h106 h118 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6649 u40 40) u58 58) u104 104) u122 122)
  have u95 := (R (R (R (R Z6650 u40 40) u58 58) u104 104) u122 122)
  have u47 := (R (R (R (R Z6651 u40 40) u58 58) u104 104) u122 122)
  have u111 := (R (R (R (R Z6652 u40 40) u58 58) u104 104) u122 122)
  have u18 := (R (R (R (R (R Z7277 u40 40) u58 58) u82 82) u104 104) u122 122)
  have u54 := (R (R (R (R (R Z7832 u40 40) u58 58) u104 104) u118 118) u122 122)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u50 := (R u54 (R u49 (R u18 Z2548 18) 49) 54)
  have good : Claims4 f s26037 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4488 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z964 u84 84),(R (R Z5388 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2189,Z7647,Z2189,Z2189⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z239 65),Z4712,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1311 u58 58),(R Z5662 u96 96),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2362,(R (R Z7827 u40 40) u104 104),Z2362,Z2362⟩,Z3542⟩,⟨⟨(R Z481 u12 12),(R (R Z5150 u100 100) u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1507,(R (R Z6772 u40 40) u104 104),Z1507,Z1507⟩,(R u113 Z2634 113),Z3810⟩,⟨⟨Z693,(R (R Z5295 u84 84) u106 106),Z693,Z693⟩,⟨Z1873,Z7123,Z1873,Z1873⟩,(R u127 Z3045 127),(R (R Z4210 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4560 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1063,(R (R Z5411 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2242,Z7689,Z2242,Z2242⟩,(R u127 Z3292 127)⟩,⟨⟨Z295,(R (R Z4794 u22 22) u86 86),Z295,Z295⟩,⟨Z1371,(R (R Z5733 u96 96) u106 106),Z1371,Z1371⟩,(R Z2395 u106 106),Z3614⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1628 u24 24) u31 31),Z6839,(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,Z2700,Z3864⟩,⟨⟨Z715,(R (R (R Z5330 u22 22) u86 86) u100 100),Z715,Z715⟩,⟨(R u54 Z1941 54),(R (R Z7346 u40 40) u104 104),(R u54 Z1941 54),(R u54 Z1941 54)⟩,Z3096,(R (R Z4264 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4604,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1171,(R (R Z5535 u96 96) u106 106),Z1171,Z1171⟩,⟨(R (R Z2289 u100 100) u106 106),Z7733,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3375⟩,⟨⟨(R u79 Z344 79),(R Z4887 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1405,(R Z5775 u100 100),Z1405,Z1405⟩,(R (R Z2504 u104 104) u111 111),Z3680⟩,⟨⟨(R u76 Z606 76),(R Z5231 u84 84),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1736 u50 50),(R (R Z6925 u40 40) u104 104),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u63 Z2814 63),(R (R Z3986 u22 22) u86 86)⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2015,Z7423,Z2015,Z2015⟩,(R u63 Z3127 63),(R (R Z4298 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4660 u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1280,(R Z5568 u106 106),Z1280,Z1280⟩,⟨(R Z2345 u111 111),(R (R Z7776 u40 40) u104 104),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3458⟩,⟨⟨(R Z401 u104 104),(R (R (R Z5081 u22 22) u86 86) u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1482,(R Z5842 u106 106),Z1482,Z1482⟩,(R u113 Z2536 113),Z3737⟩,⟨⟨(R u15 Z632 15),(R (R Z5267 u84 84) u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1815 u100 100),Z7004,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u88 Z2892 88),(R Z4146 u96 96)⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5372 u22 22) u86 86) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2131 u106 106),(R (R Z7577 u58 58) u122 122),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3200 u58 58),(R Z4378 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4504,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R (R Z5396 u22 22) u86 86),Z969,Z969⟩,⟨(R Z2214 u47 47),(R (R Z7660 u40 40) u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨Z262,Z4726,Z262,Z262⟩,⟨Z1326,(R (R Z5708 u96 96) u100 100),Z1326,Z1326⟩,⟨Z2367,(R (R Z7836 u58 58) u122 122),Z2367,Z2367⟩,Z3572⟩,⟨⟨Z491,Z5160,Z491,Z491⟩,⟨Z1516,(R (R Z6786 u40 40) u104 104),Z1516,Z1516⟩,Z2664,Z3826⟩,⟨⟨Z703,(R Z5301 u84 84),Z703,Z703⟩,⟨Z1906,(R (R Z7153 u40 40) u104 104),Z1906,Z1906⟩,(R u127 Z3056 127),(R Z4222 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4568 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1071 u86 86),(R (R Z5415 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2247,Z7700,Z2247,Z2247⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z299 u86 86),(R Z4815 u96 96),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1388 u95 95),(R (R Z5754 u100 100) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R Z2400 u106 106),Z3618⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1659,(R (R Z6856 u40 40) u104 104),Z1659,Z1659⟩,(R u54 (R u49 Z2707 49) 54),Z3874⟩,⟨⟨Z719,(R (R Z5335 u22 22) u86 86),Z719,Z719⟩,⟨Z1959,(R (R Z7361 u58 58) u122 122),Z1959,Z1959⟩,Z3107,(R (R (R Z4272 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5544 u100 100) u106 106),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2326,Z7743,Z2326,Z2326⟩,Z3394⟩,⟨⟨(R Z375 u40 40),(R (R Z5062 u84 84) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u76 Z1423 76),(R Z5785 u100 100),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R (R u49 (R Z2524 u17 17) 49) u50 50),Z3686⟩,⟨⟨(R u76 Z610 76),(R Z5238 u84 84),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z6975 u40 40) u104 104),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u127 Z2837 127),Z4016⟩,⟨⟨(R u79 Z748 79),(R (R Z5359 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2027 u104 104) u111 111),Z7440,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u127 Z3151 127),(R (R Z4304 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4672 u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1286,Z5580,Z1286,Z1286⟩,⟨Z2350,(R (R (R (R Z7781 u40 40) u58 58) u104 104) u122 122),Z2350,Z2350⟩,Z3488⟩,⟨⟨(R u65 Z437 65),(R (R Z5085 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1492,(R Z5850 u106 106),Z1492,Z1492⟩,(R u113 Z2570 113),Z3758⟩,⟨⟨(R u79 Z647 79),(R (R Z5271 u84 84) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1822,(R (R Z7017 u40 40) u104 104),Z1822,Z1822⟩,(R Z2935 u58 58),(R Z4164 u106 106)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5376 u22 22) u86 86) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2137,(R (R Z7611 u58 58) u122 122),Z2137,Z2137⟩,(R (R Z3225 u118 118) u122 122),Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4522 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z978,(R (R (R Z5400 u22 22) u86 86) u106 106),Z978,Z978⟩,⟨Z2223,(R (R Z7669 u40 40) u104 104),Z2223,Z2223⟩,(R u63 Z3268 63)⟩,⟨⟨Z275,(R (R Z4774 u84 84) u100 100),Z275,Z275⟩,⟨(R (R Z1340 u82 82) u122 122),(R (R Z5714 u96 96) u100 100),(R (R Z1340 u82 82) u122 122),(R (R Z1340 u82 82) u122 122)⟩,⟨Z2378,(R (R Z7847 u58 58) u122 122),Z2378,Z2378⟩,Z3578⟩,⟨⟨Z502,(R Z5174 u106 106),Z502,Z502⟩,⟨Z1536,Z6824,Z1536,Z1536⟩,(R Z2670 u50 50),Z3831⟩,⟨⟨Z707,(R (R Z5318 u22 22) u86 86),Z707,Z707⟩,⟨Z1919,Z7163,Z1919,Z1919⟩,(R u127 Z3063 127),(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4576 u100 100),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1142,Z5512,Z1142,Z1142⟩,⟨Z2254,(R (R Z7712 u40 40) u104 104),Z2254,Z2254⟩,Z3320⟩,⟨⟨(R u15 Z320 15),Z4822,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1393 u95 95),(R (R Z5761 u100 100) u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R Z2477 u47 47),Z3635⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6866 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2744 113),Z3879⟩,⟨⟨Z723,(R (R (R Z5341 u22 22) u86 86) u96 96),Z723,Z723⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z7378 u40 40) u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3117,(R (R Z4280 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4636,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5551,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2330,(R (R Z7750 u40 40) u104 104),Z2330,Z2330⟩,Z3412⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5073 u22 22) u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5797 u106 106),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,(R u113 Z2528 113),Z3716⟩,⟨⟨(R u76 Z614 76),(R (R Z5248 u84 84) u100 100),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1765,(R (R Z6985 u40 40) u104 104),Z1765,Z1765⟩,(R u127 Z2847 127),Z4032⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5364 u22 22) u86 86) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2087,(R (R Z7460 u58 58) u122 122),Z2087,Z2087⟩,(R u127 Z3162 127),(R (R Z4312 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4688,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1291,(R Z5606 u96 96),Z1291,Z1291⟩,⟨Z2354,(R (R Z7800 u40 40) u104 104),Z2354,Z2354⟩,Z3495⟩,⟨⟨(R u65 Z447 65),Z5103,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1496 u95 95),Z6719,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u49 Z2598 49),Z3762⟩,⟨⟨(R u79 Z658 79),(R (R Z5275 u84 84) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1832,(R (R Z7035 u58 58) u122 122),Z1832,Z1832⟩,(R u113 Z2956 113),Z4176⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u50 50),(R (R (R Z5380 u22 22) u86 86) u100 100),(R (R u18 (R Z888 u17 17) 18) u50 50),(R (R u18 (R Z888 u17 17) 18) u50 50)⟩,⟨Z2143,(R (R Z7631 u58 58) u122 122),Z2143,Z2143⟩,(R u63 Z3233 63),Z4454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4542 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 Z986 18),(R (R Z5406 u22 22) u86 86),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z2237 u111 111),Z7679,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u63 Z3272 63)⟩,⟨⟨Z286,(R (R (R Z4788 u22 22) u86 86) u96 96),Z286,Z286⟩,⟨(R Z1364 u31 31),(R Z5724 u96 96),(R Z1364 u31 31),(R Z1364 u31 31)⟩,Z2388,Z3593⟩,⟨⟨(R u15 Z531 15),Z5189,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1549 u96 96),Z6829,(R Z1549 u96 96),(R Z1549 u96 96)⟩,(R (R Z2696 u84 84) u100 100),Z3859⟩,⟨⟨Z711,(R (R Z5326 u22 22) u86 86),Z711,Z711⟩,⟨Z1924,Z7332,Z1924,Z1924⟩,(R Z3092 u58 58),(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4590,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1158 88),(R Z5525 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2274,Z7724,Z2274,Z2274⟩,Z3345⟩,⟨⟨(R u79 Z335 79),(R Z4859 u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1398,(R (R Z5770 u100 100) u106 106),Z1398,Z1398⟩,Z2493,Z3652⟩,⟨⟨(R u76 Z602 76),(R (R Z5224 u84 84) u96 96),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6877 u58 58) u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u54 (R (R Z2776 u22 22) u50 50) 54),Z3883⟩,⟨⟨(R u15 Z731 15),(R (R Z5346 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1977,(R (R Z7387 u58 58) u122 122),Z1977,Z1977⟩,(R Z3121 u122 122),(R (R (R Z4288 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4652 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1264,Z5555,Z1264,Z1264⟩,⟨Z2341,(R (R Z7762 u58 58) u122 122),Z2341,Z2341⟩,Z3418⟩,⟨⟨Z390,(R (R (R Z5077 u22 22) u86 86) u96 96),Z390,Z390⟩,⟨Z1478,(R Z5801 u106 106),Z1478,Z1478⟩,(R u113 Z2532 113),Z3722⟩,⟨⟨Z618,(R (R (R Z5261 u84 84) u96 96) u106 106),Z618,Z618⟩,⟨Z1809,Z6993,Z1809,Z1809⟩,Z2855,(R (R Z4128 u22 22) u86 86)⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5368 u22 22) u86 86) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2109,Z7480,Z2109,Z2109⟩,(R u127 Z3166 127),Z4348⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4698,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1299 18),Z5640,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2358,(R (R (R (R Z7822 u40 40) u58 58) u104 104) u122 122),Z2358,Z2358⟩,Z3517⟩,⟨⟨Z455,(R Z5127 u96 96),Z455,Z455⟩,⟨Z1501,(R (R Z6741 u40 40) u104 104),Z1501,Z1501⟩,(R u113 Z2623 113),Z3767⟩,⟨⟨Z671,(R Z5279 u84 84),Z671,Z671⟩,⟨(R Z1840 u40 40),(R (R Z7106 u58 58) u122 122),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R u63 Z3023 63),(R (R (R Z4192 u22 22) u84 84) u86 86)⟩,⟨⟨(R Z940 u17 17),(R (R Z5384 u22 22) u86 86),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2151,Z7640,Z2151,Z2151⟩,(R u63 Z3241 63),(R Z4474 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4492,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z965 u84 84),(R (R Z5389 u22 22) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2191,(R (R Z7651 u58 58) u122 122),Z2191,Z2191⟩,(R u127 Z3253 127)⟩,⟨⟨Z244,Z4716,Z244,Z244⟩,⟨Z1315,(R Z5669 u100 100),Z1315,Z1315⟩,⟨Z2363,(R (R (R (R Z7829 u40 40) u58 58) u104 104) u122 122),Z2363,Z2363⟩,Z3543⟩,⟨⟨(R Z483 u12 12),(R Z5153 u100 100),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1510,Z6774,Z1510,Z1510⟩,(R u113 Z2635 113),Z3813⟩,⟨⟨Z694,(R (R Z5296 u84 84) u106 106),Z694,Z694⟩,⟨Z1894,(R (R Z7127 u58 58) u122 122),Z1894,Z1894⟩,(R u127 Z3049 127),(R (R Z4214 u84 84) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z4562 u100 100) u106 106),Z35,Z35⟩,⟨Z1064,(R (R Z5412 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2243,(R (R Z7690 u40 40) u104 104),Z2243,Z2243⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z296 u86 86),(R (R Z4795 u22 22) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1375,(R (R Z5737 u96 96) u106 106),Z1375,Z1375⟩,(R Z2396 u106 106),Z3615⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1629 u31 31),(R (R Z6841 u40 40) u104 104),(R Z1629 u31 31),(R Z1629 u31 31)⟩,(R u54 (R u49 Z2701 49) 54),Z3866⟩,⟨⟨Z716,(R (R Z5331 u22 22) u86 86),Z716,Z716⟩,⟨(R u54 Z1943 54),Z7348,(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R Z3097 u58 58),(R (R Z4266 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4608,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1181 u95 95),(R Z5538 u96 96),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2295,(R (R Z7734 u40 40) u104 104),Z2295,Z2295⟩,Z3378⟩,⟨⟨(R u79 Z346 79),(R Z4888 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1407,(R Z5780 u100 100),Z1407,Z1407⟩,(R (R Z2505 u104 104) u111 111),Z3682⟩,⟨⟨(R u76 Z607 76),(R Z5232 u84 84),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R Z1737 u50 50),Z6934,(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R u63 Z2815 63),Z3992⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5353 u22 22) u86 86) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2016,Z7424,Z2016,Z2016⟩,(R u63 Z3128 63),(R (R Z4299 u22 22) u86 86)⟩⟩,⟨⟨⟨Z164,(R Z4664 u106 106),Z164,Z164⟩,⟨Z1282,(R Z5571 u106 106),Z1282,Z1282⟩,⟨(R Z2347 u111 111),(R (R Z7777 u40 40) u104 104),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3460⟩,⟨⟨(R u1 Z415 1),(R (R Z5082 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1483,(R Z5843 u106 106),Z1483,Z1483⟩,(R u113 Z2537 113),Z3738⟩,⟨⟨(R u15 Z634 15),(R (R Z5268 u84 84) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1817,(R (R Z7009 u40 40) u104 104),Z1817,Z1817⟩,(R u88 Z2903 88),(R Z4147 u96 96)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R (R Z5373 u22 22) u86 86) u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z2133 u106 106),(R (R Z7587 u58 58) u122 122),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3213,Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4510,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z972 18),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2217,(R (R Z7666 u58 58) u122 122),Z2217,Z2217⟩,Z3264⟩,⟨⟨(R Z268 u22 22),(R (R Z4752 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1336 u82 82) u122 122),(R (R (R Z5710 u96 96) u100 100) u106 106),(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨Z2368,(R (R Z7839 u58 58) u122 122),Z2368,Z2368⟩,Z3574⟩,⟨⟨(R u76 Z496 76),Z5161,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1519,(R (R Z6817 u58 58) u122 122),Z1519,Z1519⟩,Z2665,Z3828⟩,⟨⟨Z704,(R Z5308 u84 84),Z704,Z704⟩,⟨Z1907,(R (R Z7155 u40 40) u104 104),Z1907,Z1907⟩,(R u127 Z3057 127),(R (R Z4226 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4570 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u86 86),(R (R Z5417 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2248,(R (R Z7704 u58 58) u122 122),Z2248,Z2248⟩,(R Z3316 u96 96)⟩,⟨⟨Z300,Z4817,Z300,Z300⟩,⟨(R Z1389 u95 95),(R Z5755 u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2454,Z3619⟩,⟨⟨(R u79 Z557 79),(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6863 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2738 113),Z3875⟩,⟨⟨Z720,(R (R Z5336 u22 22) u86 86),Z720,Z720⟩,⟨Z1968,(R (R Z7369 u58 58) u122 122),Z1968,Z1968⟩,Z3114,(R (R (R Z4274 u22 22) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4624 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5545 u100 100),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2327,Z7744,Z2327,Z2327⟩,Z3395⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5063 u84 84) u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1424,(R Z5786 u100 100),Z1424,Z1424⟩,(R u113 Z2525 113),Z3688⟩,⟨⟨(R u76 Z611 76),(R (R Z5240 u84 84) u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1761 u100 100),(R (R Z6981 u58 58) u122 122),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u127 Z2840 127),Z4020⟩,⟨⟨(R u79 Z751 79),(R (R Z5361 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z7446 u40 40) u104 104),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u127 Z3152 127),(R (R Z4306 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4676,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1287,Z5583,Z1287,Z1287⟩,⟨Z2351,(R (R Z7795 u58 58) u122 122),Z2351,Z2351⟩,Z3489⟩,⟨⟨(R u65 Z440 65),(R (R Z5086 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1493,Z5865,Z1493,Z1493⟩,(R (R (R Z2593 u82 82) u118 118) u122 122),Z3759⟩,⟨⟨(R u79 Z648 79),(R (R Z5272 u84 84) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1826,(R (R Z7018 u40 40) u104 104),Z1826,Z1826⟩,(R u113 Z2952 113),Z4168⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5377 u22 22) u86 86) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2138,(R (R (R (R Z7617 u40 40) u58 58) u104 104) u122 122),Z2138,Z2138⟩,(R Z3227 u118 118),(R Z4444 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4526 u96 96) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,(R (R (R Z5401 u22 22) u86 86) u106 106),Z980,Z980⟩,⟨Z2224,(R (R Z7670 u40 40) u104 104),Z2224,Z2224⟩,(R u63 Z3269 63)⟩,⟨⟨Z277,(R Z4775 u84 84),Z277,Z277⟩,⟨Z1341,(R (R Z5715 u96 96) u100 100),Z1341,Z1341⟩,⟨Z2382,(R (R Z7850 u58 58) u122 122),Z2382,Z2382⟩,Z3579⟩,⟨⟨(R Z510 u106 106),(R Z5177 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1545,Z6825,Z1545,Z1545⟩,Z2678,Z3841⟩,⟨⟨Z708,(R (R (R Z5320 u22 22) u86 86) u106 106),Z708,Z708⟩,⟨Z1920,(R (R Z7166 u58 58) u122 122),Z1920,Z1920⟩,Z3068,(R Z4240 u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4580 u100 100),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5514 u106 106),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2256,(R (R Z7713 u40 40) u104 104),Z2256,Z2256⟩,Z3325⟩,⟨⟨(R u79 Z328 79),(R Z4831 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1394,(R Z5765 u100 100),Z1394,Z1394⟩,(R (R Z2478 u40 40) u47 47),Z3641⟩,⟨⟨(R u76 Z599 76),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R (R Z6868 u40 40) u58 58) u104 104) u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2745 113),Z3880⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5342 u22 22) u86 86) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z7379 u40 40) u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R Z3118 u122 122),(R (R Z4282 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4640,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1236,(R Z5552 u106 106),Z1236,Z1236⟩,⟨Z2331,(R (R Z7751 u40 40) u104 104),Z2331,Z2331⟩,Z3413⟩,⟨⟨Z380,(R (R Z5074 u22 22) u86 86),Z380,Z380⟩,⟨Z1447,(R Z5798 u106 106),Z1447,Z1447⟩,(R u113 Z2529 113),Z3718⟩,⟨⟨(R u76 Z615 76),(R Z5257 u84 84),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1770,Z6987,Z1770,Z1770⟩,(R u127 Z2849 127),(R Z4122 u84 84)⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5365 u22 22) u86 86) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2089,(R (R Z7469 u40 40) u104 104),Z2089,Z2089⟩,(R u127 Z3163 127),Z4320⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4692,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u18 Z1293 18),(R Z5608 u100 100),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2355,(R (R (R (R Z7802 u40 40) u58 58) u104 104) u122 122),Z2355,Z2355⟩,Z3496⟩,⟨⟨(R u65 Z449 65),(R Z5104 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1497 u95 95),(R (R Z6724 u40 40) u104 104),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u49 Z2610 49),Z3763⟩,⟨⟨(R u79 Z659 79),(R (R Z5276 u84 84) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1833,Z7057,Z1833,Z1833⟩,(R u113 Z2958 113),Z4178⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u50 50),(R (R (R Z5381 u22 22) u86 86) u100 100),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u50 50),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u50 50)⟩,⟨Z2145,(R (R Z7636 u40 40) u104 104),Z2145,Z2145⟩,(R u63 Z3234 63),Z4456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4543 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z990,(R (R Z5407 u22 22) u86 86),Z990,Z990⟩,⟨(R Z2238 u111 111),(R (R Z7681 u58 58) u122 122),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u63 Z3273 63)⟩,⟨⟨Z288,(R (R (R Z4789 u22 22) u86 86) u100 100),Z288,Z288⟩,⟨(R Z1366 u31 31),(R Z5727 u96 96),(R Z1366 u31 31),(R Z1366 u31 31)⟩,Z2389,Z3595⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z6832 u40 40) u104 104),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,(R (R Z2697 u84 84) u100 100),Z3860⟩,⟨⟨Z712,(R (R Z5327 u22 22) u86 86),Z712,Z712⟩,⟨(R u54 Z1930 54),(R (R Z7336 u40 40) u104 104),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R Z3093 u58 58),(R (R Z4258 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4592,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1159 88),Z5531,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u76 Z2275 76),(R (R Z7726 u58 58) u122 122),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3352⟩,⟨⟨(R u79 Z340 79),(R (R Z4861 u100 100) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1399,(R (R Z5771 u100 100) u106 106),Z1399,Z1399⟩,(R (R Z2501 u104 104) u111 111),Z3654⟩,⟨⟨(R u76 Z603 76),(R (R Z5225 u84 84) u100 100),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1712,Z6878,Z1712,Z1712⟩,(R u54 (R (R Z2778 u22 22) u50 50) 54),Z3884⟩,⟨⟨(R u15 Z732 15),(R (R Z5348 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1989,Z7389,Z1989,Z1989⟩,Z3122,(R (R Z4290 u22 22) u86 86)⟩⟩,⟨⟨⟨Z139,(R Z4654 u106 106),Z139,Z139⟩,⟨Z1265,Z5558,Z1265,Z1265⟩,⟨(R Z2342 u111 111),(R (R Z7765 u58 58) u122 122),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3420⟩,⟨⟨(R u88 Z391 88),(R (R (R Z5078 u22 22) u86 86) u100 100),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1479,Z5807,Z1479,Z1479⟩,(R u113 Z2533 113),Z3726⟩,⟨⟨(R u15 Z621 15),(R (R Z5264 u84 84) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1812 u100 100),(R (R Z6994 u40 40) u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2859,Z4136⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5369 u22 22) u86 86) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2121,(R (R Z7487 u58 58) u122 122),Z2121,Z2121⟩,Z3175,Z4352⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4700,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1300,(R (R Z5653 u96 96) u100 100),Z1300,Z1300⟩,⟨Z2359,(R (R Z7823 u40 40) u104 104),Z2359,Z2359⟩,Z3536⟩,⟨⟨Z459,Z5137,Z459,Z459⟩,⟨Z1503,(R (R Z6747 u58 58) u122 122),Z1503,Z1503⟩,(R u113 Z2624 113),Z3773⟩,⟨⟨Z688,(R Z5281 u84 84),Z688,Z688⟩,⟨(R Z1843 u40 40),(R (R Z7111 u40 40) u104 104),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u63 Z3024 63),(R Z4202 u84 84)⟩,⟨⟨(R Z941 u17 17),(R (R Z5385 u22 22) u86 86),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2154,(R (R Z7642 u58 58) u122 122),Z2154,Z2154⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63),(R Z4476 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5390 u22 22) u86 86) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2210 u47 47),(R (R Z7653 u40 40) u104 104),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u127 Z3254 127)⟩,⟨⟨Z247,Z4720,Z247,Z247⟩,⟨Z1317,Z5679,Z1317,Z1317⟩,⟨Z2364,(R (R (R (R Z7831 u40 40) u58 58) u104 104) u122 122),Z2364,Z2364⟩,Z3553⟩,⟨⟨(R u76 Z486 76),(R Z5156 u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1512,Z6775,Z1512,Z1512⟩,(R u113 Z2636 113),Z3817⟩,⟨⟨Z695,(R (R Z5297 u84 84) u106 106),Z695,Z695⟩,⟨Z1899,(R (R Z7136 u58 58) u122 122),Z1899,Z1899⟩,(R u127 Z3050 127),(R (R Z4216 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4564 u100 100) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1069,(R (R Z5413 u22 22) u86 86),Z1069,Z1069⟩,⟨Z2244,(R (R Z7696 u58 58) u122 122),Z2244,Z2244⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z297 u86 86),(R (R Z4797 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1376,(R Z5741 u96 96),Z1376,Z1376⟩,(R Z2397 u106 106),Z3616⟩,⟨⟨(R u79 Z551 79),(R (R (R (R Z5198 u22 22) u84 84) u86 86) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R Z6847 u58 58) u122 122),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,(R u54 (R u49 Z2705 49) 54),Z3868⟩,⟨⟨Z717,(R (R (R Z5333 u22 22) u86 86) u106 106),Z717,Z717⟩,⟨(R u54 Z1944 54),Z7350,(R u54 Z1944 54),(R u54 Z1944 54)⟩,Z3105,(R (R Z4268 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4610,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1218 88),(R Z5541 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2318 u47 47),(R (R Z7741 u40 40) u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3380⟩,⟨⟨Z349,(R (R (R Z5057 u22 22) u84 84) u86 86),Z349,Z349⟩,⟨Z1409,(R Z5783 u100 100),Z1409,Z1409⟩,(R u49 Z2515 49),Z3683⟩,⟨⟨(R u76 Z608 76),(R (R Z5236 u84 84) u96 96),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1757,Z6971,Z1757,Z1757⟩,(R u63 Z2826 63),Z4000⟩,⟨⟨(R u79 Z744 79),(R (R Z5354 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z7427 u40 40) u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u63 Z3137 63),(R (R Z4300 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4666 u106 106),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1283,Z5573,Z1283,Z1283⟩,⟨Z2348,(R (R Z7778 u40 40) u104 104),Z2348,Z2348⟩,Z3465⟩,⟨⟨(R u1 Z426 1),(R (R Z5083 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,(R Z5846 u106 106),Z1490,Z1490⟩,(R u113 Z2538 113),Z3739⟩,⟨⟨(R u79 Z645 79),(R (R Z5269 u84 84) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1820,Z7011,Z1820,Z1820⟩,(R (R Z2906 u104 104) u118 118),(R Z4152 u100 100)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z5374 u22 22) u86 86) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z2134 u106 106),(R (R Z7596 u58 58) u122 122),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3219,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z973 18),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2218,(R (R Z7667 u40 40) u104 104),Z2218,Z2218⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z270 u22 22),(R Z4761 u106 106),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1338 u82 82) u122 122),(R (R Z5711 u96 96) u100 100),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨Z2376,(R (R Z7841 u58 58) u122 122),Z2376,Z2376⟩,Z3575⟩,⟨⟨(R u76 Z497 76),Z5164,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1532,Z6818,Z1532,Z1532⟩,Z2666,Z3829⟩,⟨⟨Z705,(R (R (R Z5316 u22 22) u86 86) u96 96),Z705,Z705⟩,⟨Z1912,(R (R (R (R Z7157 u40 40) u58 58) u104 104) u122 122),Z1912,Z1912⟩,(R u127 Z3061 127),(R Z4230 u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4572 u100 100),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1074 u86 86),(R Z5424 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2250,Z7706,Z2250,Z2250⟩,Z3317⟩,⟨⟨(R u15 Z308 15),(R Z4819 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1390 u95 95),(R Z5758 u100 100),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R (R Z2475 u40 40) u47 47),Z3620⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6864 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2739 113),Z3876⟩,⟨⟨Z721,(R (R Z5338 u22 22) u86 86),Z721,Z721⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z7370 u40 40) u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3115,(R (R (R Z4276 u22 22) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4628,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5547 u100 100),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2328,(R (R Z7748 u40 40) u104 104),Z2328,Z2328⟩,Z3397⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5066 u84 84) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u76 Z1430 76),(R Z5789 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u113 Z2526 113),Z3697⟩,⟨⟨(R u76 Z612 76),(R Z5245 u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6982,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u127 Z2841 127),(R Z4024 u106 106)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z5362 u22 22) u86 86),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z2029 u111 111),(R (R Z7454 u40 40) u104 104),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u127 Z3153 127),(R (R Z4308 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4680,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1288,(R (R Z5598 u96 96) u100 100),Z1288,Z1288⟩,⟨Z2352,(R (R Z7798 u40 40) u104 104),Z2352,Z2352⟩,Z3491⟩,⟨⟨(R u65 Z441 65),(R (R Z5087 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1494 u95 95),Z5869,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u49 Z2595 49),Z3760⟩,⟨⟨(R u79 Z656 79),(R (R Z5273 u84 84) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1827,(R (R (R (R Z7021 u40 40) u58 58) u104 104) u122 122),Z1827,Z1827⟩,(R u113 Z2953 113),Z4170⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5378 u22 22) u86 86) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2140,(R (R Z7626 u58 58) u122 122),Z2140,Z2140⟩,(R (R Z3228 u118 118) u122 122),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4534 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 Z984 18),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2235,(R (R (R (R Z7672 u40 40) u58 58) u104 104) u122 122),Z2235,Z2235⟩,(R u63 Z3270 63)⟩,⟨⟨Z282,(R (R Z4785 u22 22) u86 86),Z282,Z282⟩,⟨Z1343,(R (R Z5718 u96 96) u106 106),Z1343,Z1343⟩,Z2383,Z3589⟩,⟨⟨Z512,Z5183,Z512,Z512⟩,⟨(R (R Z1547 u86 86) u96 96),Z6826,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,Z2684,Z3854⟩,⟨⟨Z709,(R (R Z5323 u22 22) u86 86),Z709,Z709⟩,⟨Z1922,(R (R Z7169 u58 58) u122 122),Z1922,Z1922⟩,Z3071,(R Z4246 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4582 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5521 u96 96),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2259,(R (R Z7715 u40 40) u104 104),Z2259,Z2259⟩,Z3335⟩,⟨⟨(R u79 Z331 79),(R Z4842 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1395,(R (R Z5768 u100 100) u106 106),Z1395,Z1395⟩,(R (R Z2479 u40 40) u47 47),Z3642⟩,⟨⟨(R u76 Z600 76),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6873 u58 58) u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2750 u118 118),Z3881⟩,⟨⟨(R u15 Z727 15),(R (R Z5343 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1975 u118 118),(R (R Z7380 u40 40) u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R Z3119 u122 122),(R (R Z4284 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4648,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1259 u17 17),Z5553,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2338,(R (R (R (R Z7753 u40 40) u58 58) u104 104) u122 122),Z2338,Z2338⟩,Z3415⟩,⟨⟨(R u88 Z382 88),(R (R Z5075 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1469 u31 31),(R Z5799 u106 106),(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R u113 Z2530 113),Z3719⟩,⟨⟨(R u76 Z616 76),(R (R (R Z5258 u84 84) u96 96) u100 100),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1788,Z6988,Z1788,Z1788⟩,(R u127 Z2850 127),(R Z4124 u84 84)⟩,⟨⟨(R u15 Z762 15),(R (R (R (R Z5366 u22 22) u86 86) u96 96) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2105,(R (R Z7471 u40 40) u104 104),Z2105,Z2105⟩,(R u127 Z3164 127),Z4336⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4694,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1294,(R Z5615 u100 100),Z1294,Z1294⟩,⟨Z2356,(R (R Z7816 u58 58) u122 122),Z2356,Z2356⟩,Z3498⟩,⟨⟨(R u65 Z450 65),Z5114,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1499 u95 95),Z6726,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2621 113),Z3764⟩,⟨⟨(R u79 Z660 79),(R Z5277 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1834,(R (R Z7067 u58 58) u122 122),Z1834,Z1834⟩,(R Z2961 u122 122),Z4186⟩,⟨⟨Z917,(R (R Z5382 u22 22) u86 86),Z917,Z917⟩,⟨Z2147,Z7638,Z2147,Z2147⟩,(R u63 Z3237 63),Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4550 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z995 u24 24),(R (R Z5408 u22 22) u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2240 u111 111),Z7682,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u63 Z3274 63)⟩,⟨⟨Z291,(R (R Z4790 u22 22) u86 86),Z291,Z291⟩,⟨Z1369,(R Z5730 u96 96),Z1369,Z1369⟩,Z2390,Z3596⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1552 u86 86) u96 96),Z6834,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,(R (R Z2698 u84 84) u100 100),Z3861⟩,⟨⟨Z713,(R (R Z5328 u22 22) u86 86),Z713,Z713⟩,⟨(R u54 Z1932 54),Z7338,(R u54 Z1932 54),(R u54 Z1932 54)⟩,(R Z3094 u58 58),(R (R Z4260 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4596 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1161 88),(R (R Z5532 u96 96) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u76 Z2278 76),(R (R Z7729 u58 58) u122 122),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3357⟩,⟨⟨(R u79 Z341 79),(R Z4869 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1401,(R (R Z5772 u100 100) u106 106),Z1401,Z1401⟩,(R (R Z2502 u104 104) u111 111),Z3656⟩,⟨⟨(R u76 Z604 76),(R Z5226 u84 84),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1723,(R (R Z6882 u58 58) u122 122),Z1723,Z1723⟩,(R u54 (R (R Z2779 u22 22) u50 50) 54),Z3885⟩,⟨⟨(R u15 Z735 15),(R (R Z5350 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z2001 u40 40) u47 47),Z7392,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R Z3123 u122 122),(R (R Z4294 u22 22) u86 86)⟩⟩,⟨⟨⟨Z141,(R Z4656 u106 106),Z141,Z141⟩,⟨Z1273,(R Z5559 u106 106),Z1273,Z1273⟩,⟨(R Z2343 u111 111),(R (R Z7767 u58 58) u122 122),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3452⟩,⟨⟨(R u88 Z393 88),(R (R Z5079 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1480,Z5810,Z1480,Z1480⟩,(R u113 Z2534 113),Z3733⟩,⟨⟨(R u15 Z622 15),(R (R Z5265 u84 84) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1813 u100 100),Z6996,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u54 Z2860 54),Z4140⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2125,Z7568,Z2125,Z2125⟩,Z3177,Z4356⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4706,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1302 18),(R Z5654 u96 96),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2360,(R (R Z7824 u40 40) u104 104),Z2360,Z2360⟩,Z3539⟩,⟨⟨Z478,(R Z5147 u96 96),Z478,Z478⟩,⟨Z1504,Z6767,Z1504,Z1504⟩,(R u113 Z2632 113),Z3794⟩,⟨⟨Z689,(R Z5283 u84 84),Z689,Z689⟩,⟨(R Z1844 u40 40),(R (R Z7117 u58 58) u122 122),(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u63 Z3025 63),(R Z4204 u84 84)⟩,⟨⟨Z960,(R (R Z5386 u22 22) u86 86),Z960,Z960⟩,⟨(R Z2157 u58 58),(R (R Z7645 u40 40) u104 104),(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u127 Z3248 127),Z4480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4500,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z5393 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2212 u47 47),(R (R Z7659 u58 58) u122 122),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u127 Z3257 127)⟩,⟨⟨Z251,Z4724,Z251,Z251⟩,⟨Z1320,(R Z5692 u106 106),Z1320,Z1320⟩,⟨Z2366,Z7833,Z2366,Z2366⟩,Z3563⟩,⟨⟨(R u76 Z488 76),(R Z5158 u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1513,Z6776,Z1513,Z1513⟩,Z2647,Z3823⟩,⟨⟨Z702,(R Z5299 u84 84),Z702,Z702⟩,⟨Z1901,(R (R Z7144 u58 58) u122 122),Z1901,Z1901⟩,(R u127 Z3051 127),(R Z4220 u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4566 u100 100),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1070 u86 86),(R (R Z5414 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2245,(R (R Z7698 u40 40) u104 104),Z2245,Z2245⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z298 u86 86),(R (R Z4798 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1382,(R Z5750 u96 96),Z1382,Z1382⟩,(R Z2399 u106 106),Z3617⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5199 u22 22) u84 84) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1631 u24 24) u31 31),(R (R Z6849 u40 40) u104 104),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,(R u54 (R u49 Z2706 49) 54),Z3873⟩,⟨⟨Z718,(R (R Z5334 u22 22) u86 86),Z718,Z718⟩,⟨Z1957,(R (R Z7355 u40 40) u104 104),Z1957,Z1957⟩,Z3106,(R (R (R Z4270 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨Z113,Z4612,Z113,Z113⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5542 u100 100),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2319 u47 47),Z7742,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3392⟩,⟨⟨Z353,(R Z5061 u84 84),Z353,Z353⟩,⟨Z1412,(R Z5784 u100 100),Z1412,Z1412⟩,(R u49 Z2518 49),Z3684⟩,⟨⟨(R u76 Z609 76),(R (R Z5237 u84 84) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6972,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u127 Z2834 127),(R Z4012 u100 100)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7433 u58 58) u122 122),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u63 Z3140 63),(R (R Z4302 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4668 u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1285,Z5577,Z1285,Z1285⟩,⟨Z2349,(R (R Z7779 u40 40) u104 104),Z2349,Z2349⟩,Z3467⟩,⟨⟨(R u65 Z434 65),(R (R Z5084 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,(R Z5849 u106 106),Z1491,Z1491⟩,(R u113 Z2540 113),Z3756⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5270 u84 84) u100 100) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1821,Z7012,Z1821,Z1821⟩,(R u49 Z2932 49),(R Z4162 u106 106)⟩,⟨⟨(R u79 Z793 79),(R (R (R (R Z5375 u22 22) u86 86) u100 100) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2135,(R (R Z7604 u58 58) u122 122),Z2135,Z2135⟩,(R (R Z3224 u118 118) u122 122),Z4436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4518 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z974 18),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2219,(R (R Z7668 u40 40) u104 104),Z2219,Z2219⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4768 u22 22) u84 84) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1339 u82 82) u122 122),(R (R Z5712 u96 96) u100 100),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨Z2377,(R (R Z7845 u58 58) u122 122),Z2377,Z2377⟩,Z3577⟩,⟨⟨(R u76 Z499 76),(R Z5173 u106 106),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1533,(R (R Z6822 u40 40) u104 104),Z1533,Z1533⟩,Z2667,Z3830⟩,⟨⟨Z706,(R (R (R Z5317 u22 22) u86 86) u100 100),Z706,Z706⟩,⟨Z1918,(R (R Z7162 u58 58) u122 122),Z1918,Z1918⟩,(R u127 Z3062 127),(R Z4232 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4574 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,(R Z5462 u96 96),Z1129,Z1129⟩,⟨Z2253,Z7709,Z2253,Z2253⟩,Z3318⟩,⟨⟨(R u15 Z309 15),Z4820,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1392 u95 95),(R Z5759 u100 100),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R (R Z2476 u40 40) u47 47),Z3633⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6865 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2743 113),Z3878⟩,⟨⟨Z722,(R (R Z5339 u22 22) u86 86),Z722,Z722⟩,⟨(R Z1972 u104 104),(R (R Z7376 u58 58) u122 122),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3116,(R (R Z4278 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4632,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5548 u100 100),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2329,(R (R Z7749 u40 40) u104 104),Z2329,Z2329⟩,Z3399⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5072 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u76 Z1436 76),(R Z5796 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u113 Z2527 113),Z3708⟩,⟨⟨(R u76 Z613 76),(R (R Z5247 u84 84) u96 96),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1763 u106 106),Z6984,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u127 Z2846 127),Z4028⟩,⟨⟨Z758,(R (R (R (R Z5363 u22 22) u86 86) u96 96) u100 100),Z758,Z758⟩,⟨Z2084,Z7456,Z2084,Z2084⟩,(R u127 Z3154 127),(R (R Z4310 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4684,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u18 Z1290 18),(R (R Z5601 u96 96) u106 106),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2353,(R (R Z7799 u40 40) u104 104),Z2353,Z2353⟩,Z3493⟩,⟨⟨(R u65 Z446 65),(R Z5092 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1495 u95 95),Z6713,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u49 Z2597 49),Z3761⟩,⟨⟨(R u79 Z657 79),(R (R Z5274 u84 84) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1828,Z7028,Z1828,Z1828⟩,(R u113 Z2955 113),Z4174⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u22 22) u50 50),(R (R (R Z5379 u22 22) u86 86) u100 100),(R (R (R u18 (R Z887 u17 17) 18) u22 22) u50 50),(R (R (R u18 (R Z887 u17 17) 18) u22 22) u50 50)⟩,⟨Z2141,(R (R Z7629 u58 58) u122 122),Z2141,Z2141⟩,(R (R Z3229 u118 118) u122 122),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4538 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 Z985 18),(R (R Z5404 u22 22) u86 86),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z2236 u111 111),(R (R Z7677 u58 58) u122 122),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u63 Z3271 63)⟩,⟨⟨Z284,(R (R Z4786 u22 22) u86 86),Z284,Z284⟩,⟨(R Z1363 u31 31),(R Z5723 u96 96),(R Z1363 u31 31),(R Z1363 u31 31)⟩,Z2384,Z3591⟩,⟨⟨(R u15 Z524 15),Z5186,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z6828 u58 58) u122 122),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,(R Z2694 u100 100),Z3858⟩,⟨⟨Z710,(R (R Z5325 u22 22) u86 86),Z710,Z710⟩,⟨Z1923,(R (R Z7171 u58 58) u122 122),Z1923,Z1923⟩,Z3079,(R Z4252 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4584 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1156 88),Z5523,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2264 u12 12),(R (R (R (R Z7717 u40 40) u58 58) u104 104) u122 122),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3341⟩,⟨⟨(R u79 Z334 79),(R (R Z4852 u96 96) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1396,(R (R Z5769 u100 100) u106 106),Z1396,Z1396⟩,Z2492,Z3644⟩,⟨⟨(R u76 Z601 76),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6875,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u54 Z2767 54),Z3882⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R (R (R Z7382 u40 40) u58 58) u104 104) u122 122),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R Z3120 u122 122),(R (R (R Z4286 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4650 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1262,Z5554,Z1262,Z1262⟩,⟨Z2339,(R (R Z7758 u58 58) u122 122),Z2339,Z2339⟩,Z3417⟩,⟨⟨(R u88 Z385 88),(R (R Z5076 u22 22) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1470 u31 31),(R Z5800 u106 106),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u113 Z2531 113),Z3721⟩,⟨⟨(R u76 Z617 76),(R (R Z5259 u84 84) u96 96),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1789,Z6989,Z1789,Z1789⟩,(R u127 Z2852 127),(R (R Z4126 u22 22) u86 86)⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2107,(R (R (R (R Z7473 u40 40) u58 58) u104 104) u122 122),Z2107,Z2107⟩,(R u127 Z3165 127),(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4696,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u18 Z1296 18),(R Z5637 u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2357,(R (R Z7820 u40 40) u104 104),Z2357,Z2357⟩,Z3510⟩,⟨⟨(R u65 Z452 65),(R Z5117 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1500,Z6737,Z1500,Z1500⟩,(R u113 Z2622 113),Z3765⟩,⟨⟨Z669,(R (R Z5278 u84 84) u106 106),Z669,Z669⟩,⟨Z1838,(R (R Z7100 u40 40) u104 104),Z1838,Z1838⟩,Z3018,(R (R (R Z4190 u22 22) u84 84) u86 86)⟩,⟨⟨Z922,(R (R (R Z5383 u22 22) u86 86) u106 106),Z922,Z922⟩,⟨Z2149,Z7639,Z2149,Z2149⟩,(R u63 Z3238 63),(R Z4470 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4556 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5410 u22 22) u86 86),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2241 u111 111),(R (R Z7686 u58 58) u122 122),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4792 u22 22) u86 86) u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1370,(R (R Z5732 u96 96) u106 106),Z1370,Z1370⟩,Z2394,Z3613⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1627 u24 24) u31 31),Z6836,(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,(R (R Z2699 u84 84) u100 100),Z3863⟩,⟨⟨Z714,(R (R (R Z5329 u22 22) u86 86) u96 96),Z714,Z714⟩,⟨(R u54 Z1934 54),Z7345,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R Z3095 u58 58),(R (R Z4262 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4600,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1162 88),(R Z5533 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u76 Z2287 76),(R (R Z7731 u58 58) u122 122),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3372⟩,⟨⟨(R u79 Z343 79),(R Z4885 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1403,(R (R Z5773 u100 100) u106 106),Z1403,Z1403⟩,(R Z2503 u111 111),Z3661⟩,⟨⟨(R u76 Z605 76),(R (R Z5228 u84 84) u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1735 u50 50),Z6891,(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2806,Z3886⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z5351 u22 22) u86 86),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z7396 u58 58) u122 122),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,Z3124,(R (R Z4296 u22 22) u86 86)⟩⟩,⟨⟨⟨Z160,(R Z4658 u106 106),Z160,Z160⟩,⟨Z1274,(R Z5566 u106 106),Z1274,Z1274⟩,⟨(R Z2344 u111 111),(R (R Z7769 u40 40) u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3456⟩,⟨⟨(R u88 Z396 88),(R (R Z5080 u22 22) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1481,Z5813,Z1481,Z1481⟩,(R u113 Z2535 113),Z3735⟩,⟨⟨(R u15 Z630 15),(R (R Z5266 u84 84) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1814 u100 100),Z6997,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2884 u24 24) u40 40),Z4142⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5371 u22 22) u86 86) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2130 u106 106),(R (R Z7571 u40 40) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u54 Z3197 54),Z4372⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4708,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z1305 18),(R (R Z5656 u96 96) u106 106),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2361,(R (R (R (R Z7826 u40 40) u58 58) u104 104) u122 122),Z2361,Z2361⟩,Z3540⟩,⟨⟨(R Z480 u12 12),(R Z5148 u100 100),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1506,Z6768,Z1506,Z1506⟩,(R u113 Z2633 113),Z3800⟩,⟨⟨Z692,(R (R Z5294 u84 84) u106 106),Z692,Z692⟩,⟨Z1871,(R (R Z7121 u40 40) u104 104),Z1871,Z1871⟩,(R u63 Z3037 63),(R Z4206 u84 84)⟩,⟨⟨Z963,(R (R Z5387 u22 22) u86 86),Z963,Z963⟩,⟨(R Z2159 u58 58),Z7646,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u127 Z3249 127),Z4484⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26037 ok26037)
