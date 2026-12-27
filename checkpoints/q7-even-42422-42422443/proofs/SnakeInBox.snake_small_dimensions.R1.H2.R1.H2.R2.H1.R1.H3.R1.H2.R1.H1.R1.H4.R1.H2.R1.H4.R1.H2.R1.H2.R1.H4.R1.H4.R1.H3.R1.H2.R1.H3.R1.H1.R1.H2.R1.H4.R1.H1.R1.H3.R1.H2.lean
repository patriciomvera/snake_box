import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s28320 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 57349) (lf 57349)) (node (lf 10994736881380318609451) (lf 1117015864568119342) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 13758980293) (lf 1004403883919212594) (lf 13758980293) (lf 13758980293)) (node (lf 16175194345) (lf 8560235097389424853030) (lf 16175194345) (lf 16175194345))) (node (node (lf 13758505093) (lf 112163609403468) (lf 13758505093) (lf 13758505093)) (node (lf 134702591025331) (lf 1080987068757049408) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106587207) (lf 909834889686761540) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283625) (lf 1044938474622943292) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1761431) (lf 1008908581581832220) (lf 1761431) (lf 1761431)) (node (lf 138001260044443) (lf 81370235961352) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101305037) (lf 1004423677276291154) (lf 15101305037) (lf 15101305037)) (lf 8658034753)) (node (node (lf 1269903) (lf 123159664312360) (lf 1269903) (lf 1269903)) (node (lf 8412634141899923931268) (lf 972858889748545556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 6567788569145960087572) (lf 16040911047) (lf 16040911047)) (lf 3391803))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 1117002670831239220) (lf 16040452267) (lf 16040452267)) (node (lf 131405532684431) (lf 1004423675128807474) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 9002839868166017318962) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892722831) (lf 15033720916) (lf 13892722831) (lf 13892722831)) (node (lf 30239992635415) (lf 136352864600148) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 1044942878508122180) (lf 1777753) (lf 1777753)) (node (lf 8255135803) (lf 9002956971651933814852) (lf 8255135803) (lf 8255135803))) (node (node (lf 118759605059732) (lf 102258474057768) (lf 118759605059732) (lf 118759605059732)) (node (lf 33538661785629) (lf 122608834625544) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564941984) (lf 1044957723861254236) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3285391)) (node (node (lf 1319057) (lf 981883680853491756) (lf 1319057) (lf 1319057)) (node (lf 118211393151111) (lf 1004403883113906214) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835899593) (lf 828743700665794580) (lf 136904835899593) (lf 136904835899593)) (lf 3162439))) (node (node (node (lf 1006706695) (lf 13423108136) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 7527136373262611120182) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 945860937456959544) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443547829) (lf 9003056040948131495986) (lf 16443547829) (lf 16443547829))) (node (node (lf 3422740499) (lf 1008892088101863440) (lf 3422740499) (lf 3422740499)) (node (lf 66524279136309) (lf 123159127425102) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398278219) (lf 1044943978019749958) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105565) (lf 9003056058540317540434) (lf 2105565) (lf 2105565))) (node (node (lf 8043618171440365453450) (lf 927840484519739432) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 127556167467016) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 909818389160312840) (lf 1990887) (lf 1990887)) (lf 3293461)) (node (node (lf 30239724216359) (lf 112163608428588) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 972882534013272102) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 9002920916466635718676) (lf 16040943787) (lf 16040943787)) (lf 3162451))) (node (node (node (lf 1138699) (lf 123156980588590) (lf 1138699) (lf 1138699)) (node (lf 3825639475) (lf 109963645714490) (lf 3825639475) (lf 3825639475)) (node (lf 51132995625029) (lf 1004413780195098684) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393833) (lf 9002956965054864048184) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182981046450943836164) (lf 1117015862554853392) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184565) (lf 1117015867252473942) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224371956933029609626) (lf 1098989372571549770) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105583)) (node (node (lf 14832345237) (lf 918839882200645672) (lf 14832345237) (lf 14832345237)) (node (lf 565315) (lf 1004406080929234964) (lf 565315) (lf 565315)) (node (lf 827461) (lf 972880879511109640) (lf 827461) (lf 827461)) (lf 3162411)) (node (node (lf 8486322024707295297670) (lf 1117012562409111596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455051) (lf 891806191083634730) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584210991) (lf 8560054953404329705510) (lf 7584210991) (lf 7584210991)) (lf 3539291)))) (node (node (node (node (lf 155655) (lf 3178869) (lf 155655) (lf 155655)) (node (lf 837765199679471754) (lf 819754093865517108) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1679563) (lf 882810542271004722) (lf 1679563) (lf 1679563)) (node (lf 1974505) (lf 6936777505910978658346) (lf 1974505) (lf 1974505))) (node (node (lf 918820095555354756) (lf 117661167542358) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 103916265447573) (lf 981896882375311436) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748167) (lf 107764957970500) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238713) (lf 9002983988851651575868) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642887) (lf 109961632448540) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150619963546) (lf 105014769303560) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 1098993770618060882) (lf 1826911) (lf 1826911)) (lf 2105569)) (node (node (lf 1564823) (lf 131956428636200) (lf 1564823) (lf 1564823)) (node (lf 56630687948871) (lf 1004423673115541524) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 7969741118750436147220) (lf 15503777959) (lf 15503777959)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971407) (lf 8043708256622689763380) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998018190) (lf 1099000916571226162) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528306159701) (lf 8560136024794692288562) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892706439) (lf 123159664943190) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 123159933681754) (lf 135802102669491) (lf 135802102669491)) (node (lf 189124053770326) (lf 1098986069003329604) (lf 189124053770326) (lf 189124053770326)) (node (lf 2056379) (lf 945866977925791818) (lf 2056379) (lf 2056379))) (node (node (lf 3959660571) (lf 5637505064) (lf 3959660571) (lf 3959660571)) (node (lf 12953559227) (lf 12818448392) (lf 12953559227) (lf 12953559227)) (node (lf 942181) (lf 1099005865245966440) (lf 942181) (lf 942181)) (lf 3482023)) (node (node (lf 15100813457) (lf 109963377033260) (lf 15100813457) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 882796792805621798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 9002839851673342902292) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342663))) (node (node (node (lf 4765048839) (lf 15033983016) (lf 4765048839) (lf 4765048839)) (node (lf 11289920815357227335731) (lf 109963377279030) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 133605361377491) (lf 1004423675531460664) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 882806687403638840) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1116971880478474256) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 1008926177123582030) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608357357895706) (lf 1099000917913403462) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2007229)) (node (node (lf 51131384569877) (lf 1080962874132037672) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 134155384815624) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 1044926379994693640) (lf 1925315) (lf 1925315)) (lf 3490077)) (node (node (lf 56628540203047) (lf 119860189937708) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829040082955) (lf 1004423674323501094) (lf 58829040082955) (lf 58829040082955)) (node (lf 1974507) (lf 8117513229723985657876) (lf 1974507) (lf 1974507)) (lf 3293523))) (node (node (node (lf 1269899) (lf 107214463991860) (lf 1269899) (lf 1269899)) (node (lf 3557187605) (lf 123157785247802) (lf 3557187605) (lf 3557187605)) (node (lf 46734814781461) (lf 1004418178241675324) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077785) (lf 9003056044246666379320) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182981059645553156100) (lf 109961632088092) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1531963) (lf 105013293342740) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 122609640030288) (lf 51133398294557) (lf 51133398294557)) (lf 2056431)) (node (node (lf 270351) (lf 113263120072744) (lf 270351) (lf 270351)) (node (lf 1614019) (lf 891817739512496148) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 990899676335603720) (lf 2007269) (lf 2007269)) (lf 3457327)) (node (node (lf 31338833174537) (lf 6862999539014284247086) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410416439435) (lf 93464864358442) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 7969822193439333613606) (lf 16175194319) (lf 16175194319)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3342709) (lf 1204357) (lf 1204357)) (node (lf 8633913991695749628042) (lf 900825490670485556) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810637) (lf 1004411580500721714) (lf 1810637) (lf 1810637)) (node (lf 7852679219) (lf 8560136020396645777450) (lf 7852679219) (lf 7852679219))) (node (node (lf 112160656195716) (lf 136352865214584) (lf 112160656195716) (lf 112160656195716)) (node (lf 846777897163571348) (lf 113263120121934) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 135804116164807) (lf 945863680263340100) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956054201) (lf 8560199085085080240196) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14564139159) (lf 981870486714220572) (lf 14564139159) (lf 14564139159)) (node (lf 35738222026797) (lf 105015708942344) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843423) (lf 1004423677678944344) (lf 1843423) (lf 1843423)) (lf 17249018049)) (node (node (lf 8191210140627507527822) (lf 837765192095219756) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 1098983322371915796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108807751488355205487820840) (lf 7231925398996240449556) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522881))) (node (node (node (lf 4630585349) (lf 123158389719056) (lf 4630585349) (lf 4630585349)) (node (lf 16174669969) (lf 123157382594612) (lf 16174669969) (lf 16174669969)) (node (lf 62127843434513) (lf 882806688410271800) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434528969722038816768052) (lf 9002902918560800620594) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1224996691971784712) (lf 123159933640794) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 7010591510958326464662) (lf 963882476215369804) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043081) (lf 108858027147334) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846250171) (lf 1098989367538090058) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 136347495268392) (lf 10537361547) (lf 10537361547)) (node (lf 106115557138589) (lf 115455096930312) (lf 106115557138589) (lf 106115557138589)) (node (lf 942187) (lf 882786895388639240) (lf 942187) (lf 942187)) (lf 3326217)) (node (node (lf 1466531) (lf 864793387331960876) (lf 1466531) (lf 1466531)) (node (lf 128107668906183) (lf 909832139229970470) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925227) (lf 8560136008302017871892) (lf 1925227) (lf 1925227)) (lf 3260747))) (node (node (node (lf 13355901063) (lf 102265520603180) (lf 13355901063) (lf 13355901063)) (node (lf 133603213615283) (lf 1008919578443104310) (lf 133603213615283) (lf 133603213615283)) (node (lf 981902380672499858) (lf 1099000916973879352) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 9002893914660080746552) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 123158725263376) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289750364200) (lf 981902372551442516) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 138003542139083) (lf 1004418179181199434) (lf 138003542139083) (lf 138003542139083)) (lf 1056891)) (node (node (lf 10537361557) (lf 918834384642424872) (lf 10537361557) (lf 10537361557)) (node (lf 96718788228421268288241696) (lf 765693306889125908) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1597603) (lf 1044932977064558600) (lf 1597603) (lf 1597603)) (lf 3490079)) (node (node (lf 100617059360903) (lf 927853678659469356) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829979607051) (lf 1099000915765919782) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175112397) (lf 9002983966861419020308) (lf 16175112397) (lf 16175112397)) (lf 3178841))) (node (node (node (lf 13624270987) (lf 123157517459510) (lf 13624270987) (lf 13624270987)) (node (lf 3825639445) (lf 123158725656640) (lf 3825639445) (lf 3825639445)) (node (lf 51133264076821) (lf 1004423675799896124) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643749955258445950812216) (lf 8117450201319434911804) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537312389) (lf 837755296490553372) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665754) (lf 105015977697340) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839352759550854397980) (lf 122610311200848) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 2023647)) (node (node (lf 778255) (lf 131954818023464) (lf 778255) (lf 778255)) (node (lf 1613893) (lf 1004413777510744084) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 972888576092618760) (lf 7986815079) (lf 7986815079)) (lf 3309875)) (node (node (lf 7046897705) (lf 837765193840148526) (lf 7046897705) (lf 7046897705)) (node (lf 8634004080183119200394) (lf 990896932791222314) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911055) (lf 882796791798988838) (lf 16040911055) (lf 16040911055)) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594852366) (lf 109963243061300) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100949364644900102929432590) (lf 122607492530226) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662547) (lf 1044928579018293290) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 123159128072270) (lf 5301985295) (lf 5301985295)) (node (lf 1098981675319574676) (lf 117661166649428) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8191327264458147414166) (lf 1004421477313478724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812229816) (lf 1044942872669454404) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14564139169) (lf 1008926173768138780) (lf 14564139169) (lf 14564139169)) (node (lf 33539064438813) (lf 107764957872136) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345474265) (lf 1098997064119607384) (lf 141302345474265) (lf 141302345474265)) (lf 3162371)) (node (node (lf 1319069) (lf 1116988373152940076) (lf 1319069) (lf 1319069)) (node (lf 127008023060679) (lf 1004396186532397094) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803303) (lf 8560090972305744085012) (lf 136905372803303) (lf 136905372803303)) (lf 3227973))) (node (node (node (lf 1220741) (lf 10939105320) (lf 1220741) (lf 1220741)) (node (lf 16107552912) (lf 1080987067951743028) (lf 16107552912) (lf 16107552912)) (node (lf 1513271052884099088) (lf 1004413779926663224) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16443662517) (lf 1098976173398556722) (lf 16443662517) (lf 16443662517))) (node (node (lf 1319057) (lf 136354475565176) (lf 1319057) (lf 1319057)) (node (lf 9076653868811560468630) (lf 1008926176989364300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 1004421477447696454) (lf 16711950553) (lf 16711950553)) (node (lf 2056381) (lf 990910671452045392) (lf 2056381) (lf 2056381))) (node (node (lf 14698111123) (lf 819754091852234792) (lf 14698111123) (lf 14698111123)) (node (lf 864795044787683484) (lf 122610042732552) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1990885) (lf 765703198936973320) (lf 1990885) (lf 1990885)) (lf 3490065)) (node (node (lf 1315106069726691332) (lf 109964048203820) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 127556839325892) (lf 122606687223846) (lf 127556839325892) (lf 127556839325892)) (node (lf 2056427) (lf 8117450179329202356244) (lf 2056427) (lf 2056427)) (lf 3178833))) (node (node (node (lf 1188959098322862084) (lf 15033720876) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8929043885775664726162) (lf 1008926175512969270) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133264076883) (lf 891817742196850748) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781943) (lf 1044936275599687736) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 123154966675472) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 136354475212884) (lf 12953526455) (lf 12953526455)) (node (lf 138003407855771) (lf 1004423676739420234) (lf 138003407855771) (lf 138003407855771)) (lf 909407)) (node (node (lf 10805813397) (lf 109963645501480) (lf 10805813397) (lf 10805813397)) (node (lf 12953559201) (lf 860288693830090772) (lf 12953559201) (lf 12953559201)) (node (lf 7047258181) (lf 101160438923272) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 819750800901554310) (lf 15033073708) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233316286277107722) (lf 882810541734133802) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1957999) (lf 6936741474914936373286) (lf 1957999) (lf 1957999)) (lf 3293529))) (node (node (node (lf 10537279627) (lf 123158390063162) (lf 10537279627) (lf 10537279627)) (node (lf 64325524299797) (lf 1008919579114192960) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045637) (lf 1099000917242314812) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554745) (lf 909830484191166524) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 783712102706954268) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 122609103093823) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305051) (lf 134155384815696) (lf 15101305051) (lf 15101305051)) (lf 1827007)) (node (node (lf 1319055) (lf 1117004865827602472) (lf 1319055) (lf 1319055)) (node (lf 11953940565910645915652) (lf 945860935041040404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 1098993765584617480) (lf 16040927463) (lf 16040927463)) (lf 3506487)) (node (node (lf 32438747504683) (lf 123158725509166) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921925) (lf 1098983323848310826) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 8560199068592405823526) (lf 1974385) (lf 1974385)) (lf 3211625))))) (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 10994736874783114616842) (lf 6863008549512073887796) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 13758980293) (lf 860290894866645042) (lf 13758980293) (lf 13758980293)) (node (lf 1974511) (lf 9002956955159259398182) (lf 1974511) (lf 1974511))) (node (node (lf 13758603409) (lf 113263120769102) (lf 13758603409) (lf 13758603409)) (node (lf 103915996995733) (lf 927853686846767180) (lf 103915996995733) (lf 103915996995733)) (node (lf 65426781003847) (lf 909834883244310596) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283609) (lf 1098981670956695612) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282159251) (lf 900825489059872796) (lf 12282159251) (lf 12282159251)) (node (lf 7010609527555859234970) (lf 122605478772744) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304989) (lf 1044950575089516626) (lf 15101304989) (lf 15101304989)) (lf 8657969217)) (node (node (lf 1564827) (lf 1117010363385823272) (lf 1564827) (lf 1564827)) (node (lf 1026930679425286276) (lf 1004421474092253204) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 6936723450620822208532) (lf 16040911015) (lf 16040911015)) (lf 3277117))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 11745419407) (lf 918833285667848244) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998051014) (lf 1044940128856637490) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 7231970451485188653106) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 15033983060) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 981902379933450326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882133) (lf 1044942872669577284) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056435) (lf 8560262135479863541828) (lf 2056435) (lf 2056435))) (node (node (lf 118759605141654) (lf 105557411594280) (lf 118759605141654) (lf 118759605141654)) (node (lf 11658617006051033448476) (lf 111063492804616) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1153045214564909216) (lf 1098999268176199772) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3293443)) (node (node (lf 1581217) (lf 123157382332460) (lf 1581217) (lf 1581217)) (node (lf 8486466157489772093634) (lf 860290894061338662) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803273) (lf 7748461254658811691028) (lf 136905372803273) (lf 136905372803273)) (lf 3211591))) (node (node (node (lf 1543577607) (lf 13423370280) (lf 1543577607) (lf 1543577607)) (node (lf 32439284441139) (lf 864791189650931766) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438002440724053245970) (lf 1004418177973239864) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1117027414004498612) (lf 7969840217733447778360) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5570453523) (lf 810727101253877776) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558569) (lf 1117005965339295822) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626206978123) (lf 1044943972181205062) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105533) (lf 9003056061838852423768) (lf 2105533) (lf 2105533))) (node (node (lf 1286173) (lf 98961684070440) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 127550328922120) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 91264834125832) (lf 1892547) (lf 1892547)) (lf 3326229)) (node (node (lf 30239321546759) (lf 113263120072748) (lf 30239321546759) (lf 30239321546759)) (node (lf 50033081294923) (lf 972868785353195558) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 972858889278717972) (lf 16846250187) (lf 16846250187)) (lf 3195219))) (node (node (node (lf 5033517067) (lf 123158389964846) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864371) (lf 123158725607482) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045651) (lf 103360469008444) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440393785) (lf 8117540271112959230008) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10182981059645553156114) (lf 85764860084252) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 16711622837) (lf 1080987070501879898) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956382669815962) (lf 1098989367538212938) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105567)) (node (node (lf 14832607389) (lf 123158187737128) (lf 14832607389) (lf 14832607389)) (node (lf 581699) (lf 882810540257738772) (lf 581699) (lf 581699)) (node (lf 1908965) (lf 1044938474622779400) (lf 1908965) (lf 1908965)) (lf 3244331)) (node (node (lf 3825541159) (lf 131956428636204) (lf 3825541159) (lf 3825541159)) (node (lf 129207314784459) (lf 1004411579963850794) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449731119) (lf 6936777503711955402790) (lf 7449731119) (lf 7449731119)) (lf 3244381)))) (node (node (node (node (lf 9518817189505810874372) (lf 3195253) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1053944579064422562) (lf 7084387492795500675124) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832738501) (lf 882803389875388466) (lf 14832738501) (lf 14832738501)) (node (lf 2105585) (lf 9002812842170206535722) (lf 2105585) (lf 2105585))) (node (node (lf 112159850840196) (lf 15034024099) (lf 112159850840196) (lf 112159850840196)) (node (lf 134702859493557) (lf 123158994157644) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415315) (lf 107758515519556) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641107641) (lf 9003002003250161090620) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14429905047) (lf 123158725361692) (lf 14429905047) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 122606955347976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 1098993765584724050) (lf 778331) (lf 778331)) (lf 2105537)) (node (node (lf 1826967) (lf 136354475212840) (lf 1826967) (lf 1826967)) (node (lf 12027736550504854511682) (lf 1044940126843371540) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 9002758786880050085908) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440961))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 8781505959233624260750) (lf 1008919578308886580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 860290895269298232) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528305913909) (lf 9002857882564526833714) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892968591) (lf 123159665205334) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 131956429357168) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 1099000917779185732) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846315739) (lf 972888576092667978) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 117653515894824) (lf 6107144219) (lf 6107144219)) (node (lf 103916399665309) (lf 6375997448) (lf 103916399665309) (lf 103916399665309)) (node (lf 876647) (lf 1099005860212703327) (lf 876647) (lf 876647)) (lf 3178761)) (node (node (lf 15101075617) (lf 100061195714604) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 1004410480183771174) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425608) (lf 7231970434992514236436) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162443))) (node (node (node (lf 11208351879) (lf 136347495456808) (lf 11208351879) (lf 11208351879)) (node (lf 11289920813158069854226) (lf 123158725574710) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 120410953375891) (lf 1044940129259290680) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 7748515317645549535288) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 123154966347792) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 8855419053356566134862) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825607806998102042) (lf 111057050402890) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 16443482301)) (node (node (lf 10478020867438799962132) (lf 837769590141796392) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564847) (lf 860278798225293332) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 1098969576328445960) (lf 1925283) (lf 1925283)) (lf 3359007)) (node (node (lf 10847144912193109426215) (lf 15034023980) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 58829979639883) (lf 1044940128051331110) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175161549) (lf 8560235087493820203028) (lf 16175161549) (lf 16175161549)) (lf 3408215))) (node (node (node (lf 1400971) (lf 123157383241780) (lf 1400971) (lf 1400971)) (node (lf 7852171315) (lf 1008923976758116410) (lf 7852171315) (lf 7852171315)) (node (lf 64327135158293) (lf 972882535489667132) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 7453367414664683094076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312403) (lf 123155771621404) (lf 10537312403) (lf 10537312403)) (node (lf 33539064487979) (lf 122606687084582) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398229021) (lf 118753631862864) (lf 51133398229021) (lf 51133398229021)) (lf 2056415)) (node (node (lf 778273) (lf 13422460968) (lf 778273) (lf 778273)) (node (lf 1630403) (lf 1004411578487455764) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 1044942872669356040) (lf 1876165) (lf 1876165)) (lf 3162419)) (node (node (lf 57728185999399) (lf 810743596075876398) (lf 57728185999399) (lf 57728185999399)) (node (lf 129207314768011) (lf 945849386612178986) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194287) (lf 8560118003799113007142) (lf 16175194287) (lf 16175194287)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 4094009387) (lf 864790090139303988) (lf 4094009387) (lf 4094009387)) (node (lf 1695823) (lf 909824987639660594) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 7453367404769078444074) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 123158993854540) (lf 3154255887) (lf 3154255887)) (node (lf 1098981675520925874) (lf 963883583377424462) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 118211661586583) (lf 1004418178778546244) (lf 118211661586583) (lf 118211661586583)) (node (lf 136904835801273) (lf 945863679390908484) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416458901) (lf 123155771981852) (lf 12416458901) (lf 12416458901)) (node (lf 35738222026781) (lf 122607894986760) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827035) (lf 1044953873624399960) (lf 1827035) (lf 1827035)) (lf 17248952545)) (node (node (lf 2214830097) (lf 109962840096812) (lf 2214830097) (lf 2214830097)) (node (lf 118211393167559) (lf 1098959680724262932) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282160193960349040680) (lf 801722102901522452) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3547567))) (node (node (node (lf 172037) (lf 107212853379100) (lf 172037) (lf 172037)) (node (lf 16174817425) (lf 1080962874132299828) (lf 16174817425) (lf 16174817425)) (node (lf 62127843418129) (lf 1004410481391730744) (lf 62127843418129) (lf 62127843418129)) (node (lf 13724904574675183108148) (lf 9002920932959310135346) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1225023081257508878) (lf 1117012567442522202) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 9076653869361651925158) (lf 981896874993287244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384969) (lf 1004418178912763974) (lf 14564384969) (lf 14564384969)) (node (lf 16846119099) (lf 8117513259410799607882) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 864786790262095912) (lf 12550643867) (lf 12550643867)) (node (lf 12953559221) (lf 122609640030216) (lf 12953559221) (lf 12953559221)) (node (lf 13060808272824844976194) (lf 945837291111350280) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3457291)) (node (node (lf 3557138473) (lf 109963645501484) (lf 3557138473) (lf 3557138473)) (node (lf 128107668906181) (lf 1004413778718703654) (lf 128107668906181) (lf 128107668906181)) (node (lf 8255266859) (lf 9002857866071852417044) (lf 8255266859) (lf 8255266859)) (lf 3342667))) (node (node (node (lf 13356032135) (lf 13422321708) (lf 13356032135) (lf 13356032135)) (node (lf 133603213631667) (lf 123157516812342) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089988771729391762) (lf 882810542942093372) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 7969885253729721565240) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 1008918476381323280) (lf 14161240211) (lf 14161240211)) (node (lf 11511308769138242388008) (lf 123159664312404) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 121510733373595) (lf 972888576562495562) (lf 121510733373595) (lf 121510733373595)) (lf 1056863)) (node (node (lf 103914386186389) (lf 100061195714600) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806492703664705601568) (lf 1004396185324437524) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8929278100447367282850) (lf 1098976173398310920) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 127005875364007) (lf 963882476215304236) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918146) (lf 860285396771553322) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1974477) (lf 8560280123490093989908) (lf 1974477) (lf 1974477)) (lf 3211609))) (node (node (node (lf 11476885643) (lf 123158390030390) (lf 11476885643) (lf 11476885643)) (node (lf 7852204085) (lf 1117002671636545600) (lf 7852204085) (lf 7852204085)) (node (lf 64327403610181) (lf 1044940129527726140) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445145505848) (lf 9002893916859104002108) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12147990677) (lf 109961632120860) (lf 12147990677) (lf 12147990677)) (node (lf 94905178124558541550600218) (lf 107764958093380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567303803656110108) (lf 127556167467088) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 2023615)) (node (node (lf 86441664369572614215221262) (lf 136352864600104) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940565911115702338) (lf 105013293219860) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047274567) (lf 1044946171204288520) (lf 7047274567) (lf 7047274567)) (lf 3359031)) (node (node (lf 7046766601) (lf 864786791604420654) (lf 7046766601) (lf 7046766601)) (node (lf 8634058123378647646346) (lf 990885382885965866) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911023) (lf 7748515307749944885286) (lf 16040911023) (lf 16040911023)) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594819598) (lf 963880283500363828) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532717255) (lf 945860937054306354) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 6936804531906789441586) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 123159128334414) (lf 9731956875) (lf 9731956875)) (node (lf 1098981675520925844) (lf 119860189937748) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 9076798002144061571222) (lf 990899682979577924) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9187586568371679461560) (lf 1098986069003206724) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 101165808402580) (lf 1080987066341130268) (lf 101165808402580) (lf 101165808402580)) (node (lf 35738221977645) (lf 107758515421192) (lf 35738221977645) (lf 35738221977645)) (node (lf 1153045214564942040) (lf 1099000919121363032) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3187075)) (node (node (lf 10805813393) (lf 819754091852234796) (lf 10805813393) (lf 10805813393)) (node (lf 118210990497927) (lf 860285396503117862) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404873) (lf 9002812830075578630164) (lf 132506789404873) (lf 132506789404873)) (lf 3260741))) (node (node (node (lf 1613957) (lf 98966985670696) (lf 1613957) (lf 1613957)) (node (lf 131954281660560) (lf 1117015864970772532) (lf 131954281660560) (lf 131954281660560)) (node (lf 50033618231379) (lf 105015709139000) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114405) (lf 9002956961756329164850) (lf 16712114405) (lf 16712114405))) (node (node (lf 1204243) (lf 136354475827320) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1080987069562355788) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 990900782491205702) (lf 16711885001) (lf 16711885001)) (node (lf 16846135485) (lf 1098997064119550032) (lf 16846135485) (lf 16846135485))) (node (node (lf 12550627467) (lf 837768490630152232) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 120959097602056) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 828753594659684360) (lf 1876163) (lf 1876163)) (lf 3522833)) (node (node (lf 1315106070263562244) (lf 105558753935404) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1044953874296258756) (lf 945860936248999974) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1925323) (lf 8560172037099036901396) (lf 1925323) (lf 1925323)) (lf 3211601))) (node (node (node (lf 9740061023700435124228) (lf 15033983020) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8929061900174174208146) (lf 900825491073138746) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48933972369477) (lf 1004411581171810364) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577650871) (lf 1098979471933440056) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801122323) (lf 1008923973939544080) (lf 46732801122323) (lf 46732801122323)) (node (lf 136902151184567) (lf 1008926177660452950) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675210) (lf 1044946177043005514) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 115457138689183988937637950)) (node (node (lf 12684894365) (lf 102260219002920) (lf 12684894365) (lf 12684894365)) (node (lf 12953526433) (lf 1004403881905946644) (lf 12953526433) (lf 12953526433)) (node (lf 860261) (lf 972878680487821320) (lf 860261) (lf 860261)) (lf 3326245)) (node (node (lf 1035927981531652258) (lf 136347495596076) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385788735498) (lf 882798991828877354) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211051) (lf 7231889380094826070054) (lf 7584211051) (lf 7584211051)) (lf 3342681))) (node (node (node (lf 13758505099) (lf 109964250579008) (lf 13758505099) (lf 13758505099)) (node (lf 7852171285) (lf 123158187900992) (lf 7852171285) (lf 7852171285)) (node (lf 51132995510293) (lf 891820491177246788) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775456473) (lf 8117477222917199183932) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1237139) (lf 810733700471226396) (lf 1237139) (lf 1237139)) (node (lf 138001394393259) (lf 111063492976714) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890977949) (lf 972892974609006674) (lf 123709890977949) (lf 123709890977949)) (lf 9445859000902036996286)) (node (node (lf 1564833) (lf 123159127375912) (lf 1564833) (lf 1564833)) (node (lf 97926681115943859833552900) (lf 945837291984273428) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 1044953867785797640) (lf 16577798375) (lf 16577798375)) (lf 3522871)) (node (node (lf 58827026571307) (lf 123156979941422) (lf 58827026571307) (lf 58827026571307)) (node (lf 51132727140427) (lf 1098971775352168490) (lf 51132727140427) (lf 51132727140427)) (node (lf 1657395039200723048) (lf 972868784883367974) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3309929))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 10994736881380184383498) (lf 7084369478396991160372) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14832738507) (lf 846774592856358962) (lf 14832738507) (lf 14832738507)) (node (lf 16175194345) (lf 8560262118987189125158) (lf 16175194345) (lf 16175194345))) (node (node (lf 13758603397) (lf 113263121031246) (lf 13758603397) (lf 13758603397)) (node (lf 134702859460787) (lf 112163608494156) (lf 134702859460787) (lf 134702859460787)) (node (lf 103367511432038939215151126) (lf 1004413780731969604) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283577) (lf 8117540273311982485564) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 1008911880116764700) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 105014500835336) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832738461) (lf 1044950569250971730) (lf 14832738461) (lf 14832738461)) (lf 2105593)) (node (node (lf 1826971) (lf 123159932780584) (lf 1826971) (lf 1826971)) (node (lf 1026932878448541828) (lf 990896931314827284) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 7231871355800711905300) (lf 16577781959) (lf 16577781959)) (lf 3350935))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 1008918478797242420) (lf 16040452263) (lf 16040452263)) (node (lf 999912930287337614) (lf 1044957721042681906) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 846774591849726002) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 136352529055828) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 123159665246294) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248486510676) (lf 1044957722250641476) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2056427) (lf 9003002007648207601732) (lf 2056427) (lf 2056427))) (node (node (lf 118759605141652) (lf 13422133288) (lf 118759605141652) (lf 118759605141652)) (node (lf 106115557187765) (lf 111057050353672) (lf 106115557187765) (lf 106115557187765)) (node (lf 843877) (lf 1098999263142862940) (lf 843877) (lf 843877)) (lf 3318163)) (node (node (lf 1843361) (lf 837769590141796396) (lf 1843361) (lf 1843361)) (node (lf 7896134315035445444742) (lf 1004406082137194534) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579048063176) (lf 7969822183543728963604) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227975))) (node (node (node (lf 2617319431) (lf 10939433000) (lf 2617319431) (lf 2617319431)) (node (lf 63225878470707) (lf 9150449851752004452406) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020455122562727954) (lf 972882535221231672) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 8560136028093227171896) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 109960826781712) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 8043744299713359953998) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398212635) (lf 1098987173548294214) (lf 51133398212635) (lf 51133398212635)) (lf 17248788669)) (node (node (lf 33537051025429) (lf 963869282075574312) (lf 33537051025429) (lf 33537051025429)) (node (lf 1581247) (lf 134153237331976) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 972868784883023880) (lf 1892515) (lf 1892515)) (lf 3375389)) (node (node (lf 56628540153895) (lf 13422460972) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829174317131) (lf 1004421475300212774) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846250155) (lf 990873288056635412) (lf 16846250155) (lf 16846250155)) (lf 3227987))) (node (node (node (lf 9814001136677396004875) (lf 837768497676632116) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 4094074931) (lf 1008919578711539770) (lf 4094074931) (lf 4094074931)) (node (lf 51132995624981) (lf 945860937725395004) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926621122665) (lf 8560262128882793775160) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182981059645083369476) (lf 810733698323644444) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711688377) (lf 1117015867520909402) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 1099000918181838922) (lf 1810525) (lf 1810525)) (lf 2105535)) (node (node (lf 8117414157133615939732) (lf 1116998268757737512) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614467) (lf 882786897200971796) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 107757508788232) (lf 16443580645) (lf 16443580645)) (lf 3359023)) (node (node (lf 2751782921) (lf 136354475212844) (lf 2751782921) (lf 2751782921)) (node (lf 120410282221707) (lf 909820589593149482) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194347) (lf 9002812839971183280166) (lf 16175194347) (lf 16175194347)) (lf 3277149)))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 1053937981793255562) (lf 900822192135553076) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832738501) (lf 1004410480989077554) (lf 14832738501) (lf 14832738501)) (node (lf 1990771) (lf 6936804527508742930474) (lf 1990771) (lf 1990771))) (node (node (lf 112160656195722) (lf 15034024131) (lf 112160656195722) (lf 112160656195722)) (node (lf 134702591025301) (lf 1080976074177642572) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 122608700489796) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956185305) (lf 891820483728162884) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416376981) (lf 1008918477186629660) (lf 12416376981) (lf 12416376981)) (node (lf 1548349) (lf 105015306240008) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 1099000918718709842) (lf 778327) (lf 778327)) (lf 17249018097)) (node (node (lf 1564815) (lf 1117024657037197352) (lf 1564815) (lf 1564815)) (node (lf 12027664488512300269574) (lf 1044916484390510612) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 9002776801278559600660) (lf 1908841) (lf 1908841)) (lf 3473729))) (node (node (node (lf 1409359877) (lf 109962102702096) (lf 1409359877) (lf 1409359877)) (node (lf 12953444497) (lf 963869282075836468) (lf 12953444497) (lf 12953444497)) (node (lf 62127843434573) (lf 1004406083345154104) (lf 62127843434573) (lf 62127843434573)) (node (lf 13724918087124272316468) (lf 882803388868755506) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 7600842263877932630150) (lf 1117010368419266646) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 136354475868280) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930391) (lf 909835982755938374) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846315707) (lf 990902974870585418) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 119852807585832) (lf 6107389979) (lf 6107389979)) (node (lf 12685107381) (lf 14965932040) (lf 12685107381) (lf 12685107381)) (node (lf 942183) (lf 1099005867393450088) (lf 942183) (lf 942183)) (lf 3211529)) (node (node (lf 1368227) (lf 123157516566572) (lf 1368227) (lf 1368227)) (node (lf 119310502125765) (lf 891803992060379174) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117024664621465800) (lf 846758099175309332) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3195211))) (node (node (node (lf 13355835527) (lf 98966985670700) (lf 13355835527) (lf 13355835527)) (node (lf 11289920815357093109778) (lf 1117002670965456950) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 133605361344659) (lf 1098983324787834936) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130791) (lf 7969876246530466807864) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 900818891184701456) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 1080987069696573518) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439179) (lf 122609103142986) (lf 121510733439179) (lf 121510733439179)) (lf 1810621)) (node (node (lf 85837127663781805736280084) (lf 864791188308672552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 1004393986301149204) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990851) (lf 846770192460890120) (lf 1990851) (lf 1990851)) (lf 3440927)) (node (node (lf 10847144907794660253702) (lf 131954818023468) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 50033081278475) (lf 1098983323579875366) (lf 50033081278475) (lf 50033081278475)) (node (lf 1925325) (lf 9002956945263654748180) (lf 1925325) (lf 1925325)) (lf 3424599))) (node (node (node (lf 1663115) (lf 123158390014004) (lf 1663115) (lf 1663115)) (node (lf 64324987412501) (lf 918844288031883328) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133264076869) (lf 990896933999181884) (lf 51133264076869) (lf 51133264076869)) (node (lf 66527500640313) (lf 882808886426894396) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12147925139) (lf 810733698323677212) (lf 12147925139) (lf 12147925139)) (node (lf 67624059232299) (lf 105014769737770) (lf 67624059232299) (lf 67624059232299)) (node (lf 51132995575837) (lf 122610042732624) (lf 51132995575837) (lf 51132995575837)) (lf 2056383)) (node (node (lf 221199) (lf 119860189937704) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 909832138022010900) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1098986069003108360) (lf 16443547845) (lf 16443547845)) (lf 3227955)) (node (node (lf 57727112241161) (lf 819750795330633774) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478226456770) (lf 972870984376451114) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943823) (lf 846767994779959334) (lf 16040943823) (lf 16040943823)) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1008911881727377460) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 1004413779524010034) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 882798990822244394) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 123158994116684) (lf 5301739535) (lf 5301739535)) (node (lf 9002857885867424759956) (lf 981897981886939214) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 972885284470063172) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812360920) (lf 972885277557784644) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14563942549) (lf 1080949679992766492) (lf 14563942549) (lf 14563942549)) (node (lf 33539064504365) (lf 105015977410568) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827031) (lf 1044953867785855064) (lf 1827031) (lf 1827031)) (lf 17248952513)) (node (node (lf 4362346525) (lf 95663149137964) (lf 4362346525) (lf 4362346525)) (node (lf 127007486189767) (lf 1099000914557960212) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196222757368004648) (lf 7748434233061047418900) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 123156242333724) (lf 4630683653) (lf 4630683653)) (node (lf 12886327440) (lf 1008923976355463220) (lf 12886327440) (lf 12886327440)) (node (lf 1513271052884099148) (lf 891817741928415288) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 13724918087123332661300) (lf 990889780731052082) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10035389081661512728584) (lf 131956429054064) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651925142) (lf 123158993207372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885015) (lf 972886383981690950) (lf 16711885015) (lf 16711885015)) (node (lf 2056437) (lf 972892974139195472) (lf 2056437) (lf 2056437))) (node (node (lf 14698127515) (lf 109962840096808) (lf 14698127515) (lf 14698127515)) (node (lf 12953559197) (lf 118760074313736) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 1044916484389896200) (lf 1892581) (lf 1892581)) (lf 3375377)) (node (node (lf 1315079681447624708) (lf 918836583665713196) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 1044953874296258756) (lf 105014501179430) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7181262891) (lf 882786896194338836) (lf 7181262891) (lf 7181262891)) (lf 3359055))) (node (node (node (lf 891803995751956615) (lf 13423370284) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 6863008549520194945170) (lf 1116992771199762486) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1089990970752647314) (lf 882808887433527356) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 7969903268128231079992) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 8043708236831480463376) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719541) (lf 123159932780628) (lf 106115288719541) (lf 106115288719541)) (node (lf 138003407855819) (lf 1004421477716131914) (lf 138003407855819) (lf 138003407855819)) (lf 1007711)) (node (node (lf 12684861595) (lf 123157516566568) (lf 12684861595) (lf 12684861595)) (node (lf 11806492703664705568800) (lf 860285395295158292) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 846777889042399240) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 127005338427527) (lf 123158993141804) (lf 127005338427527) (lf 127005338427527)) (node (lf 99739700883462732043010058) (lf 860288695306485802) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1876173) (lf 9003001981259928535060) (lf 1876173) (lf 1876173)) (lf 3227993))) (node (node (node (lf 13624369291) (lf 107214866645050) (lf 13624369291) (lf 13624369291)) (node (lf 4094074901) (lf 1008918479602548800) (lf 4094074901) (lf 4094074901)) (node (lf 48933972254741) (lf 1044957721713770556) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775554793) (lf 891816085681651772) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12147925125) (lf 85767544471580) (lf 12147925125) (lf 12147925125)) (node (lf 103916399648939) (lf 122608834625599) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839352759550854397980) (lf 127550328922192) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 1958111)) (node (node (lf 1319067) (lf 927853678659469352) (lf 1319067) (lf 1319067)) (node (lf 11953868503918561476612) (lf 81370236452884) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274535) (lf 118753162035208) (lf 7047274535) (lf 7047274535)) (lf 3424567)) (node (node (lf 57728185999369) (lf 9150449847353957941294) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478159274122) (lf 1004423674591936554) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 7969876236634862157862) (lf 16040714415) (lf 16040714415)) (lf 3342691)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 123158725558324) (lf 11745452199) (lf 11745452199)) (node (lf 113813078204559) (lf 1004418177570586674) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 828760193340211250) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 1117005970372755534) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 15034024020) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 990899676537126980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302006923448) (lf 8117513256112264724548) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 118757994446996) (lf 98959536521256) (lf 118757994446996) (lf 118757994446996)) (node (lf 35738221977629) (lf 122608700391432) (lf 35738221977629) (lf 35738221977629)) (node (lf 1013431976714764448) (lf 1044956072647655516) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195139)) (node (node (lf 12953329821) (lf 109963242799148) (lf 12953329821) (lf 12953329821)) (node (lf 127007083520135) (lf 1004400584578973734) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835915977) (lf 6936804515414115024916) (lf 136904835915977) (lf 136904835915977)) (lf 3293509))) (node (node (node (lf 13221666949) (lf 100066497314856) (lf 13221666949) (lf 13221666949)) (node (lf 131954281660560) (lf 837769591886659638) (lf 131954281660560) (lf 131954281660560)) (node (lf 63228026216531) (lf 101161445752888) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114357) (lf 9002983983354093436978) (lf 16712114357) (lf 16712114357))) (node (node (lf 3422724115) (lf 1117024662070427760) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558581) (lf 963883575726997582) (lf 35737953558581) (lf 35737953558581)) (node (lf 1117015867454570696) (lf 990900776048754758) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2105589) (lf 1044956066809086032) (lf 2105589) (lf 2105589))) (node (node (lf 14698111115) (lf 864790088797028392) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 120952655151112) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 846767993437601800) (lf 1876131) (lf 1876131)) (lf 3178773)) (node (node (lf 1315106070263595012) (lf 123158187737132) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 127557845983430) (lf 945847187588923430) (lf 127557845983430) (lf 127557845983430)) (node (lf 1925291) (lf 9002893894868871446548) (lf 1925291) (lf 1925291)) (lf 3244369))) (node (node (node (lf 1188972292462395396) (lf 131952334995500) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8929061901273685835922) (lf 1008911882130030650) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610195) (lf 909832140706365500) (lf 64327403610195) (lf 64327403610195)) (node (lf 9150697582724241866934) (lf 7969939296925250109496) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46732801187861) (lf 1008926172962832400) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 9150566962934502342742) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 1044946171204460618) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105595)) (node (node (lf 14832378013) (lf 123157785034792) (lf 14832378013) (lf 14832378013)) (node (lf 17248559289) (lf 860290892853379092) (lf 17248559289) (lf 17248559289)) (node (lf 7852564549) (lf 1044936275599491080) (lf 7852564549) (lf 7852564549)) (lf 3162407)) (node (node (lf 1035923583015338118) (lf 123159664312364) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 1004410480452206634) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211047) (lf 7305676356389798494246) (lf 7584211047) (lf 7584211047)) (lf 3391835))) (node (node (node (lf 13758603403) (lf 123158188548160) (lf 13758603403) (lf 13758603403)) (node (lf 103916265447603) (lf 1008923977160769600) (lf 103916265447603) (lf 103916265447603)) (node (lf 64327672045589) (lf 891820484734795844) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775456441) (lf 972880879511273532) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237127) (lf 819740899725983772) (lf 1237127) (lf 1237127)) (node (lf 102816351084699) (lf 120959097626716) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853197) (lf 1004421478253002834) (lf 14832853197) (lf 14832853197)) (lf 2105473)) (node (node (lf 1826977) (lf 15033073704) (lf 1826977) (lf 1826977)) (node (lf 112713432342661) (lf 1004418175557320724) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257863) (lf 1044956066809085960) (lf 15638257863) (lf 15638257863)) (lf 3211577)) (node (node (lf 32438613270539) (lf 1008923975952810030) (lf 32438613270539) (lf 32438613270539)) (node (lf 51132458688581) (lf 1099000916034355242) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723024) (lf 990883183661285414) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3342697))))) (node (node (node (node (node (lf 90119) (lf 3539313) (lf 90119) (lf 90119)) (node (lf 102816082649227) (lf 900819993112264756) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832738507) (lf 1004406082942500914) (lf 14832738507) (lf 14832738507)) (node (lf 17248952553) (lf 8560280133385698639910) (lf 17248952553) (lf 17248952553))) (node (node (lf 85771571773572) (lf 13423370324) (lf 85771571773572) (lf 85771571773572)) (node (lf 134702322573461) (lf 963882483865796684) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215052822) (lf 107757508788287) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641238745) (lf 8560262131081817030716) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12282159239) (lf 918844285615964188) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 122606686879752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008927827197264028) (lf 1044957723190165586) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 2105585)) (node (node (lf 1237135) (lf 1117012562409111592) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 990873288258060308) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 7748380189865518874644) (lf 16577781927) (lf 16577781927)) (lf 3375425))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 16040452239) (lf 927840484922605620) (lf 16040452239) (lf 16040452239)) (node (lf 1071978770998050958) (lf 1098983324385181746) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 7969840214434912895026) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 981902377450422358) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957911) (lf 1117010368754810966) (lf 101717107957911) (lf 101717107957911)) (node (lf 189121973370964) (lf 1098986074036666436) (lf 189121973370964) (lf 189121973370964)) (node (lf 2056411) (lf 9003056050843736145988) (lf 2056411) (lf 2056411))) (node (node (lf 1269787) (lf 112155286667304) (lf 1269787) (lf 1269787)) (node (lf 106115557187741) (lf 122609103093768) (lf 106115557187741) (lf 106115557187741)) (node (lf 876645) (lf 1099000919389798492) (lf 876645) (lf 876645)) (lf 3326211)) (node (node (lf 12953329809) (lf 864791188308672556) (lf 12953329809) (lf 12953329809)) (node (lf 8486430125394151096454) (lf 882810541465698342) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664621465828) (lf 8560117993903508357140) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3260743))) (node (node (node (lf 4764803079) (lf 15033720872) (lf 4764803079) (lf 4764803079)) (node (lf 11289668611578937106450) (lf 918844287360794678) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 102158438020456222074355730) (lf 1004421476508172344) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 9002857885863061717048) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 123154966315024) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 1008923978100293710) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357961242) (lf 1098987168514957382) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2007261)) (node (node (lf 33537319477269) (lf 123157382332456) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564859) (lf 134148203995144) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 990883183660941320) (lf 1990891) (lf 1990891)) (lf 3391773)) (node (node (lf 30239724199943) (lf 117661166649388) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829979623499) (lf 990896932522786854) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772246187) (lf 1098959680724140052) (lf 15772246187) (lf 15772246187)) (lf 3277139))) (node (node (node (lf 1171595) (lf 109964250480692) (lf 1171595) (lf 1171595)) (node (lf 64325524299827) (lf 963872580610719802) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158341) (lf 945859282216828988) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926621122617) (lf 9002983986652628320312) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 83418980840616371454885892) (lf 837755296490520604) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1116998273120780468) (lf 1117024664016584816) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 51133398294605) (lf 115455096930384) (lf 51133398294605) (lf 51133398294605)) (lf 2056439)) (node (node (lf 270363) (lf 112163608428584) (lf 270363) (lf 270363)) (node (lf 680003) (lf 1004410478975811604) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 945863679390810120) (lf 15638241477) (lf 15638241477)) (lf 3408175)) (node (node (lf 7046766631) (lf 6715425586424339398702) (lf 7046766631) (lf 7046766631)) (node (lf 129207314800843) (lf 1004413778987139114) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 828753596270444582) (lf 16175194343) (lf 16175194343)) (lf 3293533)))) (node (node (node (node (lf 1138821) (lf 3309941) (lf 1138821) (lf 1138821)) (node (lf 1053944578863022218) (lf 837768492375031860) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1679557) (lf 891817741525762098) (lf 1679557) (lf 1679557)) (node (lf 7852679251) (lf 7231970447087142141994) (lf 7852679251) (lf 7852679251))) (node (node (lf 112160656146564) (lf 131954818441328) (lf 112160656146564) (lf 112160656146564)) (node (lf 134702859460757) (lf 1117004871196672076) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441649815) (lf 945863686705791044) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956185273) (lf 909834882237677636) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14563860629) (lf 1008919576698273820) (lf 14563860629) (lf 14563860629)) (node (lf 35738222026805) (lf 122607492284424) (lf 35738222026805) (lf 35738222026805)) (node (lf 778319) (lf 990910671653404760) (lf 778319) (lf 778319)) (lf 17249018081)) (node (node (lf 1826959) (lf 819750793317302316) (lf 1826959) (lf 1826959)) (node (lf 12027736546106338197510) (lf 1044957719029415956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642281) (lf 6936777493816350752788) (lf 66528037642281) (lf 66528037642281)) (lf 3506497))) (node (node (node (lf 73733) (lf 123156242235408) (lf 73733) (lf 73733)) (node (lf 16174817455) (lf 981883680853753908) (lf 16174817455) (lf 16174817455)) (node (lf 44535523155985) (lf 882810542673657912) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724918087124272185396) (lf 9002893911361545863218) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1187857) (lf 123159933378650) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 1008919579919499340) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272279) (lf 1004413780866187334) (lf 15101272279) (lf 15101272279)) (node (lf 16846250203) (lf 1044946171204337738) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 15032746024) (lf 10537361555) (lf 10537361555)) (node (lf 12685107357) (lf 115461539381256) (lf 12685107357) (lf 12685107357)) (node (lf 843843) (lf 747678904554258440) (lf 843843) (lf 843843)) (lf 3293449)) (node (node (lf 1400995) (lf 1116992771199516716) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 1004411579695415334) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621449416) (lf 7969840197942238478356) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3244363))) (node (node (node (lf 11208417415) (lf 100066497314860) (lf 11208417415) (lf 11208417415)) (node (lf 102816619602099) (lf 9150503894947532996662) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970954113218) (lf 1098979471933562936) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 8560172056890246201400) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 1008905282241593360) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 1117015866715603022) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439131) (lf 945866978798223434) (lf 121510733439131) (lf 121510733439131)) (lf 1153058959936684220)) (node (node (lf 10478164998020239958042) (lf 109963377033256) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11806492703664705601592) (lf 860280997248581652) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990819) (lf 1044928579017981960) (lf 1990819) (lf 1990819)) (lf 3473695)) (node (node (lf 10847144912192706764806) (lf 136352864600108) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 58829174300683) (lf 1098969576328912934) (lf 58829174300683) (lf 58829174300683)) (node (lf 1974501) (lf 8560262109091584475156) (lf 1974501) (lf 1974501)) (lf 3490135))) (node (node (node (lf 11476787339) (lf 1080962877555081268) (lf 11476787339) (lf 11476787339)) (node (lf 4094107701) (lf 109964048367680) (lf 4094107701) (lf 4094107701)) (node (lf 64327672078421) (lf 990895278490615868) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955258445950943288) (lf 7969876248729490063420) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 99516339626131) (lf 819740897712635932) (lf 99516339626131) (lf 99516339626131)) (node (lf 32439015923739) (lf 105015306608690) (lf 32439015923739) (lf 32439015923739)) (node (lf 1567303803656110156) (lf 120952655151184) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 2023663)) (node (node (lf 778267) (lf 15034023976) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 909808494965243924) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 972886377069330440) (lf 1892455) (lf 1892455)) (lf 3277107)) (node (node (lf 3825541129) (lf 1008906383766503470) (lf 3825541129) (lf 3825541129)) (node (lf 8043708269824413548682) (lf 1004421475568648234) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943791) (lf 8560136018197622521894) (lf 16040943791) (lf 16040943791)) (lf 3195235)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 25841409253391) (lf 927851486481334324) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465358) (lf 97862910869554) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 8560172049193664806954) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239499) (lf 1117004870861127756) (lf 3154239499) (lf 3154239499)) (node (lf 1098979476296319124) (lf 123159128375374) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061571270) (lf 972885278027612228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360888) (lf 990899676335702084) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14564139157) (lf 1008923974744850460) (lf 14564139157) (lf 14564139157)) (node (lf 33539064504349) (lf 122608163454984) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 1098997069152944216) (lf 1827023) (lf 1827023)) (lf 17248821441)) (node (node (lf 4362346513) (lf 123156979630124) (lf 4362346513) (lf 4362346513)) (node (lf 113812943986823) (lf 860280998456541222) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196226605860028456) (lf 7969795161945964691476) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3195205))) (node (node (node (lf 565253) (lf 123158389817372) (lf 565253) (lf 565253)) (node (lf 16107700398) (lf 1008926175378751540) (lf 16107700398) (lf 16107700398)) (node (lf 1513254010252525584) (lf 1004411580903374904) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16712114419) (lf 1044932977064804402) (lf 16712114419) (lf 16712114419))) (node (node (lf 1187983) (lf 131956429316208) (lf 1187983) (lf 1187983)) (node (lf 9076653869361651826838) (lf 1008923977966075980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272265) (lf 972886377539240006) (lf 15101272265) (lf 15101272265)) (node (lf 2056413) (lf 1044950569250865232) (lf 2056413) (lf 2056413))) (node (node (lf 12550627475) (lf 1116988373152940072) (lf 12550627475) (lf 12550627475)) (node (lf 12685058205) (lf 118753631862792) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 1098959680723648520) (lf 1925349) (lf 1925349)) (lf 3457297)) (node (node (lf 1315106070263595048) (lf 123157785034796) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 118760746303684) (lf 91265841102886) (lf 118760746303684) (lf 118760746303684)) (node (lf 1958123) (lf 7748515297854340235284) (lf 1958123) (lf 1958123)) (lf 3408207))) (node (node (node (lf 9740061023700435124228) (lf 13086916652) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8929061901273753084066) (lf 1008923976489680950) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8929206034056095482002) (lf 1004410481660166204) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 972878680488017976) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 1008919575892967440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 131956428636244) (lf 12416639157) (lf 12416639157)) (node (lf 120410684874907) (lf 990902975072010314) (lf 120410684874907) (lf 120410684874907)) (lf 974943)) (node (node (lf 14832345243) (lf 1116992771199516712) (lf 14832345243) (lf 14832345243)) (node (lf 12953559225) (lf 1004400583371014164) (lf 12953559225) (lf 12953559225)) (node (lf 7852597349) (lf 882806686598234120) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 127005875298439) (lf 123159127375916) (lf 127005875298439) (lf 127005875298439)) (node (lf 99740291179273090748661770) (lf 860290894329774122) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957100675276) (lf 9003056024455457079316) (lf 131957100675276) (lf 131957100675276)) (lf 3277145))) (node (node (node (lf 13624500363) (lf 123157785894970) (lf 13624500363) (lf 13624500363)) (node (lf 7852236853) (lf 9150503900445091135552) (lf 7852236853) (lf 7852236853)) (node (lf 64327403610133) (lf 1098981670956818492) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775554777) (lf 7969885255928744820796) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 810733704834072708) (lf 123155771654172) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916399648923) (lf 108864469721158) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890977997) (lf 134148203995216) (lf 123709890977997) (lf 123709890977997)) (lf 1958079)) (node (node (lf 1319063) (lf 123158993141800) (lf 1319063) (lf 1319063)) (node (lf 11953940561512599404548) (lf 122605479264276) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6912794663) (lf 127550328799240) (lf 6912794663) (lf 6912794663)) (lf 3473719)) (node (node (lf 1400875) (lf 918844286823923758) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1044940128319766570) (lf 1679437) (lf 1679437)) (node (lf 8855513644349823500462) (lf 9002893904764476096550) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178857)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 11745452175) (lf 1080973873812209716) (lf 11745452175) (lf 11745452175)) (node (lf 131405532717199) (lf 990896933328093234) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 7969822200036403380274) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745239183) (lf 119859854393428) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 131954818023508) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 1004423676336767044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854496202495295672) (lf 8560235113882099269700) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 972878685320429716) (lf 100059182366760) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738221912093) (lf 108864469516296) (lf 35738221912093) (lf 35738221912093)) (node (lf 9445746397716005191840) (lf 1044956066809110620) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3219847)) (node (node (lf 15100813469) (lf 98961684070444) (lf 15100813469) (lf 15100813469)) (node (lf 127008023109831) (lf 860288695038050342) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803301) (lf 7231952420594004721684) (lf 136905372803301) (lf 136905372803301)) (lf 3342661))) (node (node (node (lf 1105927) (lf 102265520603176) (lf 1105927) (lf 1105927)) (node (lf 16107700368) (lf 900825490804703286) (lf 16107700368) (lf 16107700368)) (node (lf 102158438020456222141603906) (lf 122607895183416) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641205941) (lf 9003001997752602951730) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5570207763) (lf 702640712344371216) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813353) (lf 981897974504915022) (lf 31339772813353) (lf 31339772813353)) (node (lf 1794139) (lf 1004423676470984774) (lf 1794139) (lf 1794139)) (node (lf 17248985277) (lf 9003002015344788996178) (lf 17248985277) (lf 17248985277))) (node (node (lf 14698373275) (lf 109963242799144) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 122610311200776) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 882796790993436680) (lf 1925351) (lf 1925351)) (lf 3277077)) (node (node (lf 1368103) (lf 1116998268757737516) (lf 1368103) (lf 1368103)) (node (lf 127557845983428) (lf 1004418176765280294) (lf 127557845983428) (lf 127557845983428)) (node (lf 16040943819) (lf 9002902902068126203924) (lf 16040943819) (lf 16040943819)) (lf 3342673))) (node (node (node (lf 1188972292932182020) (lf 95663149309998) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1482805) (lf 9150449853951027707962) (lf 1482805) (lf 1482805)) (node (lf 48933972369429) (lf 909830485197799484) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 8560235107285029503032) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931262867980292) (lf 1080987065535823888) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526453) (lf 1080987070233444438) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675162) (lf 1044957722653294666) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105591)) (node (node (lf 12684861589) (lf 109964048203816) (lf 12684861589) (lf 12684861589)) (node (lf 9445602264933595545760) (lf 846758100181942292) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 958565) (lf 103359462211592) (lf 958565) (lf 958565)) (lf 3309863)) (node (node (lf 1035927981061849222) (lf 1117010363385823276) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509478091) (lf 891817740988891178) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211023) (lf 7453250308979743342630) (lf 7584211023) (lf 7584211023)) (lf 3490139))) (node (node (node (lf 10537279621) (lf 123158390112320) (lf 10537279621) (lf 10537279621)) (node (lf 101716973740181) (lf 1008926176184057920) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 1004411581708681284) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775325369) (lf 990895278289190972) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1499287) (lf 900822190524940316) (lf 1499287) (lf 1499287)) (node (lf 138001260109979) (lf 105013292728328) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832853149) (lf 990907373118521426) (lf 14832853149) (lf 14832853149)) (lf 8658034801)) (node (node (lf 1269911) (lf 136347495596072) (lf 1269911) (lf 1269911)) (node (lf 1026932878649893058) (lf 972882532805312532) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257831) (lf 1099005860212703240) (lf 15638257831) (lf 15638257831)) (lf 3277113)) (node (node (lf 58827831877675) (lf 1008926174976098350) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132727140421) (lf 860288695843356722) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577380161132323209296) (lf 1044926379995037734) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p28320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37ce35384ff0d9d114e1b784529b1337cc6fa847f1b1137ce23b84731b09361e7d78d8708fe37ca7d7c46b08ce3612701c1011c053a762358e9c9d3f11fc2358e9e9f5b04b4350843b098d3eae0d0811a9f531aa41824fa7894626027d2c5150a2212f27d1c57f0b5517962f385e50aa53e861a480ff05613e7e2bf85a69f3b08741054ebf8aa6169c0488f169d4b375475284691d7d3d5e1b0803501ca3d5c1bc44538c4a114a701c5150cae0e6424e4df79b16380c2348df69f372e5468684691955114e06a84529f3300e47824f978a8600740ef4f958a2212dc0d287090a3d3e4e01d8ee2860f0d1c1834f9182ea05fc08d410588aa113c08284b309393e3e0be818b02353e367c08f8b833205fc0b24f89819611527c3c25d0052081c09d83089f0b144c28a844e9f07161c2c186fa9f03066408d4f7f86de032c2294f7d8d520c1a78bc7071e2d3dee385835e9ef30dbc22947fb8ae6011c2ca805d0ff61cbe3f4872e9eef06840914f7581fe0ada7b9c36b076215f41d34f71835a15fc0ed4f6f868a068c199835e9edb024c10d4309868e0c227b5c3470d520c227b4c5c700ee083a7b3c5590b2917be2f985ef0aa50dd61b083748a471c4c2914f658ab20de27b1c6e70dba1a727b0c10109353d7e0ba817f02393d7603182048f3b1fa43ce4f5b82ea05fc0914f599e1603923a0c7e90e813d5e3cf87438f0a1d0a401c5891005053606e814c9eab158c2bf8090884f144405084269ea70d1438b81ab06bd3d4638b85209e9f17841a1809304313d3604887050df53d2e1b585170a2a0eaa092c71702491a3e33e868f0df53d2623b80e48407018c101476b90361daa092c5110356148a090c12102ee04927a3c0d508ad3d16018837700b23d0e39287969e8300c41bb4f3f86d6013405583aa83bb06b4029822503b93cf6152880287df01b41f74f3b8a2a2914014812f03213ce63c3876590461d923a3c81f0e8d3cde0d18ef18202048a3dacef10f69024635286a30aa50236046800f01213cd60d681dc9e6701b41f84803835a200a798c5650d12169a77dc51701563bea797c06d07e53cb62b185bb0bad3cae01c80c500513ca607f81a305b2048a78dc6a1025a0bc278cc3470d623c5e2f286fa9e1b144c1a386b30df5398e31280d504b1397630a85530c9a190a726c26d08fe02f407347f98ab606ea3aec05b0e5b1d54392c81d0e590b361668f188e3f032438dc03902be03da166c5550a7a14e42b48e671ab600bc7868e5506ca07cc3928de90aea01142b58e4d1e4e1c6c3ae81cf053a1c7c0dd825f04f609ac6d282cd1c3d1c7e3aa871f0e5a1fe478b47a1808e0172392c56b1ab607cc01785691cce155429e85391e361c940dd825f04f609dc1358da51c86387c0648259021600e40af81230342175404847259e36356c7268569005e3c3472a83651cce15543ac87250f3a0ddc1bc83f707fa11fc23387a11cc6369472e803902c2124c09181a101213c6e2c6853b0a6a3c6c3d0cd5b1c9a07cc0178f0d1caa0d942b48e670aaa394c2b98f270e361e82793c7530f2a1fdc0dd83790c5616523d0cd5b1ca6011c0178f0d1caa0d943d08ee51e3b105472b4f1b80a60efc1d44f178aea07b402281cd00b63c7c2c9469f8d521bea34dc69f0dbe1a6a786cf0d06c23c72786cf1d08123c3473185691cce3c5c1b8858d1cae0efc1ff8a849e1b15a47338f1700da356c78d87970e3e1cb43ca871b0f823c9c25f84cd1e1a39746d2860f088a0024202803902c2022405781f300b53c9e036853b0a6e10141f94f1788fe11e42338da51cc639740658f169e37155429d853706ee0de41fb847908ce3c6c1f94f2583e606e278bc53b0a72119c78b4f2388fa18ca790c277042606f278fc215015e17e411c4f1d8ad6393278dce63099a3972390c721101a18ca78cc5631cc93c5e72e84cd08a91eae3d5881b0f293c562b081b89e27157401a847f06f5181e30386010df53c462af827b03793c3e32d810b09353c3625f84cd1cba0d9c30780bf08893c2e3ab873f8ffe1cfa784c6750d021bea3b9c6730ee6208c40a4f078d4e137a782c06b010d3c0e28885228cf719ec346c68d0df53bfe1b68efe9e03044c08681909dff171c03b83f087070da41d983829dfb1ac418240c780d6087410640c5818e03140c84eeb9dd61d7277dc5f5084d3be628b85f508553b560d882871da93bde308824a9deb03fc16b811a9de7145c21345ff8db617fc4108ef190462002777c81b0f550e161b483849ddb1c6c3d04eeb90361fda76dc3691db51d8640d87609dd31e8c3d64ee7820206423e3c7210f8d3b962b9838e9dc7102c1c24ee18b2a3b7e38f87f88edf1c843b747a38e3e1e8a76ec36907053b6e2b683849db30d5c19c476d90361d723b1c76d10261d8a76bc5750b291cde4028736948b041408480288207041c081802892cb03f407d802892af1a9c09a84de9007014c0ef4353867a0d4a394c729100617f24a6c27f059b032412c42bf857e0b2c15e82c912ad0afe1668a45057e2592166c2c1059a253276ac0c90c360962769c19901fe048a768c131026a0fca767ced11d9e09cc1308e2a9da309bc7684ecf9d9e3b4613b82651c413b3e70d826b1c8d3b362168a969d97012c02781909d8b00ec7624ec9807203da763c36108ea0dd2762c4030709) (ReplayFast.packedGroup 6 0x1272822c1f91e9e411417943e587ca04f4270504b83261cea824c6dd0dc21384823c1811de541163c08766a08700e4043504182023b1a263c12b098d40fe0c084e0a07b3b7c3f6503b9dbe1e5a7fec19f1ff940e601d8ee2a06f06a43848520a06b171c77950338b0a0ea27ebc6a71fad40c63898fd4a05f1044046502d90060ef2815c0ff023d40a629b85470c85409e0cc8164a04b0e5c21450238ba608fa810c3930769407e6bb81e71a8540762b28642a037174c04650198e123f5280bc5010a41053e1a9814f0e931d243c7423d8bf208f280ac47f20273fd41bc4f658e123d92808c101093d3cee03f8f3aa01f04bc0988028a01b18647bf47b78fba1eda805c1331ed5402632986fa882f0f0c2f18416a00f187c37d50058bc60862801c59520033b7c3aa4fff8dde08aa7fec7130a413fee2de820a9ff315b476e4ee78a2a3b9a7f5c1971fd53f960788fe49fd31c0c7f44ff78e1214047b64ff58eb61e7a7f9c1870235132635083c309913fc608182b69fdf1acc2714fed807202227f5c3531f9202ca7f4cfcf1fcf3dd42fe4fe581d600a27f1c179030e04727f0c3950aa53f7e0b382f29fbb1c4c7a24a3b8ad60dfa510ca2114753f6e09a84e09fb316241d44a218e1228827ebc3dd09c13f560d285209fa70e1c1db4fd187ba3f3609f86b309c128867e68a209f9f06547e54fcd9e8a28ea7e5c70306a53f2639c878e9ecb140c7b24fad9df608e27cec0d902393e1e036808e9eeb1e444034f6d835214827b2c19f0a413d562f1821a9ea31f1c3cd4f49830e048a7a2c4b71e830694781474d833e3c0a391c7230e993c9e2b185a68e7702cc2fe873b100d3c862f484289e2f15747e04f118ffe14ca772c5631f3d3b1e1c9849c816b025405a4e4d81aa189412d482b83623e1a414c55d1e4d04161b78104904f0d247ba482586c23d12411c02d1e9120862858fac903f00c47b2481d8d4a3c5a40dc1ad1f39205e1a18f6c902714447a8480d835a3d52402c3611e81080e2da82028fd70d8c77247e980663c423efc55f1e410f6e01a8e4c818f06bc0634355867a0d5210cc34304310e461b283da87170d8c1c5434186c60e42151c3410545086e1a1821a87af0d941eb4351867a0d421a7c33d069d0d3619e834c86ef0d841bb4793806a3b1a1b9c36106e50dee1b0837a88870d9c221438d86c60e321c7c363071d10fe1b3843e888f0d9c223444186ce1102264c50b0991105e28784168f231e4c3c8477b8f261dea39dc7930e7505ce3f581728e931fac3a447858fd61f7a39cc7eb0e71002e3c2800a8eb71e143ad47318f0a1cc2391c7e90e451f9e3f487e68fb31fa43ec47c98fd21f22032c80500c91da640287688f9b205c3e647dd903e1f723c0c81f0f011fbe41187ee8e4f208c39347ff8ffe20323f2c7ff0fc91f5e3ff87d68f071ffc3c1477f8ffe1dfa3f1c8130fc51ef640987bc8f5f204c3d747d3903a1f4a3ddc81d0f751df640e877c8ea3206c3a8471990361c623e0c81b0f811b6e41386da8feb20ac36d47f3904a1b6a3f8c8290db51fbe41086da8a671fc429947ed8fde14ca3a8c7ed0a651d3e3fa85328e9b1fcc29941738ea205ca3a5c74f02e51cce3a681728e4f1d2c0b940658e660192005c72700151c8e391800a8e3b1c7400547198e32002a7e3c03d07090bc619f82f085e70cfc17944cb8a16132a263c50b098d12162868484890f143424344198a1e10621eac36507a90f661b283d887a70d941e9444586ce11127dec1af1f793b8e1b48ee29f6b144c7da4fa9868e3ea2783c5131e0d148e28885229ef70d147bd4f9386d23e4a7b0c5151ec13df61a38f7c9f130dbc7c44f6f85be3dba79ec5891e793d762da8f5c87df0db41f74f478c4a3d1a797c36d1e5d3c4e1b08f129e370cfc78d4f3386da3cca7d9c56707053bf61a38efc92af13fc4ab422b869608aa215c517085508260d78208841b06bc106420b835e082a762c36d1d890e061b4838089b7144c26d437f86d20dfa1fac36d07e90fb61b683ec929b06c44a644258a2e1092211c517084510a628b842885670d2415942b786920ada15cc3490571113e1b7844e86170d1c1854305868e0c12181c3470605077e0d681de83b706b40ed41e1835a0782107c1af041d09560d8825484b306c412c445786de115a228c36f08a107660d681d887530dac1d4449f8a2a127a24ec5150939126e28a849a85630d2415842b586920ad212ec1b104b9095e0d8825684b706c412d4211835e08421d5c36b07550e9e1b583a687470dac1d143a586d60e921f8c36d07e10fce1b683f288ab0dbc22a44978a2a125a24cc51509310d7e1a2835e8a3f144428f44e38a26138a26fc51309bd137628984dc89c3144c2704ed186da3b4228ec5110a39146e288851a8a4314442904f9786d63eca6fac2dd1be9380e2598e029f0b0dbc7c24f69835e3da22a8c5511f2d3c3e28a8f0e9cc706c47314edb807a3b6a0eec58903b93f1605f8f568ef31de43e7c7eb0f9d1dd640b87749f87045c1df4fc18c623efe1bc879d101d37de05e8f569b0f361c6fb4fbd843e01bc1064fbb8e82203a7dcc5870afe1a5a771c56b1dc53ede2e485cf0aa53ed609e8f069f67014c2c483aa9f6306c435486a304b9028e05380a300510de61b083789f5f150c00e8f349beb0d2432880ff0569)) (q (ReplayFast.packedGroup 6 0x2f2e3e48758978f0d241a58385001a07625daca97085e23425d8c34906962e9e2c4805303c12e8e1a4834b1ee12e7e01982711e152d2e29f801703c1297e0af86ce936316ec797493393622d2c4998ba714be00f41c289330ad62e9a52fc933081e2e9a4a2c34b068a08d2499ca5f178e24cc1ff8bb4926700dc2b08a5f178e26c45a5894504be24cc23c8bcd051e2e8c8548bca926700dc2b089b1169624cc4a2825f06f61e7c3cd875b0ffe06ec0de90a917460a241478b9f179a0b3c857863094bf251412f8a5f21862e9c2b08037037a1d643ce837721862e9c85d8bb513622d2c1fc8bb1007205847c350c3936243045a550bb93622d2c85d8ba7218300f477150bb87ee297c4a2825f0ac200dc5e5c1bd160b1d643ce8376937715cc1c549b1936226ec5e6847f174e15ac5824bc1899a3cba582c9b113762f3423e8bc708fe3e4c5d349bb9362430401980d9128a097c0c4817b160a2f1c23d8ba713761d643a080df02922e8c145811a960b4304019894504be2c143ac87412186037a1ecc0630b6a0f624d8d0c10066251412f89b1178e3d64582ca5f0066251412f81bd0fd215845e689bb174d297e85486cd174526c6019894504be0d2c1a289b1179a157c58281bb046e182452f8bca960b26c45e690af0abe251412f89f58e421d5a4d8d0c10066251412f89b1174e3d644ddcb05006603644a2825f031205ec4dd855b179627d40da81ef173e1a24304811d17770ecc2d649f5a1522f024ddc94504be26ea4d8cb050066251412f856113621d644ddc1bd037642a40f78ba305162e7a4d8d0c10066251412f874101ce05245e0493393ea26c45d1894512662f3414590c6926726ec5e390ad1796156c4a2825f126627d401981bd0eae1ffc8578f22937726ec81c8ba693772eec5e6893313ea11fc4dd4bbb93621b2c5d14b9b8cd211dc31849b1977626c45cd4bbba1722eec8658bcd215a2f2c2ad894504be24cc4fa8033037a1d643a090c12176039c2348465174e43345e350bba1962f348568bcb0ab6251412f893313ea00cc0de875902922f1c85d8469174e43362b68f92a1970c348568bcb0ab6251412f893313ea00cc0de87570ffe036431390af053242e45dd846b0c6527d65a5894513ea09fc5cd828913622e8a5cbc7570ffe18b252fc1f3160927d65cf90ad179607c44998345124524ce8568bcb128a0d1c37286f306960d1485490a717462e5c4998b4b05120a3c5cf8bcd0d2e19ac52f81f913e9432620783849267430401990a7172e42a45d190ad1796156c4a2825f06960d1458281f303761d4c3b590c7051609f45e68b9b215e09340fc8932a18f0364862c18902f6046a861c6c9174605243638bc6a1771d0485d49bb868a26ea857c611215e2e6a85dd0bb218302fc05e8bbb21722e6a85fc03301c942f62b3837ea17700cc4a2825f01c942e61a38349216f0354312825ca16b159c859c3b306fd42c601d8384a15f0d1c1a4860d0c1e097406a8bbaa15b0d2c1a28609046d3ece01e8fb2a157000c00282050ec609324d8c9b12153084c85449b1868e0d144d882eb21532e5c853c34706963fea852c61b04ad428e0b08ec88ef31de483750a18cd22882785c0e51e161fe284fc573008e0d0284ec0332133039478581baa11f15cc7b349e789123dfa4a2c9e71736423c4a250978c62424e3ff875693cf0d1c1a2894504d209945a58ba31337057c19c494586920d2c4a289e7068e280c4cd81f91ff62e5a848d09305cd2f063648ba2928b25145e083452132425c848834b160a42745e58689179a427c11b85a31431427e239846f174e2f1c2b38f92a13b00bc1a290970cbe42441a5855b03e61fe43ac87550e5e3b7c02f8597047b02bc11e4945a1320aec84b865f2122128408b8693096a2d2c5e58b050066156c0f987fb128a192407c906f0ef2121a84cd091173e425c37286f321321a6425c8b0503de251a84ccb9f212e4244372817b068a426416181f117961a1c7818a14a1334244372817b21323c0c4a3509b8c323e2284cd091212e12ec49f5095831205ec84a5097a1220d241a28a2105ce2e7c16282c71279424e37286f3212e1a5a848d091211e2e6c1a4834504c209ac1328b9f179a2e8c173868b160a424c1a386e502f61b2c28f895ca12f045c34a50958d160472847c3470692423a849c1f304d62f2c3448bcca1230d1c1a482431736423e12b90510c362d2c13d8bcca11b1c0c7f5508b95562a5c21888d09feb3fd40dc4eb388760f0c2738eb2a00f188c80350899b4209ec72d41b5806606d2843c7131ed942160d48522a10705fc27150818202047283fc02f03de157c139907d80ba41ee39681baa0f304fc35984dea0ef026c04e8028a0eb069480bc709202d3f267e48354902706ac40950738cb20ae20cfc19f0a3d41c60d48f02a0df192407c82a2a0db15841bc506b819e00a2795c06b035e3caa834c10b093d19c63228670819f034c0678190a0cf0d1c0998190a04b02a42f49024a06b04cc1844ae7841a17b481a48e195ce23842188acea0cb17d40558428a0c7097c8288ecea0c30bcc82e8352a0bf0bcc82ec7810f11416e03590598b7a0832805c32f2015415e0998f7c8b5f186c321414d825613a40a645ad8b5a14d42d75055808a073a829c5c5041d41460648254a09f042c24e504d8202) (ReplayFast.packedGroup 6 0x926124840f0b6524ce33685948b672f7c59a89330b662e8c2ad824907ee2ec41bb87951dde2ffc58f8b0908122c8c59480630b6a10541eb4bff8f3e1d6c4998bdf1746156c86381f317fe1fe259ac9330b662e8c2ad90c704920fdc5d88c7b17b22c642048bff03e6320464487f900c616d420a8b350ea52f7e01b802f1632103c1244bc7877a3b725d1d0c712662ec466082490dee0634372817b081e104420485210856336c67983b9082a2a5a5a5c5730b252cd677783d6960b003476e4af78c323de21c1c5650705282e05f80e48feb2c140dd47eb8d0e048a124c933174609223c1c54704211dee05f8347069242e412e861b1a111bb613981ba8ccb00c41bc8f4300b519863cf86298e6201722d9c34706920d2c1058b4b041109265e382490647156c2b08ca084932f1c499824917623304650818d06920d2c1a281d903b6005c29f82371e420fc467983b919b610541fc8a82854718f434b424992662f1c5058bff06461bb41b080370f0606ec3a987590eaa3bb43b5872f0f3a3b7c3f58805103e11fc59a8c351ece164c33086650c521d442ed87a1057624cc5d8833b15ee429c5b48bdf04fe0a242d98c0f18b21fd4175877b049a092406082a2986b0d241a5856f03b52cd65d8834906962cd42b7857303c230d401f907e966b3d9c2c9866b186a011c1c7842d18751fae5ff8a0b0f0600dc0dd87590f3a189c5d88b1f1a3a0de459a8a1a8f0700dc1b0834706920d2c0f981d903b6437c86b800d002e14fc58682110c222c243c187531dda1d442da87ea8f070d1c1a5821116121f7c58a8337011d1bb65e386ed178e33143c181ba998b2f1c3ac872f12662ec463d8b19197700bc3d046ed83e62c62191c933178e282c5ff86ed06461ff43ad81bb036e00dc0198ca716c6429c1478c4d97b2084c62946ed83e207cc86f8b11168a2c64586828d15fe1b1c05e8b3b08f63d5a191c933178e2ec41918c7b0ae6164c4998bc717fe329c2b485f9141618e436386c918a6175c5d88c7b06c61bb41a3818306920d2c29f85bb0b7a078464084e117b200fc00c80630426115412e8b19036e323c604802f0ea6030c38c4783805e2c62191c933178e282c5ff8bb1006e06ec3ac87570f3a1e0c1bc8377189a33148538bdf1a062da4143828f0d8e303c62c8cbb05d6084c27683229a2714d429f85d6989b24cc5e38bff006e06ec3ac879d06ee1cbc3d08c4c996b0d1c1a48c6b81920972626cb450d8e2cec1ff8b2894ab0b0c52a4c238b763cca505cbff17621b943798a0b1846330463d8cc506c200dc62686950d2e2c7c0f981bb0eb21e7440f847f022e2da2626cbb121ba303c51086690cd632d461a811718e62da2611c34906960d146268c6b1a52308c0ec82e7007e2d0483f8c4a984731ac86e8c230dca1bcc34b8d2921222e2c639c47f1bed31ae37286f318d631cc68986949a3b00dc87181ba9a2712ec25c8a1c98e70d241a282e6966b19a423f8b35022e2bfa635c0370dca1bcc34b8a211436306e0238c6a94372d143358b1094172ffc5d88c73141600cc5ff8bb106c2286c6608c1b03e606ec3ac879d103e340e23d86c71975306e5d88b1e9437189c60d80d906920d1450d8b41211e07c4588909505cd286e05e90d51eae11ec3638d1c941b00cc0f7907c9417189c5ff8bb12002306c86d8a0d21aa2e2c50d81171896282c8538bf694370624379849d0776344c50d8481201a340a505ca0b21c94356023803718d707cc83e4a0d8c4e306c5ff8bb1068e33045b481f3214e2f7c50682bb022e31ac1dd90d4941b2ec461a8a0b0d923162505c34706920d141758a0b1406283416283bb0976288286dcbb116822c7c313900118362ec41a383490696423c0f890db03b2076c58880170a7e2bfc08b821107762c2486ac2eb1419423e86b803706c215a4376818306920d2c0dd87530eb21d54776879d1dbe0ddc847865f0c861b1c2a0860d0a8e18640f0875109be00fc00b838f07e60f145915001976231ce63d8c4d99422c640f9802f008e41f25ffc25f21ba2ffc604900104ca329c3648c5297ff097c5ff8c1b04ca09a413090db189a31ae01b8bb10d921b1c6398c5918562d74636811718d611b41bc90d5162931365c890911899436e86d8d2903e62d1286dd0db21cb1b2463950db83e61b2458a4c1ba1ba2ec461390db1846306c0f98b0c9837439401b8c1b037143968538bd304261b246014c1b8ad21d643aa879d1dbe0de4847865f0c8618643638c1b08c2307a5ffc25f21ba189c135827b04e62ffc5aa909186920d14848500184d630222c8d0010b21438e3aa8edf211d438680981baa1bf0d1c1a4834b03b2006412e854103b543761a383490696095c12a854100320782852c3470692329c8528c08a1b70d1c1a48c0f214a331286ccedf0b251fae5d88349069607640ed803f002e14fc58f8b2307e2104c3f550d7976215cc58f50d38062434a86ac02f0ae6011c1a583450f3e1e5c3988edf047b016c11e8592a1a7011c7b850d1868e0d2c2e3807704212f1e499834906962f1c29a81daa19f00bc13587f8a07b40f42ca50cba002164a863cba31265430e0068380a17716d41eb50af801a0e125e3cbc712652e6e2ab826d173542a63e387a6a007156c80187f89ee31cb402e4f0b8e5a06e25e6c0bd04d23c2a5cdc6111735))) (q (q (ReplayFast.packedGroup 6 0x71c23d82a0838f039c1008247038e11fc1e486c91a450f2623f847508d202f413482010ac200dc1b082490dee06341e481bb0ea61b2c6848d17168a011438c806319c2101c2668b1107de151c227848908510f2612481e50d962d120e3c24917162e1436581c717220f240f28afe879311cc5bf846716f2158401b824903760f243a9852b0ade15dc7778b69076212241d183a90826006422884bf099a2db40318390848f09240f38575048e0a845c283c90d962e421e4c561006e0d84308826b08ce06ec5bc87530ea216c42da8b1116d90a8623c86c91721091e23d847f0d92091a0a7c195029d091e3668d228403429c5a7847b08fe2fc43658bf881cf429c2b080370492039c5e98b4f04d226c485390ad17ed072614f81e312a5039e2b0803704921b240738b55184e09ec58681e521c1039e36480370492072407381e71799039e36481c9038e039c8568d2881cf02f42b0803706c209241a3834b0c22039c3f481bb028a070c0e281c113e207f40ff87228393071c5c8861104022e2c0a281c916da10243048f2c8403158458441c98ac200dc12485b503920dec1fe86cd170907262b0803706c21e543cf87510eb607140dd41c784d609a45c8414783f2267a0a2c34706920d2c51e89ed03f226aa073c0bd1eb1025e0618613088901960da806518a62d7401b8561180602f413480970ea61d643ce8b15214e2f5c1b08249008a1c640318c5d0b760de4234847b18ca2c446364065836a019407381b518120994124834706920d2c85389e917b1039e604829916c60d1c0bd8183214e1b1c5ec8c9b02ca084c175814911e1019659a829900ca2d540738bdf0d8e2d540bd8183183e05940a488f481cf084c5e04065806e158412f80970ea61d8403280e7028a084c5ac414596b20bac7ae8b6d068e10245b989b50d8e0ffc5c240e7806e158412f80970ea61dac3b080bd01ce084c1758247049a14c4100824903820d1c49040e7a14e11ec5d84097812e0922032c25f0ac200dc1248c3517fe019404bc1bb03ce2e8a032c0bd04be0d84124833b06920d2c1a287530eb21d043ce80e706f6051c0a2895b0626290c4f982a1048a07240e387510e3216c41e4809716520194576874a92b709241a383490696256a5ffc249068e0d241a58bfe986b09241a383490696429c5a78bff85d6256e51e89f10382256a59ac347166a2ffc5aa8265141e0bac5ac4bff868e0d1413a8a0f14260c444cf4b35966a2ffa607c68b05cd2ffe5aa847f184e2f7e23d86c7183d2f068538bd2966b2cd45ac847f08f6429c5fc8bb18d8e2fc25acd0a7169d2cd61328249068e0d241a589e8965f1e4440c49e985d627a450181c1127525164a2824c9623101c5e04a0b8f220d524c8c991038224824a2c76b101218ca3bdc79f0e860392390c7210f350a1630485d68423202431641b5a172090412482110ac2157c64790a5194e097c1408285050e429c6178c5316c62f640f180330ef6084c0da87590e82039423286c71935084610889448ccb004400f808a8507005c045423d8022007c0444211850608f485c82490422078c3328b7917fe42e45bc824903c62f7c23086c717091996124821103c602bc1418037217209c40dd87590e821cbc59a8665141611a45974a0b8ef6092401b81e304e242623bdc0bb0ef5199685c847f14162cba108c283047a08445d180af006e42e45ac8b110cca11fc13d90e08ccb2ec405790b9049234243328b44962309246208b110ccb11a43324b59a1722de45ac8bb117ff2e442338bdf815e092457f8665808a19925d8c3470692186c1408256974709240f2834b068a08dc3048b40850708f485c82410492323c5b18033050625145d18bb103762c660f28b18976311ac05f8f58974702bc1208283006609248528ca7050230bc0f181bb0eb21cbc58c8b35808a015a141c25f04f6429211ec21104920d1c1a48cb520a2151c12f827f050608f46508c2f18a62ca40f18bd9042606dc3ac872f163200bc59a834b068a182411d4b3584920114057805696530d1c1a5820a847b0d241a3905104fe097c76a90b904922ca411e8045006e286c83e4b29806e438450dc24903c60794588423d965e119c5a24211a17209241a3834903ce08f401b82111daa32d4828860d04be09fc3fc87590eae1cbc3ff8a1b1647011402e4a1b965e2d1450d84670c612c7e3358630842308f485c8347069208445bc8b1f08ce2e4430d82570502431258fc03706c209240f38aff008a198440f4b09806e09244d8c1e720261fe2108c23d006e09240f382110ff21d643ce89b108fe0de24d8c0370492079c3fc90b9068e0d244d88d090c36095c1408c41165e011450649b18eb21e742348378842308f401b8361049215d40f390b9068e0d241a5825f04f6095412b80bb003e18342a3861b04222fe46848469136206e41bc87950ea207ec0ff89f093630d843a987590f821d443ce84450b6a0dec25f8ce107ee26c211ec241068e0d2411e825f20a2429413d8b62847b42e46478367049215d40f38241068e0d241a5823d04aa414412b90a50176007c5b1860d0a8e00cc23582110ff22f643a987c10ea211142da84bf190216ce20489b0847b09240f3823d0ff206dc0198b63214e0a0c626423d96321d5476f87590e5e09242ba81e706960d14022802f0479) (ReplayFast.packedGroup 6 0x2afa683cb350a22144c5df8ba117660a342608a36936311841fe89b099b72f244a98c4896a700dc2ad81bb0eb21d543ce8edf06ee165463a86c707fa300a56ec2790ab6025c59a851316a62b7401b81bb0b661d643ce837706f21b1c662846119b20fe46784add95ba2d4c04b82791762156c5d58b1d005e31b6022907c95bb025c59a85150a2e3e5c66d8add1762324a56ec5170a2a3e5c66d8c6d012e2ec46198bb118fe144c2d98c8504f2144428a86c7193e130456e8c991a070ee425e4add8a2a144c336848115b9336e5a982790ab6025c59a8513006e06ec2d987590e5e1e741bb83790d8e33142308cbf0f422cfa662cd0107fa3342636cb5304f2156c04b8b350ad2144c1468bdf0b6631b41b0803703761d4c3ac879d06ee0de436386430c1a33141fe846119a133162ad8c0319b20f143a84c6d8a2616cc1468c850a2e14547cb8c7f191a10544a04bdf9762025a5a9c09704f207c40f381f3160e2c4c5d88953851a145c28a8f970a22287408b83b4812f09e42ad8cc517162d9c01b8d030f3e1d6c4a98097037607cc581495384f231ec2ad8cc517162d9c01b8d030f2e3b7c32f8c6d1605025e28985b316e22e2c5b3855b006e340c3ca87c112a610445c48b530c32186c5be809716ad2d4e12f85690c85254e2ad8b8b16ce00dc68187971dbe1e7c3ad87951dde15a428985b316e2145428b8cdb0a62254c5a9806316ee0fe41eb841516d63e5c5a681e70372084c5ef4d038a2616cc5b8837707fa1b1c5c443c78ad633821e2c5130a2e0f1c1e28a2899b7144c2d98b7106ca156c63d87950f2e1d4476f85b512a62d4a662cb9504f22ddc6628b8b16cd254e2ad8c7b0b7a340c4a94cc5998a144c2d98b7106ca156c63d803707f20ddc3ca879f0ea21d6c2d885b516a601ac1078d03037609ac13b8cdb16ad340e0f380c7169933ce289851700da0fd2670c03b1db9337e289851708060fba66dc2f516c1331628a85130c1e18445be8b2916ad025e2608461012d330621889d6996b10545c74ca58aea01140f681cc9943156c7924c9b8b7a083a64ac5b50ea1323e0f381f3160d32261ab823e990319a481e4c7b8a2a145c2ba8573169a3e5c5b54c0f8dc61bc46078fa498eb145428b85750ae62ecc7cb8cae98db15640f9859498cb145428b85750ae631765d58f9718fd316659a8c92989b145428b8bc51f2e32e2620c1f30f4130ee2608ad4986b09ac5ce4c258a2a145c5e88f971991307e064825a981f045c34b4c038a2a145c2ba857317ff2f247cb8cbe97f31b246384bf78d9231a25f8c5110a2613a455c4bdf8d922d825ebc4c1012d2f4e30d80c9050e096a5e0cc6104ca2ecc61c8c15054a3b520dec56103792e8e21e8750971f01242bb838e971700ec2b590c8932b145428984511f0a00642a08f4a8e671f3439943db8c521d3a13cc5150a2609e4683836f1e8e2cd42288f85168230945c780110176183429c8d2d04da0f6c690847d1716103c4ca4b8b88fa0e144cacca50aba3d5a1edc26d0a22144c20890391746141c65281430aba18cc7dd83da84f314442898bc11a5a183c5c58d21082240e428386cd194a050c0b08c750aba119c5c78279006a26540744b8b978234b45bc8b8a97831b1c6908b7919be13045c2846508c22e3c6528bb1881e3b6a5d1c5150a2611fc2358ca51a0e3b8c00884509717118c66f84c1170b14442898ad496ff007c2284b798a2616ca5b9c5130a2e01dc2e383f496db186c12d4b698a2a144c5944b63813240125aec56b1f8d2d662538b558fa61e5a5a7c04510492d163cf87310f412cd628a851316692d0630c8f84966b032c22847218e420de2594c36f1e8d2c6613d81ba962b144c28b83ee8e9b1c243a64b0d8d6604fc1844b0980a63f6257fc32d1ef92ace386869c8d3f1c1c34f4a43a076164a51ec0cf1ef127d6174820e93e701240e649ed8b7a27b24f8c547041d27b617a820e93d319a425249b58d4e136a4d8c4c1156526ae2de85d6932b1d04407863292b7087482c49538b2617e42eb48f58cae154a478c5bb07e1217e29f8f348fd3171c1f9474b823204440c84723801201722d7c32f04b50f261358d92854315cc023838e848f0a940ef42458aea4152100c101093107fe32d9068837b00dc0de41fd850e16ba0e2c24906920d140f381e505ce1a245a041c3807203dc0a3c01f011d05167a8837a81cf1b1c2704065836a01940738c0916c600cc13480bd038a05140a381c3038f1b2465341c38abe18440dd824b0ed61d4a0a3cb19049105160a28c95036a3024124829f185e051c653847d0d9a326a0a3c349068a0a2c6074145836a30241348249068e051414f8c2f0386051c3088245194e0a2c50741c3836a30241248145053e30bc8538bd9017a09a41a3834b13d627c41458245038507168538bd9036a30245b180bd04d20d2c0e38201038a05140a389eb0516070e653855f0696217c1a389f1006609244ca824703fe07f40e14147828a429c5ec8249068e07041238ca70516051c50742478066157c4fa81ba828b429c0a28bd884032d8c23b84710402329a0e3cb630c22329c0e3847104031b2c64d41c78c22329c1a38349038a0a2c5048245141d0716250818902f6047a073c065036a039a0e1c1c3038a1c8a073c0e7038e2d5423d847f183e1b2c61341c781ce)) (q (ReplayFast.packedGroup 6 0x145437885170b1a08145e38c251746025c1308c111f2e0adc61aced517392bd64bf85730aea15bc61a8af5040a09c4608c97f04be15cc2c6809704c209bc608871f18b52f1e139897e95eb16345f3856f186a25fc12f85730aea261c612868b0ada190c30d82691821261e13d897f8ae615d42c6898712fe31342978be70ae615d45e38c250ade25fc6268af518ca30d45d789870a4a14b428a8513005a2fbc3a987590ed61d0461c8c6117be30fc2284c61817e11ac0724c358a2a145c1d683a2978f15cc2ba852516822f7c29780bf005a2f1c072873f0eae2fbe0f981ba978f15cc57a8c650aea2d045f78bde95eb15cc2ba8c3515ea11fc2348bc718492bd661a85730aea149428a851715ea3e5c6fb8b9d16d23f145ef4af5986a00d429289870ae615d457a8c2506f21e543b5852d0ade2ebc61c8df71822186c1408259187f00640ef4c39853a0a9460880bd04952bd661a85250a5a00d43904aeb8a2a145c57a8f9715d530d62b9857512fe31344c3858d17cf045c04b4983a12606ea4bfc5730aea260c612866909421bc42c686e30d2a2f9c4bf81f30a5d300e25080d91803062c0be811c930715cc2ba8983178f2d045ef4983980215d42b9852f0ada2f9c25085250ade163401781f303761d643a0872f00ba260c00490bf012e00f45e34ba598b63e5c5d24c0198ca2f9c4c385250b1a12847e28097051a0efc50c4be78ae615d46008c2516822f9c5ef845b18c930062b985750b1a117423b8c0117bd2f9e2b9857516822f7c22c8be698032cd404b4bf798223e5c5ce49879746261a5f7c46517cf43346014bdf8a2a145c5df8f971965261e4c38b1f8b1a06e24c3c5750ae6081429781f5130e2da4292856f184a00bc0dd87590eae1cbc3ff8b8b13062c7c632846719652e8e06c8f8e964307c40dd4b1f8a4a14b458f498783161bc415a85750ae60814292856f03e214bc01781bb0eb21cbc4c18baf00ba00fc0ef49839e9600fc02e452f8a2a145c5908f97160d081628a8517186e3e5c5d041cb8a2616cc04b803903f6072c0dc82790dd6062c28a81850de2145c6128557040a16f4035820f060e0a240af808f0822103c2978f9705722e7461a8bc9175618441ab803708f20b9c32f8fc08a5f031c5d7420584f2309410282790a5e3092102c5570a2a145c102474f83e6433a102cf97195e30445f18b2106ca18442da81f3040914be2ab8bb3173a2e641b286110b6a323c58382058e9e1d6c86741fb839606e404b82790a2615bc29785750ae630942d98c7503f62ebc5ce8f4b007e005c6478b07005e433c3a987590e5e016c05782051732018c38c80c310972cd45df420580721bac0c285bd041e3c140af830683f709e428a85171f2e254c2b98c1104d6144c2d98c750a5a14ac375818506162f8c03181fb18b60bac109820521561d843a987de83f70a240af8ed8839709e40e58575037215cc612856f012e09fc06481fb0e36156c13f86eb030a0c2482882a5175e2e645d28f4b042609dc01f8c8f160e06dc0178f7083f709e42ba8573184a15bc2ad85bd03f601ac5d7820f1e960bd401f8ba5191e2c1c13b802f20f9072e13c80970372072c4258bd103ce144c2d98ce516d234341b3855b169200bc022805d0e561db40e68245042a0a744a6905b0c1a32545fe484b8a2616cc6728b691a1a0d9c13c855b037e0a940fd8c25129a2ff430685b50ea22d2439581f31975072e0e58097054a09fc82880c90dd606145fb809703f70a944a68547018d072e04b827f037209e437186f1022e1a5464781cb0b7a416c0358215041e0bd45f381fb005e011402e81cd07b71db439541fb96722f7c58b41cb8a2616cc08b82790ab62da40e58bbf17662e645e283670c1e16d464041cb8a2616cc08b82790ab62da40e5866917de335467e8b3906ca16d4307802f008a0f6a0e5cb6904f2145428985950fee1db4600829d048a072c4988983130e212c5858b3303f62e8a600c27f01921bac0c2905117ef1c6c1844be7974a2f145efc27721412f0601b90e095bb01ac10649538b7a031a0dcc09704f2254c12f81b90d8e2b74624826104de308438f8c7095bb2ec43638c9f006e2cd4680855b022e344422d83790f2a1db436486c718061bac0c28c7104ca30845e98ed506120a7415285bd00d6083461c8bc88373254c13c855b012e144c5ef85b317ee2b7463a8c85006e11841bc87950f3e1db43ad8c3f0d922f0463081e704ca06e460a82131daa2f9c14e85bd00d630041064c3f84de1b246304bf78a2616cc27282790ab62cd46498cc5006e0ddc3ca876d187e310c1378bf6987f09e43648b350dd606146348265183a2f4c76a8309053a0a942de806b177e08342ba8c3983ce300610a81ca96a7097c59a8117188609841378c1d0e3e31a256ec4c117be14442898add077e2aa256ec9530a22144c55484bb15b928a6514826104de301a56ec0970ad2062c371817d0de207f408b82b50d920d7c15f8a29985a09946004953812e09e456e89530cbe2cd428985b317621b1c6428c93193e130451485130b663214632855b0a2a145c646841518fe3e5c5d581e70b2a1ff43ad81bb005e2c72514c5130a2e18f4514495395ba197c04b8b3504f21454289851706e216cc5a981f103ce1b1c66d8d071f2e254c61b8c43187230fc20a84610982) (ReplayFast.packedGroup 6 0x3cd264ac04f192932be2ba8ca51dd6164a339c351165e19ca247c051091e0ea2650c00d1901325615581de990301a40aa808e8eeb1e2c3ba906e98f70be41074c75819209620b1c1630119319600f808698c300c402d8f43100931762038f3298b701ac04541c382c2070a521ca4306ed312e00b820c905304bc06b436186c220a251ecb41147904167c28104979b00cc5e64b9f83ea2e7a61fc5591a3928361388a0c974b15e45d24b0581a22c125f7c55b17dd0f3e01983ce8d3f0d1c34f44c98a0a2d720e2c28d0389105e04c8416825b04b42644c398ac21c6261ac31f1f9d30b60178ca097e313b45f8424583da091260dc4fd1fad207e1b0881e982302847904c0f8e163dba4abc51312ad300e2ac880497ef00ec2018f8697cf13341f94be3818a03da5e3c3e1014a1092590c559006e2c825e2c65b209d2efe2bc857b0df50a0630d82810c852ee627d8ffc976704d426f4baf80a20e925d2c5b70ac6154a5d1c581074d2e760268190973309d41328d9696a7066c04e8190968b11e423f8dd2963f15d40e643c9879209a413d8e3887930f246e34b178492079c0f18c4a961f3e0c76581de960b06140c1900704b52bd628b80a103212af60d6836b0b12024254cc50d15c127d62f68552930f14840ba817909c21ba47794419812a10c42ef841892ff01ac107484b8e0a1a523f6c6a9049e0cb4183817f05611dc60ce835e8edf259408d434188be11dc23a83411955002e2c6800b03711d0e1f78cd48e3300dc1bb4533850209621b3c0bf017a3072005c0d9001630021a0cb411925002e2c681b906822e2c0198b41192602fc1b3855b0396144c2d98c85163a32345a0800b1925121e25d8642887b14444be43418396156421e848706ce00d41bc879f0eb60d040f883cf84e206ea1a0c1cb087a121c01a855906ce0de43cf875b06822d04621868b16662fbc12f8269079e3072243c5590b1a025c59a8117188600dc5a981f10376434c599443d8b1a06e424380350ab20d9c1bc879f0e8602fc7ab827503e210f43648c2c887b07cc1b383410b1a10f2243c035039615641b383790f3e1d6c0dd86c904ea2d1458b448184d209d460343cf8dd6061430d82a5130e096412b835700320f3a21ec117012e02fc34590bf04be09d41348b17161e0d5c4c343d1843a08221a0c58d07a2025c59a8bbf068206e45e8846708c6121c5d5434186822f142c683d1012e10f42ad8117174207c45c58bc1175510f621e8bd104e6045c5d0443d83161bc408b8ba1056e098461a43d183960d9c5c58bab0ab200dc1bc879f0e622c1c64787a0854317e4644400b808e0d8c07085150a26145c20a8abd157e0a8421e87a90f46002c1e887ec88af14542898f8508a214e40088edc8683072c0c5817d0b1a1284299834117563e7428a8517012e2cd466f8bbf1766120422b8a928683072c070858d0ab200dc38c80971096120422d83790f2a3bb41a08047160d1c6601b85590a66072c28a836706f21e6c3ff8719177e120454c47198a2a144c38c400180020de238cc36f1e8e2d045ce8b9b17a114ce5c581cb070e163425083b4890f40e45e44457882a2ee2221c35705cd0f3e0ec821d06110d9e5c58367079e09d42218b4108f611a468086cb18d1110e5a08c9318ae11943658c9e879f0d9c019855b1716072c1e78c1b16390f3e5a080330ab611a460d8b32878b10b44bd436780662e2c0e580e10a2a144c28b8367195609ec2358c9308a23e1405d801f0c1a151c1fa8c85078a2c721b3c0330ab62e2c06c81cb06c6038428a85130a2e11fc23d8f9b1a4e2f441b78f4708a23e1461480bb003e00642a0860d0a8e09a41fa8ce506ce092c14e81de878b156c1b1804717de1d4c77687190ea20f3c15043678ee21dbc3ce853306ee0f143668298840b11f42388d1a8397163422b809703962cd45ef41cb8b1a115c297802f0ab603841b38af5184a183c1028baf08861d440e544438b6233cc2438cae840b2bd4612860f06ce115c4fa858d012e00e42ad852f01c21bac37185150a26145c7cb85b3176608143a885b10b6a2e64035820f08861d643ce881f15d64304207808f065e1b3a221c52f005e156c5f7874f04ee110c17a897e840b1634297802f0ab6072e3a98bef04e6072c1024af588ae2c7a575c5150a2e31724fac58d012e145428b8b3517be27d47cb81b9184a118c2338cbf207231fa4fac58d012e2cd45ef8baf163e309422e8467189a2eac1d68c0e88af145428b8c03189a115c4fa8bdf08d611a42328c2515d63e5c5d583ad0ada2c141d24aeb98fe433465f49f58a2a144c5a084511f0a309400880190a8211f423f8f4b197e3b8c63f445788ae14bc01781f30ab627d484c4457817e02f422b8bdf0c4a110a4fac27b04ea3094364897e930f0a94173497f8a2a145c5d245718eb21d0406f44578a2a144c05d80bf08ae2f7a243c5b5018e2f8a222c46b0c6107ee3b58751049a16c44fa40e18aea15cc29780e10942062c0be812301c212840c5817d1f3a16340fd40e18ae615d42c68c4d12fe2f9c2b9857501c2261c61244438a2a145c5fb40e18ae615d4626897f022e31ec57a8c6500622bac2b885250a5a14245a08bdf08d202fc1bc87950f3e1f043a1873108861114070812b03e6017c02e819300860104399848692ff15cc2ba897f0316)))) (q (q (q (ReplayFast.packedGroup 6 0x34ea5a2cd6d0cd6355a404ce17101235fc6b58d351aa2157c5a28df69013156c4048d31006e30e43cf875b0ff2079c6a58d2f08fe18ca698cd691a623c8c6b64e17805e016439587310e4a3bbc3cf875518722fbc74883d91c2d3986404862d1ada352c01b85751a7f079c80148099012203c3b6879d187234fc58fc1e7163d394619683b90b021ba426d90931c971bdc37a801900a243926bcc5b71f4a17dc8648ba51ee1241e2c180b9120d359e6b3847f08d239826b3ce5108d6392a699cd671a6234cc2338d369acf359c23f84691af1359e6b6846b1acd353e0f29104828f00440a34a47817202dc31f8a47044217d46a783371cf5353e2ea856b0ac614d483490929a73353c0f38d389bdf183c3194d3d9bde358c0f38d3c9bdf07940f98dee87af1eac1eb506b851a047281dc31114c5407e2bc90118ac616a2775c1f300ad3b6e2518aa49cf71ba437086410d9e14f429d85390dee1bd4805807f00f205840ab829903220334081825c9bd3356c0f28de89bf7404425e4de78bea291a6f0c31321fd37266e48a8a9a8718f46a0c2e30d312e8e6ba81e51bf5201e5d181ef100d2e8e6f381e51ab129b62f68f2f215525c66ff901e900f078c6a1463f8c7e175453680b900f6201c0408ff712e215342a7903b12ca440c144811c92e322344b848078c7e17543018c0f046e17cc2d4880705c643aa4b8c88b0bdd201e30180b90c7e3fdc6078237044a020403d80b7097a0404403888b20d5201e2f9848f0bea020404185d501720dac5d1801b003217bc876832d207518fe40386030b6e175c2b180b90a6a241c31f86e120e22e2c53685f51e6625c2403c6030bb229b411685f5100d29b63018a47981e08da483c225046e076c19982d51ef518fe30189070b6e175c2b1863e920f180c2db85d70ac619045c580b90dd21b842ec89070a421b3c25e8333020208dc85085f511e2201c4b8ca8b1a8237246ff49078c0616dc2eb85630c8214e429a8b8b017202dc37b86f50bb213943668c0f046e08842fa8c5d148e201c6f0829b05320b5c08890e10322402c0938971151a27045368907151e1bfc0a7c31f029d25c66a089711ae5378608b810f01e639ea4b8c299220e114c87e90d2900f257c4b8896912ce249421690ef100e1e4461a896f1eca23a2523c6f70dea123c5d18eeb032127de5238a851db627da6b9c1f303ca37826a0d01f1ae6079c6a083f91a7d441e0f981e51bde361c10989c49bff07cc0f28dfe9ae735ac1fc8d72a20b011402bc02f00ad440e4b2812294bb00d423f8f1694b71894869405f805e017a482ca5d120923fe47f890313720c6452d51018eca2d8a52eca5d063226f24d9c4b31de123fe47f831f062626ca47fc8f3062223fa87fc129029d43360ca90cca1fb1bdc77384cf1db143ee08d8121020212f287cc32d061143de06784509d9b004c010808e9b933b345554db99b92119c6dc50f5882a2212879c70306a943c62b08d08a1df1c0c2fe50ed8b6e1bdc37486f520ee0644204841100f6050426d8489089241ac2c185529203439c480831111ed17ee38185faa1d71b8437782a2a1d31c0c2fd8f751f9538360fc8e0ca1cf0c7c18989b6a1cb05040c84f9b9f523e6c7be4e7b8236428407a808e9cd739ec1ff83fb1cd539ee73d83f91ce1438e1b58369076d4386690825ca1bf12bc78150dd803205027edc639053113ee27d8fda8eef1da43bb47f389ce1fca86dc42f1599435e5978670a1ab09d46e3504189664102869c0d508a9433e0798f80a0f7093c83d830684a3094414850cd8c8e0b143394f0b9e16017276cc6e90dde3b62690c6f70dea033469050c98a8a152c2fb50c784ca38e285fce2504d63a0a85cc581075542b630d8258a157028421246738e0219ca852c09d00a941fe027907e9d5716041d14a81859629324d8ceab1d2a3ad44d88eb894eb2a0453c842d14e93d660648ec88e93158c7ac4351832a0c741a88749029541ae37b86f50dde015424f836f20d541fe37b86e90dea1b8483f50a18dee1bd484cc06900ce064284ac5c10419424e1dc83bf09660eaa848c0730321423e259904ca0ff3e0c0f0507d82a2023a83dc17f056941a60068017011d413e2819086a07b1f3c3c7503b8c72401637486e108221b3a800c1b10571053618e814c9feb103c1dc4fd9897242127ebc30f12413f162bc85a89f830eac1db4fbb8192428a1a8c195063a0d427d2c5410a8e17da3f9c50f025a1a843f94f9d8892255a7cdc13b0419094e37486ef04a60ae40bf830a9ee316041dc4f6f835a06c415947f38fba1fca7b3c5790b4d3d662bc85a49e9716dc2eb475d805e1d7461649f58be227d27a3c0150046023a792c36f06d6125a788c1b106de18942a9485b90b2216c2a94eeb801a005c0ab808e9dc703fc16e8f768c7f1b84377863f05c61a5a056c0ad03213b6e0e08d868f6f01bc1064417825a1edc20b4ed989c605fc24f4dd389fe3f6a6cbc01f003202b2085c10b057106ae0d59016890b03e4242471d8e4a1c72696c4e109b604e47bc4d299e2218ca691c4f909c1042608481e080af41ec02b4d2181a206423b7c53d0a761dba68ec10b056d345e01b81ba9a1300dc68449f38aee27ca3b9c77320dd0f6e1ed8ca49a133fd461c4d078d2616b266fc2f5052d336e02781de998b0b942d64cbb80a6) (ReplayFast.packedGroup 6 0x14f429d850b0a1a111c21f80bb017e11745b28c9700720584014808901fa045457a479398163cf45d441c38f26070c5c9850b0a1a313c654803507fe0fe46928ce30b762c4468580bf08d211043e3879b20d9313e2b5879307ee42c25a3c3af078d2a26033806d1de51e4e3c990569377143c28689ba8f27070c5c9850d15121e4c68c4a899872331c6278a890a1e14343ca879f0f2e3bb43ad87bb086a10dc5a38d2b07623dca5a3c5f9168e02bc0e18b9318ee2fba663c1c3172600d48698d19198e34ac2ac83770f3e1d6c86b4cc79512143c28683b1198e2d1c023838d1dda1e5461c4c7784ea322463b50d783e20f3a869c50d0f2711d45ac87929513070c5c980350a162a24692847b1afa0dd2864c7e509dd2a262858411151213e454550bb9ea2142c28680bf0881070e0e19057971632a27dac40f01193dce5a38cc717f7011c1c641c38a1e14342b08b470386331c023838d1dda1e5485d8804979f057c6ab47998a1e1e620e1cb4703862f3c53b850f0a1608745fd90bb18723ed43ca879f0f2e3464777875b0f763dcc21b8d2b015e07cc6169057042600e40038c7707aa057c6ab8ce2a1770fe485d8ce29f6b2d1c0e18bcf00a60dac0d6850f0a1630e43ca8eef0f8200e47da802900c201b41ea8ce29f6b142c28680bb0196342c22d84409ee72d1c0e18bcf14ee014c1d88f7316123bec85d8fb50bf2341c2d68c4f095a07bc4b750bb87fe3494850c03921411e6661c8799086d3ed62878fb4a14305846c241c3808a07940e180af20af42341fb83ff20ae0232846c56120c300c4330c66106ed415e0b08d24838715840f280451a9e318412f83f707fe070c69245978cda165a267c4cf08aa1144329904ca0a710c45154bb5976a2a2a80fc6370c7627d27ffc3490ca21bea3f4c0770fd1167e0298ffe8a3b069428e45998b3e16642a95013802600840454ecb9d9607827ffc589074d3f9e32b849c85f70bec8294fcba00e095a7e4c6210c3a1bea7dfc6530df6188424f4fb598721e6421a4f9d8afe077a3ccc7bd0f313d5630b86150df5311e0cb870121ae0d52185c6a90615311679786b10b8e0c221a9c19706220d4a04cc0991ea91e266238c4503211d1e3a3878906993e1e326864b0aa53d5e2de897e9e471c347db864b0c6e1a5a2fec5df086217f2778c2e30b593b4616e88268bf7168c55945d98b1a0aec34785d90bf537ce01083f2838b2dfc05085e91de6304428b819b01063b4428b85e91eea16cc38383c700ca057c1b589571eae3e742448df3038a0e7c7db41c59de207144204ed18de616142dd8ed11e5e064479189569eeb1c1c40e86fb0d4e3cba7b8c63710952dfe2e485e90ba602847798b7f12ae3cba5bfcc1106d60e542e78f75012217242a987070bd2174c1c980a11de6145c30e86fb1ee22dfc1f94f758bd230442e980a11de617241c9802107e63dd44ab4e1f9c3e09ac7334f758a9e00947bc4f7198220e4c3838b8b1eaf255c032900d02be37ca791c49300a20ea26bcc64f093913d66bc84f486570cac81a4f118076159c76e4f038b0a1bea387cbbf0b49147e38784b90a3d04c607880eb0696028c0c881311fc9285e0d6822a919b287c4668431142d3b6e7ff82b89d833f240594e9181fe046a2b8c0330ae206ea6b6c619089d0bce6b68ea681d3177c0744219886242320b6c813047d05a619882df0ee1059e18881f90e0617840b3821902d205b483041678ece1d943c0878705e6059c7e54e7b801609e2730c1a5097239463878f0281d31c0c7f3834e81c703a400280e29c970b9416f86429c2f331411f4e078ac614fc2dc868f0b4d374e4ac88e90626257a6a2c6a921f1348e3538d228e9318043a44bef805e2fba68ec6a71ba532ee32d8d1c94ef162465d4a4f865e415a520c5f50bd208da4a8c951149e290453b4a4f85860b3c5274a41858e2902526cd45149a0b1c1678a3e9b47368c5564a4d949a0b0c5394df78c02407a6f5c58f1555379e36686c70535368e76d8a9c9b3f0ccc11b4d85880e3e1a6bfc1e71ad935f62778d798fc61e6247ec4eb15a923e647e81c111f11fd62b080370fe935b676084691bad35ae233847f03ce372a6b4cd6903ce3a7c7534d699b0a079c6dd4d5d9f7e18d21e2c989078a25da6abc06d0812023a69dcd3b03e607947034d518b06076a2fdc5fb21e535164af8973058a253a4bcc24f1f5125862ad804700ad25464bc8961058a2542482cd7b03ce3512480c901120917ee7ba85fa9a97257c492831f11d135264b18955058a262a6a3c0632175350e7da88f09a77351c0f38d7c9a6b069c1998f7a9a6307946c34d2f92ca3eaa5a2c1bd0ac200dc8094b219b3e36a42338da2948f0b3c16389a68393180c0e44907817e11a47ab480988ce3c5a31fc63f101207c40f18d48901334bc6ae463f83de07cc0f28dea897f160c1128f348393291c31f86e10dde3d2c20781c9077e15e46a185a68393291c31f8907017207242bc84bb0b4d07267a58de7081e18fc1dc858106d602dc208840900f6020c2db80af1af2085411081c90c72154c00d909283930ee42c0836b07ee097c3779005065a39447888489217200fc00d80511c96154c15c84bf0c1a20241448e17164235246bf8d7d1ad635446ae847903912c862ad8e61168a00dc61c879f0eb61fe45908d2f83ce)) (q (ReplayFast.packedGroup 6 0x175c2f487070952004c015803918ee01947ba852b0f2e2c447e485530b0a0d823cbc50d19fe2dec27c847f15a518ce30186fa8873119c1338c4f0c661f24407443589f22b1a001c3c10386143c0018437086a02bc2fc85d70b7602342858f651a3a2ae2001c5571a4a143c28587b90f763bb4777879713760ddc4028f1306e600ac001846707aa10e42eb8b250953355c0368f33038a022a21cc5470b76333c6568cd313ce2dba213c4a915e616341e081c30a12109c3e285d70e0e10e43df85e916fe404c3ec836d0b66255c7e48fe107711f6668e879308451efe287850b1e66347456444398bf2143c04680af08721ee43df8eef0eb608c482d8bdb0722320c6ab803916363dcc5b243918a1e142c03185b507211f16579858d0a1e142c28485b10a7e16e42db85bb0b7a320c5ed806307221eb43d187bb137631f43e2808d20d202bc21b83fb193a02dc36083bf1de61bec24683aa8f8b34743c9c50f0a16143456d83931591109e1e0850f0a1615542d8853f0b6e16ec2de8c8317b6018c1c887ad0f4626ec63e8f65011a41a421383ab09561d3e38490708aab143c285850d0bae1c4c7b2808d20e2421c25584f9158a16cc2f484268a57175c2f487070d4e1bec32988f489532bcc0e185570a122c6c01784a917de1d3c376827704f6302c6188c5516ca06c4064803902be32047a38f0120ee0232254c1f3005e070c2ab850d0ea61d643aa8eed0e5e3b7c4dd8c7d0952325c2958c9109122a1c5848ba90aea01142c9843300b514ae3ac872f0ea61f04285850d0c1e1c8c22344a98eb21f6425481c289e7155c23b803304f613c43e887db0fa63bb43ad880b1376435c0dd8b9b18fa30c40f38792878315ac1e044a58a161292254c6690a1a12a2278c50d13d1129623784f08783070c1e084a50f8a13cc3668c5489e709dc58d8563194614dc2aa850f0a1607cc5f787530eaa3bbc3e08edf09e6320c3f384330b2614ac2ba83911752018c0638bda8fcf158c6518bef0ea63bbc0f985370aaa143c2858d4f00ae2ea400380c717260e423e2c4a50782070c29b85550ac61b3462a827708221f1468c8213011a2f6c05780c71636353c5d447c58a1e14344e989c113aa331c4e844f3880a14dc03685b3162213cc62e46ed83e21bb2279cc9109a62bd2252c3c1094a158c65144a5878232740e185550f8a0fdc1fd8c83094a325c2798c7d13761ea477687310fee2c6c017804703e6016c2198b4a89e714e42aa8b1b005e07cc5de84f3186219ac13990030ff214b484b44f38a722ef429b8f33083a142c55887530eb21f043f38c4f09e632440a18b54977b118c23e8c9113ce2d925aac4890a72051c7bc4b5180722f3a558caf30a122fbc3a7825f04ee09ec6058c5516ca032412d82f71e0112961e08c9d03861f14286866908de12943ea87d30fc6202c1e08c9d07f6320c03681c30aaa142c27983f70286023c31a803904f62d923e2cc9d0a1614343e28c970cd211bc2528b510fa91f1664e850b0a1a2ac4648860f08c610fc3e28b518fc613ba558cb5116aa10245588a8509562ad25d6c7a3137631f25aacc8316a2163429b85550a1e142c5aa8b65175a2f6c03182a107aa02bc3d687bb086d2eb64bf8fcd157d0a86019850f0a16018c1ea87b30f5a1d6c3dd90d70fbe10d461882a118a92d5664185390a6e143c28580cb13ce115463e8fcd137625fc3d28bdb0f5e018c1ea4b518a72327429b850f0a1611f45b28f8913ce31f44dd87a50f7a1ebc21b8b5119063f341ea806312fe2f6a5a8c409015e2c7e0368039011514c6204806d01150f060e18ce318ce15541e083ff006e0d843cc85311a1d1e6628684730cd22d541bc45318aaa00dc63b8cff0a72279c5c3847f04f60de43cf875b17de2cf21b0c037197a15cc4dd8eed06c207cc59e43c18a6e143c2858c390f2a1e5c776876d1dde1eec4dd84350f320f041ea83d30006001c03080630a622d445f0820d018e085458f8bac96a3155463b8d250a6e35f45a88beb041a031c10a8b1f177935f65f6820d018e085458f8bc296a314e429b89e70912113c7e6820f17e62d4423c827b0fea163c78b47998a161e646be8cbc8f3315546928f2f20ae3614204850b006e30e43cc8c770f3602bc67f87e508f2405282bc50b1a1e30e43cc847908121e6c05787e5202b13c40a1808c9b0b155429c850f1b0a122440287970f7610dc05784090cca3de27b9c27b17dd2ac62868ab09e5f142c66b8d7d987211e46be4d85891214e429a850d089e3de400c83ab07ba2ac423c8b3c9a571e9477687af0f2a0f5400183769a4b1434239866906e62d565aa84a498cf338c0e18d2507f20fdc3668d2b1ee6155401b8c770a6e2c447978c6709fe09dc6c28b3100722fbc80a8b7a9ee702bc62f8277164a07cc5f78f518eb21cbc02f4d2b8aaa00dc63b85391a56333c046866509fe1152695c53716223cbc4ab808c9a4b1e640578411011a346628584ff1eca2ae2671c1c30ac6338a685c1612085338e2aa850b1686338c68f83ff08f235f44024ce38aaa00c463b8d050a722b447c48b8d08fe2afa568c50f099a33741fc88050f2e1eec21b80af082213fc0464abf8a1e142c2868a9b157e2b4456a8cc7872612ac1da4ca9842a08e263bc46706f23d44627c50b0a1a183c21f4b938b6a2f6a57ac60f15e6) (ReplayFast.packedGroup 6 0x3272295ccdd07f2328a277c4af09de13e431044ef895e142c2868aa3054213bc824898689df12bc256c50f0a1a2a4a21cc4231de612241cf818107d2138a21aced908450fa635586af0aa50dce2f48ef285430fa425783730542000c0e184351a3e10e465183ff08f22ad221cc3c11d8910d61b983c121660f041b683e906e610d415081c3095a143c557850b1572224c27784890896112455a84390f4e11e401c8b8689df2ad4233847919fd12b61b6837307d210d42878aaf0a162ae41f38af30a1e2abc2858ab911260f04277443587d20dcc1e081c30a1212b41ff90b515e616ec2d9843500da23c42d985bb15e60db42848c9108c614aa256c373078242cc15083e906e60db41e081c3193a16ec2d98f330f2e0a841f48373078212b467f479795fa1424233852b914214aa256c5bb0b662bf428484358916135430385d687d30dcc150836d00060f040e1850b0a1a10d43cb8ab715b622a41f383e915a61ec425687b920ca1eec1d987bd0f562e1c67f80cb007200a481285d68f7b143456983ff09da118c5b289171922416c0af900b08a62f6c62a8a6b05d6302a3ddc0030782347c1ff8ec519451ee61d883ad1a3e0ffc65147b18cd21e5e150901889ef398455344ad88fa1e9c1d98d1e886b143c2868ac7096e2a4a1b9c37307ba10d4286850f20ea2b1a21ac3730782142427b8797095612b421a47ab88ce11ac64e8fb3170d1e5e287837307ba1e5c56784b1152d13de3cb837307ba0a8400183c10386143c27b87ab09622b3a27bc50f095612b427b8ac28f2f0dcc1ee82a100060f040e18797095e12cc3d5c50f09ee2b023cbc4b30f2d1e9e23f847d19391e5e32f85d30b5910d680b87090d4e05ec2e9870e86e710d4257837308691a36050842889ef347c23c847d19462e34278c03d1db910d6285850d20ea2b6a150c50b0a1a0a8421a84f10a022b6a278c50f0a1a13dc1ee8ac6886b0a8400183c103861a343cb87a7086a143425b8ad2886b133427885a30f3210d460890650a1a12dc570862b146a303c11a44358a1e143421a47a78d1a070c1e080030f2e133479684f19a0a1e64661850f0a1a0ee45a184f1008e313c854838c8f330eb41d88b4319463414018855d18ed1e5e34682a10a16143425b8ada8d1b0a84285850d0cd213e455146698a1a2a92310c50b0a1a2a8a2d5c4af0a162aa21b9c50b06e515563c98aa889e71bbc20d849e85430a8428584af06e712cc55442a1895e070c15084cd06e611fc23390a116f50dce1b983c10b760a84202837106da1424450852b068e429c0da8aed15de29a436682eb15e113be284852a86e716ec62e42a1880a12bc611837303860f0400184cd054213c45798ca309a216ec1b6850907d213bc44584f306da10dc522849f0afa106c34685a489e72bcc1e08509002614aa278cfc7216634142358b8c89df0e4c25880030782070c287850b0a1a328c6488c7d0c1e2c6c023838d0f4e1f1c22380c3181606c421b849f030e3d9c214437389660a8426984d1099a16ec00183c103860dfc6518c9108d62d941b98af306da12d408a8ee7083a37ec445843686e72bcc1b6850f0a12226421b860685430a841b944378af6194c2a9437389662a72150c4d100060f0428484ab0a3212b41bf8ca315e62efc2d54061843a29da001c003082215540308373193a102464183f70386143c28582a1086e16c42a383d3177a2eb43d644378aaa000c03083730386104464e82a108c6324423e8b6501960fdc2048c830a1e19a45ed83910f5a1e8c3dd89bb086e31f40578bbd091218842288d1d07ca410a150c00307ee15540308373081210440e182a1193a320c285866917b612a61c890c90f610a862048c8307ee155c287850b0b62151c2de83d317b61ec43d687c70f461eec62789bb086e324463e80af13ce0a845b24373881210441fb81c30aae142c25483730f361f9427884ef19ad13c628781c30aae12a41b9879b0fca1e54777850b07a60e442d8866909de2fca254c55708f211fc2338cd7170e33fc25289bb197a279c2a38669167a2fcc40287ab07211296287850b1a5501862aa800303860fdc2ab8411081201846928c9d08de129401c84f316c901862ab858d0a1e142c64b8cd31a1e11e455f83731f9a1e5477783d50722018464d8bec894b155c2878d2509e2320c64e87d10faa3bbc3de87e3072210dc2528bdb015e12a2334c50f0a1614344bf8add1f9a3bec5628a9509562b222aac40f000512a60a18f0480072e2c001443993ea108c214806d015200a2213cb3708ee2c021b0cb8708ee343a133c46f08fa2e02015c5bb0aa5000e21381c30aae0f04284800307fe0fe40158cd715f60d842a385b90b6e16f43668c5f0952099c667847308fe1b046698b6f0df6122c7bf42678aae12a46678267006e1e641bc8cd30f2a3bb422989bb091232b2133c30d17ca155c6098efd0c22099c175843919a619a427886310fa6202a21cc50d14d229842558a6686c32bec2ab85090bae1c1c35b86cd18be0d8430686031f92401c667843918250d862eb86030bae1c1c57d85570b1a142437d8361199e12a601b8c7686c3143c1b78361095212442458657076a220c2a944a98a1e1434563855515250d861b7850b0a1a108c7798585092206042a988a91a46229a015c5570a120db42dd85b31e66))) (q (q (ReplayFast.packedGroup 6 0xb84570862b146a07242358433156e13f47e886cf14d60c3482289dc85c30e4c28686e10dde1f4c77d89fd0d32260453b82e11b12070452b82db14810b8628685e915be1bdc284816b084e28d417085d914f9109e12f8d1d1d910f9628683e30cd20df41c988a9072a04e41b783610782070c284818d08420f947bf861d084e28d43158f4d1531109e1f283e3014a1434334837d072622a409c836f072e032c07a802887cb0a847f1437d87c6070c15083df04ce0d843e986690846109437785e9030e3b1c3cb413983860a841ef826706c21f4c1f187c503860a841ef826706c21f4c1f187a70cd20f04286836b07260e5c1ca88a907d2138c09e8139007200a21b0c3e30cd214341b0837d07c60a8428683e486fb0f8c1ef82a1078214341b7842707c619a4286836084cf0f8c33483df05420f04286826706fa0d841b4850d084f2b4c22488a10f910df628682a107c619a4133837d075e0f962918ad286fb14341de836187262b4a133c36103860f0415083df07c6099c21383690cd2000c1f28493075e108c85584250dde11ac0c380a501523b1c1f185e906d219a41ef83c10a1a22a44fa8adf089a00a4219837d156d124e68a847717190f9613383690a1a00f4065838509fa1eec1c98397115200a41f483e488d7143441788db072611243e4436183860f0415083df07c6099c7c984dc84cf0f741c2803d04ce0d84266849308ee11ac67d4493970211745bd442786d20f8c33483df05420f0428685410a8a0e542f887c9084610a41ee80a1156e236c21983bd0b362b7a1f1c6690fc6124c33487e5075e143c1e0800305420f7c2868ac71132226c1f18ac103860fa43ec84490aa6109c65b8b3719a6011c1c687a50f5e0e442de8bec884f143c1e083df03860a842498ac108de1fe421387e716791fe628783c100060a841ef86690a1a2b1c44c889b09260f8c56081c308de0fa43ec84490aa616c43f283af0a161fe466b8cbd06c2011c1c6803d0f4a0e143d783f707a51fe61e08f9309251f9e27e8fc68fcb143c00182a109262b040e18d1508de11dc68f90c117191f66271817f09320ebc68a845d1a090f8e28783e315811f5609c802887c7124c287889b11321434563866907be0a8400183c103860f8c68a83bd08ba0e6c1cc87d51a090f8e1e084930a1e226c44c850d158e19a41ef82a103861f6422487e30aa61f541f190ae8fc714342878e03158d1f663348493075e143c2868ac7054208023eac44b089213342a983eb005200f413383608927143c1ef82a103862b0424987d38fa611cc237845d193a133464847d3992e119c23c8cfb099a343a3dec2e30241124e15087d30a1e0f041ef8669077e0edc2be850d158e226c44c87bd0892154c24884930a121734557811d02f606843ec47d38a1e226c33482a1076e0efc2be88990782143456383df0f7a11242a984910926112c28487d3001e04f468e85cd121e03dc5578c0f14f21f543ed82d7129a0a2475f8aff21ce2bc23edc50f0a12048c7bb817b0fb3235c40e843315991f563828d408fa714342878ac707be1ef42258899113619a415083b7073600a407a8a2b13ae06cc4bd47bd8a1e070c1e082a107be19a41df83b70afa1434563839b1582226444d83e90f4e138c0bf813d0272126c014864f159e18ac07a8a2a893b127468a46698a1e2a5c1ef82a107821ef41b786690892222c4fa87c909220e7c2a983e71de606040c680a111a21f4c555843318362a2a3e9c50910391f264fa842308520f9c0c38fe70aa51ef62868aa507be0a8429187bd0dde1f1e374841b2106126a3dec1010542148c1cf836b07be0f0424d86e70ca6155477983e71116154a2aac181083a138a1efc2a10a1e142c28683df0f262b6c56485550a47126424b81870dde10a20d2c1a50a451ec66f985528f270a8429543df85420f7c295c7091e810f7e28583df155112762398ca287bf142c56a850b0a1e2b243c9906513fe0a842868adb178a29641e081c307be2ae42958ae30866237485580a108521bbc2df849d07e641fc0078385130a07045e18473175114ae3c9850f0a162b242f48f21084601c4277c5bb07e50f7e285850f15921e4c2868adb115e0dbc5e383df148a0df41db43df9fce3b1c377865308460f7c2a942a18a1e142c28682a109de14ac56d8ac91df61ec42448423215617a411c47b1854213bc287850b0a562b242868adb0aaa1e623d3c7a7192211fc5bd47a788ce1ef23ccc423084a1bbc0c3849e8a570a8400181c30f6214ac3d387990f8b108c21286e90302138a3d3c7b105421e9c21182a10f621e9c3dd90ab06de13bc1e085e909fa1e5c22489f5116a20bc21988928f2f14343cb8ade8f4f14ac3d3800303860ec41d68ca31686157423c8ad11a3d1e5e28690ab0f76236c27e8433156d14ae3d882a109de14ac3e2836f078219a444587968f8b14342118489154914ae3d882a10a563bcc0c087bf8d4e138a295c7b1054213bc26e8003078217a427e837f15163f1429547bd88d62d923ddc423084a1ba481f44dd89b6137437490468f7304fc7f747b18a1e13bc2868ac70966143c54b47a789de143456984ef05420f043d38a9c8f57142c56a47a78a1e142c56088a115aa228c1c984391db21e5e22489f48d5f143456944ef896e13ba355cc8307fe335a310c3f907f6) (ReplayFast.packedGroup 6 0x4740bd8ebe82df14342878139158e000c1b083dd07820e64073850b1592226c44c83e90a121a244d9817b0b6e3c22073c50f02720f742868ac701ce12c4327850b1592099c0018f61089605bc1df803d0c7a03da0b7c50f0272039c560850d0a1e04e4563810107ba12c4133890f0f7a04740908a2b034603740b78a7881cf0f04286850f02722b1c1ee839b06c2226c44c850b1592000c015817502fe04f4073839f0c8603d484040e78c321854259849a8057143c09c83610a162b2444d88990a1a2b1c1e083dd07320fa401584df09fa0d8409c850f0a162b2444d88990a1a2b1c1e083dd07320fa401584e301ce003c478402b8a1e04e41b0850b1592226c44c850d158e0f041ee8399000618641be802a81cf0d8409c850f0a162b2444d88990a1a2b1c1e083dd07320fa41cd800307be1864225855300520fac07343df87ba0f04286850f02722b1c1b0850b1592226c44c839907d20f8c001413d827a1f521eec50f02722a5a1e0c50f02722a5c09c850f0a1a2b1c00183c10c2a423a1e0c1390a1e0d8444d88990a1a2b1c1e0803b1c060e142e68552873f1434287839e878304e4287850d158e12cc09c850f06c2143456380030c4e1b5c0b586d3076a2f142c68a51020235e44bd8acf0c860b1c3378c0f1032282c53c439f89662b1a133c1390a1e142c56484ff04cd0e4e08082e183320472133c1390a1e142c564826705c2100c68e42e184ce0d8485842678a1e04e4001850b15920f0409a826706c2143c09c889b1132142c5648003155e1884015853f1e661aaa015c3e900561382133c1390a1e142c56484091a390636776838a827304e435e80028273000c13383dd084204e430c818d07261e620c6c3dd04ce142c56a80030272186420d842107ba099c0c6810109e5063630a861b0a123d5478690d115da2bbc53482eb0d962bc209cc42107ba099c20f818d027222841b089f508720f9c2a98657073e0b8209cc42107ba099c00181390ada15948108a9c8273108420f818d07ba099c28488a1027106361b7836d06d610d209cc9f502721f241f4855307ce3bcc0c683df0df5107e1ee82670f55106e1ee82670a162b5421083dd04ce106c3dd839387262a7220dc42107ba099c0018509084e063420f8f55073e195c450841a884f1a9c28480030842109c17083dd04ce228401544278c32137c0bf818309e63d52210c3dd04ce1aba1eecfd506fb1b1c001426786fa3f541be82670a16143427c8f4515450f0630b861917650df6133837d0cbe000c21086c70a16143456d86a7115222ac28483c10ad20f741f38ab7084e245c2768c6f092641e45358317062611ac51a449398de142c2868adb0d4e186422984d70c860c1c535831308d7303c53e44278d4e15a409a89570c3240342a989f502ca05e40bd8f03085110863648002878334b430c84dc86fb099c001850b0a1214341be8adb115622a454c83c1122e108451a80dd084e1a9c80f86370c761b2c2498d2d201a0f9c574846a89271a9c80f86370c761b2c7838d2d03060f9c235ce5d0df505be0b786d305760d42213c37d0a1a099c1e08917084228d406e8a990006109c5af846b1eb237d2235c50b0a1a2b6c52b8ed5180a090c535844d827e1acc183444985ca0f92213c31d14fa18dc31d8e4b07c910861be8267153218f400143e583460d7a1e0c37d04ce14342858adb0006066409a895709fe4034364816486fb3d14133850d09ed099e001826702f2061c1be83c107ca1b1c29043e58a162b94554864f09623b1a1e0c37d04ce061c0bc80030c4e1b5c285816b0da6197c1e08aa907260f9421384a11d8e148c30a83bd2136190c2c6811f181e0aec2108a7e884f142c133837d07822aa41c980ab13fe06340bc81810a1212cc7018bc51d9629645e181c113090f962b6856509660ed21e0c26702f2437a1bec26702f2437c133818d0a12000c1be8f55073e0f7c211836d07ca122c1e0888b06c21f221e0c26706fa0f041cf83e509160f7c21186570c9e196c0c6850900063d5400186270dae05ac369841b002614f445c8871070a190c60783b510fa1634162842186aa2cbc337441b8056000a1f2c37d04ce0e7c373800303020f8e36384de87bf1b9c2488554873f06340c385090df60f7c1b5839f0726000c445856907d10f7e24f84d508450f06133818118350df613384210006107c36387ba84cf0b841338003096604041e0837d084a10a4279861900550df6001837d04ce122424683df08361b1c26e43df8d4e000c28486fb0d8e060c26f43c1911612bc133437d84ce12cc2d5826685c317c41cf842884cf000c13382e10dde0df430c8f6086fb1bbc7928003078215a44fa42e184ce000c2848ef308520b841cf837c8783142c7a088ae86fb0db4001837d0a3615a42dd84050f610df6001850b115e00ae1b685690055099e001850904ce3bcc214836d07ce0e4c1cf836105c2154c44586c70a350b867aa86190c2a062424d4267800615a400182e10c321bbc79285ed0be2099c2a943618ad2000a170c6ef0f8e148a133c267054313e428d42678dde410444540038f26000a0e1c3af06fd04e62a08545073e1f22001c3df0542000c1e081c30daa05bc286866907c6099c1b0849d0fa63bec09c836f06fa0e4c1ca88a913fa0fa41f28ef30dc217a44fa8adf089a)) (q (ReplayFast.packedGroup 6 0xdac1b685aa803b0074116843590fe1c247a2887a87cb13e4337401d8c2e00741f2822f0b8e1aba213c435084d171e29d85490b8d1abe11785b10a0220da34ec2ad03bd171e28285d687cb185c00e85c70d3a08bc1f288b708560b9410b889b012a10c42ef904a87cb1c2c36683e48d5721cc0ff88aa8d3b08bc28085b08b8f14ec2a48831045e14042eb417582ea0d7a00ec617003a1a7210bc8bb0dfe22da00ec01d033b067419a8f7a803b08bc1ab835d05ca00742a182170d5606740118549002a1abc0b2808b030204cc107822b0b8e4012357c42b06d20dac40981170776422c4b888428d570b640ef469d80460054043466f86da0dbc4da4669885e226a31ec023002a022a30bc87f0c7a174c30b463d804600547b280888c430dac1b781010966126230bc87b06d20dac87183b90976085a2f6c217076910ae2fa836b06da02ac21545d982f208aa2e3c54d0a76107c0b486428b6b3d9445145b18a7615242eb45ab8bd2108a2cdcaff0d520a1c36744bf897e15bc434457781563be22b7c19901e6059225fc25f0a9a14ec25f86430ade1aa43678709114515be12f853b0a9a12fc321802704b606640b28ecf022e1d34451451fa0ba3c6a25fc1990a3e228a083c2db0ca20d2415a82b30316041c25f86fa81df04bc07781648aab0b74815452399be0a6a28dc19920cd13de2b485d689e71b0435b86fa89c70b647d044e19d2a3aec23f8dc289bf06a472844dd8b6e16e437d40ada13202b226ac6ef0dc21a72268c6370c76154a263cedf017912c62048c22895b10bc4bd449d8ac22f0224dc0a106e5124e1638a04892303fc66d410b8cb6042a235c1a31d2107a602281e900b9112e2e184d107e501de03b85c7041911267e484548873133422a443584d609dc13d8d8e884f109c13482751c55109e6d982651b3510863288ed0883f1c44224441b868e0d144cd43eb806a1dea1f4c2431c350f9e28a900887c7401c12e43df84463cd21ebc49507550f4610e885f018d0f060bd818902390e7e0bf83068433025410c412986263f3c094905e8737076c0ec853f18950df609a8d1d09fe05941b0c409163d0cee104806f21210bbe6b38b2085d327dc4b342a18ab606da125c53f0a6e169a10bc5430a76169a0e3c5450a7a169a0dec22b046d052e0d78a168183052c06081c7068e0d140da8065214e30245ec82eb1336314a0a5c1c70dca05ec1a4834b037a314c03290a705d22f640fc86cd0a4227ba060c25f038e2bcc124833b06920d2c1a281b518120a844c789a700ca429c06c8bd905d60bbc10b8c5305120a3c0af8c2f194e23bc0f1855f0c2206540db814b0ea61d143b587270182092a150c1b51812092414f8c2f0542314c144806485430a840e3c065038e09241a3834b13220ba61248347068a06f462981b502be302419c829f051230ba0e3c1b500ca30241a48347134a06f46298249038e0a2461781e31295071e1a48347134a06f46298a0304d6071a0dec21303790a8617581bda14e2f6205ec5750b25018e0318b8b193d018e05e8609017a17e459f856100c609e41cd80e1219630b205ec0bd054233c205ecb3f017a158403188051a121e7c1cd81e503de1d6c5e48c49037a15fc7988d2704ee31c464480af10490a86289851707ee0fe41f78cd883f718242d440bd8a2a145c022804717fd018e031905b017a336459f8b8b193e158401b821d179233c40f2804507f21982031c0bd19b22cfc5c58c9f0ac200dc28a851717ea018c2da8cf107f20d8440284150f3e32fc3988f9717920f7c59140bd817a2dcc1508bf4817b349c05e8bf5042631c40fd825f04f609ac5c4871f184107ee5fa85130b6633642da80631a4e145428b81fb17923e5c1748cbe86c30fe41eb8c3885d333c428985b319b210542af8b8b193e0fe41eb871883f72fd428985b319b216d41b28cf11a4e0d842af83df03f6327c59f802f03761d4c3a8856f07c507ee1fc87f4817b349c1be827b017a0e7c5b98cd906ca0d842af806b07820f9c61083e90ed607ec126856f07c60ba41e88bc887d309ec019855f0ea606ec1f483df018e2f221f4c55f04f600cc3a981bb0e7a0f9c05e818b0de214fc29b83df179208740ed8b3f056a208c0f98d1104f21a4c1d98fa287cf01ac13d803316e633641b283610abe0bd410782090b6214fc10e8bc907c61d443a983df03750f8e28a851701c215dc13c8cbf075e0e8a1e0c06b073e327c1e089ed18410f061be8d27017a0d8423f827b0abe326c174894486fb349c2af839f171216f41be82790ac618241e085d687bf079459f43dd8abe260c6f743c187ee16f4035815f018e103c8218bc9193e2cfc0578b4e86fb2e24035803902be023c1fb806b1936103c17a8c9f184209ac1be87f4873f1bac37186ce8543084c5fc40bd817e02f4150439b84f20df60f98b3e86c3184430782a198422da4680426784ce366c2338d9484cf11fc2348e3a82df13a4263413d8fba1f2a09cc34b0be61bea073c57d0745000e00180e7096e12bc09c84ac81cf0df428e800280571c2415040038272000c287850b0a1a2b24563889911360f041ee839b01ce0ec4080816f09361854327901d005604f407a8f5e82df14342878139158e000c1b083dd07820e6407383b10202226c44c85090c3212442a9816f203a173455787db051a) (ReplayFast.packedGroup 6 0x79c708841f0b4d15261e1883c8a7706bc18c81b11c1206b46ec80b50382090c607883a80430084009808687d30af41f445018006318a271c0b5042a08d2243c0ff05710ac60d881ad069e0aec1588846885f02d410a8236885705dc1af43c3836206b4271436f83662192158c2c31f4221c205ac0b50856211a05ac42b06de0f0c0d881ad035e121c2f5822b045e06040c3842f0a02226442c887d032e02d439b878d061621dc188834d05760b0c1588870816b06b405a86091bfd14061b78487046210ac417442f86de121c118842b085e20ba25fc3370add12ae1858338885f0dbc1e184870856226421785d31125121e24384ab097e14ec2808549083e071a2a4c1ad12e1150e0d18f7a8a031404255453b885620bc215836f078610c444c45018856216419981b3085621aa25fc4ab10ba06cc607886e895708fc243c42b10b210ac1b7809f029607240d9886a890b0c4443b4435915e20d427488a0885710ac7fb848506de1c5c21a416d8a0205b2242c36f08563d142424435885610d411f4485886a14f42a285a9078610d40d68883108220b4447843112e110d60d681af0bd608ac0bc901688570dbc809854b0a7a08c42eb43e58a7a152c2eb43c3815617d40a5413d827a20821b7c02100260f0c043836f1d990f0e7b28860876b153c29e848686df3fdc43041758dce1b7c1928175060d0db600a807f201d0dae2b08d4e86070c1c18183698b8a2b721a9c21d046d0d0e33b86830df50cfe0b0806d1fd90b2e7d3897c85470cbc0b2420183ce2f320fdc64d0b15064e00a86ad0d6216620b7c1df12e104b66988d3281f319242424015802a39844468015040212ec0fd40938e0a0a8a044c77d0ea9009e37486ce80471c44386823a803b0c9c3b84015867e022400a836b06d205bc1dc858d004600740418837032a0f941da82010a9a14ec2a4854310920b3c36b8672803b068400e83530869008e0b7812d10f100560b7812d10f2005404485050b6a0cfc0b783e50402008c2a4832f201604cc106801d106210ac2b7886d0c560b2c623401581121abc19f816f07ca08041e18343076a20c441b88b1012610ac09581930a160054439848501f21cca00ac16f106204b443c83e504020db421a801505760b5c436862b188d0056096816f10f20db421a8015065a12aa00ac16f07ca1534013853b06d200541b7864301ee21b416582ee895704b40b788790fda25e410e8fae878705bc451436d83460b64385832906bd02260b7808911290d4e60786e4867f22340b7c74d0112220425b85ec81130d4c1e185c707ee04b41b6836f01120cfc43c87b90a0e402c0b780230a9208c4106433f895602261a983f70046005419f8f65210e022219fc3530b8e2234337833f1162226c3a2842b8c4222aa1e1c3c3067e0da41b6836f1d1e3aa421584611d621b1c756442b86d20db41b78e8f08ce3aa21e1c3c3085612ae28183f71e8d10ae8188352878704b41b6836f07861ee443c43c386a6171c45883c31135105e37386ce867f0cfc1a9c3f70b610cfe42b83e5067e1c041b7836d025a21d43dc889f029e20cc099832f097e140c451414f825613ac0a7433f87ee10d4119863c842f099c717412d825a0dbc4ab86af1e8d07fe38e805c82df19a4418412d82de04b43a685b082df04b47b285d31e8d04b645881ff02de225410b83e50e02228c273854d0a7615242a185c7113604b43b187e10bc61e44431885b06a61c6210bc8951146139c00e843510c6171c44d84170c8a1cf20ffc5d302df22dc25588b1042e0cfc1f2836b06de142c35083b511461c7c3f787f10db620043c287690856185c43981ff115610ec0b746178a16085c38f83e5076a1fc43e788a3040212144558621111905be0b788371136020c2fe8830890b10ec242442b8a9a14ec2a485430856185c43188311e9e07e442d44ab8956225445b8217067e0f94458850b0d420ed438f88310db610cc39444ab912a185c44d8217095622c43b1c33f07ca0ed43f988a28957177c45b43e591760f947ee889087cb008c00a874d1eca02241f288b30e121d3444b88bd114a0dac1b6836f215641c444e842d07863aa421d8891095622b23a6c023002a3d947fb80868e8b0db41b78eb28dcb1534013854906523e6c3728f7a8d570d5c6d946458b8e19a21dac36b06de191432386aa8127025404983b48e7b08cc41847278c2609321a1c33d06860074431420184021284871888c8e3f177c2f083b5913610ac431420189420ed41008887094639844484719846220c21dacfdd06d2150c1b58e611e4e0ed22f6c36906d63f742f64201840222ac3848f4511111b9616c82588403128410046d7863e216a100c36b06de080236ac1850df5051601b856107fa05145eb42eb8ac2345a126c0c305d609343b18f5c888f143428584468aa31044047439f84ee09d46e842b3849e0acc15886e7073d07ee871853b0a861b542a886d703f61b9442186f783ca3812372c1f310851b5e87188430dca241236ad0e310861b5c36a86e503e235ea372c36d1ae20dac6b790e30a76150c2d485c721ea35d236ac6d505ae356a36bc6d505ae438c36b884306d60db472a8e531bd23ebc2158f1d11091b5e0f788428dab438c433884303662152365c6e70dba1a621ecc4c107b11abe27e866e8c2f0dac1b690aa8b8f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c102404386c60bc43ea82b101061eec0cf80430a220cd450a81b312c5010e158851100860e241868511032e02c404a821901661cdc3c6834d04e2174c51c40b1861a144428985170161010e18685110a26145c1e58197008602c65648a2b065e09c41348a650a3e0d32021c2b10a22144c10c80430ba62b8a021c09506ca0ac42888509098a0f3402185d30f55010e0cb833d006609c40d980db069a1e3c39c81730162010c0ff43cb8a220e2646781b3118d0bc6288851315aa0d8c3ea82b10106067c28884c3098a0c3446c8a3104e209a4197833514d229ec178819720ba0d321b1c4f506c62df43ec85110a262de461d8b7086c71f643ea84f50a2a144c28b8b691ada113c4ca8b950c1a151c5b58cf306c62dc43e38a2d145e289c2af8389079634a23ecc2b109ea021428a851307062df46b68b9508af115c3ec4383812e118c22c8461172a2e0c1c18b668fb700cc69f47d389ea0ac422b847d08f61f4a22bc097172a118c23c8b7d16ce0ecc22b47d988de2e0a3eac337033d1f4e2078caa86cf145428980bb08a20d9a3e7c60d0c1e18447c28c1c8f9306cc4be47bb833e0c3415885110a2e020c46589d7066a26f410c85d313c513d60af819e8373103c642419f85620614272817d081e10240b28b350a22144c0cf8ccd191a33a4260846115a9067e0a1818509ca0ac4041817d02ca2cd420485d3081e13d41fb85110a2e422c0dc87bb0f923264230819e8f930ac4272817d030a059437586e30d9e174c0dc808500fa063c0c5868701d61df4793424d842609323ddcb35192633f42b0803706ee045c1d8879f188632cc5998731008e07bc02e44f589ca128427a819f08b211b4649419f8dc6144428b8ad7033e10c456044f585620fdc6668c8d19d2158401b846d098213d41bd42b18a221eec3e48a2509ca061425f82b08f9314443dd87c913a91f2e66a84c119f906e637586e301b206e452f41cb845606fc0e547c9836625da3e3c7c7172a09ac5ab47c784f609a461447c58a8e14e42eb47bd833a3ed23ddcb150f760fec1fe8b8b19191eee5c58c8507fe33323dcc045008e072a141c00d050513e6307861119262da460642b18a22144c1588913121a139c48c42b18a22144c5f882b11569067e46c819f117d10ae15b82b905ae096a16ac4f91ed905d616a817520f60ad436e842a81d310b407446338c1618ca3d8c51303921c1435386fb0b9a17543a247af88622b5a390c561006e119c39047ab886228e2327c64f0d311e9e01288448f4b009441c47998aa604723cbc051173917ee25d85fa854704cc1514793837e3e0c2bf8e7a815302a4014456f866e04d427f856e8f2301e403f85528b3f29dc77d859e8f0310c4463440380da00ec201808b17ee15ac2dd81c50bad1df62a2857f0afa0154014477b80d241f23b4c6ef0dc21a5a3b3c26f036d18a6018909f008e18a43d44581805a0172268c5811e0504f609e80f8802b00542684437802a10da3b1c0151e751d7600a900e8e9b00547914745802a3e1a098c01502611cf600a8ff08e6700548814729802a34ba38fc01513e91c7600a8ba48e33005483b46ed802a3f92372c0151e5517be00a85ee8db700547db45e5802a179236bc01510551b5600a880c8da300547a646af802a3972048c0150121040e00a81028aa700544b24029802a00a20b4c0150aa5009605a8215004205a401281ad0d5e18fa012c0b5042a0084012816986ae08dc0b485d31d991ac6364869a804b02d410a8021004a14f40d68545002618fc30482370b52169c19a84bb01ee0482357c0b5042a00843048d9e8ce735cc69c466f83061b520a2c4610289041e38881068cd3156c376464d806e3c521ebc58507ad11ae16c846a8c93156c86b464581fa3dda0e1c5670385058e20881628c7b192c7b8462180062dd230bc003191517b60018b2a8bc7000c67a45c7800633ba2ccc003176d15360018c3c8a97000c66545498006339a271c00319ed12160018cb0885f000c67540a3802a085405a80a287cb29b434643c383e61d721b7c61914790ac627688fc848707cc4b0414d832a05320b4c0b502d2090c82782b103f22162158c243209e06c452788768487008419a84e282d3008419a80b5042a08d40d88a4f00420cdc19a904f038a21ac010830d016a21dc43e889905922d8c3b387650f021e1c158834d0da23f7a010c0b5090a05a401085ed03f215242e34021885e05a42428021016a06c40d681af0e160dbc1e181f91bb238240e082430bc50f0e1b78169090a02d40d881ad107207046f18243181e21321b7c3c302d2121405a853d035a15140d7884f107a07e42a68dd882d305a41f2859882d306c40d78fa90042152c41f870710a205a41b7454b89c60f96010808307ca06c40d78fa90042413c43b4485804206c40d78fa91eca17b4242854b00423d9443e454b8a760084041854a8bdb17b401040a181423bca2e3c5c7004117b67b288588bc705a441d45c79eca211a29dc5990ba6404a010c53b00423fdc766454b8a7a152c11985d68b6b000c5f445b18006305a29dc53b10b1166665480b48a7714ec0d881af1f5202d40fc88768a7721640d881af1f5221dc41a8319016a085429d8237108e15260d781ad1bb2079c3048e108a7720d418c8021046614ec0d781ad1bb214f42a285490a9b) (ReplayFast.packedGroup 6 0xb403180d9193204ac20885130a2e0fbc0b98a828257144c28b83f707f21d0a06dc0f70a22145c07087b903e62fbc2ad80570eaa02bc76f85930bf2036a005c059001606145a4812b01ee197c34482791cf6010c07090030fb600dc5818241163904ae0c5817d20d604aa0c2c18b02fa061408e4241805a4304031418f806e0ada0c2c02d00c62cd4599860f01ee1c848608b1c801701640c2800b031e04ac0168063031614440be8513023a03cc146826d0a0e07cc0f285d30baa09e47cf8bd0825703dc510812b01ee144428a81fd894628d20c7c18f0482189c0fe812a848301640c2800b005a018c2888513180203cc28390c10ba617547e183b70afa169a102c5390b4d002e32f80f700161a24017818f03fa08142af824109f218c4408875b037607947e98aea8483197c34482050abe00bc07b8d5c840b03dc6558b450482081463c41fd868207f46558b9508b62cd468641fd868211cc22e8c5916cd072e07b8c25195615841ba418f805a018c8608c008017197c07b86e30de209e434a80e1001606e40179002830b016407b85110a2a368c1718a1c81b3103485e4059831605f402c80d902350166589802f01ee00b403186f90dd6063c0c586e302fa06143788b5b06661e241b18367186615841b28c51050a03942b28c3703fa011c15a837517421e4c0e58059015e077c00b8d0a839703dc392875503960baa1bac02f03ca31b2142c0f704f239ec1428bee86cf00b481c806286cb2cd4621860f01ee1c821b1cb5b166a310c01780f70cbe0d8c3438fb318a230cc307880886c700bc07b827901c207cc80141ff8aba07fa1a6cb491666119c58e433d831605f40914333831605f4250812285e315f41db42cb8a82190a15bc0f7163a3c5c5a440f7840a03da158c02f20da3d0c02e42858e5a017207bc21901ed0906016806304262ff42b185bd08220a1207bc2b118f209d407b8c2904822e52158c27705610176017804503ca0172158c0f7180e09ec5b082418192097c01690a300c503de1208205043203da136c5110a2a0936165898a843300b43638062840b00b4366806283ff09b463941cb8ac607943048f9f174106f62be83aa81ef03dc63c82651851067e19a823e8253182479340e78a2a145c07340f784d609dc60340e58a2a145c1d880e681b7422c67640358ab200d41bd409787d63c4a016c0f701b600b4021ce7b03ce09e2016c0f701b6159415886f5031e061401681bf0ba617340218689012e0a0480e8aff181e25fc0de404381b6062c0be87eb0a2204a4371817d01b61b241af8a7b005a06fc378818b056e010c0f28b1280870b3c52a402d81b60ac437c86eb0dc600b458387930086036c2b282b101ca174c7cf40e581b6062c0be87ea805b036c0c5817d005a1fac01680db0aca03947cf85d3056103960f78ba0805b036c34482b10dd61b8c2b280970c86174c14686f91e4e1e4c0168b4c812f036c15885410087174c798402d81b615943448281005a010c36484808087036c2b2868905020d9c021812905620fdc072873f0f36174c1ba8f9f1755010e0c5817d012e010c08e40f7825210f2058c7af1581010e04b80db1682067c28b8513008600f40c5817d02460a3407b801f0ada072c321854707ea1f2c09480b10a22145456c82cb036627620e5c12901b6144434482791cf625f40dcc1bf191d067e0948b8482e7105466a40978252036c2888167076639ec0df8097022e18fc4be409782e6036c0b383ad0dea0ecc3788e7b037e162c158856d025214442898043086a062c0be809702360a040cf85cd02d218e424080b0833f036c0be81670766062c2b6817302360a0406d817d0316046c1458e7b037e1bc415c844282e7036c25d81678ada062c288851502fa3b7425e803d0d16046a094c0db16820ac40948167081e324a0b3c0db0d922d040948c6900861394371817d030a11ec2368b7d19fa045c1af816702e6166c76441738a2224020b3c6e302fa036c3648b41025211ec5be846d19fa045c1af8c6900861bac288818501920c1c48041298562173406d86c90dd60614232845908c22de40948011003e0e0c0648307041e103c62b8c85193230345ee81171452184c12641298562103c232846108b2036c364804309ca1b8c288817d030a315c5b38c99022e0d7c764859b1201036e5bc80db02521444289851702ce13a45648aa902e610540cf846308b211846648d1b075a32aa0b9c2b119ca11e40dc416781b604a402185110a2a144c0b989171232242c21d819f082a33946688b3502cd067e0cf846f08f2059c59a8cfd19660eb4649419f9a1a265466441738a22145c4874129825233a459a8cf902cf11f422b412988c633e206dc0430a22036c48986eb0dc6139436785110562174c56b89d90a262b542618129025702c428887c913b104a628b85111582177c18686f5031e0ccc1968a7b14d206540b38fe9025243a44fd841503ee072a06dc6eb0dc6139402186cf061a0ac42e986f5031e144428a85090a26145c57c80db13b20ccc196891315822b545698ad714f629a409585df186a065438186a1025243a43c7878702ce07dc3c287ef13f6132c24181ca81b7010c67280b104f609ac5b88f59182902c62888a30808714443ea80db016228c402180db16f2339413d836281b71b240cf40b186c6)) (q (ReplayFast.packedGroup 6 0x15a15fc2bf06f51fe601c81908f0b14fc3f943ab8fe605343c283aa8fe7014408083aa8f971f2c39947f19bba10546ef47eb81021faa3f7c28d21451fb605c851100160f5a3f5c07b0aa517162e2805889b3076c0ec85352185124e0bf849f09b211521bdc37b14420b3c24947e78c7e2c5c07b81da8fcb433c04747e38af619723f0c21902e60a623eec5c90b9e02443c445178e1a1ae42e786dd0d2907fe0df82490a2e32840ff47db84e209cc6e347d980e631ea04bc47f012d1f56039820e8fa7158c2eb45098a123c9a3e7c1851e611f2e01c81208f93020403d87288f8f16f436487450d861a623bdc0390ef51ab637786e10d3103161a38059018a1ab234bce490cd63a6a34ac7450d29194e383865300b119467dc86970ca207823b1c0790ec5023e136808e8f7717542e686fa8ca70ddc1d486530db51ee61208f788f5f0f8477947ab866e406a3d0c6b90e1d107624a841d00ad1e5e00583a88f27086432185350cb91b1620681d883ff03dc0ff46bb8d761b123c7c5c90e0e1e362e786b90f131bec02c478789660e4a3c2c4b302391dce10a80b502aa01fc350474b81ee077a3a3c05901ee1bec0ef4743855a016239fc47b071d1ce61c7847f1d491ab635681688e6f0f9c32b816887330e642c5472d83460642392c34b06ee3cfa342c53f0d091c860678f788d8b1b1402c470f86ee0e9a185c3390d86139418546fb8cb219540b446f9891a3e5a37ac20f0a8e0972342c5470cb919e633c868500b11bc617c83388dd70be4372c07319351b8e35c86c300b11b7633f869100b11b4651f82c114e51a861a585530891125602884948d3f0ddc36d469d8e8a1a5a347c10f022a015a344c58b012119ee03583030411191e03480868c67161c34e42af837e09240b982af06ca05a2201c4030961166e735859b1cd918c637386dd0d2d18b60ae815700ad181e39885808bcf066477345df9c8e09ec6ce459b9cd6166a27ac4f51d05166e73f83fd1cf103963a280e48a5f1af410c408b8076103c045451f8ab2290a28dc26d0115145e07b81e081b71c3435485cf0e8a016406d85158bce1d32289cab30d3615a43a24511817202dc02b40d78302061c06b45098d72061227cc55f00662c62163c647058d13d613d8dac89e709ec74444e582e6096226ec6051f89134626c866e83270d1c0c98058899718242d6413b827600a2264c4c904e209846c944c99b4209a470e44c5826e00a224ac4952065130e1fe83ff08f23ac203ac07507e5128e0c59068858f070416387728907066c240c791023911760bc8ff288b30d2407f805688af2c3452d44498342027c02b443d827e3da221dc2d7219d05d6127832502e910d6051822a881b013c025805687eb07cc24e43eb8aae3b5a1f1ccbb08a50f6621689d687a306441e6c15100ad0f2e1fe83d8871f0e3c1e58dcd08f236da1e5c46108c636f21c7cdb91ba90e2635483290d9d0e0e039805686f70afc49c8a21058a24f2005c00b0f2d0dde00584d086e3002c319434380160d0a1b3c00b1f9502b600580ac86cb002c26e4363801611221a6c00b0a350d0600584f2867b002c33d433b80161d2a199c00b06750ade00583e28273002c09c42b5801643da142c00b1f7d09e6005870e8263002c098426d80164262120c00b1f9108660058f5483ff002c76541cb8016381a0dcc00b1ffd06460058be2831f002c587418b80162d4a0c2c00b177d05f6005869e82e7002c80341678016419a0a6c00b0dc9033e00580ce81ef002c7c140e780161a3a072c00b0da103860058f0881b7002c30340c580163c62031c00b0189016600586fa80af002c0c84043832a0c743a3814c807f3bec573402d801606b435a86bd0b9a3e0c0b4400b807e015c07b8367163a2de4593800b0fea0fe4596400b80ae00b413c80430016078c0958b06805b00b402b82191692002c07b80e10cd607c4801402d80ae00b4031803720722c72021c2190086197c02b800b057603dc37186f116921a5c1d98b1d00b22cd45b48b030f9e297202cc0571692016459940438cbe015c00582bb1f1e2cd459980430d0e3ecc5a48059963a0d34307818e8087197c02b800b057603dc37186f104f21a5c02180e102ce400c01b8b1c80af002c15d802d00c6144428980db0a0e015c2648f8e80af086400581ef005e03dc02c82eb0eb21cbc02b87a10395015e07b800b03de127402b847f01ee0bac3ac872f0ac200bc1ba87a117be2cd44ca8b6a80b300fc10c800b03de00bc07b8cab09f2157c0dd87590eae1cbc3ff862d0cd6016206dc02d0822018a02cc27901ca1e8463f40578c1e1c8201fc00b05760cf2005c00b007e01640168063207232342b0811716ee03dc4838ce916822da467c81ff183100fe5bc802d00c640e407b803f164e32142b080e704f203843dc81f317de1fd402b87550866436201fc02d00c640e4073827901c203dc2ad80db07f200dc1bb87f50f2a07cc0dc8c8f1dda3bbc2978415071e351c01f83d11615036e2ad80e101ee00b403185110a2e2c7406d81f317de1d5476f8593086210cc2088aae825715fc09440e780b2002c01680630822036206dc0f7163a1ee477540d98ac61a4c304824b0bad002e00580d901b60d9c64c40db99da2ce407b8371076e0e1c62681e502561fd206ccced1672036c13c80e71972) (ReplayFast.packedGroup 6 0xb540e0870111e606541aa878b0f9a27144d489c701f227220e0c99913b6277c4d789e103821de407c42c981fe1442127c0ff087506d6119804f137a18240da41d7843240720e2c24f1f3506d60da8099009e075c1e0841b03ae0b241678099009e08c40e2849b0966265c4d189e513b227744eb830f0c561c044db8671201620540fb910083af106c02787a5046608c42e985cf0b92075c1ca82c3093612cc4cb88f713ca26b44ee81950e020e721cac0ff05ae1bec4138395090329dc1dc41d78836068402787a5046608c40e2848101e612cc77a82c303ad0b3e250804f0936272a164c2c9059e288224dcb8b077d12060d080f30901106e304841a8907267418e88f28837013c4e58b8b09850fa635380588783268c18e88f683af265c4ee89ad13ae07040eb906e873b07043ba835485d31c4c843834903921f7432c8340832724140f986f68133026402789250132013c174892e813318240c98099069f0d3c0f881ef1ac50d3e72281f31aa90266304834f073a0aec1198231009e0f040df8a77182202621e0c1931a790d3e304834f06db2e2c1dc434f8462064c1b64099939e26e44c989c30e02026479c834e873b013c7ec839d0976272a1cecfd9009e0e742d189ca873b064c118804f13960ef41b6ca771a790dae35a86308587291c4df82c3135d064e30484eb03250c8e73281f31ab50ba625b908483531bec2c541938ba6064c0d48231009e0c8c0c98231009e06847ee836b125d06a62e9804f03260ba4492823106da06a41b5436d832608c4027892f03420dae31f8b1703b2328436242e9832608c402783b914ee3f74174432389b218fc49242e98c7e24ba0ffc7910235075e3bb80988327013c3d2836b0466075c0c9804f0d9a421c4e541f9837e076c07bc24901ed064e3048fdd05d20cb416b828b06d6045c0d081930e0e013c3d282330462174c35c81ff1716106c3f8837103f21874191812d13b10dae174819304660b8c33f83390c0605f2174c193009e1e9411982e903ae1824144804f0326421435c89cb077e0ef41e08f5f17ee126c27642e985c60ce41a380c10c061724364851683f31c1c34f8c108327013c3d28233066e064c0ebc78d05cd064e0c984bb209e06d602789ca8327013c3d2815f0905040e0aa851081df0ddc3cb40c18e1a181433e819281730ef43f9811c809f174c5c5804e812700841b68164809f013c1a4860b0c06182411880c1046600842e485cf0fba1bec0be837106823fec35390870b66024c4b78a8b0b3623fc03c807f020614441b681d712e203bc69d4093809e0d242e480c10042173c37d83710d4e16cc05b80b90c060d04843823102fa182c3ee860904660ee453b839d0126240403c807f0fcd03be1ff83fb0426384a049c59b1a7a25da027c0ef1476173c2e480ef0c1208c406082330042416c02781f90c7e253c4af893512ce0ba4406874501260d1c0da8811127e256413783e885d3257c52689730e02200430f404f818208c4077860b037e07640ed82490032013c251906901ee1dec7b286b51f6225bc14c81b3143907e6060823120b603bc11980af05d224d44b385fb12be0b9c4b9825f0e0220044ac81f906220dac6a64801a0162c34474814f12d917ee7ec896e85d30304118905b0b9e1724077860b0c0608cc01085fb068e402c0be86a91f363dac58681470e6e1d140b98b290ef614cc0968aa105d229bc48488011535187e405895886d7383c1b58dd88bf703bc30480c1046634f447f8f65207629c2077c609018208cc07786f3214e187c58b88111fba17ec6a4461f81de182430f48119856084c5ea461f9716106e7e1806481df2e2c060802101de06844d98fdd0c1208c41df83b9094229dc31f861f0d521a9c05b87ed1f561e4420d47ed8ef61a3a30fc0210c16180c02c83770db6187c10c8ecf0526251a077cb8b0342182c3018609018208cc26183b91f860b9c3f6858506ee0d0435a829901de3ec2407c2ff01a20972406c5cf0b92182c30487450d3a1ad41b8480b8622383209bc309026e139418240ef81de051a3f6c5cf0c16180c01080910db6016430f8fda8fcf0d24081802900ae034415c4653803e23c2276c7ed06e1130e25d83be8183030438686090d9217242e7860309861a5434e84bb022e145c1e3806489871b3484384c28183174c11980c109d71b34843878d0987009442340c19716030220dc41b09d625da20dc95512fa26144c0813d12b90e565ae8faa8183182438382310d9a421c35c86c9034207fc82d8653077e03041738fc302220cb419b806504da14440a387f10282126c26b832312e234ec0968a53156a29a44fd81c107fe07e46ed4323864625dc4be84ed11d50c8e4b1898b12ba23ac3808de0818318241dc870704621ae436685cf0b921b243f380c1093617a40e2839516a216cc76680651f223c1c0b4861d00b1030605784b10fe2092486283230182106c12f8d4f093a1fd42618b3a8fe30ee40d08809001a320400546538c121c1c118905b0d7206840ff86cd210e202c173832d066e0a240e490691d9a01943298c11096225bc4b88a4b152e298c4fc81c103f21fc2405c6090d9a421c35c870704621f9c4b7480987720ddc84944eb930a13ac47548018e02053a32bc2851fce05a21ccc65707311e361a4860b0c0617243c6437b868e))) (q (q (ReplayFast.packedGroup 6 0x3df43da80a1149a374c72141238a7600f4036812b094601440908f5b03723b4c0cc85e701e203cc091824d0aa60afc11f86032046395c5448b5d077e2ed20dcc03d203608fa0c8c26b1c3900f60ce854300da1ac409085431e6e3ca40d1806d0256128c0288c0f0d9209340c8803d077e25cc4a7893f05821dca0d3c03d03210286090807b01420efa07cc79300b1028601e873280db03e430481b9024201b47bb803902f6355c77d80a1034e1b2435641b981f206e477186451f3a068409581210946053430481bd04160bc42ec41bd837219147bb8101037a2e2c1db41b98c1203e4036c53b025608fc3d2841f00da0bc20bdc15f090504ae0bd8189024503e625186090b5a0c4c11a823f0c8a3ddc07f81011f3a03e41158f670732159c1db40f98c120c4c11f81a10c8a19d409084a30299014609586750646014426a8f630c7e03e411f86450e0a06e207cc0251019014609580510cea158c30480f90b521b2c34f4323825619d47ad81a31e521c441918f63031e18fa191c67500a204ac20f82f18c1237dc3bb420b8d5a15947e2412b85e208d41058225004a19d409580ff03a63ddc11f82e98c161f72095cf5b024219d4028812b05e208d410582230646132c012803905d2013c0e086a100f6344a174c2f10416200c0958323046a08940128051047e023430585cb0ba20ba46d144cb8bce368a178c6751eb6068c794812304161b1466d82250b0e1b8c7bd420b8c7e04ae265805185e204ac33a8f5b00a207042c483bc80a3014411a82f1044a04ac33a823f0c16082a178c63f02570bc42bf8f5b0cea070402886f702560bc602882f10c8a1262178c051004a0bc42d1823f046a027c2d087b50b3b068403d87ca85e3014409082350cea0bc42b38609047e3d9c0d0809f029a1e2a178c2f102511266304823e80db16840d1812301fa3ca47ce859d0b461c4420f80fb030e3cdc090814d0f96057c24c823900da192c34c828f1d9112660af80fb030e08ac764828f0d59014624c8b8b00a101b603686811f8101463ed85a10346048c07e8f291f3a168c0128711083e061c33a86c90f8e1ab434c822b0da2192c11c85bb0d0201441db47db8626126679484988627068c33a860906263dea3e6c1b90f151ef60c281688f6b26ac7a5822a8f4b1ef411f47838bea08221aacbb513610c8e19181f10f05082e027853b077a16243ee8802841302ac1154175843a0e6c11a817504160d54104439b843a0e6a3cbc05906ee19723c6c01702821032192c325045a3fea0d3c239034e08d22ecc78b0e22069c1af85d904711e2e11a823f013e08aa31ac2f11e4d18be066825c8bfb18d4294862e883317f43da84188f1339640f98d588f0707bc6bd417782ee3dec11f4781833a08fa3bcc24b0fa51dce73387731c3e09ec19490511b491c7e110909484d709ac72d46818e3e028224cd02d0c7d125e7878803092e12642c38cda8ceb0d1411b40f99436159434086751f8a03e23bbc5630b5215ec37147758e2a1dc23b9ce4304ee399a262c0cd04b5069e0d3871106bd0c1e38f8422840f0c141838207098908de1a58235846e08d239fcf691df51cde71282691b591b5e6c386d70e6d1cf613b90d48e7310cc86d47379ad2361a37bc5a3047d1b6e2168a2a8daf35ac6bf46d18ac616740724237809e08da284c0cd0dad13461cc822a88fb1fa477d4399948242e21c7cefb1f2d0c4e361850882b7056c0aa8056819b0334189436387320242161c2c3071e11f41b1443997ce151c21c423389a208ca34fc70503091a56856861b06f70344066837b04ad170e510893f0b1e287a2dfc5bf0b86039c12543e98e160fa233ecf310e161ad40c245fb9472414c46741b983721d2a03bc5fb00ed19c6382869c8c3b18743e946598e0a1b3a32bc3490f11112e22580588c63072c3e9461f85fa1e0c12e461d8a7e14dc2d445fba0ca3bfa2cdcea31b9e11fc761459791a62abc2188aba840b150410241958e0a0652299c9890f0225ea28bc71f085113b64b38a8f0b1e2a32275c5690d7a0d942eb44d983921b8a267c4cf04ea09946cc44cf9c5209a46d8402d8baa00b2215c0ff0855128e0bc8f4882630664098449180f21dca241c0210f21112630d853287131c2c1c442d58e120b52203c03720d90cfe203833e87af188c407405180a20f5a21dc5cf0b92013c29d816881ef06fc07b441b809e08d21f3c1f50b2d034e06984ce839716dc0e543c183da32ba1cec27504ee36a21cac7db21110d8e232873f1d410d5629f80171e690c767b7873c857b1b4415e8a808627034402b430f80421c62174c101209a1bcc32b42cf973236bc1348e2685933a1c6b082431ced0b0e75287391d3a0e3a119c0cf06c508c62e787070db602441f341c58e6e01620e0c491034210342248f34836b0a5c196825c832b1d1434a80f98d6a016204cc6190531013e02782310466026418681b5124603e40ca88e306260c74490891d0b9207120cac349049e0b2448e81331fad03e60278233036a248c48f8707125e421c8428fd905aa140c25084af126224a449688e312561c04162819501f240f41aa41b5809e08cc0da9085096e26e40da9085210e12dc04c804f03820b0c24181b5009e1e9417481c085870d240ab82c8838306d484284af09423f6425b8713009e08cc11882c3209e) (ReplayFast.packedGroup 6 0x7ec32982f3059a28c4102817685e70e24135405588123bec20784110a7602140b2834b03021d7409a85fb056a015416183b10a1102c61dd80b105e623842fd862b064203746d9452b8586109c5184509859a250a216c543047d0d2e1a5853b03f6109c73182c3016217d405580cd085911f62ed85dd0ea102c605888d8885b10b4311444f873a31d476742859dca0a12216c3970c890eee4f18cc111950c5e18b89208193032463a850904a902e605c82ff981e08fa104c7e904110b3634083b8843f11f43c1411f8d821adc1668340817302e43bc823f16ba3f0c2a140b985fe087c08f823f03460b6411c852b017109ae472891d063224ea05cc7791a260eec2b585d7135616ec13580b887771de41dd9081100603d40c98946843f1f14213839d047e0d140d182d90472034410f805085ff1de468987c5096e12cc17f823f068a1c2c0d1854304720b6432e83650bae15ac4a38a31085a113c390822707d110b609181f31a650bfe68987c5084e0e742168111047e1c2c16c865d05fd139e2738d3282ef3de4161411f82ee047c0d1823e85ff0d1411c835b0bea02ac17f46998b7a3fec3db80511f35034612c825701a23daa0a7c8fb133e28cc5118a13145e1c0c0a745df84521eda22bc45714610a9e0cc8427073a096412d82a70552402c099834d20b60594114834089df08941a043eb8cd60faa104c3ef09de17d4104801703bd0e7634c839d0bbd0b1636f82c48903120431f42af8bde0abc21a469984e209bc1398db28d2f1a5c74c44f3819a09521cfc39f09e5194e0fd8652826f16e41a38efd026e0d2415483648ca7357c74186531bd913ce2798dae8be33bcc21285f1075110b621681fa8d03200c4b846538abe0dd2231ceb91d76118c75a464b804a21022cbc59705cd191605284288c6b0d1c12a4623805202943d741b7972e06da2fbc4ff0b65141e1718ec8886f10dc826430984aa188c184444d8d6a1af43e742798d6a1af413c4275868e1b0428381730899099639b827504ca364a28cca8b155610cc468436386c60712225c6c71f2907460e882e6871f14642254285871e0ee2084c1bf0492150408482848bcf045c14c45d983321bb43cc45978df6121a216c42d0b2d14e615382a905ff0bfc3378056885b1ce446b842d11bd02a629c8058814b029405445cb809610a22e2c1fb183e0caa2d0c429014a13ba013c6e1004d105e36f8416890f121c173459d9a860fba2c5c44f1ef2194c69642c7928628b44f58a33058e2822195c32b217d09166998123048a361a2bbc427143914e607b85f68a3715ec1a042c78dfe0b1a28ac635077d077640181dd0cad139e1ba8d86830b0614793446f88de139a284c62320690bfe02b82ff0989140e2b0855f0ab63a9a1b1c6e906c513d60f98d5e88af115c512446f89ea11b42378e7289eb3a2423c8e6e893f1b7c24f44e79d0a3a2c2398e7088cf0b5c2338298893f1b9c37781c488cf09fc11b82c2846729dc0ed86c51aa2161c0bf81810466127a22bc4e7146d11564a6825901f60472218c43104ae3e941b34431861204dc0c08fa500a10e0e70a8e2d1d1e1c9c749437b8706133c1bd84308707133c13a838286f709a4711837b1bc510c66c1837b1b550e0e1328d811b220dee0f390f0865709dc86342f392362304218890e858b1b9c37786f3038901d62dd8074856f0dec12c4295a0ca200c3c1426b8f06200c2bb423788ae42da105c37702d1026652d809908a907ee39e84f483131bb47c0415d82b2146a0abc15d02ae02b2050c04f0a760284386860904161d342e785c903f61a7436481bd083e08da091c2f31d3e372c2338dba81b7172406d40a18996013c29d819d0246173c2e48383057e013c26581990ba60284078803d021e19d428d40a1899643140cc8f9108ba3b9c304863f03123ff42658123009e066422e90c51f223b9c304863f03123e341978f570d92174c0ce82c50142180c13541898a0613fc36382b505de25f2091c7070996013c29d8337219e093c0798f8d031203ec03e86c70d6e0a54091832b0c060ada26ac0a30469132e027901a895b040414244a380de1a3a1c1c6fb104d0b164038395128d0af615e82c4864701bc1c142c59442281c1628a1086270044632407d810a01f42a942f1821e0b4e1369042859b12343cb426b841208d2126cf7905dd082e027853b0a29048e0918c5a83fb429c2e2897e838301c41f941bd8a5e1ad41bb843a818b162c06240a1814225da0dcc4a1007906d60da829a832b0904227412b852631ac14d412380720a6a07aca2103fa28c2050c4ad118d022600c878c80db0b4c04481ba807b14ac01e4051819a096201ec06d00a21ac40508645009e01b4028869b0ad23d8c26a803d025600840ca87050b7a1f32050c06d00a21a6c2b484d5007a04ac29d81950b9208fa028c12102463ddc028817b0141014601e82350256048c3228f7701fe1ae4361874b00a20404126804f007a01b42518121042a02d42ce8b5d0f6a0efc52682cc814300f411a805102463ddc080824d01f603fc0d08645007a04ac2518121014206e429c82cd057e03d41498fb10a1106e6091804f0256128c7ad81b90f6a175c29f81c0837300842ce40a1804201440918f770202093407f81a10c8a013c01e806d0256128c0908f5b0d7a1ad42b48ed50e96)) (q (ReplayFast.packedGroup 6 0x1fb425e80cf0391049e02881a11d22066a06ec67500a202dc0d087f91d22046c7c890fb01f617043b483450cea0c2c1ce8a1c819f06fc12481ad09b217342ea849e80a32e2c06e84bb0772014416b82df0b09014608b811101ba12ec259816f17160ee40328511016e0684027805108d608d406782851e7a0ab42d9840909a6135c275852a819f08d40108b8b00ca09b43c58edb0f061b8437485f30732348422984b1001a41a42a884db0282094c2ea82ae80a3128408b811101ba12ec259816f17160ee403280b70342013c40182e7045a01442b4843b0d6a1b1c1b7828107ee102418284db019e09ac3398d3b024e084c1bd89a109d223b2093cad9027a049c4cf8319141d04f648a88f91222163c70084c11bf1049e4ec83211225033e69e813c80a30b9c1ae822d02de02dc0d0804f1716140c1dc880300ca014409387c50e420adc2138fa909ce1774507894311f60c6469e40518a060ee44018051084e28c427380cf07d505be5c583b900ca144405b8357027e0b5c2c2413f83060d5c19c82e70d861ae417b83b481bb2e2c08b8065009e04fc06e82d705be08d414a896f02de104454e84670c7200b40e440dd827e045c06e82d905ba0a9206ec13f1716045c03281110a2202dc0d0804f04661a2c17280dd143908ce09f8b8b022e01940d084bd05ce08b41ae823304fb25bc13e8d3c827f2e2c08b8065022214440d0826d030604fc17182d7097a0a5425884d9065a072435c86cd091618cc26d90dc827f060c1ab81110a2202dc36683390d861ae409f82f7056a0b9c1dac5a31db50ad636481a1022e2e2c05b84b5056a0b0c54e41278812401477940dd824e0aec21382b707ae1f1420886cf0dfa0372096c4b30a9e1e9c1da872102590c5e0d6805300510c561dc81a11d22046c07e823510061342122c0b703420ce41a384cf03423a4408d824501fa15048498295046909ae1358315062e238a2c2c2e710060722261d0a50b09066e1a2819a83f328ec670853d0f91066e0278235042a0a5405a87c91b92130a084ca771aa207e4084819a84873a046af82431ce914560d6832d0f621e32267c10f06950d467d488fe84fb09f450e42a585ce28741a882a504fa14521a8ca1d009e107426740dd92160d4406e8a9c8c3f3d4c366881288ab115412c413d92fa26044758955130a2574274813c8bbf013c2d6433380e606bc17c86f10f62050209dc10f035e018c347813b066517062b486750d0619dc36486b506ca008420f8015046902a636186b90dc6089405441c9809e303c0e4878a87d71c847d287b8825b04b409142cb8a6a0b2a122ce911f220adc25542178d4e34b2091cd8705de34cc091805f0e561cc43b687fd048a0fac14f821687b7048c699812d07b6361a066c073019a0bf437a45a3844a1d0a262c07305fa27c42624051819a01422c5c97112dd161680087e689eb13d4740456f92de37244b845159a7a25ba277cf7d11fd13b618d832112050d167c88345034208b436284e58c7e25ba261c51312dd05be68990691b9205ba04bc5ad09da254404b405180a211567d2817c883b10744b740979c9e39a472f8da7017e025a225c5470f2d006e00d83a888872c2411587831d5510ee3e2836284fb242c19089ca83070d5c11a4155869a05540b28183025e131416b825c82ab09f40aa845904ad035e02983a31d5614fc10780d68833068402782d9045a0d7420c4431944a1b6c51c408f8cea023a1a8ca7106a2242a215c1fb128d0f261e48a1c883310641eb8430883b37ac5564309861211521edc3db00bd0f664ea83d913c5106602b80cd083906a62e785c903520ba21e8c58b0b390d8e689865d09d50b3624482c282fb18d4272415d811a00e40ae40db81b605f42d1823f05ca036a105c365041505f626180da823f1b5c27782c281b7047c06d817d0b8208fa0bec11f0ad2036c28a8281022e112c3648675047e08e416f82d90c8614bc2fa822102fa0b342998264859b0ee44018d3d059a19cc10983ba82fb0ee41c38a210bf60b344a488c30832250208fc0db0a2a08fc1ab805482330b7c11f40db8c061824305867501b606f41dc40db8c06046435c80db0b9e1724383853b0cae110a08cc53b0232180c2e485cf058a1c1c33a860906e20ee455e83628233180c2e985cf0b921c1c29d86090772046437d865702fa1a8c55e86650855046606d8609077e045c08c8fdd0772140c33a870705ce200c117811f087605cc120842709ce28c208fc3b9077e1c1c2a08585023e1a641e880d1032a14aa06dc60901b60efa13ac6750389036e30486030cea174c3838fdd05be08d406d83b905ae200c08b84b304ea087c141866505323ec4404427585ae1a9c2b787970d9e1c9413a822b0dca0cea2eec99f0dae24722edc2410f2d106637f84188b830d1433e431586420c5447342019b8a3af46fe82011c69005600a87450271144e3c481ef03e235da06bc22b01ae10d2284c6090a2501c6038851686931cbc39142e986920ba2249d06307390fae0f583ea883b01cc30f43e9809e175a1e8c34507d10eae2e085de874f0eac1d3419b8dce124a049c19b01250d2e01c83d085e70d1439641778de6107206dc04f0f5502c61a380da80ab12cc25b80b90822103c2048675047208fc77d81a3085a045c08882df05b20a1402a83130162) (ReplayFast.packedGroup 6 0x4747af80ff05ce08d432587050fd6063c07790650add037605b87f881b3010c24d40cda102047450e8da301f60e7c22482ce812f0ddc1d44065953e29bc0328a84811f166c04b407b878a10aa03bc5450a7a16a2028c73f0529010e0d080b700a2429c02181170ff201dc25a84b3095e177c0ba84e480ef068405b8051214e010c3fc868f00c61fb408b806b0e3e05d403b80d90842033414990a7064a0cca03bc043021e014485380b7034205343fc8175214a1a3c08b817500d61c7c8538f570dd60bf415982930c7206fa021c051214e02dc0d0804f0086040425984af1dce3eac683807705be0b641ab839b04f901de027896f06a61bac030c0dd1a79010e030805100d61c7c85381af0342013c0478e910e5200ec021822d15ba0da403b84b909760cf41a240778a8e14fc125865d0772016438b84bc8087014403581af011e1f2438f80610d1a013c02184b9097637241a9880712dd010e02881af011e1f240d08e91214e013c03d804305360a4430d8362808701ec028806b035e023c394803b00c21f2403b81a1023603ec7c88e91214e02dc02780c7043a0afc07484b70bbe18fc16a804281d30afc25e83b9040a1c8480e844f049a1efc0a740c795ba19ec2a382b680f7014403581af011e1ca401d80610f920684748871f0d1a013c06384b701d21b2403d40e98bbe013c15e82d506a618fc02140c7811e014403581af0e5200ec03084bd07721f240278778811f0144035871f214e02dc19d80e9011e0b6411681470d0a2b72047c05100d61c7c05b90a7067603a40d086eb011e3bd406680c703423bd402782991fb641d41b140c780a201ac38f8061034202dc853833b01d22e2c375808f1dea033402784bd077208142f387e30d7a052a047c1a1016e0144035871f214e0cec0748b8b0dd6013c05784c5011e12dc68380c7046a0d4c08f82150dbe195429087210d8e109c1ed8a18818f02dc028806b0e3e429c19d80e905cd023e0d08051214e02dc19d84c500d61c7c0748b8b00c206bc02784bd0772092c1a985630b2d0186028808f096a12340808fab016e429c0d08ee70dd601840638ef5019a03e2063c0b7214e068477384c50216031a07cd0a7035e049c14c40c7828e0b9a047c08f00a201ac38f90a7035e02dc0d080c71d22046c7c887c901fa05bc09e84b709760ec410a822d043a18fc07c813f033609440df852283370684057897d1efa1a5422983da827f3da41078ef30f0903e631f81a1023603ec748871f05f603e409f8523041e151c0da413f8d7e18e43cb40f98342046c07d8e91009e0afc4be80f90f8a093207cc6bf01f1031e028806b0e3e429c05b833b01d2031c16c822d06ba2b741b4844a818f0144035871f016e429c19d80e90222023c0d080c7076204fc0cd8ef5019a068477a8299214e3f6c0dfc6b50d7a1e5a0cdc1a1016e018485381af098a0b9c15c9073046a1eec0359069212600fc21e821e827f429c03582f90de21f647b48ef50a7e151c77990930e42197400c813e818f0144035871f016e429c19d80e9018d023e1d6808e81b3429c33b868301b20d0a0b7c10101fa03ec853806b16122ebc2478495027a00fc10f85411ed23de483c8f0d071e1c1425e414b81b219ba0a3c06b0e3e08b41ae83690cdd04fe17c86bb1ed226d40a0413da14e01ac56e8ae70a7e0e9a093cfdb0c821ad435e820a823f131424340c78342031c25e40e9a14e19fc34886dd01b30c040fe40c7a02e0b5483487e901b1023e028806b0e3e429c0d780b717ee00ec67081f91de6154c29a85370ada0cec4bf8add018e1f6418082fd040e08b436e8299214a0b9c243865b074501460278051096e12e42d6808e812f29bc5248909219a2a82047c0510342025c01c810f202e023a06cc5f10749025e02884b7095e02dc0d0804f0cea2e2c7fb90690f8a344c39090370d8e1b3428180971d22379c1ce81df09ce286204bc1a100a212bc25b80970cea3fdc02782d507ca40dc36686c7016e1f143908d13028e41a45c582bb02220cec13681411f52091c0e482b708320aa411a8043023e34f450c84ed1389010e021893e812f02dc0278443046a204c20890691a260ea203dca4d04be0a6c14b830d08a60bbc04b8a6f153e01960748a908087257c474896b008625b2028c0b70342013c028856300ca00e4087867500c609b43be8f27097616a2032c051009e036403d869300ca3b940e440d98ef212ec30e407b809e1f2403d80818976071a032c051024601942b1858d016e12840d0804f0222341c06c8693067609b425983b1010210442d38ee5040a033c7b3813f0af6130c39082b7058608ac213812680f70684027807b01021f243b785450b51049e1638a2082470ecc78840cf809e08142b2901d1f3e0722028c0510246150c06784b3097619d40288b8b016e06840278235062a00e43fc8d57024d048e0678051171602dc09e822d0902048c01c8c0f05e5048e69a81a11d222e2c1dc822d14ee12cc33a80b7009e02bc364832909e604b43e487c50e42048c4be413d819e12cc25d8051171602dc0278235062a09145a88127850a0722067c0cf00a2150c4b7834f01bb272c538831f1215033e33a80b7024e0684087826d0072018c3f680dd00a20a3c0678769181e19d402782350f16052c28a8028819f03740938675016e)))) (q (q (q (ReplayFast.packedGroup 6 0x3a410e8e0b044a309c07f82131c561b3471f81011c62014c31986e2820338e46a981f30b1a0e1c83284b11c660fec20a89691fea25d207fcd5301fe011c71840ff9aa607cc074821d1c16085461687530ec2080c71989250b12325461384030b66102471780db124e38e428883ff09a638fa023c55b03e6011c03c40e981fe03a472081011b36109c08181431aa6041e019855b03e62fbc2b883490eb1040e07f8101084e004c0748e41011a0fdc6a98bef0eb21e7460181028203004c07f8e2b01d23904080808d1f320fdc7058d53042607cc87881039f6a38ba080c101007239040d68c2703320544079840d060600a4033826d0d1e11640868e3d0d36124c710866d1441040600980eb062503fe0c18e2101d239046a9855b184e29dc11a803d1c620d640238a0d1b36057c07ec01305e103e6009823881db0b6c11a40e98afe076c09486d5020e08d206ec15f022604341694097838a025a06cc059068640a435740d781d620a2069c4350471033e1098924819b157c1398b97037502de27f86a70e160cd4367409f86b6015a04ec1810266033204dc539056d026638385650d6a1724300852f0f79024e009823e811f16ec27b408383960392040c2350306067203fc55f036d01ee3558da880f300bc785407781e203ac0d780290eba128a037c10f01e203ac0cc81af00ee005c0378131027501de107820d01460d32032c3e3046d018e5d385cb03c1010e2068632803715d40e740138cea010c0d0807f002603cc031401380860194009801b00f201fc02780770e51019600d8013008606840278ef1010201ec075817b0e360d2c010806480f70204021807900fe068403d80210f310206009801b009e341a00dc0130086013c00d80830042057c04081208107006c0218079010601fc0d0879103121ca43f2809d0695006e021807900fe0684047807b0042006c3cc80650799023e02180130342013c09184b7097612cc08b8111040a092c07480b70a220d34390862d02aa1f5406782990a550196021809b013a1bb47f14061840a407200dc4830085004e021801300c203cc069804300c2093c07980130342013c16f807f010601e451d808f0036044403d8021016e144411a834d0c5a04bc09a875d1006087c16f82e30576019404984490132035c257856e812703b416184af08a1023e03082df00860b8c009808300fe097c027807b0042120c28882350eba419485283531eca013c0578dc91396090c20e82131c3101964e28a6f14c20c44032407b813e010a030c01300860684049808f00f6010c7c0812100c21514247408f8086068404780930026010c0d0804f00fe020c03c801b0222036401080f90d163d9425e80b70a2212343b1834d0c5a04bc0298b6d090e08b406e40f981b200840d08013008601fc04980790036044405b8511069a18b409781350eba03e425a82e505ba114411a84f300a2035a07cc04300fe01e40d0801b010628ec7b280ed897a0b3454e40dd846a204c25e83a10add03660d08013008601fc049807901ba006a049c0130086068403f809300c6034e32580608127010c03c808300fe024c075817b0ef61c6c08b818b00421762049c0d30026010c0d0811101da1a2c7b284bd01b2008405b876301264292076c1110026010c0d080e901da12e416e80b7069a13cc2bb40ed81d200840218111002601fc05b85110c5a04bc3ae90a501da0b64116881306ba042425e40ed83a208d2074c04301bb044408140d98206010a00dc7992102151400d40938596024c11681d0812708d416c81da8027010c0d080130976024c069c0430342048408e8483013f12440c1401380860684009809381e601ee078806381d605ec03d401380c6010c0d080af0242117408d80610106120c00981ad0a7a06c42488385025a0cc411a40638086068403180f3011f043407880eb00f70d2c38d830e80c72e2c05b804300f201fc1dc83bf02220cec1a6812f062e018c7ab81c880c70ee402180b7077e04440ad862d01260e5c03c807f067604bc18b81350f0e11441a684b70106013c03182d9083210ec3e282a7058610c422b820080c7018c1ec8431078a29d418d8d3c80c725c44a3807b16da0992030c043034207fa021c6750086023c0d0803d00c2027c069806300720434283826d0efa04a2069c04f00c2023c0d08043007a085405a811d0fd618c2047c043007a018404780d3009e3bc40d080dc81a7010c0278121198a08d2047c043007a018402181a1011e034c2b381830042036408e80b7034d03663f590b081a7010c1db80610afa08d41728128819b1f54115408f85be08d2030c043007a2e2c04780210342033416f82d705c6097c06c804301d2043401c828d01da09fc38c80570e9e010c02780af12de01841a98803153a0d44164846f1b46034c24b40e98086023c01081a1019a0b7c16b82e301b2013c840811d1ebe1fac3a78da312de03f40c988ff06a63512047c1a1019a0b7c16b82e301b2010c027830d05120a2c840811d046a085405a87eb14761d3c6d1841d011d033607c80d90086068407482d905ca049406e80cc81d3068406e80f90042036402181a1009e04747af80fb01fe1fac17384df12de03f42778fb101d103f611a8d3d09ea0d4c14a8dc881f30d5c0d083390d520374074c0430e9e068406c804f2102) (ReplayFast.packedGroup 6 0x63e33a86e2831719d43f040ef8cea03ba0c4c6750f4105ee33a870e82eb19d433c41738cea14ba072c67501c905be33a840c805b19d4016400b8cea002a0b3c67506ed059633a837082c319d41b3415d8cea0d920adc6750681056633a833c82af19d419d41558cea09020a8c6750431053e33a81ca829b19d4773414b8cea05ca073c67501cd038633a80e080b319d402c40578cea015a0a3c6750e8d042e55e810a827f004c29d863b0c6e17bc07c413d9b92013c5da400f88e611d4007413b8cea075a06cc67501b1040e3ab87ff020504de30c89e6826315a428485e5068504b62448af6824f19d4055833a8247004c06d41218026023208fc675069500d623d803481fb19d407e40dd8cea0372021c6f3008503ee33a815c81af03ec06b404b80960f7a08ec039010e056433a83cc822b16dc09b410b835a0772084c25f0b89040633a82d281db1c1c0de40d986460832038c3f300e20fb2067c609030903260099022813f158c04f86090fa61de47a585b90cea0cf401e409f8c12020e33a863080f72a2c039c0130179016e33a8fbd043a256c1cd823500e60aac04f403587fa00d2022c55b0ac23a62007cb8b1b7a371c69b80451b5207bc009805b18721fd43ca825f073a0984777800f171636f406486cd1baa01ec2048dc101063f3417a8d8d0796296c6e64083971636f47ab8e4d1b1a0f2c6e6407b8f8a19942d7808c80b72e2c6de83f707f20ffc6e08dd50bee0232022cd37008a375c02d81f312a6363400980c917160aec11f80db019e01ea022c0c9171636f42b08b910106362c318804503ca0fdc6308411015e08fc06d881312dd034e0fa866d0ff5032669b80c90c1207cc6eb40c98c12375c69b85f9005e016c4a98d8d01920db43048dd71a6e016c301804f0a76162417488028193371c1e389251b7a084c6d986cd1baa0ffc28f89670ae610242cf8dbe810718240418ee50afe0322041c2250afe085405a8b91010501e60f78078819303b40ed40bd9eca023202dcd8b1b8e016c5c58dbc80b700bc0f6855b008a198402281ed0aea016c0e682150ab60ffc6ea905b0d9a36346d982130c9a0f0c3aa8433098d016e02281f30ab600bc3af876d0e5e1e743fb805b100a10cc05e40c584c2003a060c5630e92146c2d2406381ee018a058c6df0dce1bbc06c40ad82c240ba053cb8b01b5029605287710eea1b8406940a5847e08d42f5822a80ef14b429481f5126501be2b4809904f10076052801d00de004c29d8121018201bc00e80770241029600e806f024206640378013003a15541718133065e293c31e816504b21414332407785ca024a037c0eb01e201bc172810d09aa0d32037c03d003b04cc1a380130a76007408b80eb01e603c434780a3014a293c382900b016201dc025842108a9008e1bf80a0803b00740538023015a04cc19784ff2016311403740ad896a12ec099834703321c1435480ee814f0664151406f88460eac2124023802604cc1a3853b00460cec197841f016208fa011c32f030e007409983470332004c0b2810108ba1aa480582290db90076009853b0332007403e8166803b004c03780ab0046004c053806f0156007411d40a780de1c3400e80ab083501be0378133033214140b28327015a032422e870d096a12ec009853b0cfe08d405385eb04460e942e880c481931a4c22e40ad8026066403781330a0a0594193823e80df03c409983470d1e03ac05180130a7602940af80f3021e06640568303009610840648c750a8e01ba00ec2e50039026e0b9809a805716ec015410783be150431741038c1e1112080c28302ae023207fc5a107dd03a60d28da281c707cc7a8864880bb11c40a480e28093157c017827303de06ea007c00f1c8203a46f281e70aea354c02280130ab6017403c83750e561cc43b687fd20aa32942c98595042a17e4160905b047638847058357042638aa015c56b0802175a007c013001e0124718400f801e38bc2b38d531c7200bc0748de5005638840f4872b1dda32d47628e328057309c20786090c61003e6a980e91bca01140f2802b001d01260748de51aa601140f2800f009238bc015c56100564182024c00f0ace0ebc278402b9c720ffc1fc8e3f067e38ca007cd5301d237940f28045001e0fdc015908d1c5d00ae007802b081638fa015cd9b005611c40918e3c801f00ac6cd80491c6603fc7178567217a0e141d9800f002238f4238845f1c7e10e471d40ff9b36099c23d8e3f099a16ca024c0e91bca01140f28e39009238bc1fc908c809303a46f2804503ca366c71c81c31c6232d430387a8805700ac6a98049168e38ba024c0e905623792015c6091c6203fc71781011c62366c6a9802b1c420a5c138893f07660482015ce3901d237940248d9b184e040c2c0872b1dda32d45c78e33082616fc20083ed00560f12081c6931775040607481031bc903fe6cd803301d237942b083790f3e1d6c07f8e210202040e0f28d52820300cc2b083790f2a1db44f9849d042a060c21340ff83c60f3a074c0ff1c8215fc0748225035a309c08080838c12158c0418128820303fc720857f01d20894613803d02521b5419e40ff81d208747058d5303e603fc080803d1c421b340818d9b052e09c40838f91028612ac40989468207309c0af80fd822a03f2080ce2b05263b3c109891c81ff)) (q (ReplayFast.packedGroup 6 0xb6414181de814b1b342a180c8806b00d4009902e806b0294027902f0b92173c36680210d6e059416286c10c0613fc0ca8f650d8e013c5c580ad073a0bbc01a8a30814b0674049409b88123cb2001c25f00060e7204cc3ad1475025e35a86bd02a205aa047c2730189021636386cd017101f625a8f7880e71ad435e8058800b1d342e485cf0a820014338406f836212f2034cfd50979014605080f71e6900fe35a86bd00d201640b285691e961b2401086c700a23d94009819900e20df407c82250bea00fc09c8221044e16cc207808500fa186430d811f01ae01bc09480db211609942e18e991c6e3af475b81451d5d01be00980a480d301bc034807180260bfa037c6150ad2014432140698c2a1bbc36480210ad2172407682c50d92008404c85c90ba6013c2b486b50d8e01447b28b8b00de0ef403880e900d101c60108d1d06fa0f440bc851680d3013c0388d6d0b5601a2037cb8b1eca340a034c3bd06a9014631d86b50d92008402885c90e8a0592028c0130d6a04fc0ba8780807f085405a85ee80770434087803c800300042ff4035866e0a6a018c603009e14ec2dd85cf0d721b340188275006a41942148183030205e40c381c11e0e05547bf811a806b173c027853b0b761ae413a86cd07e2167400f81a68063173c027853b0b761ae40db880302ce00d41048030806b1b3435c85cf009e14ec2dd818f0e8a09d40db81bb0b3a41e402888030063060c027853b007a02841d68381001a025a003c10d0226047a002c6b50261000e04d84268003001421781c9000212142f68005000e10bc2f1854d0076185c00180350a9200c4230862107ea09bc06e4035800a10bc01d8617006a04dc0968621017611ec5cf40038bc617b4002842f0076185c2ad80070a9a000c2898035007e15242448137025a114c31080bb0992038c3fa8571015e0fdc0a1823c807f00c4310803f04c20bac5e580c2809b09c405f84652139001e02680070c2e00ee01a803b075a3fe2026c5ed000a00d421785e303e6013431080310a92122422985b104d2127423d8162809b001408b842e806f16ec298840907d100c623490bb103d001e2178005800a070c23a80068053068c84040058c4205c40028621005200c408981b88053004c29d80cb007200040338029009a1212018c013006205fc034811c806300d430c814d1efd001601b80050a91001e2868b59080d0016286845b094e142c28687d10fae1f043cd818d087d00062868005000e070c0008b311a0a07cc3144001800e01bc0af8eed0f2a070c01a842f0bc617b400085590062207c069862108da153406587ef0b8d00060e1850f0a1a11d4253813b0001001e03983f700de2e2c287850b0a1a10442048617085e171c2a5846d000e149c29283d31dd20e2a003c50f0a16143425280b3071a001c1ea4073806a1824009808f00e5038635a80e080e701cc046406f8bda072c01a81c50bc61a1c03741c59716185c0e287a90e6200c462041cb97160e1c1dc81c9806a071e34380cf8d7a1ad40674005800a070e5c5861682e300d45d88616800b00142308469038605c406141c38c4200fe01a85b10b8e0a1c7dd4005800a1e54776803e800b142c2868171088210fc002818d8a520de20b8c7c30f4600fa0b5c5690d7a17340b3816882c71b1c2e3415f937607145a1413b8a4a06343e840c38c26030c22340018a1e143425387d10fae3bb43cd800081bb140405bc15f01f902ce287850d0f5a3bbc3d18795000300041c6408b8c9e3dfa035c52d1dc100fe0e285ec806b004c01a803f09c6142c035808b00e6023481783f70b6a171c2a584790951022e0398fb50c2d01ce00186d90a1605ac0b886d31eca3474571873b11b901ae01a85b30812023405b823e806b2e2c30b86090bc600fc2da804f09c600dc03580730a960e443d98eef0eb61e543ef86690a0215340b180dd0b8e00d43104073809e16cc2048bb9011901ae30b803f0b6a013c271806b1196084c28081630b8e11e446c406b8c2e18242f1860b007e16d42fc800302d605c405987350eca01ac11a808b042614041ab854d03e201ca045c6d902e224bc4cb81e7043501ce01b84e30bc6155c36c82bb04e619ac0e18c3f0aea12142cc881700a61944500406b8c12178c00181710da608bc0358feb0276084c0f8892e80d7258c0f985ec807f138c00181710da6004c82d806b011601cc01f85f90c2e18244a9822f0aba178c2cc8575006e079c0e188c70276258a01fc4e3002601cc0e3806b011616f430b8fbd007e0d8420485ed0c421f4c23f85e304f60fd20e3c0030db2143c0b581710da6235c39d8acc80e7416c00980030db2143c285816b02e21b4c0e4807308123bec0e388d50e762b2a0e4d05b0bf2004c035808b042a185c30489530aba178c2cc83c10bd9071e7ab86b300263f3427d902e838b143c2868bfa838719ac2c886688277065c760406180c218140308707027501be364802100dd06fe32b817c819f19d406741318cea04c2083c675020d02c633a80b080df19d403740c18cea030204bc675012d026633a8098813719d404d40a98cea02a20dec67509e506ee33a85da836f19d43c741858cea06120dac675089906c633a84ac832b19d40ca40ed8cea03b20d3c6750f71022633a8088834b19d436841a18cea13aa0cdc6750461) (ReplayFast.packedGroup 6 0x9c6da86490eae1dfc01b802f0006392474c80271b6a07c4006865f008a008474d827300363a4c0198e631c5a18440664037853a0b42017c0210006009c14b8e491d3207c4006865f008a3a6c1398db500363a4c06a869b0c4a01f2013c0030042003434d8001016e39b2010c0010d9239b2006c0011cda1b240018e491d3207c4003c697016500060018e49042609bc0038e9b0abe000474c869703e20a8403f806b0ea900060038e9b000639241378213061a07dc3048563000200345108f9f052637c40f1807f0c1e0192006c007061a000c724826f0042000400680270c1207dc20f86590daa1e2a006c6091d36000c7248013014a1b0435b80851aca00bc0f78049019a1d5c306860f0ffe016474985fd01160032000c213000e3a6c2af80031c92158c304865f1f3e37c40f187670ea61d8464380a30002026c74740019eba080c17685e10001001e35a821300063924137802b000e0c3474c81f1054235943638e970eb21d042b481f7008e3a3401f8db5007204dc01b80fd070640d45e940079aca00bc0018e491d3207c415087551dbe1d643978753008a3a541df866d00ee0f9c429807900be01b423e8041000d00fe017802b1d3207c4022826f009a052402e8e9301be3a5405d812c8003198c333866b000100263088009042100ee1dc88c4801b13840068e9b08ee36d2015c02b0aca137407080ce805702e40158c0f00c100ae00180c88053004c0cf400f800600f2006c00f09c1002e74c8df1194a3592001c00b1eca004c04680130016000c0b6400b8016016c0018013047208fc16c82950031002e0098029001600fc046400b8016000c0068971005200ec3e2802b128e004c001823f06ae002c08480ad071100ee0098003047e0d5c00581fb128e00ae0098003023100a6014800d0016162a014c40f0245000e0538002801b1824014800d029e004c29d81a51c2d00a6005800d005206d4041814f0ac6004c29d85ad0b4e3e7c102812307660ebc2bd84370056102c11f821707120b7c082810901ea015a014c6c30d72039c0c2400d836a020c0098df70246102c11f8357004d002e053800b0ba60032005c01321163eb4009800d0802002a006c01300061462005c1230a76422c11c823f1df602ac83285f506ba0d5c20285bb07c2175404b810b082e0e2401d4007832e1c0c39d40038996002c2e980071eca06640018013007e08d4301860920ca04f400684bf02b6023c4b7400d8c12180c00182350b92173c009853b001a06a4057874505cd0036111804308b2055c42582e6800f174c0058f65000e004c0978133026a01d402a8707007e180c0068b050791003619b82d70532062c12e400b800e000c11a860b0c06173c2e4810b013a002c093800c80170664005818902f61adc040400d83323f8c065839306e610a40bb80ef02b61ae47c540078226004c003800c8007000c00381a30026003608681008007000c009803f2035000e0018111014e003416f835705b2068c50e8715084e012c1178603017a052c06c80d08007003416f80a706ae1c540d186031fc6000c50e400d801a004c7b280870c8e019c0ab8124801b0b6400880a706ae1c5416f8039001a00a4257860302fa15dc30182df05ca004c29d82cb03350036053871505ca004c0068f65011a04942088068801b00e411782d9001a076400880a706ae0b7c17281a3097a368c7af8fe3018e0c24167893f0c12064a042c0850181012e025816081a714dc2a385bb060d01960328e928097095402581bc8197001c17040c9897600f2062c1f10165030e09582568147278c3848f4513990206003902680b31c740ac405780ae3aec13b8e7c80af2e8c6ba8ebb08c63ad401783dc807701641154007807603ac0788199000e054c02b80a30101029e00980a6800f00ec00980c30a86001c07c85d301f5001e07980eb01e2028c00340c3846a03c401d80f301d60664051811e802b1c1400a400984c6002202dc5bd00b5012e027804a817f004c29d40bd8b7a045205cc013093102d6009842c8047173c01140b392e6262c05a81ab016624dc11680bc816702cc4c58f1f1fba263205ac09313163f744b940598442083c35280588167004c46440af8c0618243448164811f0a0c3198970802b18ec00a4089811e0642037c0130bf5015628c85ab1769012e2f585e91b2d00962a190228037040c27c40098ed61db414f81eb1dee002400d401980261c2c02580190a6e17340ae80550c6642bc0124055809600642e680548097012c11c40198032175c2b5802500ab0674046402581b60094046802d9eca25ba00cc239044a08740d6870b0baa00b408580e502d202442d3814b028e005c00c805506ae0d6c3678fa9016a05ba02ac70b047208940aa802d035600f40ce80a507121b3c1ac8089136a00ac1dc806e805b0544016404b8b06161c29f80a900e608b40ad88130afe1624025908b077a12ec02a404b981e160c2c380730e1603dc354853f01521504084815b1026251c689822d0afe1624289835b1fea075411181d30b06161c0ad881321161c2c07b86a900e614fc054835f020e0cac16f8a1c804b08e438580250b9a02cc0ae4025844a08741ad8c950096015c3858357004a02bc2ea809102d201640a381730296105c00b80191f5202d627e8505028102ce1418632815f))) (q (q (ReplayFast.packedGroup 4 0x173c027853b1cc2187c301865714990016002800d027a17a4027805501fe000c3838023001a4194027853b01a617a42e786a70cae018a002c5d3001a00142f4842902f241942d580030e0e00c47bd8234800b2e2c30480030a2600341dc804f007625a404a804f0a76000c00a895f000a02cc3808feb005a352a00ac61f12dd0036007804f0a76000c2e785d30e0e172404c800d0bd202840298abd028d003600785d30132000c050800f0b9e1be455e816480171b24004c01300060092003c003016e00f2000c00d0006002434b80011c2a16f4009800710360284364842c800f001c0018e49001a000470a801500361d4c3b68017042a087400540178026000c82c82350472005c38a8050801300240068e9900060314724401b801a3a645f78d64802b000470a826f04c239b417a8e2c800f00240068e99000639240f880070dd21b9c0394009801a000c1b580011c2a416c0008e150b7a06bc00480151d3500260008e151eae000470a821d0006392413986271be2197c0068e990002385400980450e0a002471682f50d9e0074817400d8056000470a8003002616f430485630bae02947ab8389047d00060008e6d001a006c09480011cda0034304801b00060324808401b8af615e40c7400d8006392474c81f1001a197c0108e9b04e6) (ReplayFast.packedGroup 3 0x1754016400b805a000c005800d000a02942ea841700321a8c00b86a90186096c008801f063a074c07c401980160014367870b0125002e006861b0d6a006401183f7001500660128022801b0034002801901250036006802e804715a4007800500460682017c003100e001404480930c3e251a016c0030242067400a401380262332015c0131f69009e05f81be804b02fc0b54023817e02c2010c0130625007600985328037004c1dd4017817e024200ac013000a08fa006c00500061b2405a400b80161b1c006851d1516027c1de400d838e0db403d40058c120014006836c800b174c00287131faa1adc00180350b92)) (q (ReplayFast.packedGroup 2 0x29400283891eae03e4832810b0f05001e004802c800300040028070800300040078005000e01bc25b8012800f001c001861f0029001e0028001003606cc00e400180160014014800d0016001c01685cd07ee004435c86c3000a00ac0108001004e1bbc05487f50006201a003c00b0d92000c00383948023) (ReplayFast.packedGroup 0 0x50126001c00086c9005a1b0c2ea85cd0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28320 : (runProg 6 (evenMask 217) (s28320,get4 s28320 0) p28320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h48 h68 h70 h76 h82 h84 h86 h88 h104 h106 h118 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s28320 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1045 u17 17),(R Z5504 u48 48),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u118 Z1956 118),Z6404,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2886 118),Z7385,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u70 Z286 70),(R Z4556 u36 36),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1318,(R Z5747 u48 48),Z1318,Z1318⟩,⟨Z2191,Z6538,Z2191,Z2191⟩,⟨Z3108,(R Z7715 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5134 u48 48),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1493,(R Z5959 u68 68),Z1493,Z1493⟩,⟨(R u126 Z2388 126),Z6660,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z748 79),(R (R Z5299 u48 48) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1761,Z6151,Z1761,Z1761⟩,⟨(R u113 Z2632 113),Z7055,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1159 88),(R Z5549 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2022,Z6436,Z2022,Z2022⟩,⟨(R u113 Z2955 113),Z7577,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4658 u48 48) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1355,(R (R Z5772 u36 36) u106 106),Z1355,Z1355⟩,⟨Z2242,Z6558,Z2242,Z2242⟩,⟨(R u63 Z3140 63),Z7758,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),(R (R Z5196 u84 84) u86 86),(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨Z1517,(R Z5996 u68 68),Z1517,Z1517⟩,⟨(R Z2504 u104 104),Z6692,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3324⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5335 u86 86),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1809,Z6248,Z1809,Z1809⟩,⟨Z2687,(R Z7111 u104 104),Z2687,Z2687⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4214 u36 36) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1235,Z5599,Z1235,Z1235⟩,⟨Z2105,Z6470,Z2105,Z2105⟩,⟨(R u126 Z3009 126),Z7631,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4764 u48 48),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1398,(R (R Z5819 u48 48) u106 106),Z1398,Z1398⟩,⟨Z2300,Z6590,Z2300,Z2300⟩,⟨(R u126 (R u118 Z3217 118) 126),Z7841,(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨Z669,(R Z5227 u84 84),Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6018 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6771 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3418⟩,⟨⟨Z922,(R (R Z5373 u36 36) u86 86),Z922,Z922⟩,⟨Z1871,Z6274,Z1871,Z1871⟩,⟨(R u113 Z2739 113),Z7151,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩⟩,⟨⟨⟨Z194,(R Z4354 u48 48),Z194,Z194⟩,⟨(R u18 Z1290 18),(R (R Z5665 u36 36) u106 106),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2141,Z6504,Z2141,Z2141⟩,⟨Z3073,Z7677,Z3073,Z3073⟩⟩,⟨⟨(R Z481 u12 12),(R Z4899 u48 48),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1433,(R Z5858 u48 48),Z1433,Z1433⟩,⟨Z2345,Z6626,Z2345,Z2345⟩,(R u127 Z3250 127)⟩,⟨⟨(R u70 Z715 70),(R Z5259 u84 84),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6128,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6834 u68 68),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3517⟩,⟨⟨Z969,(R Z5410 u86 86),Z969,Z969⟩,⟨Z1901,Z6315,Z1901,Z1901⟩,⟨(R u63 Z2815 63),Z7304,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3842,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1070 u86 86),(R Z5514 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u118 (R u70 Z1960 70) 118),Z6410,(R u118 (R u70 Z1960 70) 118),(R u118 (R u70 Z1960 70) 118)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z7412,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u70 Z295 70),(R Z4568 u36 36),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1326,(R Z5756 u36 36),Z1326,Z1326⟩,⟨Z2217,(R Z6542 u104 104),Z2217,Z2217⟩,⟨Z3112,Z7726,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5150 u36 36) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1497,(R Z5970 u68 68),Z1497,Z1497⟩,⟨Z2401,Z6670,Z2401,Z2401⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u79 Z752 79),(R (R Z5307 u48 48) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1782,Z6156,Z1782,Z1782⟩,⟨(R u113 Z2636 113),Z7063,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1171,Z5561,Z1171,Z1171⟩,⟨(R Z2028 u104 104),Z6448,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2968,Z7585,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z344 79),(R Z4678 u48 48),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1371,(R (R Z5779 u36 36) u48 48),Z1371,Z1371⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z6567,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z7797 u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u126 Z1530 126),(R (R Z6002 u68 68) u104 104),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 Z2511 49),Z6706,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3335⟩,⟨⟨(R u79 Z793 79),(R (R Z5342 u36 36) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1815,Z6255,Z1815,Z1815⟩,⟨(R Z2696 u84 84),Z7117,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4240 u48 48) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1257 u17 17),(R (R Z5610 u36 36) u106 106),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2121,Z6480,Z2121,Z2121⟩,⟨(R u63 Z3037 63),(R Z7645 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4782 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1405,(R Z5828 u48 48),Z1405,Z1405⟩,⟨Z2319,Z6600,Z2319,Z2319⟩,(R u126 (R u118 Z3221 118) 126)⟩,⟨⟨Z690,(R Z5232 u84 84),Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6028 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6776 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3456⟩,⟨⟨Z935,(R (R Z5377 u36 36) u86 86),Z935,Z935⟩,⟨Z1881,Z6280,Z1881,Z1881⟩,⟨(R u126 (R u118 Z2781 118) 126),Z7159,(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩,Z3704⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4396 u106 106),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u18 Z1296 18),(R (R Z5689 u48 48) u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2145,Z6512,Z2145,Z2145⟩,⟨Z3085,Z7686,Z3085,Z3085⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z5063 u36 36) u84 84),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1447,Z5883,Z1447,Z1447⟩,⟨Z2355,(R Z6632 u104 104),Z2355,Z2355⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z728 15),(R (R Z5269 u36 36) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6134,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6844 u68 68),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3540⟩,⟨⟨Z978,Z5419,Z978,Z978⟩,⟨Z1912,(R Z6323 u104 104),Z1912,Z1912⟩,⟨(R u127 Z2840 127),Z7338,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3849,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1075,(R Z5532 u36 36),Z1075,Z1075⟩,⟨(R u118 (R u70 Z1970 70) 118),Z6416,(R u118 (R u70 Z1970 70) 118),(R u118 (R u70 Z1970 70) 118)⟩,⟨(R u49 Z2921 49),Z7441,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R Z4584 u36 36),(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨(R Z1335 u82 82),(R (R Z5761 u36 36) u106 106),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2229,Z6547,Z2229,Z2229⟩,⟨Z3116,Z7745,Z3116,Z3116⟩⟩,⟨⟨(R u76 Z601 76),(R Z5173 u106 106),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1502,(R Z5982 u68 68),Z1502,Z1502⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6676,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z757 79),(R Z5315 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),Z6166,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2669,Z7097,Z2669,Z2669⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4036 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1218 88),(R (R Z5568 u48 48) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2040,Z6455,Z2040,Z2040⟩,⟨Z2989,Z7604,Z2989,Z2989⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4696 u48 48),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1388,(R Z5796 u106 106),Z1388,Z1388⟩,⟨Z2276,(R Z6575 u104 104),Z2276,Z2276⟩,⟨(R u127 Z3165 127),(R Z7802 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5206 u84 84) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1538,(R Z6007 u68 68),Z1538,Z1538⟩,⟨(R u49 Z2518 49),(R Z6738 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5352 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1852,Z6262,Z1852,Z1852⟩,⟨Z2700,Z7125,Z2700,Z2700⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4266 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1268,(R Z5628 u48 48),Z1268,Z1268⟩,⟨(R Z2131 u106 106),Z6492,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),Z7651,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4864 u36 36) u48 48),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1418 u12 12),(R Z5838 u106 106),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2329,Z6608,Z2329,Z2329⟩,(R u63 Z3232 63)⟩,⟨⟨(R u70 Z702 70),(R Z5238 u84 84),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1629,Z6111,Z1629,Z1629⟩,⟨(R u113 Z2539 113),(R Z6815 u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3465⟩,⟨⟨Z960,(R Z5382 u86 86),Z960,Z960⟩,⟨Z1891,Z6292,Z1891,Z1891⟩,⟨(R u118 Z2791 118),Z7166,(R u118 Z2791 118),(R u118 Z2791 118)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4454 u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u18 Z1302 18),(R (R Z5713 u36 36) u48 48),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2149,Z6520,Z2149,Z2149⟩,⟨Z3094,Z7693,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z496 76),(R Z5076 u86 86),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1470,Z5911,Z1470,Z1470⟩,⟨(R Z2370 u48 48),(R Z6640 u104 104),(R Z2370 u48 48),(R Z2370 u48 48)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z739 15),(R (R Z5274 u36 36) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1712,Z6140,Z1712,Z1712⟩,⟨(R u49 Z2596 49),(R Z6858 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3560⟩,⟨⟨(R u18 Z985 18),(R Z5447 u106 106),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1920,Z6334,Z1920,Z1920⟩,⟨(R u127 Z2849 127),(R Z7355 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1153 u24 24),(R (R Z5544 u36 36) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2002,(R Z6424 u104 104),Z2002,Z2002⟩,⟨(R u113 Z2946 113),(R Z7471 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4634 u48 48),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1339 u82 82),(R (R Z5768 u36 36) u106 106),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2237,Z6552,Z2237,Z2237⟩,⟨Z3120,(R Z7751 u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z610 76),(R Z5183 u48 48),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1508,(R Z5990 u68 68),Z1508,Z1508⟩,⟨Z2492,Z6687,Z2492,Z2492⟩,Z3317⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5325 u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1799,Z6236,Z1799,Z1799⟩,⟨Z2678,Z7104,Z2678,Z2678⟩,Z3635⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4190 u84 84) u86 86),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5581 u48 48),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R Z2055 u36 36) u48 48),Z6464,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u126 Z2998 126),(R Z7617 u104 104),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4714 u48 48),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1393,(R Z5807 u48 48),Z1393,Z1393⟩,⟨(R u76 Z2287 76),Z6584,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 (R u118 Z3212 118) 126),(R Z7823 u104 104),(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5222 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1547 u86 86),(R Z6012 u68 68),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2527 113),(R Z6764 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3397⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R (R Z5363 u36 36) u86 86),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z6268 u104 104),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7133,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4298 u48 48) u86 86),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1285,(R Z5643 u48 48),Z1285,Z1285⟩,⟨Z2137,Z6498,Z2137,Z2137⟩,⟨(R u127 Z3062 127),(R Z7670 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,(R (R Z4885 u48 48) u106 106),Z459,Z459⟩,⟨(R u76 Z1426 76),(R (R Z5848 u48 48) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2340,Z6616,Z2340,Z2340⟩,(R u63 Z3244 63)⟩,⟨⟨(R u70 Z708 70),(R (R Z5248 u36 36) u84 84),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u88 Z1646 88),Z6122,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2544 49),(R (R Z6822 u68 68) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3495⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5399 u48 48) u86 86) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1896,Z6310,Z1896,Z1896⟩,⟨Z2806,Z7296,Z2806,Z2806⟩,Z3730⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4500 u48 48),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1307,(R Z5728 u48 48),Z1307,Z1307⟩,⟨Z2153,Z6532,Z2153,Z2153⟩,⟨Z3101,(R Z7705 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z531 15),(R Z5095 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1481,Z5922,Z1481,Z1481⟩,⟨(R u126 Z2377 126),(R Z6652 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z744 79),(R Z5283 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1736 u36 36),Z6146,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2621 113),(R Z6873 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3578⟩,⟨⟨Z1025,(R (R Z5469 u36 36) u48 48),Z1025,Z1025⟩,⟨Z1925,Z6346,Z1925,Z1925⟩,⟨Z2859,Z7374,Z2859,Z2859⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1046 u17 17),Z5509,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u70 Z1957 70),Z6406,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z7387,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u70 Z288 70),(R Z4558 u36 36),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1320,(R Z5753 u36 36),Z1320,Z1320⟩,⟨Z2203,Z6539,Z2203,Z2203⟩,⟨Z3109,(R Z7717 u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z550 79),(R Z5138 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1494,(R Z5960 u68 68),Z1494,Z1494⟩,⟨(R u126 Z2390 126),Z6662,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z749 79),(R Z5301 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1762 u106 106),Z6152,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2633 113),Z7057,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1161 88),(R Z5552 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2024 u104 104),Z6438,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),Z7578,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4660 u48 48) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,(R Z5774 u36 36),Z1366,Z1366⟩,⟨Z2245,Z6559,Z2245,Z2245⟩,⟨(R u127 (R u126 Z3151 126) 127),Z7760,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),(R (R Z5197 u84 84) u86 86),(R u76 (R Z616 u68 68) 76),(R u76 (R Z616 u68 68) 76)⟩,⟨(R Z1525 u62 62),(R Z5998 u68 68),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R Z2505 u104 104),Z6698,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3325⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5336 u48 48) u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1812,Z6250,Z1812,Z1812⟩,⟨Z2690,Z7112,Z2690,Z2690⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4216 u36 36) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1236,(R Z5601 u106 106),Z1236,Z1236⟩,⟨Z2107,Z6472,Z2107,Z2107⟩,⟨(R Z3015 u106 106),Z7638,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4770 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1399,(R Z5821 u106 106),Z1399,Z1399⟩,⟨Z2303,Z6591,Z2303,Z2303⟩,⟨(R u126 (R u118 Z3218 118) 126),Z7847,(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩,⟨⟨Z671,(R (R Z5228 u84 84) u106 106),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6019 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),(R (R Z6772 u68 68) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3420⟩,⟨⟨Z925,(R (R Z5374 u36 36) u86 86),Z925,Z925⟩,⟨Z1873,Z6275,Z1873,Z1873⟩,⟨(R u113 Z2743 113),(R Z7153 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4356 u48 48),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1292,(R (R Z5668 u36 36) u48 48),Z1292,Z1292⟩,⟨Z2142,(R Z6507 u104 104),Z2142,Z2142⟩,⟨Z3075,Z7678,Z3075,Z3075⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z5057 u84 84) u86 86),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u76 Z1436 76),(R Z5863 u48 48),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2347,Z6627,Z2347,Z2347⟩,(R u127 Z3251 127)⟩,⟨⟨(R u70 Z717 70),(R (R Z5264 u48 48) u84 84),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6130,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6836 u68 68),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3521⟩,⟨⟨(R u18 Z972 18),(R (R Z5412 u48 48) u86 86),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1905,Z6316,Z1905,Z1905⟩,⟨(R u63 Z2826 63),Z7321,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3843,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1071 u86 86),Z5521,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u118 Z1967 118),Z6411,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7422,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R (R Z4574 u36 36) u48 48),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1327,(R (R Z5757 u36 36) u48 48),Z1327,Z1327⟩,⟨Z2218,(R Z6543 u104 104),Z2218,Z2218⟩,⟨Z3113,Z7729,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5153 u36 36) u48 48),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1499,(R Z5972 u68 68),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6671,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u79 Z753 79),(R (R Z5308 u48 48) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1786 u36 36),Z6158,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2645,Z7067,Z2645,Z2645⟩,Z3616⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨Z1181,(R Z5562 u48 48),Z1181,Z1181⟩,⟨Z2029,Z6450,Z2029,Z2029⟩,⟨Z2981,Z7587,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z346 79),(R Z4680 u48 48),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,(R (R Z5783 u36 36) u48 48),Z1375,Z1375⟩,⟨Z2273,Z6568,Z2273,Z2273⟩,⟨(R u127 Z3162 127),(R Z7798 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5202 u84 84) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1532,(R (R Z6003 u68 68) u104 104),Z1532,Z1532⟩,⟨(R u49 Z2514 49),Z6707,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3351⟩,⟨⟨(R u79 Z794 79),(R (R Z5345 u86 86) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1817,Z6256,Z1817,Z1817⟩,⟨(R Z2697 u84 84),Z7118,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4247 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1259 u17 17),(R (R Z5613 u36 36) u48 48),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2122,Z6482,Z2122,Z2122⟩,⟨(R u127 Z3045 127),Z7646,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4795 u48 48) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,Z5829,Z1407,Z1407⟩,⟨Z2321,(R Z6603 u104 104),Z2321,Z2321⟩,(R u126 Z3222 126)⟩,⟨⟨(R Z692 u6 6),(R Z5235 u84 84),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6106,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6778 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3460⟩,⟨⟨(R Z939 u17 17),(R (R (R Z5378 u36 36) u48 48) u86 86),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1885,Z6282,Z1885,Z1885⟩,⟨(R u118 Z2782 118),Z7160,(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3718⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4406 u48 48),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u18 Z1297 18),(R Z5694 u48 48),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2146,Z6514,Z2146,Z2146⟩,⟨Z3086,Z7689,Z3086,Z3086⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z5069 u48 48) u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1452,Z5890,Z1452,Z1452⟩,⟨Z2357,(R Z6635 u104 104),Z2357,Z2357⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5270 u36 36) u84 84) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6136,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6845 u68 68),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3553⟩,⟨⟨Z979,(R Z5424 u106 106),Z979,Z979⟩,⟨Z1917,Z6327,Z1917,Z1917⟩,⟨(R u127 Z2841 127),Z7340,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z1081 18),(R Z5535 u106 106),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1977,Z6419,Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z7445,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4606 u48 48),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1336 u82 82),(R Z5762 u36 36),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2230,Z6548,Z2230,Z2230⟩,⟨Z3117,(R Z7748 u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z5174 u48 48) u106 106),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1503,(R Z5984 u68 68),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6678,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z760 15),(R (R Z5317 u36 36) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1796,Z6167,Z1796,Z1796⟩,⟨(R Z2670 u36 36),(R Z7100 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3620⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4164 u106 106),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 Z1228 88),(R Z5569 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2046,Z6456,Z2046,Z2046⟩,⟨(R Z2990 u62 62),Z7611,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z4704,(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1389,(R Z5797 u106 106),Z1389,Z1389⟩,⟨(R u76 Z2277 76),Z6580,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3166 127),Z7804,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5211 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u126 Z1539 126),(R Z6008 u68 68),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6742 u68 68),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3366⟩,⟨⟨(R u18 Z875 18),(R (R Z5353 u36 36) u86 86),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1858,Z6264,Z1858,Z1858⟩,⟨(R u49 Z2718 49),Z7127,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4275 u36 36) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1274,(R (R Z5634 u48 48) u106 106),Z1274,Z1274⟩,⟨(R Z2133 u106 106),Z6494,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),Z7655,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4872 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1420 u12 12),(R (R Z5839 u48 48) u106 106),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2330,Z6611,Z2330,Z2330⟩,(R u63 Z3235 63)⟩,⟨⟨Z703,(R (R Z5240 u84 84) u106 106),Z703,Z703⟩,⟨(R Z1630 u24 24),Z6112,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2540 113),(R Z6817 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3488⟩,⟨⟨Z961,(R Z5384 u86 86),Z961,Z961⟩,⟨Z1892,Z6298,Z1892,Z1892⟩,⟨(R u126 (R u118 Z2793 118) 126),Z7167,(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4456 u48 48),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1303 18),(R Z5715 u36 36),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2150,Z6522,Z2150,Z2150⟩,⟨Z3096,Z7696,Z3096,Z3096⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z5078 u36 36) u86 86),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1471,Z5915,Z1471,Z1471⟩,⟨(R (R Z2371 u48 48) u62 62),(R Z6642 u104 104),(R (R Z2371 u48 48) u62 62),(R (R Z2371 u48 48) u62 62)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z741 15),(R (R Z5275 u36 36) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1733 u36 36),(R Z6142 u104 104),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2597 49),(R Z6860 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3572⟩,⟨⟨(R u18 Z986 18),(R Z5457 u106 106),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1922,Z6335,Z1922,Z1922⟩,⟨(R u127 Z2850 127),Z7356,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1154 u24 24),(R Z5545 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2015,Z6426,Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z7567,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4636 u48 48),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1340 u82 82),(R (R Z5769 u36 36) u106 106),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2238,Z6554,Z2238,Z2238⟩,⟨Z3121,(R Z7753 u104 104),Z3121,Z3121⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z5187 u48 48),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1511,(R Z5991 u68 68),Z1511,Z1511⟩,⟨(R Z2501 u104 104),Z6688,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3318⟩,⟨⟨(R u79 Z786 79),(R Z5327 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1800,Z6242,Z1800,Z1800⟩,⟨Z2679,Z7106,Z2679,Z2679⟩,Z3637⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4198 u84 84),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5582 u48 48),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2084,(R Z6466 u104 104),Z2084,Z2084⟩,⟨(R u126 Z3002 126),Z7622,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z406,(R Z4716 u48 48),Z406,Z406⟩,⟨Z1394,(R Z5811 u48 48),Z1394,Z1394⟩,⟨(R u76 Z2288 76),Z6586,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3213 126),(R Z7826 u104 104),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5223 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1553,(R Z6014 u68 68),Z1553,Z1553⟩,⟨(R u113 Z2528 113),(R Z6767 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3399⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R Z5366 u86 86) u106 106),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1868 u68 68),Z6270,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7134,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3690⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4300 u48 48) u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1286,(R Z5653 u36 36),Z1286,Z1286⟩,⟨Z2138,Z6500,Z2138,Z2138⟩,⟨(R u127 Z3063 127),(R Z7672 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z469,(R Z4890 u48 48),Z469,Z469⟩,⟨Z1427,(R Z5853 u48 48),Z1427,Z1427⟩,⟨Z2342,Z6618,Z2342,Z2342⟩,(R u63 Z3247 63)⟩,⟨⟨(R u70 Z711 70),(R (R Z5251 u84 84) u106 106),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u88 Z1649 88),Z6124,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6824 u68 68),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3496⟩,⟨⟨(R Z965 u84 84),(R (R Z5401 u86 86) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1897,Z6311,Z1897,Z1897⟩,⟨(R u63 Z2808 63),Z7297,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3732⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4516 u36 36),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u18 Z1308 18),(R (R Z5734 u48 48) u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2154,Z6534,Z2154,Z2154⟩,⟨Z3105,Z7708,Z3105,Z3105⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5108 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1482,Z5923,Z1482,Z1482⟩,⟨Z2378,Z6655,Z2378,Z2378⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z745 79),(R (R Z5288 u48 48) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1737,Z6147,Z1737,Z1737⟩,⟨(R u113 Z2622 113),(R Z6875 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3579⟩,⟨⟨Z1027,(R (R Z5490 u48 48) u106 106),Z1027,Z1027⟩,⟨Z1926,Z6347,Z1926,Z1926⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z7378 u104 104),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1048 u17 17),Z5510,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u118 Z1958 118),Z6407,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u88 Z2892 88),Z7389,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u70 Z291 70),(R Z4560 u36 36),(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1321,(R (R Z5754 u36 36) u106 106),Z1321,Z1321⟩,⟨Z2212,Z6540,Z2212,Z2212⟩,⟨Z3110,Z7723,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z551 79),(R Z5144 u48 48),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1495,(R Z5966 u68 68),Z1495,Z1495⟩,⟨(R u126 Z2394 126),Z6663,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u79 Z750 79),(R (R Z5303 u48 48) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1763 u106 106),Z6154,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2634 113),Z7058,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1162 88),(R Z5555 u48 48),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2025 u104 104),Z6440,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7581 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4668 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,(R (R Z5775 u36 36) u48 48),Z1369,Z1369⟩,⟨(R (R Z2263 u36 36) u48 48),Z6560,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7765,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),(R (R (R Z5198 u36 36) u84 84) u86 86),(R u76 (R Z617 u68 68) 76),(R u76 (R Z617 u68 68) 76)⟩,⟨Z1527,(R Z5999 u68 68),Z1527,Z1527⟩,⟨(R u49 Z2509 49),Z6699,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3326⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5340 u86 86),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1813,Z6252,Z1813,Z1813⟩,⟨Z2694,Z7113,Z2694,Z2694⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4226 u84 84) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1248,Z5606,Z1248,Z1248⟩,⟨Z2108,Z6474,Z2108,Z2108⟩,⟨(R u63 Z3024 63),Z7640,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4774 u36 36) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,Z5823,Z1401,Z1401⟩,⟨Z2304,Z6598,Z2304,Z2304⟩,(R u126 Z3219 126)⟩,⟨⟨Z677,(R Z5229 u84 84),Z677,Z677⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6026 u68 68),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6774 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3451⟩,⟨⟨Z926,(R (R (R Z5375 u36 36) u86 86) u106 106),Z926,Z926⟩,⟨Z1874,Z6276,Z1874,Z1874⟩,⟨(R u113 Z2744 113),(R Z7154 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3701⟩⟩,⟨⟨⟨(R Z218 u6 6),Z4374,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R u18 Z1293 18),(R Z5683 u48 48),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2143,Z6510,Z2143,Z2143⟩,⟨Z3082,Z7679,Z3082,Z3082⟩⟩,⟨⟨(R Z483 u12 12),(R Z5059 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1439 76),(R Z5864 u48 48),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2348,Z6628,Z2348,Z2348⟩,(R u127 Z3252 127)⟩,⟨⟨Z720,(R Z5266 u84 84),Z720,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6131,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z6841 u68 68) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3536⟩,⟨⟨(R u18 Z973 18),(R (R Z5413 u48 48) u86 86),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1906,Z6319,Z1906,Z1906⟩,⟨(R u127 Z2834 127),Z7331,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1072 u86 86),(R Z5522 u36 36),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u70 Z1968 70),Z6412,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2912,Z7423,Z2912,Z2912⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R (R Z4576 u36 36) u48 48),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1330,(R Z5758 u36 36),Z1330,Z1330⟩,⟨Z2223,(R Z6544 u104 104),Z2223,Z2223⟩,⟨Z3114,(R Z7734 u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z594 76),(R Z5161 u48 48),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1500,(R Z5978 u68 68),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6672,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z754 79),(R Z5310 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),Z6159,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2647,Z7081,Z2647,Z2647⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4010 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1216 88),(R Z5566 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2033,Z6452,Z2033,Z2033⟩,⟨(R Z2987 u62 62),(R Z7590 u104 104),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨Z349,Z4688,Z349,Z349⟩,⟨Z1376,(R (R Z5784 u36 36) u48 48),Z1376,Z1376⟩,⟨Z2274,Z6571,Z2274,Z2274⟩,⟨(R u127 Z3163 127),(R Z7799 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5203 u84 84) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u126 Z1533 126),(R (R Z6004 u68 68) u104 104),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u49 Z2515 49),Z6708,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5348 u48 48) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1846,Z6259,Z1846,Z1846⟩,⟨(R Z2698 u84 84),(R Z7121 u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4258 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1260 u17 17),(R Z5615 u36 36),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2128,Z6490,Z2128,Z2128⟩,⟨(R u127 Z3049 127),Z7647,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4816 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,(R Z5832 u48 48),Z1409,Z1409⟩,⟨Z2326,(R Z6604 u104 104),Z2326,Z2326⟩,(R u126 (R u118 Z3223 118) 126)⟩,⟨⟨Z694,(R Z5236 u84 84),Z694,Z694⟩,⟨(R Z1627 u24 24),Z6108,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2537 113),(R Z6782 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3463⟩,⟨⟨(R Z940 u17 17),(R (R Z5379 u36 36) u86 86),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1886,Z6290,Z1886,Z1886⟩,⟨(R u126 (R u118 Z2787 118) 126),Z7162,(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩,Z3719⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4408 u48 48),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1298,(R Z5708 u36 36),Z1298,Z1298⟩,⟨Z2147,Z6518,Z2147,Z2147⟩,⟨Z3091,(R Z7690 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z488 76),(R Z5074 u86 86),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1456,Z5895,Z1456,Z1456⟩,⟨Z2366,(R Z6636 u104 104),Z2366,Z2366⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z732 15),(R (R Z5272 u36 36) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6138,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6847 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3557⟩,⟨⟨Z980,(R Z5436 u106 106),Z980,Z980⟩,⟨Z1918,Z6331,Z1918,Z1918⟩,⟨(R u127 Z2846 127),(R Z7346 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R Z5538 u48 48),Z1129,Z1129⟩,⟨Z1978,Z6420,Z1978,Z1978⟩,⟨(R u113 Z2940 113),(R Z7446 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4608 u48 48),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1337,(R Z5763 u36 36),Z1337,Z1337⟩,⟨Z2235,Z6550,Z2235,Z2235⟩,⟨Z3118,(R Z7749 u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u76 Z604 76),(R Z5175 u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1505,(R Z5986 u68 68),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6679,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z761 15),(R (R Z5320 u86 86) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1797,Z6168,Z1797,Z1797⟩,⟨(R Z2671 u36 36),Z7101,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4174 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5573 u48 48),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R Z2051 u36 36) u48 48),Z6458,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R Z2991 u62 62),(R Z7614 u104 104),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4710 u48 48),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1390,(R (R Z5798 u48 48) u106 106),Z1390,Z1390⟩,⟨(R u76 Z2278 76),Z6582,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 (R u118 Z3208 118) 126),(R Z7818 u104 104),(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5212 u36 36) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u126 Z1542 126),(R Z6010 u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2525 113),(R Z6745 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3392⟩,⟨⟨(R u18 (R Z885 u17 17) 18),(R Z5354 u86 86),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨(R Z1865 u104 104),(R Z6266 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2719 49),(R Z7130 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3680⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4276 u36 36) u86 86),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1282,(R Z5636 u106 106),Z1282,Z1282⟩,⟨(R Z2134 u106 106),Z6495,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),Z7662,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4878,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1421,(R (R Z5843 u48 48) u106 106),Z1421,Z1421⟩,⟨Z2338,Z6612,Z2338,Z2338⟩,(R u63 Z3239 63)⟩,⟨⟨(R u70 Z705 70),(R (R Z5243 u48 48) u84 84),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1631 u24 24),Z6118,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2541,(R Z6818 u68 68),Z2541,Z2541⟩,Z3489⟩,⟨⟨Z962,(R (R Z5386 u48 48) u86 86),Z962,Z962⟩,⟨Z1893,Z6302,Z1893,Z1893⟩,⟨(R u126 (R u118 Z2796 118) 126),Z7169,(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4488 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z1305 18),(R Z5721 u48 48),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2151,Z6524,Z2151,Z2151⟩,⟨Z3099,(R Z7698 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z5081 u86 86) u106 106),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1478,Z5918,Z1478,Z1478⟩,⟨(R Z2373 u62 62),(R Z6643 u104 104),(R Z2373 u62 62),(R Z2373 u62 62)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z742 79),(R Z5277 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1734 u36 36),(R Z6143 u104 104),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2598 49),(R (R Z6864 u68 68) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3575⟩,⟨⟨Z990,Z5462,Z990,Z990⟩,⟨Z1923,Z6336,Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z7357,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1156 88),(R (R Z5547 u36 36) u48 48),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2016,Z6428,Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R Z7571 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4644,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,(R (R (R Z5770 u36 36) u48 48) u106 106),Z1341,Z1341⟩,⟨Z2240,Z6555,Z2240,Z2240⟩,⟨Z3122,Z7755,Z3122,Z3122⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R (R Z5194 u84 84) u86 86),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1512,(R Z5992 u68 68),Z1512,Z1512⟩,⟨(R Z2502 u104 104),Z6690,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3319⟩,⟨⟨(R u79 Z787 79),(R (R Z5330 u36 36) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1801,Z6244,Z1801,Z1801⟩,⟨Z2681,Z7107,Z2681,Z2681⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4202 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5591 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2095,(R Z6467 u104 104),Z2095,Z2095⟩,⟨(R u126 Z3004 126),Z7626,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4724,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1395,(R Z5817 u106 106),Z1395,Z1395⟩,⟨(R Z2289 u106 106),Z6587,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u126 (R u118 Z3214 118) 126),(R Z7827 u104 104),(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5224 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6015 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6768 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3412⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R (R Z5369 u48 48) u86 86),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R (R Z1869 u68 68) u104 104),Z6271,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7136,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4302 u86 86),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1287,(R Z5659 u48 48),Z1287,Z1287⟩,⟨Z2139,Z6502,Z2139,Z2139⟩,⟨Z3068,Z7673,Z3068,Z3068⟩⟩,⟨⟨Z478,(R Z4894 u48 48),Z478,Z478⟩,⟨(R u76 Z1430 76),Z5855,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2343,Z6619,Z2343,Z2343⟩,(R u127 Z3248 127)⟩,⟨⟨(R u70 Z712 70),(R (R Z5254 u48 48) u84 84),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u88 Z1650 88),Z6126,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2549 49),(R Z6826 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3498⟩,⟨⟨(R Z966 u84 84),(R (R Z5404 u48 48) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,Z6312,Z1899,Z1899⟩,⟨(R u63 Z2811 63),Z7298,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3735⟩⟩,⟨⟨⟨(R u70 Z282 70),(R Z4538 u48 48),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1315,(R Z5739 u48 48),Z1315,Z1315⟩,⟨Z2155,Z6535,Z2155,Z2155⟩,⟨Z3106,(R Z7713 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5120 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1490,Z5939,Z1490,Z1490⟩,⟨(R u126 Z2382 126),Z6656,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3264⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5294 u48 48) u84 84) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1751,Z6148,Z1751,Z1751⟩,⟨(R u113 Z2623 113),(R Z6878 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3582⟩,⟨⟨Z1031,(R Z5495 u48 48),Z1031,Z1031⟩,⟨Z1929,Z6348,Z1929,Z1929⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z7379 u104 104),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3832,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1063,(R Z5511 u36 36),Z1063,Z1063⟩,⟨(R u70 Z1959 70),Z6408,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u118 Z2896 118),Z7392,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R (R Z4564 u36 36) u106 106),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1324,(R Z5755 u36 36),Z1324,Z1324⟩,⟨Z2214,(R Z6541 u104 104),Z2214,Z2214⟩,⟨Z3111,Z7724,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z555 79),(R Z5148 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1496,(R Z5968 u68 68),Z1496,Z1496⟩,⟨(R Z2396 u106 106),Z6664,(R Z2396 u106 106),(R Z2396 u106 106)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u79 Z751 79),(R Z5305 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z6155,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z7062,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1165 88),(R Z5559 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2027 u104 104),Z6446,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,Z7583,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),Z4674,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1370,(R Z5777 u36 36),Z1370,Z1370⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z6566,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7767,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z618,(R (R Z5199 u84 84) u86 86),Z618,Z618⟩,⟨Z1529,(R Z6000 u68 68),Z1529,Z1529⟩,⟨(R u49 Z2510 49),Z6700,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3327⟩,⟨⟨(R u79 Z792 79),(R Z5341 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1814,Z6254,Z1814,Z1814⟩,⟨(R Z2695 u84 84),Z7115,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4238 u48 48) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1256 u17 17),(R Z5608 u36 36),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2109,Z6476,Z2109,Z2109⟩,⟨(R u63 Z3025 63),Z7642,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4780 u48 48) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,(R Z5824 u48 48),Z1403,Z1403⟩,⟨Z2318,Z6599,Z2318,Z2318⟩,(R u126 (R u118 Z3220 118) 126)⟩,⟨⟨Z683,(R (R Z5231 u48 48) u84 84),Z683,Z683⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6027 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6775 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3452⟩,⟨⟨Z934,(R (R Z5376 u36 36) u86 86),Z934,Z934⟩,⟨Z1879,Z6278,Z1879,Z1879⟩,⟨(R u113 Z2745 113),(R Z7157 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4384 u36 36),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1295,(R Z5687 u106 106),Z1295,Z1295⟩,⟨Z2144,Z6511,Z2144,Z2144⟩,⟨Z3084,Z7681,Z3084,Z3084⟩⟩,⟨⟨Z484,(R Z5061 u84 84),Z484,Z484⟩,⟨(R Z1442 u84 84),(R Z5869 u48 48),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2353,(R Z6631 u104 104),Z2353,Z2353⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z726 15),(R (R Z5268 u36 36) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6132,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6842 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3538⟩,⟨⟨(R u18 Z974 18),Z5418,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1911,Z6320,Z1911,Z1911⟩,⟨(R u127 Z2837 127),(R Z7336 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1074 u86 86),(R Z5525 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u118 (R u70 Z1969 70) 118),Z6414,(R u118 (R u70 Z1969 70) 118),(R u118 (R u70 Z1969 70) 118)⟩,⟨(R u49 Z2920 49),Z7434,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R Z4578 u36 36),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1333,(R Z5759 u36 36),Z1333,Z1333⟩,⟨Z2224,Z6546,Z2224,Z2224⟩,⟨Z3115,(R Z7741 u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z595 76),(R Z5168 u48 48),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1501,(R Z5980 u68 68),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6675,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z755 79),(R Z5314 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),Z6160,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2665,Z7096,Z2665,Z2665⟩,Z3618⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4034 u48 48),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 Z1217 88),(R Z5567 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2034,Z6454,Z2034,Z2034⟩,⟨(R Z2988 u62 62),Z7596,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨Z353,(R Z4694 u48 48),Z353,Z353⟩,⟨Z1382,(R Z5792 u48 48),Z1382,Z1382⟩,⟨(R u76 Z2275 76),Z6572,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3164 127),(R Z7800 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5204 u48 48) u84 84) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u126 Z1536 126),(R Z6006 u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2516 49),(R Z6732 u68 68),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5350 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1847,Z6260,Z1847,Z1847⟩,⟨(R Z2699 u84 84),Z7123,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4262 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1262,Z5623,Z1262,Z1262⟩,⟨(R Z2130 u106 106),Z6491,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),Z7649,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4822 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,(R Z5833 u48 48),Z1412,Z1412⟩,⟨Z2328,Z6607,Z2328,Z2328⟩,(R u126 Z3226 126)⟩,⟨⟨(R Z695 u6 6),(R (R Z5237 u36 36) u84 84),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1628 u24 24),Z6110,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2538 113),(R Z6790 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3464⟩,⟨⟨(R Z941 u17 17),(R (R Z5380 u36 36) u86 86),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1887,Z6291,Z1887,Z1887⟩,⟨(R u126 (R u118 Z2790 118) 126),Z7164,(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4410,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1299 18),(R (R Z5710 u36 36) u106 106),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2148,Z6519,Z2148,Z2148⟩,⟨Z3093,Z7692,Z3093,Z3093⟩⟩,⟨⟨Z491,(R Z5075 u86 86),Z491,Z491⟩,⟨Z1464,Z5903,Z1464,Z1464⟩,⟨(R (R Z2369 u48 48) u62 62),(R Z6639 u104 104),(R (R Z2369 u48 48) u62 62),(R (R Z2369 u48 48) u62 62)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5273 u36 36) u48 48) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6139,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,(R Z6851 u68 68),Z2594,Z2594⟩,Z3559⟩,⟨⟨(R u18 Z984 18),(R Z5439 u48 48),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1919,Z6332,Z1919,Z1919⟩,⟨(R u127 Z2847 127),Z7350,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,(R Z5543 u36 36),Z1141,Z1141⟩,⟨Z2001,(R Z6423 u104 104),Z2001,Z2001⟩,⟨(R u113 Z2943 113),Z7450,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4616,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1338 u82 82),(R (R Z5764 u36 36) u48 48),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2236,Z6551,Z2236,Z2236⟩,⟨Z3119,(R Z7750 u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z607 76),(R Z5179 u48 48),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1506,(R Z5988 u68 68),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6686,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z766 15),(R (R Z5323 u48 48) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1798,Z6234,Z1798,Z1798⟩,⟨(R Z2673 u36 36),Z7102,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3633⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4176 u48 48),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5577 u48 48),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R (R Z2052 u36 36) u48 48),Z6460,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u126 Z2992 126),(R Z7615 u104 104),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4712 u48 48),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1392,(R Z5803 u48 48),Z1392,Z1392⟩,⟨(R u76 Z2286 76),Z6583,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 (R u118 Z3211 118) 126),(R Z7820 u104 104),(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5220 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u126 Z1545 126),(R Z6011 u68 68),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u113 Z2526 113),(R Z6747 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3395⟩,⟨⟨(R u18 (R Z886 u17 17) 18),(R (R Z5359 u48 48) u86 86),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6267 u104 104),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7131,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3682⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4288 u86 86) u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1283,(R Z5639 u48 48),Z1283,Z1283⟩,⟨Z2135,Z6496,Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R Z7668 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,(R Z4879 u48 48),Z455,Z455⟩,⟨(R u76 Z1423 76),(R (R Z5847 u48 48) u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2339,Z6615,Z2339,Z2339⟩,(R u63 Z3242 63)⟩,⟨⟨(R u70 Z706 70),(R Z5245 u84 84),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u88 Z1643 88),Z6120,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2543 49),(R Z6819 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3493⟩,⟨⟨Z963,(R (R Z5393 u48 48) u86 86),Z963,Z963⟩,⟨Z1894,Z6306,Z1894,Z1894⟩,⟨(R u118 (R Z2802 u86 86) 118),Z7171,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4498 u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z1306 18),Z5723,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2152,Z6531,Z2152,Z2152⟩,⟨Z3100,Z7700,Z3100,Z3100⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5084 u48 48) u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1479,Z5919,Z1479,Z1479⟩,⟨Z2376,(R Z6651 u104 104),Z2376,Z2376⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z743 79),(R (R Z5281 u48 48) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1735 u36 36),(R Z6144 u104 104),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2610 49),(R (R Z6866 u68 68) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3577⟩,⟨⟨Z1023,(R Z5464 u36 36),Z1023,Z1023⟩,⟨Z1924,Z6338,Z1924,Z1924⟩,⟨Z2855,Z7361,Z2855,Z2855⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1158 88),(R Z5548 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2019,Z6434,Z2019,Z2019⟩,⟨(R u113 Z2953 113),Z7573,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4656 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1343,(R (R Z5771 u36 36) u106 106),Z1343,Z1343⟩,⟨Z2241,Z6556,Z2241,Z2241⟩,⟨Z3123,Z7756,Z3123,Z3123⟩⟩,⟨⟨(R u76 Z614 76),(R (R Z5195 u84 84) u86 86),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1514,(R Z5994 u68 68),Z1514,Z1514⟩,⟨Z2503,Z6691,Z2503,Z2503⟩,Z3320⟩,⟨⟨(R u79 Z788 79),(R (R Z5333 u86 86) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1808,Z6246,Z1808,Z1808⟩,⟨Z2684,Z7108,Z2684,Z2684⟩,Z3641⟩⟩,⟨⟨⟨Z88,(R Z4206 u84 84),Z88,Z88⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5598 u36 36),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2104,(R Z6468 u104 104),Z2104,Z2104⟩,⟨Z3006,Z7629,Z3006,Z3006⟩⟩,⟨⟨(R u1 Z415 1),(R Z4761 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1396,(R Z5818 u106 106),Z1396,Z1396⟩,⟨Z2295,Z6588,Z2295,Z2295⟩,⟨(R u126 Z3216 126),Z7839,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5225 u36 36) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6016 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6769 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3417⟩,⟨⟨Z917,(R Z5371 u86 86),Z917,Z917⟩,⟨(R (R Z1870 u68 68) u104 104),Z6272,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2738 113),Z7144,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4343 u106 106),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1288,Z5661,Z1288,Z1288⟩,⟨Z2140,Z6503,Z2140,Z2140⟩,⟨Z3071,Z7675,Z3071,Z3071⟩⟩,⟨⟨(R Z480 u12 12),(R Z4898 u48 48),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u76 Z1432 76),(R Z5857 u48 48),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2344,Z6620,Z2344,Z2344⟩,(R u127 Z3249 127)⟩,⟨⟨(R u70 Z714 70),(R (R Z5258 u36 36) u84 84),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1655,Z6127,Z1655,Z1655⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z6832 u68 68) u104 104),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3505⟩,⟨⟨(R Z967 u84 84),(R Z5406 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1900,Z6314,Z1900,Z1900⟩,⟨(R u63 Z2814 63),Z7299,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u70 Z284 70),(R Z4540 u48 48),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1317,(R Z5743 u48 48),Z1317,Z1317⟩,⟨Z2156,Z6536,Z2156,Z2156⟩,⟨Z3107,(R Z7714 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5128 u36 36),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1492,(R Z5958 u68 68),Z1492,Z1492⟩,⟨(R u126 Z2384 126),Z6659,(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z747 79),(R (R Z5296 u84 84) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1759 u106 106),Z6150,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2624 113),(R Z6882 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3585⟩,⟨⟨Z1032,(R Z5499 u48 48),Z1032,Z1032⟩,⟨Z1935,Z6402,Z1935,Z1935⟩,⟨(R Z2884 u24 24),(R Z7380 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28320 ok28320)
