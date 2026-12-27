import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s37356 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 909804095509135372) (lf 57349)) (node (lf 10773132750418740527108) (lf 7516880931) (lf 8117540263416377835562) (lf 10773132750418740527108)) (node (lf 5973286983) (lf 9298059818845317169180) (lf 5973286983) (lf 5973286983)) (node (lf 16980484325) (lf 1004423672578670604) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624369291) (lf 3187075) (lf 990873288056274964) (lf 13624369291)) (node (lf 92487031319406406334308386) (lf 7379481334988652527632) (lf 9002983988851651575868) (lf 92487031319406406334308386)) (node (lf 1728595) (lf 117653516222508) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 129755190755366) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944596496389) (lf 13087211544) (lf 108856349081636) (lf 15944596496389)) (node (lf 35737953558581) (lf 783712100156669976) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882121) (lf 981883682330198068) (lf 66526426882121) (lf 66526426882121)) (node (lf 1056879) (lf 1004418179181199434) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736230924) (lf 1135002774548742190) (lf 1099008059235991588) (lf 85837127663781805736230924)) (node (lf 139101174472861) (lf 109959216431128) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925349) (lf 1135012667536113728) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 882798990016725000) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204363) (lf 3277139) (lf 7231889365801174908940) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 13087211632) (lf 9002902918560800620594) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 864786790262095916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 1004411578487455764) (lf 1990771) (lf 1990771))) (node (node (lf 9731940485) (lf 138549404860483) (lf 9002776801278559600660) (lf 9731940485)) (node (lf 8929061900174174208146) (lf 810727105817378832) (lf 8707809066472044118084) (lf 8929061900174174208146)) (node (lf 64327403610195) (lf 8043600166933097791534) (lf 64327403610195) (lf 64327403610195)) (node (lf 8255135803) (lf 860290894866645042) (lf 8255135803) (lf 8255135803))) (node (node (lf 810733704834072708) (lf 963877533110681628) (lf 97860293378084) (lf 810733704834072708)) (node (lf 67624059232299) (lf 117653515894808) (lf 67624059232299) (lf 67624059232299)) (node (lf 1794139) (lf 7600959378354602573878) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 1062968272133914712) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615939732) (lf 981891933365026870) (lf 891816085010481190) (lf 8117414157133615939732)) (node (lf 1564847) (lf 119854284357656) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 113257751412814) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 118753161838600) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 1098955282677432332) (lf 4630814725)) (node (lf 59927477723179) (lf 79172353589264) (lf 945863679390810168) (lf 59927477723179)) (node (lf 14832672909) (lf 864791188308672556) (lf 14832672909) (lf 14832672909)) (node (lf 2007157) (lf 122606955348004) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 927848735286345744) (lf 7453331363877431509012) (lf 13892706443)) (node (lf 31339638464533) (lf 7600923328666862616592) (lf 7969939306820854759498) (lf 31339638464533)) (node (lf 64327672045589) (lf 963865985822670894) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329235005) (lf 120959097602104) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 31338296188949) (lf 109964249595948) (lf 129749620293668) (lf 31338296188949)) (node (lf 9224227823600260169882) (lf 927840484519739416) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 9298023806540972556346) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050817) (lf 972854491231649800) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826977) (lf 981891933633462330) (lf 801734195918815274) (lf 1826977)) (node (lf 1614019) (lf 6641611578635998052380) (lf 1614019) (lf 1614019)) (node (lf 2023655) (lf 1135026961187209306) (lf 2023655) (lf 2023655)) (node (lf 3408175) (lf 990899676335603720) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740205138888510980100) (lf 3441009) (lf 8117540246923703418892) (lf 9740205138888510980100)) (node (lf 11142328850567594819598) (lf 810727101253910544) (lf 1098997064119550008) (lf 11142328850567594819598)) (node (lf 131405532717199) (lf 927847081589604396) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104664461493) (lf 122610311200804) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5570453523) (lf 107214463729688) (lf 9002920916466635718676) (lf 5570453523)) (node (lf 1098981675319574676) (lf 927820695592353808) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804250415255) (lf 864790092018352180) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224719037) (lf 945863686705791044) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550627475) (lf 837765199141748782) (lf 1098986069003108388) (lf 12550627475)) (node (lf 68723839311917) (lf 102260219002904) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980353181) (lf 8043681241621995257920) (lf 16980353181) (lf 16980353181)) (node (lf 3293449) (lf 3758391304) (lf 3293449) (lf 3293449))) (node (node (lf 4362346521) (lf 109964249694280) (lf 7748479281151949111338) (lf 4362346521)) (node (lf 98530627489893313900199942) (lf 7379535384781250838556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943787) (lf 118760074313736) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 666609713080860684) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 1062926485121433612) (lf 155655)) (node (lf 88255274414894044026257412) (lf 10939727956) (lf 9003074050948594499626) (lf 88255274414894044026257412)) (node (lf 4899512329) (lf 981870486714220572) (lf 4899512329) (lf 4899512329)) (node (lf 7584210991) (lf 122605478920212) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957888523) (lf 3416479) (lf 846758097832951828) (lf 24740957888523)) (node (lf 100617462112403) (lf 783705507516235792) (lf 7748524331441874059332) (lf 100617462112403)) (node (lf 102158438020455122562727954) (lf 138546787287084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528440393785) (lf 105014769418282) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46732801187861) (lf 107212853051420) (lf 134148203528228) (lf 46732801187861)) (node (lf 66524816023607) (lf 85767544340504) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385241) (lf 7084387493895012302902) (lf 5973385241) (lf 5973385241)) (node (lf 14093889000144529899582) (lf 1062972121162809418) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 121508719730843) (lf 878304193998700596) (lf 891806189405683750) (lf 121508719730843)) (node (lf 9298023808194401697948) (lf 981897974504865816) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1925351) (lf 109958679658568) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 972870983906312200) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3490133) (lf 7969759128750899150860) (lf 1597587)) (node (lf 129205167055019) (lf 702640708586242064) (lf 9002983983354093436978) (lf 129205167055019)) (node (lf 15772377291) (lf 95665028186156) (lf 15772377291) (lf 15772377291)) (node (lf 8255332435) (lf 1004418175557320724) (lf 8255332435) (lf 8255332435))) (node (node (lf 1171471) (lf 734172510832263184) (lf 9002812830075578630164) (lf 1171471)) (node (lf 31339638579237) (lf 7379517363785671557136) (lf 9002983993249698086980) (lf 31339638579237)) (node (lf 51132995624981) (lf 837765195719196718) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980598971) (lf 990896933328093234) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910023) (lf 107212853608476) (lf 909824986230177828) (lf 1677910023)) (node (lf 94905178124558541550665754) (lf 810743593928343576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696388745191374922) (lf 927841586850152502) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9445859000902036996286) (lf 1099000919121363032) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270363) (lf 107214598504502) (lf 1098981670956531750) (lf 270363)) (node (lf 11806492703664705601592) (lf 810733698323677212) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6778560549) (lf 9298140911126400680014) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 882808885621522440) (lf 3326245) (lf 3326245)))) (node (node (node (lf 107762072780933) (lf 3514795) (lf 8707709956493916209164) (lf 107762072780933)) (node (lf 59926403915789) (lf 6420169578360718196752) (lf 1098986069003108408) (lf 59926403915789)) (node (lf 120959836651660) (lf 963870381587218476) (lf 120959836651660) (lf 120959836651660)) (node (lf 68727597867061) (lf 14965735460) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7600842263877932630150) (lf 981891930814890000) (lf 8707709960891962720276) (lf 7600842263877932630150)) (node (lf 64325524299813) (lf 864770300809052176) (lf 8707836091368343273546) (lf 64325524299813)) (node (lf 102762974726248130400518164) (lf 7084369478396991160372) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114852675792889672658288700) (lf 134155384815672) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48932092846089) (lf 117660831105068) (lf 909830483788398628) (lf 48932092846089)) (node (lf 35738222026781) (lf 98964099989528) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241869853) (lf 927843783457488954) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 765693303332175880) (lf 3195139) (lf 3195139))) (node (node (lf 1826971) (lf 1135009371618508858) (lf 9002812842170206535722) (lf 1826971)) (node (lf 1613893) (lf 6715425576528734748700) (lf 1613893) (lf 1613893)) (node (lf 1892553) (lf 122605478772744) (lf 1892553) (lf 1892553)) (node (lf 3227955) (lf 972886377069330440) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1138699) (lf 3539313) (lf 9003001976861882023948) (lf 1138699)) (node (lf 131403384971407) (lf 900799095143497744) (lf 7305793462074738245692) (lf 131403384971407)) (node (lf 1071978770998050958) (lf 105561169854508) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 134706416615604) (lf 134155384815652) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14161191059) (lf 107214866432024) (lf 9002956945263654748180) (lf 14161191059)) (node (lf 31339772796951) (lf 79172354080784) (lf 31339772796951) (lf 31339772796951)) (node (lf 8191327264458147414166) (lf 900818887158333492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664527069) (lf 990899682979577924) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698373275) (lf 927848737299611694) (lf 1098987168514752548) (lf 14698373275)) (node (lf 68723570810909) (lf 927847081589604376) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827023) (lf 927847081992372288) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 111055640756232) (lf 3244301) (lf 3244301))) (node (node (lf 532513) (lf 109964249989192) (lf 9002857878166480322602) (lf 532513)) (node (lf 127007486189767) (lf 837755300651417628) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224444023324234301610) (lf 134153237331976) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506491) (lf 7231790286609372577804) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 846753699786440716) (lf 1106053)) (node (lf 56628540137479) (lf 117660831318102) (lf 990889780730855474) (lf 56628540137479)) (node (lf 13490512069) (lf 963856090218020892) (lf 13490512069) (lf 13490512069)) (node (lf 16040943791) (lf 1004400583371014164) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 6567806583544469602324) (lf 9887652990688889487364)) (node (lf 133602810945683) (lf 6862999522521609830416) (lf 9002902928456405270596) (lf 133602810945683)) (node (lf 133605361344659) (lf 1135026961187029036) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445950812216) (lf 945860936517435434) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 83418980840616371454885892) (lf 819744752848519196) (lf 882798990016725028) (lf 83418980840616371454885892)) (node (lf 66524279119897) (lf 1134992876326060056) (lf 66524279119897) (lf 66524279119897)) (node (lf 5973286937) (lf 9297996782744185028662) (lf 5973286937) (lf 5973286937)) (node (lf 2105567) (lf 1004421478253002834) (lf 2105567) (lf 2105567))) (node (node (lf 103914654638221) (lf 98966986162228) (lf 97860293378086) (lf 103914654638221)) (node (lf 1564735) (lf 117653516222488) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 963880279473832008) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 882803388063301640) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 801717703244398604) (lf 1409359877)) (node (lf 1053944579064422562) (lf 819734300642705424) (lf 909830483788398648) (lf 1053944579064422562)) (node (lf 8634058124478159274122) (lf 900818886352863276) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 1004423673115541524) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154239499) (lf 810727102260609040) (lf 909808493555810324) (lf 3154239499)) (node (lf 33538661834773) (lf 819734304535265296) (lf 7748542346939895201862) (lf 33538661834773)) (node (lf 51133264076869) (lf 864786794020339758) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846250171) (lf 1099000916571226162) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 95668450738220) (lf 1098976173398310948) (lf 12282159251)) (node (lf 138001394393267) (lf 95663149137944) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439179) (lf 981884781841825846) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056893) (lf 1099000919389798492) (lf 1056893) (lf 1056893))) (node (node (lf 221199) (lf 900822190994817082) (lf 1098986069003108390) (lf 221199)) (node (lf 12953559201) (lf 900805692213264412) (lf 12953559201) (lf 12953559201)) (node (lf 16443613413) (lf 117655797940308) (lf 16443613413) (lf 16443613413)) (node (lf 3326247) (lf 972880879511109640) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 7969876222341210996748) (lf 4764803079)) (node (lf 11068532865973856059404) (lf 7379400270195359711248) (lf 972888576092618808) (lf 11068532865973856059404)) (node (lf 129757137633420) (lf 900822184887795756) (lf 129757137633420) (lf 129757137633420)) (node (lf 68727329169461) (lf 122608700391460) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956877) (lf 107212048367632) (lf 7969876226739257507860) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 900799095949033488) (lf 8707836095766389784658) (lf 93091568025198314593337364)) (node (lf 12618104419557713788998) (lf 819754096281436212) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 139105067245805) (lf 972882535489667132) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107144219) (lf 13087146028) (lf 1062952873400696868) (lf 6107144219)) (node (lf 68723570860085) (lf 927841584031383576) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389369941) (lf 102262635135034) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 945837291111350280) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 105564055699520) (lf 909820588183715882) (lf 1564815)) (node (lf 97926681115941660810297348) (lf 810733702350274588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742795) (lf 105015306240008) (lf 7315742795) (lf 7315742795)) (node (lf 3424565) (lf 990907372917112840) (lf 3424565) (lf 3424565)))) (node (node (node (lf 5033517067) (lf 3309941) (lf 801722100888141844) (lf 5033517067)) (node (lf 1581201) (lf 981863889644126224) (lf 8707746011679214305340) (lf 1581201)) (node (lf 5302198289) (lf 963880277192015916) (lf 5302198289) (lf 5302198289)) (node (lf 8121147507) (lf 105015977410598) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161240211) (lf 113262784528408) (lf 8707854076080038838292) (lf 14161240211)) (node (lf 65424633258023) (lf 963849493148254224) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 927840486801653812) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131228) (lf 1098986074036666436) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129237020685) (lf 963877534318641198) (lf 990907372917112868) (lf 51129237020685)) (node (lf 106115557187765) (lf 105560632983576) (lf 106115557187765) (lf 106115557187765)) (node (lf 876645) (lf 981890277923520576) (lf 876645) (lf 876645)) (node (lf 3375377) (lf 129749620129800) (lf 3375377) (lf 3375377))) (node (node (lf 105563922071696) (lf 981897981551394894) (lf 8707746001783609655338) (lf 105563922071696)) (node (lf 8486466157489772093634) (lf 864776895999770652) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930661) (lf 105012756004876) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375425) (lf 9002677717688710758412) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1062926485121449996) (lf 1597573)) (node (lf 1400875) (lf 119857707155546) (lf 8707709977384637136946) (lf 1400875)) (node (lf 1663051) (lf 1134992876326748188) (lf 1663051) (lf 1663051)) (node (lf 1076488969238724782) (lf 1004406080929234964) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 86321394720907) (lf 3506559) (lf 7453250299084138692628) (lf 86321394720907)) (node (lf 133603213598867) (lf 810727103401459728) (lf 8707773037675025088580) (lf 133603213598867)) (node (lf 1089990970752647314) (lf 810743597954924590) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056315) (lf 1098983323848310826) (lf 2056315) (lf 2056315))) (node (node (lf 810733704834072708) (lf 864780749122306076) (lf 972870983906312228) (lf 810733704834072708)) (node (lf 11511308765289750364184) (lf 105557411594264) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1777878) (lf 8043645207327418089526) (lf 1777878) (lf 1777878)) (node (lf 2056415) (lf 1098993770618060882) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730837) (lf 878307492667850806) (lf 118753161838630) (lf 121508719730837)) (node (lf 516143) (lf 138546787287064) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 1135017065582624840) (lf 1990819) (lf 1990819)) (node (lf 3473695) (lf 107756703383560) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 882782497342423052) (lf 2483134469)) (node (lf 33538124898341) (lf 927820693310210064) (lf 1062952873400696888) (lf 33538124898341)) (node (lf 15906611403) (lf 98963563118636) (lf 15906611403) (lf 15906611403)) (node (lf 16846315731) (lf 1099000914557960212) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 864780748316999696) (lf 1062930883168108564) (lf 9731956871)) (node (lf 64324987412501) (lf 837748701165731856) (lf 8117540278809540624454) (lf 64324987412501)) (node (lf 48933972254741) (lf 981880382318870574) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727732084845) (lf 111063492804664) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429905047) (lf 100060054863916) (lf 111055640920100) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 819754091852234776) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675210) (lf 864793388674187322) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034753) (lf 765688905285599240) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319067) (lf 102265520816186) (lf 990910671452045350) (lf 1319067)) (node (lf 565315) (lf 981870486713892892) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 8053981268) (lf 7449927719) (lf 7449927719)) (node (lf 3375405) (lf 891820483057057800) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355835527) (lf 3342701) (lf 8707754992490189996044) (lf 13355835527)) (node (lf 61026049810471) (lf 702640714223419408) (lf 990907372917112888) (lf 61026049810471)) (node (lf 7449731143) (lf 102262098051116) (lf 7449731143) (lf 7449731143)) (node (lf 112434528969722038816768052) (lf 122609640030244) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3422724115) (lf 107212852920344) (lf 7748524305053594992660) (lf 3422724115)) (node (lf 134702859460757) (lf 9298059812248247402512) (lf 8707854113463434182744) (lf 134702859460757)) (node (lf 119311441748167) (lf 9297996781644673400884) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067180221) (lf 1098983325056270396) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537361555) (lf 138551552344108) (lf 945863679390810148) (lf 10537361555)) (node (lf 35738221977645) (lf 100063611633688) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839492372788973043740) (lf 1135009369001230394) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3350935) (lf 1098959680723648520) (lf 3350935) (lf 3350935))) (node (node (lf 2214830097) (lf 105564055994432) (lf 1098971775351849002) (lf 2214830097)) (node (lf 1026930679425286276) (lf 7084369465202851627036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846266603) (lf 107756703440904) (lf 16846266603) (lf 16846266603)) (node (lf 3506487) (lf 1098997064119549960) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13624254603) (lf 3424633) (lf 891794094777729044) (lf 13624254603)) (node (lf 32439150206995) (lf 6641611572038928285712) (lf 8707809062073997606972) (lf 32439150206995)) (node (lf 925769) (lf 963883575726948396) (lf 925769) (lf 925769)) (node (lf 7986798647) (lf 115461539381286) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944596496403) (lf 117660831105048) (lf 97859890626596) (lf 15944596496403)) (node (lf 104465887019158) (lf 79172891181072) (lf 104465887019158) (lf 104465887019158)) (node (lf 48934106603545) (lf 98963563380788) (lf 48934106603545) (lf 48934106603545)) (node (lf 9335178535360133824700) (lf 1004421477447696454) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127537679366701088780) (lf 95668451278894) (lf 1062968266563715108) (lf 85837127537679366701088780)) (node (lf 139100906021045) (lf 109956800512024) (lf 139100906021045) (lf 139100906021045)) (node (lf 942183) (lf 963875880890449984) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 107756703236104) (lf 3277077) (lf 3277077))) (node (node (lf 352291) (lf 1135020368882270286) (lf 7969903260431649685546) (lf 352291)) (node (lf 8486466157489704943750) (lf 900805693018800156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 882810539720867852) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506497) (lf 76969572335628) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 945832893064970252) (lf 90117)) (node (lf 10773348927599370608674) (lf 10939662420) (lf 8707836073776157229098) (lf 10773348927599370608674)) (node (lf 4899528713) (lf 927827290783072284) (lf 4899528713) (lf 4899528713)) (node (lf 138554371817700) (lf 105013292859412) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624500363) (lf 3219847) (lf 1062930883167944724) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 7600842263873569800208) (lf 8707854098070271393852) (lf 92487031301390908245950482)) (node (lf 50033618231379) (lf 119852807913516) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 134153237332006) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 138549404860440) (lf 111055640772644) (lf 29139004497941)) (node (lf 31339772813337) (lf 819740897712504856) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426882073) (lf 9298140896832749518900) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007735) (lf 972888583004946506) (lf 1007735) (lf 1007735))) (node (node (lf 86322065875085) (lf 1135014320159031342) (lf 93462246801446) (lf 86322065875085)) (node (lf 139100905971869) (lf 1135017065582231576) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990885) (lf 927851481917931592) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 891806189405683720) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3342675) (lf 7305676342096147333132) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 138549404860528) (lf 9002920932959310135346) (lf 90068884532266470469812234)) (node (lf 14698537163) (lf 900815587817930796) (lf 14698537163) (lf 14698537163)) (node (lf 7852679251) (lf 909832138022010900) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537279629) (lf 79167186206736) (lf 801722101290909716) (lf 10537279629)) (node (lf 8929061901273685835922) (lf 9297969740255699828752) (lf 9002956971651933814852) (lf 8929061901273685835922)) (node (lf 48933972369429) (lf 819750797209681966) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980599027) (lf 1004406082942500914) (lf 16980599027) (lf 16980599027))) (node (node (lf 98966516703364) (lf 981874339434151964) (lf 846774590507466788) (lf 98966516703364)) (node (lf 32439015923739) (lf 7516553240) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278219) (lf 900819988549009462) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 1062972122102333528) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615939724) (lf 100066497790006) (lf 972880879511109670) (lf 8117414157133615939724)) (node (lf 1581121) (lf 8053981208) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 1135020364117213262) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 120952453529608) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 7231970430594467725324) (lf 10000375941)) (node (lf 59926403964941) (lf 79172890460176) (lf 972885277557686328) (lf 59926403964941)) (node (lf 15906414733) (lf 900819985864507436) (lf 15906414733) (lf 15906414733)) (node (lf 68727329415221) (lf 105015306240036) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745222791) (lf 107212048072720) (lf 7748479269057321205780) (lf 11745222791)) (node (lf 64325255864357) (lf 864770298930003984) (lf 8117513259410799607882) (lf 64325255864357)) (node (lf 64327135043605) (lf 95665565597742) (lf 64327135043605) (lf 64327135043605)) (node (lf 68726792364093) (lf 122610311200824) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31337759285257) (lf 10939433004) (lf 134148203675684) (lf 31337759285257)) (node (lf 1548349) (lf 98961684070424) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 900822187572265018) (lf 1810525) (lf 1810525)) (node (lf 17249042624) (lf 1062926485121237000) (lf 17249042624) (lf 17249042624))) (node (node (lf 1269911) (lf 102265521045562) (lf 6936777505910978658346) (lf 1269911)) (node (lf 1630403) (lf 6715398554930970476572) (lf 1630403) (lf 1630403)) (node (lf 1892551) (lf 138546787582064) (lf 1892551) (lf 1892551)) (node (lf 3457327) (lf 1062957271447273480) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205143286557491204) (lf 3457393) (lf 8707836057283482812428) (lf 9740205143286557491204)) (node (lf 11745452175) (lf 819734300642869264) (lf 1062970465587003448) (lf 11745452175)) (node (lf 131405532684431) (lf 105558753935404) (lf 131405532684431) (lf 131405532684431)) (node (lf 138554908754148) (lf 129755190755364) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10134659219) (lf 100066497314840) (lf 7969939277134040809492) (lf 10134659219)) (node (lf 134153036538004) (lf 927820696129224720) (lf 134153036538004) (lf 134153036538004)) (node (lf 135804116164807) (lf 864790092555223092) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224653533) (lf 1004418178778546244) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698111123) (lf 864786796906020910) (lf 972886377069330468) (lf 14698111123)) (node (lf 68723839311901) (lf 102262098051096) (lf 68723839311901) (lf 68723839311901)) (node (lf 138553297944732) (lf 900825486107148352) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326217) (lf 103358119837704) (lf 3326217) (lf 3326217))) (node (node (lf 270361) (lf 963880284506996808) (lf 7969840210036866383914) (lf 270361)) (node (lf 98531217785703672605851654) (lf 7600896313666168111132) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250187) (lf 122610042732552) (lf 16846250187) (lf 16846250187)) (node (lf 3391803) (lf 6272559594774731063308) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548871) (lf 3162439) (lf 1098955282677268492) (lf 548871)) (node (lf 30239724199943) (lf 13087211604) (lf 846774590507515954) (lf 30239724199943)) (node (lf 48933166948361) (lf 85769423847452) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927727) (lf 860280997248581652) (lf 7449927727) (lf 7449927727))) (node (node (lf 24740957921293) (lf 3441021) (lf 882786895388786708) (lf 24740957921293)) (node (lf 133602945179827) (lf 783705508053106704) (lf 7969885260326791331908) (lf 133602945179827)) (node (lf 102158438020456222074355730) (lf 117655261069356) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528305946681) (lf 860290894329774122) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 83417800140907063963435012) (lf 783715955829489692) (lf 801734195516096548) (lf 83417800140907063963435012)) (node (lf 66524279136281) (lf 963856087935844376) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426865737) (lf 837769591886659638) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105595) (lf 1098989367538040895) (lf 2105595) (lf 2105595))) (node (node (lf 88521223348365) (lf 864790095440904244) (lf 909820588183601190) (lf 88521223348365)) (node (lf 1135012671898730652) (lf 113257214492696) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990887) (lf 109959216529480) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 1062942977795899400) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 8117333081340843999244) (lf 7158066364012550996100)) (node (lf 129204361715851) (lf 79167790186512) (lf 9003001997752602951730) (lf 129204361715851)) (node (lf 14698504331) (lf 819754091852234796) (lf 14698504331) (lf 14698504331)) (node (lf 7718199347) (lf 972882532805312532) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973579) (lf 89619861700624) (lf 846758097833099284) (lf 1140973579)) (node (lf 31339638579221) (lf 7600878292670588829712) (lf 8707854102468317904964) (lf 31339638579221)) (node (lf 64327135158341) (lf 7379562416274619760686) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315739) (lf 1004423675128807474) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 89620667629596) (lf 972875381952888868) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 819750793317302296) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765561280206010400794) (lf 9298086854736732602422) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2105473) (lf 1062970471157170268) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 1135007172595253302) (lf 891820483057057830) (lf 270359)) (node (lf 96718788228421268288241696) (lf 819740897712635932) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941733) (lf 113257751642190) (lf 1941733) (lf 1941733)) (node (lf 3162407) (lf 891816085010481160) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3539297) (lf 9002857861673805905932) (lf 1105927)) (node (lf 59927477723149) (lf 6641530507245635469328) (lf 972886377069330488) (lf 59927477723149)) (node (lf 129755929673868) (lf 100063074762796) (lf 129755929673868) (lf 129755929673868)) (node (lf 66528306045013) (lf 105015977410596) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1187857) (lf 89619862257680) (lf 9002857866071852417044) (lf 1187857)) (node (lf 64325524299797) (lf 864770301345923088) (lf 9002983996548232970314) (lf 64325524299797)) (node (lf 1761367) (lf 7379517383576880857140) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 882810542942093372) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252200188107210772) (lf 119857706909740) (lf 945859281344233508) (lf 84628054252200188107210772)) (node (lf 68723839311931) (lf 837769590141796376) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605909) (lf 927843785336537146) (lf 68725718605909) (lf 68725718605909)) (node (lf 3219847) (lf 81367618715656) (lf 3219847) (lf 3219847))) (node (node (lf 1237135) (lf 1135014320964337722) (lf 846770192461004842) (lf 1237135)) (node (lf 11953940565910847266882) (lf 6862999529118679597084) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1876169) (lf 12818087944) (lf 1876169) (lf 1876169)) (node (lf 3277107) (lf 1098987168514752520) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2885787659) (lf 3178869) (lf 9003074034455920082956) (lf 2885787659)) (node (lf 1071961176664260750) (lf 927820693310373904) (lf 7748515319844572790844) (lf 1071961176664260750)) (node (lf 1071978770998018190) (lf 1135012667535654956) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135041812513980596) (lf 105014769303590) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013723795) (lf 105564055535640) (lf 8117540251321749930004) (lf 12013723795)) (node (lf 65424767508531) (lf 79172890951696) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061571222) (lf 900818889037381684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664527037) (lf 1004423676336767044) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8043618171440365453450) (lf 95668451049518) (lf 972888576092618788) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 105558753935384) (lf 68723570745373) (lf 68723570745373)) (node (lf 761945) (lf 927847083871420480) (lf 761945) (lf 761945)) (node (lf 3260685) (lf 115454224138248) (lf 3260685) (lf 3260685))) (node (node (lf 10805813393) (lf 113260637093966) (lf 7453367404769078444074) (lf 10805813393)) (node (lf 113812943986823) (lf 9297996768450533867548) (lf 113812943986823) (lf 113812943986823)) (node (lf 1941613) (lf 860268902083624972) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 7748299120674179547148) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 882782497342275596) (lf 1138821)) (node (lf 10846928735012479320070) (lf 1135024766928781398) (lf 1062947375842525234) (lf 10846928735012479320070)) (node (lf 14564270279) (lf 981870488190664732) (lf 14564270279) (lf 14564270279)) (node (lf 16040911055) (lf 105013293023252) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652997286160605194) (lf 3383707) (lf 765693304271880212) (lf 9887652997286160605194)) (node (lf 102816619585683) (lf 7084360451406527102992) (lf 7748542345840383574084) (lf 102816619585683)) (node (lf 1089990970954113218) (lf 8053981228) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872496543863466033208) (lf 972882534281707562) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 83418980840616371656237060) (lf 878301993364799516) (lf 891806189405683748) (lf 83418980840616371656237060)) (node (lf 66524816023577) (lf 98959536521240) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901657) (lf 7379562420672666271798) (lf 8120901657) (lf 8120901657)) (node (lf 2105535) (lf 990907379560972370) (lf 2105535) (lf 2105535))) (node (node (lf 121508719763613) (lf 1135006073083625524) (lf 1098976173398310950) (lf 121508719763613)) (node (lf 532543) (lf 119852807913496) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 981894677983346760) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 972875381952888840) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 7231925394598193938444) (lf 2483101701)) (node (lf 1053937981793255562) (lf 837748699420622864) (lf 945859281344233528) (lf 1053937981793255562)) (node (lf 14832722117) (lf 98961684070444) (lf 14832722117) (lf 14832722117)) (node (lf 16443662515) (lf 1062954525352886292) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154239495) (lf 819744752043212816) (lf 945837291111645204) (lf 3154239495)) (node (lf 64325524299827) (lf 819734305072136208) (lf 9002920943954426413126) (lf 64325524299827)) (node (lf 64327672078421) (lf 7600959373956556062766) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846119099) (lf 105015977410616) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 98966985670700) (lf 103358120001572) (lf 14429642899)) (node (lf 103916399583387) (lf 963865983540641816) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003542139091) (lf 100063612108854) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067521) (lf 1099008066416705644) (lf 8658067521) (lf 8658067521))) (node (node (lf 516123) (lf 900827140340645946) (lf 972886377069330470) (lf 516123)) (node (lf 17248559293) (lf 927827290380140572) (lf 17248559293) (lf 17248559293)) (node (lf 15906676933) (lf 119854284357716) (lf 15906676933) (lf 15906676933)) (node (lf 3162411) (lf 990895278289027080) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 8117450174931155845132) (lf 2617368583)) (node (lf 11068532865973856010252) (lf 7600761199080276983824) (lf 1062960569982206008) (lf 11068532865973856010252)) (node (lf 1695823) (lf 927843783054671916) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582389332) (lf 111063492804644) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10805715085) (lf 1134996725959720976) (lf 8117450179329202356244) (lf 10805715085)) (node (lf 103915996995733) (lf 8043681215233716191248) (lf 9002984000946279481426) (lf 103915996995733)) (node (lf 12617969311018801217558) (lf 7084387492795500675124) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 139105067245789) (lf 990896933999181884) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959644179) (lf 10939727916) (lf 1098981670956531748) (lf 3959644179)) (node (lf 33539064438813) (lf 100061195714584) (lf 33539064438813) (lf 33539064438813)) (node (lf 6241820701) (lf 1135009369000935482) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 972858889278226440) (lf 3293443) (lf 3293443))) (node (node (lf 1826959) (lf 981890282822516800) (lf 972870983906426922) (lf 1826959)) (node (lf 11953940565910645915652) (lf 810733702887145500) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 12818251784) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 1098993765584617480) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597722763) (lf 3342709) (lf 81367618846740) (lf 9597722763)) (node (lf 12886327440) (lf 79172353753104) (lf 9002893916859104002108) (lf 12886327440)) (node (lf 925775) (lf 109958679560236) (lf 925775) (lf 925775)) (node (lf 8121147495) (lf 107764957872166) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161436819) (lf 10939432984) (lf 9003001981259928535060) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 981863891120898064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 927840487338524724) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513900345131196) (lf 1099000917779185732) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51131384569877) (lf 981880387217866798) (lf 1062964968028782628) (lf 51131384569877)) (node (lf 106115557187741) (lf 105561169854488) (lf 106115557187741) (lf 106115557187741)) (node (lf 942181) (lf 105560633147456) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 134148203511816) (lf 3457297) (lf 3457297))) (node (node (lf 1335331) (lf 113260637323342) (lf 9002893906963499352106) (lf 1335331)) (node (lf 7896134315035445444742) (lf 864776897878818844) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129722662957) (lf 860285394758287372) (lf 62129722662957) (lf 62129722662957)) (node (lf 3408193) (lf 76968364376076) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 6567806579146423091212) (lf 1138823)) (node (lf 32438747504683) (lf 1135026963804553306) (lf 9002857882564526833714) (lf 32438747504683)) (node (lf 58829979639883) (lf 1134992876326813724) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211053) (lf 882810540257738772) (lf 7584211053) (lf 7584211053))) (node (node (lf 9731940491) (lf 3539327) (lf 7969759133148945661972) (lf 9731940491)) (node (lf 6863008549520194945170) (lf 7896017190651223769104) (lf 9002920942854914785348) (lf 6863008549520194945170)) (node (lf 8929206034056095482002) (lf 6863008546213539004462) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 1099000916034355242) (lf 8389615707) (lf 8389615707))) (node (node (lf 85771907383428) (lf 927848736091652124) (lf 990885382684229668) (lf 85771907383428)) (node (lf 11511308769138242387992) (lf 109955994976280) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 14564376776) (lf 864791191529979958) (lf 14564376776) (lf 14564376776)) (node (lf 2056383) (lf 1099000918718709842) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730829) (lf 900827140072210486) (lf 120952453529638) (lf 121508719730829)) (node (lf 1581247) (lf 117655261069336) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 963883575726997582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 108856349229064) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3244381) (lf 945832893065134092) (lf 4630618117)) (node (lf 24741897609229) (lf 79170474541072) (lf 1098981670956531768) (lf 24741897609229)) (node (lf 14832722061) (lf 98964099989548) (lf 14832722061) (lf 14832722061)) (node (lf 16846315699) (lf 12818104356) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 878307490117713936) (lf 1098959680723943444) (lf 11745239183)) (node (lf 33538930286629) (lf 837748703581650960) (lf 8707854103567829532742) (lf 33538930286629)) (node (lf 64327403610133) (lf 95665028497454) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926889558125) (lf 115461539381304) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 963870385950048390) (lf 107214597963820) (lf 115454224302116) (lf 963870385950048390)) (node (lf 9224227824150620029098) (lf 837768490630152216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8191345281055680184474) (lf 8043645209526441345082) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056881) (lf 76969572139016) (lf 1056881) (lf 1056881))) (node (node (lf 1319063) (lf 107214866645050) (lf 1062968266563715110) (lf 1319063)) (node (lf 581699) (lf 85769423519772) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 138546787516500) (lf 7986798631) (lf 7986798631)) (node (lf 3391789) (lf 909834881834975240) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 7748542315054057996300) (lf 13355901063)) (node (lf 11142112669538808283150) (lf 702640714760290320) (lf 1098993765584617528) (lf 11142112669538808283150)) (node (lf 12322920480632667160590) (lf 102262634922028) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 112434676543674628493180980) (lf 118760074313764) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570207763) (lf 10939105304) (lf 9002902902068126203924) (lf 5570207763)) (node (lf 103366241173652) (lf 927820693713305616) (lf 9003002018643323879512) (lf 103366241173652)) (node (lf 135804250415315) (lf 7379562419573154644020) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067049149) (lf 1099000917242314812) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537361547) (lf 810743601377476654) (lf 972885277557686308) (lf 10537361547)) (node (lf 35738221977629) (lf 1135007169977434136) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980353243) (lf 7600959383852160712768) (lf 16980353243) (lf 16980353243)) (node (lf 3178761) (lf 2550431752) (lf 3178761) (lf 3178761))) (node (node (lf 4362346525) (lf 107215269593152) (lf 7231970447087142141994) (lf 4362346525)) (node (lf 1630279) (lf 819740901605031964) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 107764957872136) (lf 15906726091) (lf 15906726091)) (node (lf 3522871) (lf 1062970465587003400) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11476787339) (lf 3449251) (lf 909808493555646484) (lf 11476787339)) (node (lf 63225878454323) (lf 6715398548333900709904) (lf 9002956967253887303740) (lf 63225878454323)) (node (lf 598033) (lf 981897974504865836) (lf 598033) (lf 598033)) (node (lf 7986667575) (lf 118760074313766) (lf 7986667575) (lf 7986667575))) (node (node (lf 29138736029715) (lf 119859854393368) (lf 3758407716) (lf 29138736029715)) (node (lf 135252682399922) (lf 1134986279256981520) (lf 135252682399922) (lf 135252682399922)) (node (lf 5973401673) (lf 98964100251700) (lf 5973401673) (lf 5973401673)) (node (lf 9445872510601273245884) (lf 1004423676470984774) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85837127663781805736280084) (lf 95665028358190) (lf 1098997064119549988) (lf 85837127663781805736280084)) (node (lf 139100906021021) (lf 963880277192015896) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 981890279399964736) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 118753161691144) (lf 3293461) (lf 3293461))) (node (node (lf 417827) (lf 117660831105108) (lf 8707773023381373927466) (lf 417827)) (node (lf 1646665) (lf 8043681221830785957916) (lf 1646665) (lf 1646665)) (node (lf 13429734148749317144620) (lf 1004418175020449804) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3522881) (lf 846753699786424332) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 972854491231846412) (lf 155653)) (node (lf 10773348923200854310916) (lf 7516880963) (lf 8707854088174666743850) (lf 10773348923200854310916)) (node (lf 48933166964745) (lf 8043708243428550230044) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 122605478903828) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 1098959680723779604) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 783705505637187600) (lf 9003002003250161090620) (lf 92487031319405306755432466)) (node (lf 50033618214931) (lf 7516880940) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577650871) (lf 134155384815654) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 138551552344088) (lf 118753161691172) (lf 46731190542357)) (node (lf 66524279136309) (lf 864776894657298456) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973385289) (lf 98964100481076) (lf 5973385289) (lf 5973385289)) (node (lf 1007727) (lf 1004421477716131914) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230805) (lf 819754099167117364) (lf 846770192460890150) (lf 121506572230805)) (node (lf 864795044787683484) (lf 113255335444504) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1876163) (lf 927851482454802504) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 909820588183601160) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3391829) (lf 7453250294686092181516) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 138551552344176) (lf 7969939293626715226162) (lf 90068884532267569981440010)) (node (lf 15772278987) (lf 927837185984806956) (lf 15772278987) (lf 15772278987)) (node (lf 7852679219) (lf 1004413777510744084) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246853) (lf 89619861536784) (lf 6936777493816350752788) (lf 10537246853)) (node (lf 1482805) (lf 6863008529720864587792) (lf 8117540277710028996676) (lf 1482805)) (node (lf 51132995625029) (lf 819750797746552878) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599019) (lf 882810542271004722) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 981891931620196380) (lf 882803388063301668) (lf 1237015)) (node (lf 67623924949035) (lf 8053424152) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626072694859) (lf 900819989085880374) (lf 67626072694859) (lf 67626072694859)) (node (lf 1958079) (lf 1098997064119550015) (lf 1958079) (lf 1958079))) (node (node (lf 8117414155484147122316) (lf 107214598438966) (lf 990895278289027110) (lf 8117414155484147122316)) (node (lf 70922862534689) (lf 138546787516440) (lf 70922862534689) (lf 70922862534689)) (node (lf 7852564549) (lf 963883578008715342) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 129749620293640) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 7969840193544191967244) (lf 13221601413)) (node (lf 33538124849165) (lf 1134986279256260624) (lf 990899676335603768) (lf 33538124849165)) (node (lf 15906611341) (lf 927841584031383596) (lf 15906611341) (lf 15906611341)) (node (lf 68727597867109) (lf 122607492284452) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892706439) (lf 963877532305375248) (lf 7969840197942238478356) (lf 13892706439)) (node (lf 64325255864341) (lf 7896071233846752313360) (lf 9002956974950468698186) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 1135002771931398190) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 114852675792889672658419804) (lf 129755190755384) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48929945329673) (lf 13086916652) (lf 882808885621522468) (lf 48929945329673)) (node (lf 35738222026805) (lf 963869282075574296) (lf 35738222026805) (lf 35738222026805)) (node (lf 6241869909) (lf 900822188109135930) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 1098955282677071880) (lf 3162371) (lf 3162371))) (node (node (lf 1269903) (lf 107214866874426) (lf 7231925411090868355114) (lf 1269903)) (node (lf 1663171) (lf 7600842270470639566876) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 105012755791880) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 1098986069003108360) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740205143287027277830) (lf 3482023) (lf 9002983962463372509196) (lf 9740205143287027277830)) (node (lf 16040452267) (lf 837748699420786704) (lf 1098999263142838328) (lf 16040452267)) (node (lf 1071978770998051014) (lf 981890277923356716) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135041812513980596) (lf 129757338239012) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10403094675) (lf 107214597963800) (lf 8117513229723985657876) (lf 10403094675)) (node (lf 1499191) (lf 9298086833846011674640) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 9298023803242437673012) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653501) (lf 972885284470063172) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550627467) (lf 900827139535339566) (lf 990900775847247908) (lf 12550627467)) (node (lf 33538661785629) (lf 102262634922008) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827035) (lf 900825486644019264) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 107756703219720) (lf 3178765) (lf 3178765))) (node (node (lf 4362346513) (lf 981894683016511560) (lf 8117414162626811232298) (lf 4362346513)) (node (lf 98531217821732469624815622) (lf 837755298235498524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846250155) (lf 122610311200776) (lf 16846250155) (lf 16846250155)) (node (lf 3440955) (lf 666609714423037964) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 765688905285812236) (lf 155659)) (node (lf 56628540203047) (lf 138551552344148) (lf 882803388063350834) (lf 56628540203047)) (node (lf 5973286921) (lf 85769960718364) (lf 5973286921) (lf 5973286921)) (node (lf 7449731119) (lf 1004396185324437524) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740957888517) (lf 3506557) (lf 972858889278373908) (lf 24740957888517)) (node (lf 102816485367955) (lf 9297942718657935556624) (lf 8117459212916736180292) (lf 102816485367955)) (node (lf 133605361377491) (lf 117655797940268) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259515480) (lf 882810541734133802) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 83418980840616371656237074) (lf 878297595318222876) (lf 93462246801444) (lf 83418980840616371656237074)) (node (lf 35737953542169) (lf 85769423388696) (lf 35737953542169) (lf 35737953542169)) (node (lf 66526426865689) (lf 837769593765707830) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105591) (lf 1099000918181838922) (lf 2105591) (lf 2105591))) (node (node (lf 103914654638229) (lf 900827139937992756) (lf 972870983906312230) (lf 103914654638229)) (node (lf 1135011022429913244) (lf 113257751363608) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1892547) (lf 1135017065582329928) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 97860293378056) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3408215) (lf 8707628891700623392780) (lf 1089541)) (node (lf 129205167022219) (lf 783705503086870544) (lf 9003074055346641010738) (lf 129205167022219)) (node (lf 15772246155) (lf 837768490630152236) (lf 15772246155) (lf 15772246155)) (node (lf 16577896691) (lf 1004421474092253204) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 810727101253836816) (lf 882786895388934164) (lf 3154255887)) (node (lf 64325255864371) (lf 819734302656217104) (lf 9003002007648207601732) (lf 64325255864371)) (node (lf 46734814781461) (lf 7600923345159537033262) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315707) (lf 1062954527366152242) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 1134996726765027356) (lf 990889780730806308) (lf 5838675991)) (node (lf 103916399648939) (lf 864786790262095896) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388745191374874) (lf 100063075008566) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8658067577) (lf 1062972122370768988) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 1135014320695902262) (lf 972885277557686310) (lf 270351)) (node (lf 11806492703664705601568) (lf 837755296490553372) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 2007269) (lf 1135020364117442638) (lf 2007269) (lf 2007269)) (node (lf 3211559) (lf 909830483788398600) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 7305793435686459179020) (lf 1006706695)) (node (lf 11068316684945203691532) (lf 6715317483540607893520) (lf 1062958370958917688) (lf 11068316684945203691532)) (node (lf 129757137682572) (lf 100063611633708) (lf 129757137682572) (lf 129757137682572)) (node (lf 66528305913909) (lf 122608163455012) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1140957193) (lf 107212048302096) (lf 7305793440084505690132) (lf 1140957193)) (node (lf 64324987297813) (lf 9298023783451228373008) (lf 9003002010946742485066) (lf 64324987297813)) (node (lf 48934106587207) (lf 819754093865517108) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852565098911132447113276) (lf 909832140706365500) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269787) (lf 119859854393388) (lf 972880879511109668) (lf 1269787)) (node (lf 33539064504365) (lf 864791188308672536) (lf 33539064504365) (lf 33539064504365)) (node (lf 51133398294557) (lf 981886979388637242) (lf 51133398294557) (lf 51133398294557)) (node (lf 3227907) (lf 846758097832804360) (lf 3227907) (lf 3227907))) (node (node (lf 1564823) (lf 927847087293972544) (lf 882798990016839722) (lf 1564823)) (node (lf 11953868501719538221060) (lf 7084360458003596869660) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15436906696) (lf 12818104328) (lf 15436906696) (lf 15436906696)) (node (lf 3326259) (lf 972888576092618760) (lf 3326259) (lf 3326259)))) (node (node (node (lf 5033271307) (lf 3228021) (lf 81366410887188) (lf 5033271307)) (node (lf 1581231) (lf 79170474704912) (lf 7969876248729490063420) (lf 1581231)) (node (lf 8781650092016033906830) (lf 927851479636181036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554908639412) (lf 105015306240038) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14161207443) (lf 107215269134360) (lf 8707836061681529323540) (lf 14161207443)) (node (lf 65424767508503) (lf 1134986279256752144) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061472918) (lf 927840484922605620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664395965) (lf 1062957277017636932) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1286173) (lf 107214061338670) (lf 1062960569982205988) (lf 1286173)) (node (lf 95509714816837451367415836) (lf 963875879145439256) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1585337443753328672) (lf 927847084408291392) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3293453) (lf 118753161674760) (lf 3293453) (lf 3293453))) (node (node (lf 12953329821) (lf 113262784577614) (lf 7969876238833885413418) (lf 12953329821)) (node (lf 127008023060679) (lf 7379562406379015110684) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930667) (lf 105012755988492) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277117) (lf 7969660049559096819724) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 891789696731234316) (lf 1204357)) (node (lf 10847144907794593103878) (lf 119857707090010) (lf 1098976173398360114) (lf 10847144907794593103878)) (node (lf 14564270277) (lf 9298140883638609985564) (lf 14564270277) (lf 14564270277)) (node (lf 16040911023) (lf 122605479067668) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652997285959254020) (lf 3408255) (lf 6936741465019331723284) (lf 9887652997285959254020)) (node (lf 133603213631667) (lf 7379508356586416799760) (lf 7969903274725300846660) (lf 133603213631667)) (node (lf 981902380672499858) (lf 138546787516460) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259286072) (lf 990896932791222314) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 99516339626131) (lf 837759151358033948) (lf 909820588183601188) (lf 99516339626131)) (node (lf 11511056563710617616408) (lf 100059182366744) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 66526426767385) (lf 7600923349557583544374) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056439) (lf 1004423677276291154) (lf 2056439) (lf 2056439))) (node (node (lf 103914386137229) (lf 878304194132918326) (lf 103358120001574) (lf 103914386137229)) (node (lf 516155) (lf 7516880920) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 109959216758856) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 1098976173398310920) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 9002812825677532119052) (lf 4630585349)) (node (lf 1053944578863022218) (lf 864770297587499024) (lf 972880879511109688) (lf 1053944578863022218)) (node (lf 15906463941) (lf 963869282075574316) (lf 15906463941) (lf 15906463941)) (node (lf 16577880275) (lf 1062972117538930708) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 837759150552727568) (lf 972858889278521364) (lf 5301985295)) (node (lf 29140480991253) (lf 9297978747454954586128) (lf 7969939304621831503942) (lf 29140480991253)) (node (lf 51133264076821) (lf 900815591039369262) (lf 51133264076821) (lf 51133264076821)) (node (lf 9298289549712696230074) (lf 122608163455032) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 98960543219756) (lf 107756703383588) (lf 12282159239)) (node (lf 138001394393259) (lf 95665028186136) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733373595) (lf 7379562422871689527354) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034801) (lf 666609712007053320) (lf 8658034801) (lf 8658034801))) (node (node (lf 516111) (lf 927843788759089210) (lf 1062958370958917670) (lf 516111)) (node (lf 17248559265) (lf 85767544471580) (lf 17248559265) (lf 17248559265)) (node (lf 16443547845) (lf 119854821228628) (lf 16443547845) (lf 16443547845)) (node (lf 3195179) (lf 1062952873400696840) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617434119) (lf 3178861) (lf 8707745985290935238668) (lf 2617434119)) (node (lf 1433647) (lf 702640712344371216) (lf 1098989367538040888) (lf 1433647)) (node (lf 5302214727) (lf 102260219002924) (lf 5302214727) (lf 5302214727)) (node (lf 112434676557187077582389300) (lf 122609103093796) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 87970662170764) (lf 1135014318145765392) (lf 8707745989688981749780) (lf 87970662170764)) (node (lf 134702859460787) (lf 900799097828081680) (lf 9003002015344788996178) (lf 134702859460787)) (node (lf 12618104419557713788950) (lf 837768492375031860) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 139105067245757) (lf 1004423675799896124) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3959644171) (lf 13087211564) (lf 891820483057057828) (lf 3959644171)) (node (lf 68723570860077) (lf 981884780365135896) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389369885) (lf 102262635364410) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 990873288056143880) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627507527822) (lf 105564055928896) (lf 990885382684344362) (lf 8191210140627507527822)) (node (lf 15369576645) (lf 9297969746852769595420) (lf 15369576645) (lf 15369576645)) (node (lf 7181262891) (lf 14965735432) (lf 7181262891) (lf 7181262891)) (node (lf 3408183) (lf 990910671452045320) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10403029131) (lf 3252619) (lf 846758097832935444) (lf 10403029131)) (node (lf 1466419) (lf 79172890624016) (lf 8707755018878469062716) (lf 1466419)) (node (lf 647185) (lf 109959216431148) (lf 647185) (lf 647185)) (node (lf 8121147479) (lf 108864469516326) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 13086916632) (lf 9003074038853966594068) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 981863891657768976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603593) (lf 963869282075836468) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445872513900345000124) (lf 1004418178912763974) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51131384569869) (lf 981891932828155950) (lf 1098993765584617508) (lf 51131384569869)) (node (lf 139101174472891) (lf 1135012667535654936) (lf 139101174472891) (lf 139101174472891)) (node (lf 827459) (lf 105561170018368) (lf 827459) (lf 827459)) (node (lf 3178773) (lf 3758407688) (lf 3178773) (lf 3178773))) (node (node (lf 303139) (lf 113262784806990) (lf 7453376411968333201450) (lf 303139)) (node (lf 8486430125394151096454) (lf 864776898415689756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930605) (lf 105012756152332) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440961) (lf 765688905285795852) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 765688906225369100) (lf 1204359)) (node (lf 25841543503883) (lf 1135026965952036954) (lf 8707746006181656166450) (lf 25841543503883)) (node (lf 12175328513094792527882) (lf 810743593928343596) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8657969261) (lf 1004410478975811604) (lf 8657969261) (lf 8657969261))) (node (node (lf 10537246859) (lf 10939293740) (lf 8117333085738890510356) (lf 10537246859)) (node (lf 8929061901273753084066) (lf 8043591143241168617488) (lf 7969939303522319876164) (lf 8929061901273753084066)) (node (lf 51133264076883) (lf 7084369475098456277038) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389615675) (lf 105015306289202) (lf 8389615675) (lf 8389615675))) (node (node (lf 98966516703378) (lf 89620667334684) (lf 1062942977795899428) (lf 98966516703378)) (node (lf 1531963) (lf 113254932512792) (lf 1531963) (lf 1531963)) (node (lf 14564376776) (lf 864791192066850870) (lf 14564376776) (lf 14564376776)) (node (lf 2023663) (lf 990910678095855704) (lf 2023663) (lf 2023663))) (node (node (lf 6936696433977169445004) (lf 927848737836482614) (lf 129749620293670) (lf 6936696433977169445004)) (node (lf 1564859) (lf 117655797940248) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 981897974504915022) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 111055640920072) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 972854491232010252) (lf 2483200005)) (node (lf 59926403964965) (lf 963849490866044944) (lf 891820483057057848) (lf 59926403964965)) (node (lf 15906463885) (lf 1135006070465789996) (lf 15906463885) (lf 15906463885)) (node (lf 16309182643) (lf 14965588004) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 900827137522073616) (lf 7231970434992514236436) (lf 13892722831)) (node (lf 33538930286613) (lf 9297996761853464100880) (lf 9003002008747719229510) (lf 33538930286613)) (node (lf 64327672045637) (lf 95665565368366) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329366109) (lf 118760074313784) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759301653) (lf 102265520603180) (lf 118753161838628) (lf 31337759301653)) (node (lf 9224227824150620029082) (lf 864790088797028376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 864793390553235514) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969217) (lf 846753699786227720) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319055) (lf 963877535123947578) (lf 1098997064119549990) (lf 1319055)) (node (lf 614467) (lf 85769960390684) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 117655798153302) (lf 6912794663) (lf 6912794663)) (node (lf 3457325) (lf 945863679390810120) (lf 3457325) (lf 3457325)))) (node (node (node (lf 108861718642823) (lf 3375473) (lf 7969939272735994298380) (lf 108861718642823)) (node (lf 11142328850567594852390) (lf 9297861653864642740240) (lf 990910671452045368) (lf 11142328850567594852390)) (node (lf 131405532717255) (lf 1135009369000722476) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434676557187076642734132) (lf 122610042732580) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3422740499) (lf 13086588952) (lf 7748542319452104507412) (lf 3422740499)) (node (lf 134153036538034) (lf 7896134284241535614992) (lf 9003074076237361938520) (lf 134153036538034)) (node (lf 119311441748119) (lf 7600923348458071916596) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719085) (lf 891820491177246788) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550643867) (lf 819750800632234030) (lf 990899676335603748) (lf 12550643867)) (node (lf 68723839311925) (lf 864793387331960856) (lf 68723839311925) (lf 68723839311925)) (node (lf 14832853149) (lf 900825484228100160) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 93461307228168) (lf 3211529) (lf 3211529))) (node (node (lf 270365) (lf 1135012670153392192) (lf 7305757423382114566186) (lf 270365)) (node (lf 56630687948871) (lf 819740902141902876) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726059) (lf 108864469516296) (lf 15906726059) (lf 15906726059)) (node (lf 3211577) (lf 1098999263142838280) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13624270987) (lf 3506553) (lf 945837291111481364) (lf 13624270987)) (node (lf 32439284424723) (lf 6862972500923845558288) (lf 8117540273311982485564) (lf 32439284424723)) (node (lf 7583899665) (lf 113257214492716) (lf 7583899665) (lf 7583899665)) (node (lf 16577880279) (lf 120959097602086) (lf 16577880279) (lf 16577880279))) (node (node (lf 46730922074131) (lf 13087146008) (lf 103358119854116) (lf 46730922074131)) (node (lf 1107989974220161174) (lf 1134986279257047056) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901719) (lf 1135006070466052148) (lf 8120901719) (lf 8120901719)) (node (lf 1056891) (lf 1098987168514752575) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280076) (lf 107214061568046) (lf 1062970465587003428) (lf 85837127663781805736280076)) (node (lf 106115557138589) (lf 981894675969933336) (lf 106115557138589) (lf 106115557138589)) (node (lf 106994141370981130044981282) (lf 105561170247744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 93462246801416) (lf 3326229) (lf 3326229))) (node (node (lf 1400995) (lf 119857706909780) (lf 9002920928561263624234) (lf 1400995)) (node (lf 4899528773) (lf 900805694897848348) (lf 4899528773) (lf 4899528773)) (node (lf 13429788191944845590572) (lf 972882532268441612) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3547567) (lf 882782497342259212) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 990868890009763852) (lf 90119)) (node (lf 10773348927598900822020) (lf 13087146068) (lf 9003001993354556440618) (lf 10773348927598900822020)) (node (lf 5973286981) (lf 927827292662120476) (lf 5973286981) (lf 5973286981)) (node (lf 7584211023) (lf 105013292875796) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 3391869) (lf 81367618863124) (lf 1155085)) (node (lf 102816619602099) (lf 8043564121643404345360) (lf 9003074060844199149628) (lf 102816619602099)) (node (lf 102158438002440724053245970) (lf 8053751852) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1112522164304265398) (lf 860285396771553322) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 46732801155093) (lf 89620667007004) (lf 129749620146212) (lf 46732801155093)) (node (lf 35737953558553) (lf 900805692213133336) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901717) (lf 1135006070466281524) (lf 8120901717) (lf 8120901717)) (node (lf 974959) (lf 1004423676739420234) (lf 974959) (lf 974959))) (node (node (lf 103914386186381) (lf 837768497676632116) (lf 882798990016725030) (lf 103914386186381)) (node (lf 1135012671898730676) (lf 963883575726948376) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1876131) (lf 981894675970031688) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 945849385739436040) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3424597) (lf 7748398199865981878284) (lf 1335443)) (node (lf 102816082649227) (lf 138549404860536) (lf 8707836078174203740210) (lf 102816082649227)) (node (lf 13893197963) (lf 95663149137964) (lf 13893197963) (lf 13893197963)) (node (lf 7986896947) (lf 945860935041040404) (lf 7986896947) (lf 7986896947))) (node (node (lf 702640716170477700) (lf 107212047581200) (lf 7969795161945964691476) (lf 702640716170477700)) (node (lf 33538930286643) (lf 7084369458605781860368) (lf 8707836088069808390212) (lf 33538930286643)) (node (lf 64327672045651) (lf 9297978763947629002798) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599003) (lf 972882534818578482) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910035) (lf 89620667564060) (lf 891810587452260388) (lf 1677910035)) (node (lf 94902964506261946789871642) (lf 138546786959384) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 67626072694811) (lf 927841586313281590) (lf 67626072694811) (lf 67626072694811)) (node (lf 1827007) (lf 1098997069152944216) (lf 1827007) (lf 1827007))) (node (node (lf 8117414157133615890572) (lf 100066497855542) (lf 1062952873400696870) (lf 8117414157133615890572)) (node (lf 11806208975238779568160) (lf 138546787581976) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564517) (lf 981897975981359182) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 134148203675656) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 8117414146134136815628) (lf 13221666949)) (node (lf 59927477723173) (lf 702640709660016656) (lf 1062957271447273528) (lf 59927477723173)) (node (lf 129757137682628) (lf 100061195714604) (lf 129757137682628) (lf 129757137682628)) (node (lf 68727597867093) (lf 12818251812) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892968591) (lf 981874338628845584) (lf 8117414150532183326740) (lf 13892968591)) (node (lf 33538661720085) (lf 8043645186436697161744) (lf 8117540281008563880010) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 6863008549512073887796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792889672658419772) (lf 134153237332024) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 48932092846101) (lf 117658683621420) (lf 891816085010481188) (lf 48932092846101)) (node (lf 35738222026797) (lf 98963563118616) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389369947) (lf 9298059835337991585850) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 81366276538376) (lf 3187075) (lf 3187075))) (node (node (lf 1564827) (lf 102265521111098) (lf 7453286339975785627690) (lf 1564827)) (node (lf 1728707) (lf 783712104586002460) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 105013292728328) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 945864778902454280) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205143287027277828) (lf 3506545) (lf 8707854071681992327180) (lf 9740205143287027277828)) (node (lf 16040452239) (lf 864770297587662864) (lf 1099008059235991608) (lf 16040452239)) (node (lf 999912930287337614) (lf 105560632983596) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 138554908754100) (lf 134153237332004) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 12013707411) (lf 102265520603160) (lf 8707809040083765051412) (lf 12013707411)) (node (lf 31339772796967) (lf 981863889644453904) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 7600959377255090946100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224522429) (lf 1004421477313478724) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698111115) (lf 927837191689322542) (lf 1062958370958917668) (lf 14698111115)) (node (lf 68723570810925) (lf 900825483422728216) (lf 68723570810925) (lf 68723570810925)) (node (lf 1827031) (lf 9298059838636526469184) (lf 1827031) (lf 1827031)) (node (lf 3195149) (lf 108856349065224) (lf 3195149) (lf 3195149))) (node (node (lf 270353) (lf 109964249923656) (lf 8707709972986590625834) (lf 270353)) (node (lf 118211393167559) (lf 837755300114546716) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772246187) (lf 129755190755336) (lf 15772246187) (lf 15772246187)) (node (lf 3473723) (lf 6936642381429482881036) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 76969572352012) (lf 77978150488493595035746308)) (node (lf 56628003266567) (lf 981902379597906006) (lf 972875381952938034) (lf 56628003266567)) (node (lf 119310502125765) (lf 1134992876326518812) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943823) (lf 860285395295158292) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887580933094851559428) (lf 3539325) (lf 1098959680723795988) (lf 9887580933094851559428)) (node (lf 133603213615283) (lf 6715425569931664982032) (lf 8707755023276515573828) (lf 133603213615283)) (node (lf 133605092909203) (lf 119854284357676) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259515448) (lf 1004413778987139114) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 83418980840614172431630340) (lf 810737553593761820) (lf 846770192460890148) (lf 83418980840614172431630340)) (node (lf 66524816023605) (lf 85769960259608) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901705) (lf 837769594302578742) (lf 8120901705) (lf 8120901705)) (node (lf 2105583) (lf 972892981051457618) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682645) (lf 981883685752750132) (lf 1062942977795899430) (lf 121506840682645)) (node (lf 1135012671898681500) (lf 1135020364117164056) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1892515) (lf 963880278936961096) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 846774590507466760) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3424599) (lf 9002776796880513089548) (lf 872488965)) (node (lf 837765199679471754) (lf 810727101253746704) (lf 882808885621522488) (lf 837765199679471754)) (node (lf 129206509461643) (lf 864790088797028396) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846332147) (lf 990896931314827284) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 810737552788455440) (lf 891794094777892884) (lf 5301739535)) (node (lf 33538661834789) (lf 8043600150440423374864) (lf 9003074065242245660740) (lf 33538661834789)) (node (lf 64327135158293) (lf 864786791604420654) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846250203) (lf 1098983324385181746) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 1135014318951071772) (lf 1062947375842476068) (lf 5838921751)) (node (lf 103916399648923) (lf 900815587817930776) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388745191309338) (lf 100063611879478) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8658067569) (lf 1098999268176199772) (lf 8658067569) (lf 8658067569))) (node (node (lf 221207) (lf 864793393975787578) (lf 1062957271447273510) (lf 221207)) (node (lf 11806492703664705568800) (lf 864776894657429532) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876165) (lf 117655261069396) (lf 1876165) (lf 1876165)) (node (lf 3309863) (lf 945859281344233480) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 7748515293456293724172) (lf 2617319431)) (node (lf 11068532865973856059428) (lf 7084252365015470014480) (lf 1098987168514752568) (lf 11068532865973856059428)) (node (lf 1062970471896088716) (lf 864793387331960876) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727329300533) (lf 107764957872164) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10035172900632860393480) (lf 89619862323216) (lf 7748515297854340235284) (lf 10035172900632860393480)) (node (lf 93089501971846011145191444) (lf 7600959357463881646096) (lf 8117540285406610391122) (lf 93089501971846011145191444)) (node (lf 48934106587159) (lf 819754095744565300) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852675792886373586534460) (lf 945860937725395004) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959660571) (lf 10939662380) (lf 990895278289027108) (lf 3959660571)) (node (lf 33539064504349) (lf 900819985864507416) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605853) (lf 102262098264122) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260675) (lf 882786895388639240) (lf 3260675) (lf 3260675))) (node (node (lf 1826967) (lf 927848738507571264) (lf 891806189405798442) (lf 1826967)) (node (lf 11953940559313576148996) (lf 7379508363183486566428) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925227) (lf 105014769303560) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 972892974139195400) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2885804043) (lf 3277173) (lf 765693303332306964) (lf 2885804043)) (node (lf 1433745) (lf 963849490866208784) (lf 8117450201319434911804) (lf 1433745)) (node (lf 647241) (lf 109956800512044) (lf 647241) (lf 647241)) (node (lf 2023543) (lf 12818251814) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 109964249595928) (lf 9002983966861419020308) (lf 12013756563)) (node (lf 30239992635415) (lf 963849492611383312) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 8043708256622689763380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104127525053) (lf 1098986069003108415) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537050976269) (lf 963865988708352046) (lf 972892974139195428) (lf 33537050976269)) (node (lf 95509714830349899516968988) (lf 981890277923356696) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 843877) (lf 9298086860234290741312) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 120952453365768) (lf 3326221) (lf 3326221))) (node (node (lf 12953329809) (lf 963883583041880142) (lf 8117450191423830261802) (lf 12953329809)) (node (lf 118210990497927) (lf 7600923335263932383260) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129722712109) (lf 122604942032908) (lf 62129722712109) (lf 62129722712109)) (node (lf 3350935) (lf 8707529812508821061644) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 972854491231862796) (lf 1335429)) (node (lf 10847144912192639614982) (lf 119859854573658) (lf 8117414167024857743410) (lf 10847144912192639614982)) (node (lf 118760746303684) (lf 85769960947740) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040714415) (lf 860290892853379092) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887652997286160605188) (lf 3441023) (lf 7231889370199221420052) (lf 9887652997286160605188)) (node (lf 133602945163411) (lf 7600869285471334072336) (lf 8117477227315245695044) (lf 133602945163411)) (node (lf 1089988771729391762) (lf 138546787581996) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872528070710125068344) (lf 1004423674591936554) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 99516339626117) (lf 878304192388087836) (lf 945849385739436068) (lf 99516339626117)) (node (lf 11511308769138242404404) (lf 102258474057752) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 14564376776) (lf 864791189650931766) (lf 14564376776) (lf 14564376776)) (node (lf 2056431) (lf 1062972121699680338) (lf 2056431) (lf 2056431))) (node (node (lf 121506572181645) (lf 864791194952532022) (lf 107756703383590) (lf 121506572181645)) (node (lf 516151) (lf 8053751832) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 1135017065582559304) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 103358120001544) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 846753699786588172) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 900799095143333904) (lf 990895278289027128) (lf 8633913991695749628042)) (node (lf 13624713357) (lf 981883680853491756) (lf 13624713357) (lf 13624713357)) (node (lf 16577880243) (lf 1098983322371915796) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 878304191582781456) (lf 990873288056438804) (lf 9731956875)) (node (lf 64324987412517) (lf 7379535378184181071888) (lf 9002956972751445442630) (lf 64324987412517)) (node (lf 64327403610181) (lf 963865983540953134) (lf 64327403610181) (lf 64327403610181)) (node (lf 2072701) (lf 107764957872184) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 100066497314860) (lf 108856349229092) (lf 14429642887)) (node (lf 102816351084699) (lf 95665565057048) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 7600923351756606799930) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056889) (lf 76968229961736) (lf 1056889) (lf 1056889))) (node (node (lf 10551816850932691550222) (lf 927848738104918074) (lf 972892974139195430) (lf 10551816850932691550222)) (node (lf 1153027620231151776) (lf 963856087935975452) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892455) (lf 1135026961187029076) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 1098981670956531720) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 9002893890470824935436) (lf 4765048839)) (node (lf 25841409253391) (lf 8043483056850111528976) (lf 972892974139195448) (lf 25841409253391)) (node (lf 7449731147) (lf 981886979388424236) (lf 7449731147) (lf 7449731147)) (node (lf 112434676557187077582258228) (lf 115461539381284) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1204243) (lf 89620666875928) (lf 9002893894868871446548) (lf 1204243)) (node (lf 134702322573461) (lf 900799098364952592) (lf 9003074072938827055186) (lf 134702322573461)) (node (lf 12618104419557713690646) (lf 837768494254080052) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 139105067180253) (lf 1062954528037240892) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6107389979) (lf 138549404860460) (lf 909834881834975268) (lf 6107389979)) (node (lf 68723570860061) (lf 100063074762776) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 1135009369001164858) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326211) (lf 1062930883167813640) (lf 3326211) (lf 3326211))) (node (node (lf 2214830105) (lf 107215269527616) (lf 1062942977796014122) (lf 2214830105)) (node (lf 13490495621) (lf 6863008536317934354460) (lf 13490495621) (lf 13490495621)) (node (lf 16040960235) (lf 105015977410568) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 1062968266563715080) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11476770955) (lf 3375481) (lf 882786895388770324) (lf 11476770955)) (node (lf 32439284441139) (lf 1134986279256424464) (lf 7969939299124273365052) (lf 32439284441139)) (node (lf 7583948817) (lf 113255335444524) (lf 7583948817) (lf 7583948817)) (node (lf 8121147447) (lf 111063492804646) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 117658683621400) (lf 93461307244580) (lf 1220629)) (node (lf 135801968418967) (lf 9298140877041540218896) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426882133) (lf 981883680853753908) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445872513899808129212) (lf 972886383981690950) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85835946946058649289785356) (lf 95665028186147) (lf 990910671452045348) (lf 85835946946058649289785356)) (node (lf 103916399665309) (lf 927851479636181016) (lf 103916399665309) (lf 103916399665309)) (node (lf 876647) (lf 1135012667535818816) (lf 876647) (lf 876647)) (node (lf 3195157) (lf 103358119854088) (lf 3195157) (lf 3195157))) (node (node (lf 319523) (lf 113262784872526) (lf 8707755008982864412714) (lf 319523)) (node (lf 8486466154191170060422) (lf 9298023790048298139676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792429613) (lf 860290892316508172) (lf 68726792429613) (lf 68726792429613)) (node (lf 3473729) (lf 801717702841630732) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3227987) (lf 6936741460621285212172) (lf 1335431)) (node (lf 58827831894059) (lf 10939727984) (lf 9002893911361545863218) (lf 58827831894059)) (node (lf 12175328519691862294538) (lf 819750793317302316) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200723052) (lf 891817739512496148) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 86321394720901) (lf 102265520676922) (lf 8707628896098669903892) (lf 86321394720901)) (node (lf 8929043885775664726162) (lf 810727105280507920) (lf 8117513256112264724548) (lf 8929043885775664726162)) (node (lf 48933972369477) (lf 819750795330633774) (lf 48933972369477) (lf 48933972369477)) (node (lf 8255332443) (lf 122607492333618) (lf 8255332443) (lf 8255332443))) (node (node (lf 98966046916740) (lf 107212853379100) (lf 1098971775351734308) (lf 98966046916740)) (node (lf 33539064487979) (lf 5637505048) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777864) (lf 9298023804341949300790) (lf 1777864) (lf 1777864)) (node (lf 2023647) (lf 1004423677678944344) (lf 2023647) (lf 2023647))) (node (node (lf 8117288054694580748428) (lf 107214598209590) (lf 134148203675686) (lf 8117288054694580748428)) (node (lf 1564855) (lf 1135024762163740696) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 113257214541902) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 115454224302088) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 1062926485121597452) (lf 4630683653)) (node (lf 33538124898317) (lf 981863889643962384) (lf 909834881834975288) (lf 33538124898317)) (node (lf 15906611397) (lf 837769590141796396) (lf 15906611397) (lf 15906611397)) (node (lf 9224480056519836713138) (lf 105014769303588) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 927831143100301328) (lf 7305757411287486660628) (lf 11745222795)) (node (lf 64325524332597) (lf 7379562399781945344016) (lf 9003074066341757288518) (lf 64325524332597)) (node (lf 51132995510293) (lf 1135002771931168814) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366077) (lf 122610042732600) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31337759301641) (lf 105564055535660) (lf 120952453529636) (lf 31337759301641)) (node (lf 9224227824150619963546) (lf 900818886352863256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 864793391090106426) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056833) (lf 882782497342062600) (lf 1056833) (lf 1056833))) (node (node (lf 1564833) (lf 981886984287633466) (lf 1099008059235991590) (lf 1564833)) (node (lf 680003) (lf 1134992876326191132) (lf 680003) (lf 680003)) (node (lf 1958119) (lf 119854821408858) (lf 1958119) (lf 1958119)) (node (lf 3359023) (lf 972885277557686280) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 9002956940865608237068) (lf 9739988966106397196292)) (node (lf 11142328850567594852366) (lf 783705503087034384) (lf 1062968266563715128) (lf 11142328850567594852366)) (node (lf 113813078204559) (lf 900825483422728236) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664576181) (lf 120959097602084) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3422773267) (lf 95668450738200) (lf 7969903248337021779988) (lf 3422773267)) (node (lf 134152566751380) (lf 8043708236831480463376) (lf 9003074078436385194076) (lf 134152566751380)) (node (lf 119311441649815) (lf 864790090139303988) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719069) (lf 909834889686761540) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698127515) (lf 878301994572759086) (lf 1062957271447273508) (lf 14698127515)) (node (lf 35738221912093) (lf 900822184887795736) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103053766813) (lf 7896107289032050409536) (lf 139103053766813) (lf 139103053766813)) (node (lf 3227913) (lf 97859890610184) (lf 3227913) (lf 3227913))) (node (node (lf 2214797329) (lf 927851487487967304) (lf 7453331375972059414570) (lf 2214797329)) (node (lf 47834057990151) (lf 7084387479601361141788) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 115461539381256) (lf 16040943819) (lf 16040943819)) (node (lf 3277113) (lf 1099008059235991560) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11476885643) (lf 3539321) (lf 972858889278357524) (lf 11476885643)) (node (lf 92484965266054652776169490) (lf 7084333429808762830864) (lf 8707836083671761879100) (lf 92484965266054652776169490)) (node (lf 925713) (lf 113257751363628) (lf 925713) (lf 925713)) (node (lf 16577880247) (lf 122610311200806) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190509587) (lf 10939727896) (lf 107756703236132) (lf 46731190509587)) (node (lf 135252682399894) (lf 85764859985944) (lf 135252682399894) (lf 135252682399894)) (node (lf 5973401625) (lf 963869283820683316) (lf 5973401625) (lf 5973401625)) (node (lf 1056887) (lf 1099000917913403462) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663780156267462668) (lf 95668451344430) (lf 1098999263142838308) (lf 85837127663780156267462668)) (node (lf 139101174472885) (lf 109958679560216) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892581) (lf 1135012667536048192) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 846770192460890120) (lf 3375385) (lf 3375385))) (node (node (lf 1466531) (lf 119859854393428) (lf 8707809052178392956970) (lf 1466531)) (node (lf 40136939708425) (lf 900805695434719260) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980484331) (lf 1004421473555382284) (lf 16980484331) (lf 16980484331)) (node (lf 3178821) (lf 891789696731217932) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p37356 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x500632c93ff87a2201c43853fd84c601ec11953fb818602fc01543d187720f429fcc73f0ad94fde2398c7ea7eb1cfc2848553020a4f649b393eaa7e74fcc25084bb096e433a9f9d3f3095e12ac86853f3a1c6130c94e53f18d4e157c37a4497878e125a846d3f1235a130c84653f1897612dc84553ef86be4fb62a993cca7d7076c1a4814f02f54f8e257929e905b1cdc9f18483106a20dc4498889107e20b49c493e9835613529f3c7370a0e154c9ec81dd109605ec3c8c7fd0f214f960bd824b02f14f360f493cca7c7055c35084830a594f86354833aa76b4ed48ac9077095245729efc1dd0aa64f7639b93890d1a4f6e421887990f621e29ecc1dd0aa615b29ebd0d72552128c95153d5a1e64ab425692d4a7a71c3438a86f0892f18f424b4c5b98b62fd45f4834717794f462b3868107da13b29e7d0cb24f612b4939449781e6125a9e6c73f0ada4d7497b53cb82a2120c29553bb878a179c2cd4c5ba77631a41a48c5aa793010c98b433d873a0cf29e3c0e909314f169e284a5093a456a9e2d16f096245629e0d3c11cc14f0e2b38518a783396424e8e5ca77f15942b38492850707ec14153bd894612b47df53bb86a60d7c69f53b9878e03a424b53b78d520cf27e8d3b71fa2128c7ea53b7896a12a47e753b5a76a41f42529080a76b12fc2569170a7671d041db53b1878e125a3b0c83d0ec14a46948845525354ebe2dd862705e215f410b875910a54eb60f5837b0ac24ea219fc39d067d4eae1ce86a9067d4ea60ae81a2a74f179c0418234a74b1cb432486c8a7471854308859a879b0ee41e653a183f201ac11147b384861eca9cfd39f029205147f2539fa07a050c7f6539d8ba607e4035937f044620843b24cd19efa424c0a291d296732d6459c939d19920c4c668539d860e0c2c6714b3996b22d2459c830916794e6e39786c8a73300ec9c95397873a18bc319833aa72b07e40388222a72716841e947b38b42174c1dc81f900d600ec11187b307a5201e41e88068ef720f43bd53918b621bac332538f8dda199a3bec7ef0ef94e3638b871907ce11929c5c10902f54e26283856ca70f1d0437b53858c120e64056825e90bf221c444885e875b1cc41c981e906c20eb29c1c73307554e061dc85a1079d4dfe035934aa6fb167c35f85fca6f70f0c2b4856707f14de60a4814521591f1e44087c6a6ef02f406a5375a6ea169c2d192aea6eb457c2cf9160a6e703cc24d42f3872e0bca400c75d10014d6e1c9935aa6e300d41e7536f8786016406383f8852f00ac97e829705f94db62b392ff005605640ea536b8fe21efe44987bea6d306fc0e880d4a6cf21043c4c8890f114d9635286a30b354d8e2ef8618a6c31a9c2af86f6a6bf054429744698ad2031c234535d8ff2211e4248846a6b707a41d7535980861bec01553578d42055c19441a78c7a03cc14f41a5834a06e40d353458afa4d142fe43e58b7a015c1f25355840a4d4e030932b8f421d76441875c8eab1d54995532d8592091c10447558f4e1d5440385af24860ee489e80410b3a4cb299bc0e726a14cae2d79243227a01040fa85ad24c216ac92f859d0b0e16041028207047a4cac99b53518086065408c534f90ae1e8a9a6c6bd0bf94d2e0179349819a02429a3c6ef07154d1642a888110994d0e0fa8039049208229a0c1f5059208e4104533f8ba6090c2fd533d814e060c0c581d4a677200c42bc87510ad4cde12382b7266e474a99cc2c9265f1afc32d47b3a65e1eca99bc235246a0cb4907532da65a0f3a99ac8070eaa4cce3d382048ea31d44437865aa6631a1409c82fc9027204c997c8810ffd4cb62048fa0a65708f412491d300ee40f2994c19702354c9e2d2803f09860f4a992c4af01b60442991c5a7059a0822990c685027213aa98fc1dd036e15b43c98893107d4c763d2877990b61de298dc785109221f298cc7d3112621da091c6a70a790476091801502394c5e03b80a6a62b1bec08c53138ba217f21ecc3c1082a0f62988c6b106754c3e08c80210df6034c05346fb81ca038c0ea44698c2e11a237cc6f90e161bea979c1ff05ae4bca3d8c56908d11d663ac87b0a61b1ebc407c83d101d202e44088128e8f1d1c405530b8ba6174488a482191021eca40ac02102411d2e3a58814901b1d4441047cb8ea21f2a3a5c74b10194c2640b8875103d4c1e1e083d8a60b17f4981c813110221523dac0e702411eb63d688830f691eae44087aa8f931f243dbc8750f6d4c0607481208ee721943b952ff826604dc01552fd826a04c401552fb8d4e057c29e41b5836a06c434e832b0d964be63f0889311094bde1c983ac8cdb022c06746678cda160c3334b5996b24bdc188830516994bde5ac8d1d06062dca5acc30f06020c345ac4d3b8a12141c2798b9c98af34ec1ac834518ae151462a4d3ba5ee34ec1a6854518c934ee2a28d3aa5ef318c97ac34d1a714bce0738633053d4bc60dd81c303454bbe388870f07860f1423652eb837a07140d152e7897a129492d420583ea0812972d2e725ca4bac8a982a924354b9e97382bf054e0aec89852ed8e261c2c0ae833ca5d70ab41619122a5cb4b9c97252e981ce00ac2cb82a0a5cf4b9c15982c922414b9e8a182af24294b96899920b056e48ea971c04302414b8697092e3005e00cc7f052e3a5c23d1c01c8f34a5c300c401b803d1e6d) (ReplayFast.packedGroup 6 0x2d26041823295432a846828b49014607ac2398ce299e74e4c2b64ce3a6ee33ca61dc35f29012f4e3c187f504bd2d2667d8bd3288a338c5a493ef187552362f387b0a917171c1fb542f8d4e50baa44c3eb08cd521e2c085910cd1510e119822f0bce510aa42c5ad0cd1520e0828178906f20dc4205481a5ee05f4a3fc78f0ff14db6a2483d08253027c9b641278252049c14187cb0e9d51f60ac815b005551ee0af81a2a7e34fc40d08631277151e60ae93aaa8ef16d433454758e1a1c5437b54738bfa1dbc42c54718cfa1ca2a37c6370e5151b63068222a8d707b49d454698d620cfaa33c14f069205f2a1cc3632871182e1ab860aa8cb1c7413554638246069c9db5461829e1a74195545f8bba08c2a2ec73328b74bdc365886f0fe5516610d832aa8af505c3fb945590c6187aa29c76f0f395146353944f82be50baa26c1eb01464ddaa25c20728931ea44045447a5fa0bfaa22c27115432a8423f8d04a5d31acc2a046798cf604bc26b460b8d3a053c1ca85550e62077441f88410fc21e24437832b065205ec0be86cb0d924ba403585d30c4a03642fd885510421f1c4268221050619e4305884e85331ab40b0829906811e2e3c587830295510e0b4853ea8831e243ca488f8f22223aa1fc1570d420caaa1ed0290492480aa0ac7bf0fc25054111543b884614eaa1cc73325ed50de0af853ea86b071406a543382a2153c297c69b0a5d50c63f7888ca85f108c29f4b498a122d22a16c5a3285709249a19429a69e17f2a13c42308d14f7e42e87bf0fc24f7c11141b58d3a1b2c0da88850f7e088aa12c423284705a4359853ea8430f9c233541f820a05eaa0ec3e708d6506e38e84eca833076ca0bc73d25ed5056382832aa8271cfc97b5411a6ce05f2a07c01b046950360a7817ca8171a9c29f54098ff621a23c0c7890f0150063c287f8a7bf06c419553dd8c1a09829ebc69b0a594ebe4378890a73b15b4365939390de21029c4c0a3033d4e0e228844b0846158a9bfc84f107d1e6e3a9879aa6e306dc42953558b4a50022bec85b0af94d3620884eca6830f9c276533d8e624ce62aa856ca64703cc31e82a0849f1eec127530f8022007409052e98d92167c365489b80864c3a44cc04326790a5e1cf8296905b19d441648978a0e4f7244ac1f7275d224e01993549113141c9ef4887a7e64f5a441c737271122062d3933890f7167c9a6466d83b219b243ac1ff25d12196121939c87270e4c9c1484987724e4a41ec3b926e120e6121937e8ffb00f499143af8b4e4d0213fc1fb04fd08060fa820084bf0e4c1d742238732097a0fcc1f9044508960fc8224844307e41104421877a108217ac39705e9085e0fb8216842b07dc10a421383ee084a130c39904c1096e1cc825a883b0ef420e425d87320972103c1f5040d080e0fa8202841307d4104428583f60a12140c1fb05010eae1c983aa87530e4c1d443a787260e9a1e7c3b9079d0f2e1dc83ca87a70ee41e94487877e121a1f0c3bb07c10f8e1dd83e289170efc24547978ffa1e5a3fdc7fd0ff51fae3fe87ea8fb71ff43ed41b7909206da414c84910511e3e424878e9037212440d47ef909220e23c2c8490f09003e3f7800e8f531fbc3d4476f8fde1dba3b1c7ef0ec51f363f787cc8ea720f43a9476d907a1db2431c86510c51f0e43287c28f7b21943de482790f6209a3e8c87b0fa120be43d882e90df22244434837911220da412c88910491f8e44487e28f9f22243e747bb91121eea427c893109d1d5e4498756906b224c41a482b912620aa3f0c8930fc11f4e44987d290b7216c43747ed90b61fb23efc85b0fbd20ee43a883a902f21d440b476990ea1da23eec8830fb92136440884c8e8b22043a2481d91022072384c89b0e11224644a870890a722643844851912e1c22427c8910e1115f6427857c909b21342be479d90a615f23cdc8510af906de3cd81b68f331e640db47978f3a06da3c9c797036d1d5e3c981b6801f1d5c00747538ea6003a3a7c74f001d1d363a6800e8e931d2400747458e8a003a996c1f50b3e4cb2193c395064d0ca61ca832886570e54195441f877a107a244c3bf09114ff60fe93fca7f307a49fc53e1873a4f82091c56502454ece1cd93b2a77707f49dd53b7873a4eda9d6c0a327594f1e1e393c6a6b71cfc9ad53958baa4e529b9c63d26e54c9e1dc9326a687168c9a15357872a4d5a1f2c3bb07c9501e2d783d8a6230e7498852fb8abe4bea135c3a104d511b62b4846c845f07f4117423383fa08ca118c1fd046114e62b2853888630f1421844678ad2119a232c56908c911ae2b4846a85f70e7c17d42ff873e0bfa249c3c709250d061ce834086770e7419d4339873a0ce211ac1fd04690a6e0ff829a853f07fc14f449b878e126a24ac3c709290fde1e183f689df159c27744ed8ace13b2275c56709d50be61cf82f885fb0e7c17e42a383fe0a8a14ec1ff05390a860ff82a0846f07f411b43f987860fe21fac3c307e90fc61e183f087e70f0c1f94499878e1262273c56709cd13a62b384e8876f0e6c1db45418aca150229ec5650a7914ee2b2853a8a7f159429f53bf878e4efa9d3c1fd274d4c862b39320834f07fc0d35331873e4cc2a02c5ad0cc9500e0cc811ca363052c421878390f61e0a3cac795036d4236846908f237a12e48d84831909220c23ebc87b0fad)) (q (ReplayFast.packedGroup 6 0xf40a19512aa5b1644332552b8022007408f536da6da081aa92c0510286018aa61c80707a13a0e1ce839f1de255347524e8180ee08da73ec06b012139ee1ce83a11cf3179c04182369cef20c44294e758ef60442739c5d5083939c63cf82069cd71f4ca614af195e213fc5214e3ba6560812703c0b5036d37c65188309146937363a987a690f738eca968e711ce621ec7408443086a37c473b8dcd1be2381c71d952b054a08026e6ce0700da1e9c3b68091019a3732703ce3b2a4a08ec735487b9ce239cc71d952b054a21ec6f884371cee381c7369525047a39aa736c5a304124d3c9894e07aace39f47368e072a561af473a487baa9238ec2d195671cfa39b4703952b054a09249a187a310ae17f443d8e758d8655e2738ce3b008216a4ab38e7d1cda381ca9582a52b0e12c425284bd1cf639e474182d90c6239c4a9b95531cea08243d38807079e0ffc6e655879c7601042d4952b2b0b0a94ac1d44b07a555fe3d48206aaf339c416c8e82aacf55fc71d952b054a559c739843f086611047408e771be2168caa48039268601b4abbc79f0f4e1e8c405876d10ae107404884770bf5559eabf8e3b2a560a942d4804104121e9c40383cf08123732ab1c14900c539be03687a70eda0252736d5771cda3a0c2618e730982558c73e4e6daaee39b471d803d2a560a9473795671cfa12fc73995790f4e1dec2a9810aaacf55dc07b952b2ac639cc2568e792abe0b6c3769566ab0301c42ea841eaac756043d3876d2afe558aab0c06d269539beab08e6eab0355fc71d803d2a560a9410485a92af239caabfce3b073a0e6caa995251ce239ac11e823b1d0237c4abec6ef2af7066c1c555779cda38ec01e952b054a3734abb8e732af21e9c3bd810f028639baabcce3b007a54ac15295792a3638ec2d18e812a4a39ac11d84431be155e671d952b054a081aabbce3b007a54ac15285a92aee1e9c10355779c7616a401e9575900e0f4aab9c19b073a0e6cab8c6ed071555be1ab8c4eaadb1e9442d8654aad70e7c1d0839b2ad332741858b2caa4b38ecaab95512a49559e2d684ad1cf255963188662aac711042198df11cee01b49a58dcc9cdb036c06c8e792abe39b2ab0c1431b99557e1ce839f2abb03cc31e82a2a80f011ca03555b86162dd2aa4c5d32a9239aaaa2c2012a8a02423e4c003000a07e43e48284aaa738ec12382392aa555666be830b1a35555e1ce83a12a79555663483071899554e7408e6b2aa30e741d0945eaa9f06541c2554d8c660a72aa5c06b012955261ce83a10b9e174411b80831ced551e18f85d3274155163b487a2aa87065c97155418c621ba4335553f873a0e6c1c3553d80ee08baa9dc03d021e4c7698e8206aa730e841cd8272aa6f13649dc553589b2104ca99c5c307ed54c631580e1090d54be074811e9997332c59f830719b554b60198dccaa570e7c1cd8b391cdd54a610486592a4f216c3d255259d0209246f855238c624f1aa84c5032a1154861ca869d109d2b5656a847f08e62b3a56acad508ea360aa8fc48f09dd51be31d946eaa3b1a74365551b807a0802a8cc1bd0f6101f603e80730895545e05181eb0345545601985a70586544e031932b040d54460b486b30a79529e39894a6aa1f02dc05c802aaa1b053c34e8328a8c30dac10d9460aa1715540be5509825a19d426a55078fc62242a82c7a90f392c762398b1caa0716a41e8550181da00aa3edc7db109553fe97e802b05120bf29acc07703fa4d62a7ac67706161a3a6d5cdab08f211cc6c254bf83ba05442a49411a82215b25bdc1dd297d0bd6185812b0cee0bd2282d4f5172e14145c044fb89f62deaa7ec17302ea3fb26c8cd91192215245df4d918a8e15545dc44fb8a2213ea5cec13909dd2dee5ce8d910a262dea5cec4fd09fe2e0227dc50f09f62e72a7dc6750d2153e60ac819c81db03c407681d4961713f458554f78a2214246c554f58a1e141c5bc539b8d36152c9cd54f3873a05740ea54f182ba0cfaa77c1eb014602e406a54ed82be10a429f54eb838a0f6c22f84d3090214eaa74c5510a124f326d5cd9508de36aaa73c73b0bea1a6c2a386caa9cb07b49d9548d8466183ca464ae395c62be423a8daa95c711fc2398ae2a9c7185c063846aa99b533464954a3825e528aa70c347043650faa6fc469018e185c9d3826aa9bb0a94a5692e4a9b7011c08f54d98656535ea6992f6a9ab07a4a09c21b068e1a840ab94130656534e3f187f2a9a301dca6554cf83da0e049d954cd88fe29d2a65c5dd04654dae9b58222a8f30deca3c54c983d2504aa28c2b723b11ef62ad94508f73086c1a382510f721ef43df87f704461c0497b54c782ba4edaa62c6330cd1530e3f8825ea98310ac0b49443067d52563509494a97f053c35085490656525c0be54bd8b621992a5dc04f042d52e62f28234a96f040c0eb817aa96b1a6c365478b8f160602a59d49702f552c609882f8a95f09dc9ab54a98aa2078ca5454ad81ce0a6aa55c13909d952a628494a78ada4e4c36441b5843606d2a52c3c7078a14eaa4ac21b270a525419554a38cf60bca215c42b02ce14faa50c423293d1e063c08176a93f1c2c387949d8a7e526e0e287b0a933223c0be54978f1e1fa2a4ac7e30f81524e02180a6a923071429f548f812251163b788089a0b07ac9bb4cfb8e361bda671d2eb01a9) (q (ReplayFast.packedGroup 6 0x1dd2436c2d907111c9e438886d073a0e6c65c8e03097e1c9a65cc39d073606541c5487190da390c43d82e7073a0e7c1cd8e4b2aae38fc18f8d091a220d8461f486d90da390c43d82e7073a0e7c1cd88711c96371c16d8cb91cae343c68e84a50692397c0cb8bdc9b8f0a9c43d82e7073a0e7c1cd8cc9998e33241a38c2a9973392c721839d073e0b6c16e8d0f1b8e0c7cada8e3e90e321c472b8e53054a0e0c74082d919713a0616f8e758086399e074811a9ca721c472b839d0736394c72f819b0709394e25f8e030086394a438c4ab094a399c3768e5e90db390c43d82e7073a0e6c4368871054a0a9c15682ab1c96399c70181950712371c3768e57094a397a438ce4310f60b9c43883132ad60e7c1cd839d1a12555c620821b1c7d21c665c804310da390c43d82e710e2399c25584bd1cae397c074932897af0e741cd838a90e3371c72b84a51cbe065c438866705b2392c5eb831f1c7e3a04731c5811b9716443314bd7873a0e7c1cd8d091a220d8c5eb4871873a0e7c3768e4b2aae21c471f4bc9873a0e7c1cd8cc719920d245e44dc78086398c38d8713038e03a431884991b8e397c29f8e7b1c7e372c37b82d91ca706549804dcb873a0e7c33382d91c961b0c18f8d109b8f18c407484990ab635362d686629973390c43d82e7073a0e7c70184ad098612fc72b8e671cbe18c465c86ed1c960b6c6638669063e16047408e3e99730e741cd86672af60b6a436ce4310da32e4ac38e029973390c1ce839b008632e473384ab097a395c72f819726024d1c16e4cb990f60b9c65c8e57094a353265cc5b12b6a38fc1ce839f0c62198c3758e4b10e30c7c5a5486dab6a38fc43d82e7073a0e7c1cd83132ad6342410d8c408eeb390c43d82e7073e0e6c3ba8d17062634ba3bac87b05ce0e7c5a945758af20a0a0b9c39d073e557c6e385751c9e37b472b8173054a1dd473382d70c660b5470182a31e3212b400a802110da029c43d80cb2b86372a436c86d037e071c22281a090db380c72595571c7e398c2e98241007e0e741cd83d31012200c3be8857022217f41b183571a711dd66e38e4f0aea37b40b9886d2b1a380c01f839d073e0a8c06b955f1cae12ac31182a50eea196499388090efa043cae58e468eeb1dd4438486daabe395c25586230b223a0471f886d1cc632e4222843d1cbe394c03885d50a461224984841e997321b4731955f1cae12ac31182a5000a566c70182d31c9632e4402885b0cb61b046a6c4451cbd32e672b84ab07a521b62c88e811c7e174caaf8e570956188c1528cb91c060b4c72586bf0482196c436885726f932e6aaf8e570956188c152877510e2196c35b839d07361afc35e8e4b0e4f55ec72f4173aabe0e741cf83a107360a6ca56829d01ae00842c88633046e38fc0b983871cae393c70184ad0e360e74393871307420e6c1c2819b25f6397c378843d1ca6148c6a68cb90436320a3bac807264d05ce7338e571c9e380c0df81c71c960b2c73a87751cc6111472f81a10d8205cc5ea4e758e361c4c37984450de91dd6261803f073a0e6c16586bf265e33646728871069239d22cec7ab042915d66e385750b4a393a2bacdc72abe0e741cf8e4f1cce18cc151829d05ae035c72b8e03095a00fc2d0859d0aea21ec0fb839d073e18cc14e82a505aa392c6f68e632b6a38fc75d8775087a394c0388745009e372a75dc11102e6559c72f4dc7aabe09d46e3859d0b52169c2d18df91dc23a0c7788eed054a0b5416b86332b6a3adc7658e1b1d1a00f478c82392a361e9c3bd8ebb0952559c7744ebb821e050c6ed4dc79b8e54e26efc5d30bf5371eade95bb2abe377c71395c72abe389c1ce839f0c660a7416a8e172b8a16b4065887b094a38bc33186e91c66091c6e3804f0812224a6efc87b1d76032cade80412abe0b0410387a70ec25704ae684ad1bbd573602082c12b053c6606b8f18ab970e7c1cd95c986160c4c68b4ebbab7a56ec065955f1c2621ec75d8dd3095a570aae3ce3709565716065887b1b8e570e02784092b2956f6add8e1b2a72032c13a95bd007a21ec75b82070f4e1d846ed95c1809e050c02f55bd854a0b34741532f895e188c99755bbaabe0e741cf92f32b1a52b43108591054a0b4cadd8df91dc23bc475b8ecb1d020efc746823904061e7c3d387a50ec2216c6ed80332a7221ec02787ab073a0e7c065805f2b7a57041838313187e0d2c32a55c190f607dc1ce839f0736310462795bf841a087c42655bd90f60e841cd8213060e3082abfd57f10e555d6aba87a696570c241898b2a9d030e741d08e809bd310246f455bb80820e7c1ce94ad054a56342c1858b040e1e9c40383cf07f61732adcc04f00c556de2558ebaab6b0e741d085dd1d0156ce1248204a69f4d3c2fd55b19bf208ec74655af8f2e20cca8455ad80660812ad5c76d26951d2e3a5841cab53004498355a7a656546aad2c63127610f662d683d8ab471b0c73655a1840e51241e7559f9a260c2c6b24f1981b60e741cf955f054618cc78c559d87fe5532acdc0d901b6390caaf8e56ab3301ac0368e8d1cf63b7aacbc2c3040d565601a83d110020182ac9c30b06263102ac8c1990715563e17182dd2b1b0e741cf958b81ce0a8aac4d31b0295561e25684c3097e395c7338e5f0c6255e62d895678dd2198aaa9c85b0cb155360288062aa93) (ReplayFast.packedGroup 6 0x1d8c40856099b3a15446d455138066013ca894b4589fa144c5a256078aca15a403c8430ac0b01149835603861a052ca0083aa9e133c242918f16abef57dc60c56018042004c08d55ff847e05d404a47918f221c22afec64d1b7557ee0278892abf320243b78e7cabef15246e055f58b621bacabe55f388aa5762af8c7c7050156f60cc85652b7955062b29540abdf177411a55ed83d21cfc12f935d27f136d6af68db4abd757acaf6c549181912162b3851687bf12141ef87448e9f0ef4af080e10e9d57ae2b28db4abd3039c15055e78bba180aaf2cd9d08ea2b9aaf1c039040957862918dc6abbf18cc07382d7054138de2d48e36abbb552ca228848abb71a3443c8850abb3015c2de83e29b4b144c6d2480d9b4611cc6dd474f901a1d3a9bdc5670aca12549df801d0b164deaaebc1e30e6e15b4aead3db0d29574e2e8881f101a205c402841f00062122ae8c75b0ebe1d1c42b83e30ade17f2ae7c751100957362398db28937164424d55cb8aca303c2a48db6ab8f15942b495c58106179c21855c38c660a82adec6ed0ac556ee00d80a6ab6b2e142398b94ab370cb41c34b938aca2e4aac3c5670aca4dcaac2c32d0709560e073811e97272e4c2a48b08aafb18cc335546d816a51b29b5c0b50c1a4daa3cdc0db0c461e6aabdc7690ebd222633b8888a95f1a84a8394aeaaef1cf41d455739c76019aab8c5670aca559aab5c631277d559e0748494a6e70f1c9b955418dde06642b154c3859a081a367c7310d9d52063fa88790d29516e6078c098a8e3022a1ac6b302d20cfa9d0c7330d36516a9a3c5510c8e220c9ed8690a6670de49db532f81da4ec2994c1b928692bc62898af0a63b0c7411a530980ae0852982c23b1f1518a6314862b06514c0603685d12aed3cbe2e183f49e5704443bc876a9e330a84789c59104693b5e3b693329da70cb49d34ecd859209141044ec5865a08d2760c6a70a713aee340859a9d7338bc1424ead819a025a754c06d01213a660af85409d2b01b42e8841c9d0f174c12193a09ca71aa43794b9d8d0a2e7271bc0410411383e03685d1260a10726f9c03900663cfa3e5c0e1055e0a146f982088f931f242b982030f3e20843e38e0e8f930a043e487cb0f4a0802719c2d7298938be6f982069c4f0b641ce839b0332394a711c6311c3f14c49e34e0f850209fc2bd800d03f1382e2d48041040d37ae39c83ab10fe1a42664c39d073655f2210c72702e60e741cd8cc908423a946fc8e1b007a0ad406c8deb1bea3bc4705879f040e168c77686eb2a72028c1c54e0b90f61eac3e382830af2085c0278dda9beb169c3128207050637ce3e3879e9bd705cc6e2cea510f6342e1738eb688433324393817310f601042d484211be637ac15a80d91bea0b9c103879f0f561f1c1418579042e013c6e24421873a0e6c68584211c1e12fc2618ea91d0e3aba210cd0b0b5201047058421097e12f42528e371c4e16b431886690cc60a9435b86eb1c66384e11e85d32852081a210cd0b1c160d0c43d839d073e0e6c21084ad0986384c7978f130b5a18c4334866307061bac7608f2b05ce08f461f8c411756313419181db0e725202709c19b2ae60e741cd82df0709108671795731c2638dc25b8e2b0956389c2d4804110f6081c74a879f0aee16dc2de880b1c3e104c26c83f107ee114c00e84950a4214c4711807108413a562d48041077221ec0fb8625056e081c3cf884d0baa10ec7114e9183b65202705d557073a0e6c70584bf09863a5474c8e87833655c2685d5571a16382caab8e871d12036415a85a90082081c3d3877b021e050c6e74d0b8b5201046858e911c1e3abc16682070f4e530c6e8c4091ba13a466858e131cbf16a402095829c270adc15a8e369a17397c707887b1a160b9c7094e5f8b52010443d839d0736397c74882b501b2342c1738ec50dd60e2c0b681110ef220141e94d0b873a0e7c1d08d0b193e086c6234e918b5201041ce839b1d5a1bacac283869d174c740884dc781c2371a740c5a90082081272fc23d1caf16a4020933507a5394e37683889c2f16a402082a51bef55d41044dc78c561222664c72702e633247508ecb1c2e37dc02085a9056a081c3d388071b8e3b5c4248e532aae3a2a729ce171b8e3b5c02085a91d420ad410387a310ae08f42e985fd0d6e0b6c2618ed9095a3b3c31894049b8f385c02085a91d42036415a82070f3e1e9c4038dd72b6a3a2c1dc887b03ee013c3a280711d9a371c20483d09b8f12fc21d8ed299931c9c0b981bf038e33246f9819d055e0b6c43d8bc905ce37d2664c72702e6332416d8e530472371a729c1731d4a0abc1ce95571a223a32701c2e70631371eaab8e8c9a3b05140314cc985b60e746648d1d1c1e0abc66a831f1b8d34761ce839b058e335466f8347186533266648e0f09863abc25f8ea9058e16a402082070f46215c68e82390cce1adc3748ead1bdb174c2fe4d1daaae3a1a664c87b073a0e7c1cd82af1a3a371c25684c3097e37b41738cc89bdb380c2d48041073a0e6c6f68ec5048e174410487a310ae17f46168e3f869630ba701d5b51d323a4474a85b12a8137b67448e7b1d71371eaab8e0a9a3b0abc1ce82391a230c7c616487f8ff621fa393c1731c9e1c9c7234cb990fe1fec12f48718e72097a3bac36318b901be0fb806f00a6003a393cded0e4e)))) (q (q (ReplayFast.packedGroup 6 0x5d262408540ac8f13b4b2384e6ae8f01ec1194bc1820e04145e057458c8e19245a1488f8d9205ee447817aae87194455047958fc61e52679ccf32a395d061ae935cae7f5cfc189830f16255cfe58c8311185d5cf60f193470c8e1c0ca54573b8ac21bdab9cc15f0aba14fab9bc55f286d5626ac48690ae6b0cb41185733804200740645731850e4cc2b97c1d70e5a155428986cf99e61b3ab96c12f09a95caeb96972b17a15cb6081810519f15cae0838c0aad275cacb498ba8ae57040c0828c32a95f0e5ca57572988fe11cc5355727a6ce15b2b92d60b00c15c8e1b882a305bd5c861ba837f05415c7e3d79308ae3b040c606571b8e6215442b6571989061352699c313060e34caaf0c1eb2bc15c5e2aa836326b9591e099849882b700840ad9646ae2b0a1c999971383860bf2b88c12b2cb91d26030875d0e915c3e0ee940d86a65032b86c53f0a72058c9d8478182061e02b85c67509ad5c26095814a8f03075c3c0814a8afb15f432d570780820f4ab82c2df051a0e2ab81c67706161a52b80c5090a26321aab9c0332ae55bfe07781d4adfb1b0c35f9264adf7404c984904cadf30d6c9ae56f782d2058424c56f5893213aab79c13905fd16762ce879eaddb0104b7653098b7a4c22b78c5132d2d5ac607796b08727076c1b18392addf03b424c56eda66a59ca76bc0391dae39f2b75c0391dae024aa4cc151293252d2b74c32d05bd05fe0bf81a903011e463c8950aadcf053c08493e6adcb06bc0bd56e38902131ab70c2cd098637dab6fc5410ac536f65d184ff1b795b766788475153d5b6e196838aadb35b64b6d8a2f060a28c2b6dc30b06222a3ab6ccab315420c0c52156d7adae2a84667830b168d5b5eb6b8311060a2d5ab6bcd3306062e8ab6acb71062235f2b69d13508123d82407c075101d5b46b1d8373262d5b3eb5b8db8ad9b156c37856cbad9610342038f64ad973db4204915aad935adc5d196c78a1236e2b62c5091ae95b0e0b48340ad83200403356bf8a262902b5ec04f2d1d5aee23a8d6aad730784a40d48107555ade2898507172957f632495fcad6b19dc9a356b380b6137c1fb56b1865e0a82a7bc5110a263652282d4f70a095abe3c187d710f259740a582b90d215ab63ad8060ad3f144cb1255bb802256ea626d69f189a0c0463456ab89fa2c82b4bcb2509fe3232407c187014d1eb60219696842b1eb410a47af8f5e203c1f251699ee60ffc8b456a998ea0c4c62f56a7990e0c4c63156a586122c52b51c0311ec95a861998234ad3f0c141878c408a1f143c58d569d81ce0a7a9aed3f926ba59d2b4dc6a126fd5a666198c890c92321ab4bc19502325a5601080a68f17040c0eb878aad27041c5da40978cee1a52049c0970006024ab47c0352d1d5a4623a8c7cad1f0184b46c80110795a2e0ae833c98bb5a2c1ae834518b95a2e627835118d55a26328864d192d5a1e0f5819cad0b095410a41118222003404a568380fe08cab40ca4714ca0d5c53b474f83f61d3a3e5c62b0f954cbeab5932e852f165c14b56658cfa59922acc4a50ab157fe03595feac2f00fcb0b4df5856e37d29a3c72d268d3ab60178eacaa930b04aa4550b83ba542aa54c7312951530635994c0905b13f44165667896e599ab28c5bf2ca123de0ee88f69bef16a46fb56338a9258caad9c0392b65589e01e9626acff00ec1e9567d8b424c4a703c3991c0d551e1209546a9ef144ca7b53cb8a9a4f2ab39c5a92ce559ae121966aacf704d417f567986be50626f9c0411be5547e33e951eaa1b0d5ca8654ed8aba53b2b3bc37d29c950e60ed9438a85f156ca17544f8aba513a9ccc3b927311ff60fa87fcaceb1cfc1d452fb8aca4beab39c041079d59c61c3966f871e05741a0566d8b5212fc6fb566b80d659a62e98220accf169420583d0accb16642cb92ff00560fbc276566383d6338ab30c4270182119aa55c6852955597e2df85c10e51380e1548e02a68f141c9a3565d8cee0bca56acae115a9596e0af853cacb30b041628f72aca71aacb29565780b60fca945d6570812100c94556579f920ff47df5655838606ec0cf565382be12342ae853caca3175c2d5859a95c311ec23c846f15c1593e2ae8498ac9b1c9438e8567026e13b4b25c05903a9592605a860d08b5591e08f819eac8b07ac05c81d4ac6351bc15055e18ad202f40ea48f983c2052a47bc5490ad920ee47b88f90b35207e27e96308ab3148caf085591076207a606cb0f020e3032b21c5090aa643aab20d6412c86337c0818b6aac8704240828b3cac832c145e6810717e10b4613b82d0ac7f183c2cd4c3b83ba1cfc61d563d8c66198a6fbc0411bed58ee03b8234ac731c3c38b86f0ac6f07b41db563382a258ca56ecadd08e62bbab1ac1dd02f558ce0ee817ca8cf076ca3356318e6e53eab17c625050558b616682b91c893a2e01e8e8aac5706549e4562985b25852b0ec5b10bba5872b13c2c1040d4e462d893910dd6164430156258e6e52fab11cd9f08ea2ba2b10c32d07194efe2b38565277e12542c18015260d587e26084b51e5154960189524ac3b1bac301561b832a524aa61c03d298558661fd9306ac2f12b41e9531d8f8e07ec42682850b9e4c72b0ac1950239584e3d5875aac23039cb07c043023d4db6020936cac1b01dc1194ea3ac1a0aa415d8ea2ac1b3ad41578e9eac17) (ReplayFast.packedGroup 6 0x86c1a9969b0c3e197c37f8b6f16da156cbd048618c0a5b1c39d861f10c2219c43c884730324f646ba97031a2d60665fa970317b15b1eb638d7c90bb0de4bc2981903fe58fa37fc60510c2217437f87bf0fc209741738326b0330de41479784b02f141c5b556c78e6e5564b6358079a7635d42898b6aac870414b2156c79a362fccbc18d72a907075ca41486390c6338e1c181eb0146158467153ed86260c244714869888a0352431c2710bd6181438e886917ba1fdc43198151746305cc0396c727da36e26d8cdb109fe2e5ac0ac73d0c3d604e592851118e960462118466af43108cbd056b9a65250baa2bc73d28ad59e61af834918b121a638e826f2efe6024b5c87390bd61814b8096b70c3e21a428385130ff659e4584580985fe5dc4c0594a2ad731ce413897cb04de17ac302980906860de497b87f10fee1f844318df10c3e2f6c6258ca316ae343418996b9029e086c381832ab01309bcbbf85d70e2e1c3c30285bf30121bd432f9651002e009c0ff97f2b0131ce430085eb0a861ba416e81ff0b360a3c9fc93cd1086211443c88632ea6187cc048d0cb01f144c28397a4b01b08e4b76580b8136028497e4ed784763b5ac04c349068e2eaabc2d3e12f0a4edaa51c1bb039603525eed7cb17ba528cb8a8c5b2991528ea3394c918230d7caaa8b2497bb0e9c12f873d300d143e289850e96cb2d94c03873d04be1fd43fc87d70f1e2f741af8179164a04146434bdd97ba528c6085807982e0d7c649580587860f0420b56ff8d3605442a7852c82f705ec365546797ba0c1c5874d51adfe0a8a5b2c1e103b62c3a0c0d46703022d940828d50af6f1c5c38797b72f8a1bca687cb65060e343a4d4c9a91201600e5cb83071a5d60062d8957cae930534ba4565dacba5ffe0d78328affb191c2838551294d5fee437951ca8a711d46ad469390fe1a4a339c057042d19c6338867328a5507e2ab941ea6731cb42899338adcb0c4428996e4a7a34f442cd57f987ce13babfbc3ef09dd5ee608197b8afeb42ac90582b522655fce08d82daadf3154cb7c57f187ce2e72bf7d6ff00555f86bf08b66afdb03cc24c57eb9f4e0ffc92457e9afd25fac565831114695fae186830f14855fa65508a93062628babf3c84f0d721a32bf2c2872e260cf26f8c67706125202559cab31be20c4c1858aa695672b2c5218307156538ee71d8062998313fc66057e387d601721b6c6c306d95f861888cdaafbf06ec17f4b03960a0c245814b4b96ba0c245a549db8fb20c2447249a993b60c1c4d4579388f25e4a679c55519e55bfe392872301d65bfabeec51f0ea95f6e2c785950c315dfe1e1977e9b7b36f428984fd17355f66319829eaeff0f14bbf971d817a119a606d71d1819520639c9480afaf02e402e57d596ae0c245b855599a665562b5cc7392d715f4e019935304015f467b68fd71f7e168cb7651b380a2013c8d957cf9ac636541898b7eaf9707a4be557cd81b21d12be5c1dd03c62c12be4d67b29fd5bae0b896ea9b0f15242a98d86af8f52ac27d57c58b5a5db2be1c5af2ed95b56b6a8ce0af8317141f857bf803e006c00892fd00b95c76b8e8109172d5d16326974517315d6eb3d8296ae9f5d6cba757bd91d624644ec969f13a55eee189830f167d5ee61ad978f28fe0602bdbc5ab2ed95ed639287170e461c3cb2f976d0b021862bd9c5a12d1d540639287230e3a017427783c72a015dfe2c6977eaf6301d403981d4af5f011405357ad80b20fd2bd5c5e104655ea603f81d4af4f13f4097979caf4b13f45c857a3804e166424c579786165e5aa54c69d06aa52a2bd0c48d0a715e7e00d83f4ad375a6c47b574b8c921cdcba5579d8a92054498f5727878e544450e550b8aaa5c9ca85579b8bc208c25a4c5e116915e6641887f8aec704b433a850d06225d8abcbc72d03ae143408286472f114ebe34d93aeaf2b199c96e579388e62ddab57c377051e5a2a4ccc10527cd23b609586772d5d1f66476830b13311e16b2e87d90fa6211c3c288771106052c2608690af235d64277578f83b60d6c1d5578d891a18faba0c5512e815be618796f8af17162c2c88618af1304ac33b9588af0f0c345504bad975a2ea41a48c2c975b0d6c1a28bac8ccb1994972568386765a0c19e578582ca08cab72c73102061554b7257578fd20ca2447c557111d5c06bab970116495e0e0958c8caf03070c091577f8b261862bbec14f069e4e2abbdc1c306815de61f384e6aeef078c9a357758bae180abb9c15d06ee0a1c19e577183fe0beabb7c5e12c195b960eb856d108621043c187892dca052aba5d74b0ad952cea868357029e52cabb6c5bf0b9958fe309963eaed70a3c19e576997760d8c64a50e7a1ce127c86a57678e4a1c8c37d811aaecb0da45d7531ba63623e2bb1c1070c9a5622bb0c04302355d7e14582faaebb317c1838c42aeb70f1c1e184e6aaab564caaa575983fe0f1c31e859aaeaf141cb808b1e91bb236c46e859a92ab254c4aa859aaeab0a2c17e57538612025a37fc67b025e1c5c38e882f0fae1bfaba8c2b92255323628481e3020a46c49ec45018d42055c29644f5991a140427a8c86991b32042858c8cad275a4c5898b1f02122bfaba7d2ff09d91bfe26a94a3090209d431f46978c6219a2349c6970dfe1a4aba6c55b0a7d5d2e421884110f221bc34887032749)) (q (ReplayFast.packedGroup 6 0x7bc1bf93b2a00301ac0b8808e93d7280c23989ea9fab32147e9c47318ed3f4624f91749ef7013c02891009d1742b485d84ab2165371e22086f09b3738dca24967298b70b8c43382dc972312b47454b7d96fa130c256925a96fb4924257924096cb467411e918296c32d847a78f5109563d625b0cb61098612b47e94b619f8a12bc7de4b49abe641ea504d5d31b8d24ae312865a91e71ffc405841e8e9f188c32d46ff96362d9c5af8b2f28262df22f9c3492f4117be1bc816a83031d3c37f81810d6e0a9438b870f04de17bc37b86f106f20b64330865f2f36032c38e85bf2f8a0fecc028b652946113420885df09da166c2f98d9b1692168c8028f6d223249e412188dc8be734ec47945ef9ef61bfc0c0874f04de24ac504843329460fec2ad82710d6e0a94065871d16c216fc20882ff2e3a13b4b8088612d925e2c30c8d3b0bde17cc24985e118b650ac1218f5d222e443488984cd02922e4262dcc5b1e733ce411e8f3698b7316c80a8ff9200211540a4980316a30c245a84c5b9aa208f48064b619ef61bfc0c0874f04de24ac50484332652528c2b082710e2e181438e85bf08225c7427697cb2e02218430c8d3b1b7a1784a2b96ef18b60d1c2898b609f9b3d0c9828f709f93013c9134f7b8dfe06043a7826f1256282421983fb0d6e0a9406585bf08225c7430c85cf0bc2366c5a485a3200a44147b69163223245ac017804f08aa090cae880609b37418c8bc8fd7240600bc95f4a09882e28242254bdd847a50f2495c50504de1d3c37f81810d6e0a94be1892a9693366c5ee9005169244625eecd5117b9366e7a08b491f11354602792c897bb463476b901696933b5cc04802f1ed924ae065844b14122d2494597c52d825ef44958df330424012495cbdd125660247c44a098b8a55149b1474f81961bfc0c080a301360284138826f01a2034cbbf976f054a1c5c38786050e3a16fc50486f70de20d0c32f97c505b20b541fd82fb2f962d9421b84112e3a5f6cba7970d1a4235443a78d3b1b7a11cc6cd84ff17091d3e8d98fc91f9a3e247b68f7b1ea63f3c7c98fd500e2015c7e8803d0e9d46ce8d992c9220a44ac89e916b22c649e4a8052c98b46489a93cd07f028644f2913c03326a6081a6a8cd5110c2515c6de4d51a5b245e47eb920325924b448769227095200cc8d980710e9d2d96223841708bb11749b14a09aede021c38b871d0a86156c220843b24f25e2cbed97b52fda5f241fd84172ece607c6a897ef06f20cfc025814d16ca2824b8097b7303a5eccc0d57b790c230ec5814a09afa22824bd996cfa1a2050c9214b659aa20de41fd96c12e022d948b9d15f23e208e49384b6587f61c5c30282751aa25fbc1bc833f07de45cc0a696cf2f965c04430945716ca0d7c2898b08ad8345e49538fd716da46ea93cc4672f6e0facbf79822941349e42d185a122b523ce4798a08aae7127c25b8fd2a4f35f4493c915b23da08f4ab95279907a00d4b605173893e45cc8ff92790b526032c12c23924fd4b5e96b92a7255e128495052d7b04a127c25b92d6b04b4b7425592d0afdf07fcbf757b78b7e1c74bdb85cd06f2160c2c397c91aa2608ebb3981eafa33e247b6823d2fa146d6028804f23695fb69e397ed303d6086c10803b005e3d92c10d80922263d7488883ff17b960661249428ae4b18f4bf6554588ba112a95fc06b0476551242ec03d1e9d0f862d18206830309bc37f86b7054a032c38e851f0a320fec265977f0302528c2df85cb082610542778451089615842ad85df26c65d64229885d2f36607c7339523005a0f84bde8bdd125660247ae8f8104925bb2495cf3f1e7224ac79b4bddb0322f74c04918722220924afd4bdda042404c5ee8ffc87c30f847b88f8b1f863d0c2d48ed687c3608495f80512e4a0f8295fd1f722ce4afc2d38ed6b0434164804906b20aa01442d3968eb03f0b6c37682deb013174c121806b28e60242a80c2e708aa2d4280ad0231ffe2f7480a418184de147cbbf851909e2026c06880d301420604bed92ff08265402bdec5a126e92f7611e95fa925708f4b76418184e2028cbe580d1010e09bcbbf86ff0e2e1c3c38e860f0c260f9c233842308761bdc37885cb06860de4320865f3012166cbde8bdd0ff21e3cc0f869312560604504581faf7a5f2c58193ed300606062a98180b03b3df411e8f60b037473411e9134b033168401a883d2f662024028804f0f52081c8804be197c22fb462f83531a69605eaaa8b1898a31efca364be197c20d7c1a48c5097c32ec41a38be0af43053c748578986163452b52d5552d4a2c92b77c379067d519e185978896072c0ca3356c7829e2662b3cd4e104361f9c3e1946ca09341248f3823b22a123ce28988f28d271ce4349825e982359e45dd834717cd2d965b28c1128cd2c0e1898b02ad8b086ca3656a98a864f325eed7cb17ba1ce497b4d218e4a1c8cb7749a9ad522c6a3ecc7d91351338e87284ab21a52dce0a885492c692db62d496bc96bb1cf412f49db8b525bb23ecc9db06261f62596cd2308e63482433c0e702351bfe671826f2efe1c74c0486fe90c7218c23c84731ab5218e6b1846f1ad51bfe137977f10c609c437f886190c2605c5b948618a265b1237fc5d70c0216fc30c885d0bd61c5c3028861165a2dcc5b888eb16322c145a68b5d07321cdc33b9651029e) (q (ReplayFast.packedGroup 6 0x173c2c48e7f28962134738544b8ace15a42de8efb08220fc275cc0771e62554c166803d317e169c77584c31d723aac19695ef28953ae6aa98f3109860b3401e98b73172169c75c944b9e5a512c4244eb9859a00f42d395ef063a3ae2aa9cf31317e38c4aa985dd2b8e169cc6184492ae23c54a038f1f0942380401c98bb0d6e55fc1618ec2aaff169cabf874eb18701dc0ca8443292639fc7758de50196630602784092d1d554e7988e312b8e62e42d38f2d1bca3b0c2238033058655c4a0383e11e2a3c7c3d284a10d16554ac5fc7190e223b5437a82471e5a62f62ee98bb8b56180ac5bc0db01b262dac5cc6250c4662de75595871e291b3e39886ce8b3b036c2578623091115c62d4840b2dd90856035859d0ae215bc10a82208b3b08142ce879f0aee2084110459d8b3a0812b2ec30504ee19dc34e872d0c92597443b868eacbb1f4c3f0965cb16b15540ee94a6b167531c0ae93a92c220682c58c3a10c2a1ca2a08c1dd2821626e2ad842a82cf059cc4d58afa60e004479758798d5e61e429f588d8a3e14641f3988c9a334cc45b7d72526412d565b7831306122d525b7cb6f06163462c46d88d08d562b61f39894b15305a49748497315162ae0b498a98d660cf2c53c04507d24c1abdcc30d2f7162965ce97252661628e43f868eb1430df4139589f8b0e16643315879878a16c4c3c589db09a18c431681cd09d54d06387870d2681626e0b1802ab13310a42ad85ff088d625e0e2845f0a81625627484e703961c742355893a8fe0eaac48c3e90c2611aac47c46508ce1c74c46c1cb09dd524623284670e2e5242c45d30126854ba60b492e8a6335c0c98c97108d5f1aac357859ab113169c25386c105921d3ac43ce3f307d621605e846ab107011c98358818b860fc2c3fd76d0b9a170c235587d802e009c08d587b819a489ac3cc5db0b353aee33e8ebab0ef0a9408e5875803a046ac39c19905a604729bec24726f961c62e99428b0df0a94ad0586d832e524a140c625056e0a02c35c2e72c5d61a600e93b0b0cf01cc03c87b0a7a30f041ea93d0b0cb054c3a258638c560a0ac30c4a51bed617e2e8841eb0bb00bc03055f1882210ccb8e47c985ce08043e4879f0af657c2c2dd79b1cf21ec2c2cc3830df1615e0de846ab0ab1a0427654b9866a52e2a94c5a72a515d0e3239742b0a718e431a8728b0a319f4394863909dd613e2539158a2e312ac8b8551b80be03eca8d52f9a5f20caac26c62f0c5a1ca2c25c1d906d6022c0be58498d520d02c23c69b0a961b12c22c36125ed610e08a811727f54f760f2834725ed3afe05a93dc9d7b3afc75e81d4b0831cfc0f4825f0fea21e433a8694b07f16ac2e6583d8bba58eac1dd25724c212ac92158398cea140c34a534187ce4d040e5846ab06f04b433a873904be1fd43c1882f10f223e4a8484af0d215c2e09685032e15537ea6f8272a8030df4b1b4b5da8022d7265cc737061e32e440f583587ce538a293c31326b5019e30683990fea1fe43f8882f1c0e213c29384d480cb019c0008064b0670ddca785831808a60be2d79306b05716242c8982ab05b045c05281a4b057126400e83f4b053176c21858278b8e1ca2c11d65f0b9932ce3038609196560862268449301b16cc98357ebafd6493aa32d46505f90fce02c83f2b007079497b57ff8b1e161c2e64dcb8b62372c30157ef878a0f042c985850c06111a97ac631092533562c585cc868b4bd466a8c33068a315266ac359068e335297acc6325ea337abf6c69d035938fe2bf85890c0530b66168e3f187952660ec836b01165262a6cc5d90c05505e3fa87f10fae1f84bff82f2835b0d1c10d873d0c12044c11181ad03625362089c7c10f7e1f8c3f8832b0352505a086c113000a0432bedccf9153211dc67657d183ea013c6e6cdcd040135fe39d87311afd5ef62a985451825570601895c0905b15144164e75832e39d2bafc5eb2f795bbe35496eeaeab19fcbaa57378cfe5d7ab88c30b2e21599e01a9666ab67168cad956af8d5a5abab79c6a72e6d5bc634296f2aa3f04cca8f54ed8d5e53b2a63c37b298d0f7e1dd83de824f04ac09356ab85b61bac16f5697ad2e5bc4b5557a584924432afcc7370ad917e62fc933b07954afeafc83ce9b6300e495f4d3b9a7636c428997a4a0933fd482457c3af8609241219110af87408411e8ffcaa8b284450b8483140d3fd6aa2824b0482091c7fa5545aa8a3fec11e901eaa8b0924aa2433780fe0cdc077816a9b4311cc6d0851317095ede2df8618af6b0784a0957a187ce52aa8c6c88727e612e424f90e89ae32fc42a48d70a0f74e9c2245027810214dc0b55003a31a409c83d823f200612ac8055027848a08e481384ab205d56862d480412b415406257904ea31b463411c824520412f765ee9500ad835b04ae8577f8a0e2e32a09d41316b95dbe14393e0aecf2e7428c56c1a21a090c7fc55d38a0e4fba636cc7308e631b2ae8d141207e08ec8eb55458486092c8874f39aa8a3ce25eecbdd2232090c8025545848609247ae5501a406418c11d9178a893013cbe9543d82360b7aa09d40930290f4e25e83d2a6c75e4c5bf4e7380e239ca5a4cb4920d94d4e25184b525a94c1625d84b3094243928d9cc1118cd4636888823f1ff9445e6318bb506923152880d045229a08ec8f1507ba23e44442559116a02b) (ReplayFast.packedGroup 6 0x393ea3782a2864f053c1934e3189ca0fe2717c6fb023d386e19782a29c03169c7664df9817a50741f394a3082e37d621b971c9bbf55645d14ddb83860cf2264c56d0992209641288409b9b1ccc0a8854f1d21371639b97a69a171ab4bb54cc78d524e1a650ce052c5a39a2624c3512cb931066108271147530fe0af96f30abe4d8421e81a2984311fc5ca4c1f8c821bd260ec56130b12f4e117807b2f51173e2d185ce97872df47454babae4a2e7258bc4832a112c560f08bd292730384c314935a01208e48164895a88a023a428c44930521142419c24b1ff11e76b92952305b91e5e70098168cab127c25b905e8bf7490c92b84ad2169173e01c8249311516ee2c485810b9915e60fe826a874b0a2417c42838e7204b498d983881bb5f0c8f8915f04764152005c03904021e7c410966b04ae174c2d187a310ae1f1c3d587a903ee3b5c6ef81d90e5e037410b800b00aa39843ce40dd8af216ec141885301ba06da13ec7330e5a0c5a105ce8710421e7cad941139c9e2c5c1d281130b9e566401c827d1c36082c7528e83059a38ba105c87b073e0ad42fd820b185509f672785cf007256641d28113162e21ec1ce839f295a3a942fd820b1cfe30aa105c1f704fa09dc10589351b9917ee1cf83a1183a09dc60f45cf874a044c58b839d073637e40b984212aae3a94746831f2a9e3b2a1d2cb171c9e1c6c0e3839f074239c46fa8ecb1bf210840ca9557198e3a3411e821b1dda2f0c7188cc91dd214fc2a48ca082270a9458b8e4f10f60e441cf83a1073619547528c21183e31040898df90842555c07b8e8d063e0c8c12b8ecb05b206547788bab0b4e18940ed820302ee1e7c3c387c70eae03741414113854a393c01c82012b320e6c1cf8c2118820e8460f86551d4a0a9458b8e4f073a1e7c3d187ab1016215c61f800902a6037406c80e11c360e9474693a72aa208c476f8eed0b9e168c74a942b30be17eca36834b0d36044a1d2cee107360e7c6108c4112720e8460f86551d4a2c5c727887b07220c7c192825904ae087c76582d91d6e3bc42d38217112a16f476e8b1509e2136462484d5106620bc3cb83a510a12c566ed8eb7073e3b940a48b14987f393c01c9599073e308449c82a5187e21ea610cdc50cab0a9458b8e4f10f607dc1ce839f07420e6caae81731dc200e41df8d0b1c360b4cac682d71d6e3b2c31085911de208c42d382011d1a1e7c3d2885b1d2e1954adf8c208cab0d2c18486549d2f0a941cf839b18820d2c32a95931629342e1cf839d2aba3b841df8e4f02e600e4acc82a51a1621ea717c39f073a557477083bf1c9e21ec0b980392b32342e06d8c3fafa2376a58bcc3f073a331c1cd8c4f1d6e0c1c58b4cc790f637d40b98d0b1d4930fe1ce839f187e37d40b98421198e3a926face4f010e0924ad895511dd9331e717839f073a30fc7388ecb1c9e331c16c8ef11bea00cc6ed4cc7873e0e747278cc71cff0aa475b4e2f873e0e7461f8e711d9639fc7528e2f1d6d39fe06b839d073e557414d82d31dc2036c70d4e2f9c9e00141ce839f01b20aa470d8cc705b23bc42d38e2f050139c6727824704723bb4aa88e8c9cc3189c9b84e31887a37e2700c3a32d4937966f290ed254e12b49684de5a1ce12e425192a09b071fd443c83130e6e60e2535ce611c023bac63c8efb14d6379263cc5670ad21044c404a6b9c023bac53584371e0e39c42b3856908aa31e45358e011dd610dc7838455080615a47188d83082a3c7c2798d9e9c63100c7188e7108fe57ec73f4e319c023bac53585a308863cb2700ceb91bc929ae6f28e0114d63cc42d38e311e0e571c74b8ec3819a3b5a755d48f107938c65358f310b4e380403680391ce208143d3876d269129ae7618e010e3207245358f072b8e3a5c0358eb91dd616d4ab58f15077e3b5406b98b701c23aac7184a6b9c0239c41de806d1d723bac76a98b714d53aae75580472bbe18cc16b8121067e0dec3354ed5807239c40fa874d0ed24d22535c5b51c02074c0e085691c62011c983841101aa3bec066845514d53ae673885a928965bb2738ce71266e3802738ceb92aa639c42234ec3809e39fa75cced529a209546f28eb91ce23bac2d480411cfe013c98e883d0ffe20243d587630426018c1818ec29dab554c7838de51d7239c477585a900820ee40fa8e97047208ec0388ed51c0220f43ff88090ec639fc027931d2d1e018c3a282a5019603ec3d68e30aaa7571c74b823d04763cb421e8e009d7339c475c8eeaa8970fec2b3856907fe620477d4e719ce216d4a2583fb266e581470053379ce2092411d8245266e3cb2a25ce710b6a512c79682491c020114aa98efb08224c1aaa9ce7128963cb41238ed5049238042d195532c5238c2aa9cde500a25524761544b9ce2110c700823b048a4cde74b961d1da939c67988e711d2e08f411c823b1e5a3b54700944b054a0b3415b8e31266e3aaaa25ce7f1d2e10f478385d5077a3cc4c5c85a703ea4c747758de50066081c3cf884d0b6e512a98ed5a11d7310246f24e719e62571c78395531d72380403682cd007a62dc2d381f51ce2571c78383bd0e8a39fc0278de49d733cc4aa982cd316e62fcae38f07077a62e42d380771d72630c75598c5263a16dca258e7eb18b0b3401e85a71ce1630e03b82cd007a571c78383bd3172169c0fa832d046a))))) (q (q (q (ReplayFast.packedGroup 6 0x3042174b6b80824cd41e84a098a262c8a436cb4706022dc242fc7411ca5216692084a1249120666678b57061a346a3e5d0d70966434a3e4c7c921da12dc87a47c98972130c96e476b8caa417425590648e9f066409046bb80760f3a34fc03b291d19669ff865a8c4f58f416d45b9807e0f3a247c3c307da04cc275848f0b3514c68bd914d05b241fa238cc4116d510be21787b0883f16a49b643df88ea2e2a1d7d32326610e462b0845087131b1442f861e86db14c4b92432387ce6212142c6b106810a060a4954c84ff013cab1427d8106179c119427bb0a6126213cc58b0b061732108c2b705920b34852420f841e0ad4163921a841f432c15790a883f34a14261926e83a30d24a0c417d829e0d5c0be41bf8e820e04b9d40db845e0304c2d40558b0254b2029d4290409003e66c8ce5068e30f2005c1cd03a206fc0e38e5b1d7a002c790800f049208f46fe95571d25002e72d81bf038e07340e88ebd001e5544749800b022608ec2218dfc801f0e7c1cd879680170f2406d800f001637f421082d900a5002e0058f21001e036c3758055054a54fa02ac00b1e42003caa88e931cb608ec06d86eb008216a410487a70eda07e478e966d2a9638ac0b6805483f3396c0058f212aa23a4c11d85a9008208243d388070eda1e7c40582111ce639f423883ce801f036c72d800f1d4e01042d4800b1e423b4413c820f04f60abc12282090f3e1f1c410806b063e07e43e593950af63c3c78182850c6214c406b849884f3396c0078ea71da20abc0058f21008221ec0e681d1037e071c1d08dfd29a23a4c18f82390f923af2107cf1d1cb6003c75382af01b601042d4871b038e091410498612cda1e9c7878e2b0eda548caff853f1cf63a4a06dce5b1e4e036c1078ed100163c8413c827baaa23a4a13cc5a9008238043d3880702823c743cf8821048a003c753800b1e420c7c9ca821188723c0a107c00f1d4e3c9c15b80410b52002c790839d07365544749823b04121e9c40381411e3a1bbc10784c32b2238aa107c00b1e423c9c0078ea7056e5544749823b1bed050625e967e81b7396c0078ea7056e01042d4800b1e4237f406d8ed119923c7470584bd2ae9036e0058f2107425344749800f1d4e010411c83af063e1e7c4109395087a3c0a029c39d0736553a007c3c902e6002c79081cd03a206fc0e3839f073655447498ebd04761e5a005c3c9073a0e7c06d8f2700163a9caaf81732bbe18cc72d8f0f1c560a7412484ad1c2d002e72d800b10421e7c0078e930b42010411e80530411002e72d800b010e003c74985a10792010411e842100a608243d287ed028205b40ca81971da23c7418f836c8283003c749823d0b42010402982090f46215c00580870792108406d8f271bda08f435b80551da20c7c36187cb272a3c747878e231e0501561ce839b10d9014e0058087079210840078e93047a01042d0839d07360a941578ed1032a0e2435b98710409002e0078e930ba616841dc887b1bfa00ec121806b1cb6002c0b6954b0eca1db441087a71d0e59ac0a082088017003c7498dfd1cb6014c768806b048600ec2e985a1077221ec0e681d1072206fc0e3805510423a1cb358323064a09640a0934328561e9c3b680951d7a0b9c005414183ee09ec13c884d041e1d1202ac39d07361e7c42a82091bda0a9435b838880a7551c15788210f3e4d0a007c00f0076555c6fe400f801e3b441d0839d1cf23c0c06d8f270b42014caab8dfd1cb601b412585d1055e4d0ca15879f0f4e202c3b6841f012a14841ab95230f963c3a029c00f1da20e841ce8e791e0638ac06c9557077221ec0fb8dfd049601b40b780950eca1d140278de0801f0e841ce8e7901b63c9c2f583c92aae003c5eb86ed089d003e06d8f2707420e7473c8f0310f6555c6fe82811c56003c1a181cd03a20e440df81c702da067c3768ebd05ce0f7c02982491cb5014e15582e701b201b401d85d10b420ee40fb80950eca1dac3b787c7101621343a287790fbe216413f841f1d2a1a7c313805500a6042cb3e81570c1a050413e9370801f0e841ce8e79050238ac06c95571bfa0d0c06d8f270bd60f2443d85bd1dee113c376800f0422083c1ef400f87420e7473c8f0300da00ec2e885a1077221ec0fb800f10122064b0b83cf083e3a5478783fb0a42114cc15823087bf150c1ce839f07420e6c64d8ca7193a1a740f494a685033c0c06d8f270e36071c713853f1e3a548c7878523094a282206dc39d0742036c2558f0f2abe3a9c1ef8e5b05023a4c73c95571e06173c6fe42819cb6010406d84c31c5612f478e84ab1e1e557c75383df0c4a16841dc887b03ee0e442e9823d04121e7c3d387a30f8e21343b688570b721964b17828101be0c9473a8dfd2a96002c2fe465990f607340e881bf038e0b9c75e43df856e396a06dc5a107720e741cf83a11d063a4c73c8f030ba2555c6fe803b273201b43ff8809100a202c3be885b083e3a5473f8e2b01b60a9415c82cb1d4e3b4414e85912e69036e40e85d110f607dc1c88e8d1d4e557c787862301b6121c3a7852507be213432c810f0cea5c2c35d85b91ced3a363e381f70c4a03644268745042258ba73fc7a91cb60e741cf9343054a0adc73f4e8b8b221262741ce5b073a0e7c11e8df7054a0b3415b8e2b1cff52b47534e7184ee482a730c56728e1) (ReplayFast.packedGroup 6 0x2872190c393118225444908983117623440ee89010e6e28342a9856d107e212c3fd89450d320f141e386a1143a15040e281b90f7e25f41a18321076e4bbca3689f892fb0e4c46088d1141a053c4cc890492a323041c98a0d27ea24124a2c1dd0e6e25c41ca884f1186260c490834925ed230e3048a24872705b4774895111ea2544466835711a21cb434e814f072a25144be896d12420e4c4f187f11186213c05d8eb9140d25f675381d7029e51843f4878f1c0e612c4f68f07118525461ab88d102da165c2c288c10cc60c7401483c100320f1c323811b279e0e2c2c280250b260f0400c83c50c0609c4053844a9253623c4fc48c19e1e2302466c8d107860f1c74948c191a20f0c1e283c71dc223045038a17105a15145088b9d134a2334494892112fa1834c4789f492532404184935d068e2542466c3c3078e20b45088b9d134a19dc3508545072a24041e2969b109e24a441f888303ce623c78a88cc9183230423989f11e0e11fc46448c191a2240423f88c11e0e2884303860913da25a441685451242267418495ec94433b8423f88c108e62882749c6750cee3a4a510cf07072a234448089ed105a267433b969b1e2a246a460c8d107860f141e388c3105a2314239988f118127de303860d12f92346510847f11a211cc78389f6a44b1154912526f8e620d849fc9393296948961e083c321b612ac86650d987860f141e390dd08aa436282dc4c320b6065c86e518da99e22ea4b8c3c3078e19d44b8516ba0de424415b90a0a2c70dcc4c650e786ba0c3cb3a50df825a23e2869c5970b0a164c2c683c3078e19d433b883b173a23924f7c64913d10e4e189839291d30f141e388e8933b0f0c1e3899d173a27ba853c3c3078e04b40958f1c92e319dc78e495f87860f1c4af8b9d12e1244e1e183c70cea19dc4894f938a4e22ea775d72127653b361b18dcc90b3216425b849f24b5282e93d849f24e5240676689010a12282a766c5130a0e23d26edc60913e927a68a191d9047641024f3c1d929652796a69950c93c7022c74849e1849245324a0c3c1078e250476684a9097e4a724efc76b20a126ce124903c92830f041e283c721a2437c87190eb0a4612944a0499b8f5619ca409c3fd08aa1aec4098e94931b057419c494193fe3bac7658ee9141923ce90782b724c123be398979c842b00e410a48bd8e62542a026c3c107864a2c02682a511de5684477804d078a45acc028941117a23ca4b2c28705f60be438a8dda91e760140128593078e45bc8bb88f30a4608d418e89e4917b0f0c8b188bd22f201444cd97b292830a94ad08f6c917b0f0c8b183c522d611148028455019a277cb8e88bc91df0f04921980511de22ec13889e708fe22f2477d80511de0c4c4f448efb00a23ba026d805131a01344a083c121ce490a026d805009a263489e90e71283601445d8271136622f23a7c195014d0136c0289e7009a3b7413789df08ee22f2026d80513ce3e4c1e183c70e9e2e744f1898d128216a44b28609136622f413888bb11de0d6439e81e1025a0c341d396030fe2041c3df9595009e013413049b3b00a266e23f89e68e9f165c0148019053e1d3c08f83c7244a429c25689e08e9f165c014829f133626342c283c5078e0abc15a827713ca1d3c71190df218a438c29190d321d51d3e4cd898d04ee279415782b7005200641e283c713664a0496592d30a461d3c96d49b39336263413b89b30b2e00a414f85970052161400c866b298e04827c9cf6d1f420f1c7e79805131a165c01483c305523e4c14f82a1173a0c744f189e509062782873c30d11dd434e376866aa14b168441e502d87820f141e3929509564b02804d68d00c53cc629195809e5b0c0c339c5bd0ce523ce1e083c5078e45bc8ad916b22ee3db49e291190a4600d41e680710baa23ca793c3c1078e4fcc9548f21a1de12b49694f1f8e2a1bca78ec9ad173a284a78acf0f004a0f042b080a310a13c3e2ad8eea9e0f0f0c1e2971c93af13c48c648bb9176275a4e7c355036922ee45d83c3078a11cc4e748bb88fe22ea4e7d71d139d3c0e1b2938a924309bc49048fb8422083a474c8fb25d223a24f2c3c5078e26cc97489e49df717d4a8e4ef783720eda778c7d705e93b8639b873b144124861368ee09227244c5ce89209ddb45fc89682ad227d3bae1e283c71d813ba62aa8551123d3b9614382dc911f0424328888e9dc322ec76e89cf08ee275a76fc55d1d953b7630b83c3078a031c2364ed5838606ec0d04ed1a59e4a9425592da9d9b0f041e392cf254a12b48754ecb82be529275bceb7123d3ae61e183c50c0a181c23689ec9d6f3adc1e083c508913ade0518e969417144c5054ea787860f1c095812d1d253a9614382fa9d2f230c23f8a069d27267c5ce89fa9d1b056408a81a08fb7078c99c87db2e213a0eb7482e29cff0d2cbfe4e7ba2c2492416090d69cf339e4164820e9cf339e484282b320e139e615882cb226139de37186d70e51396e21c87b09ca7154ca084e2b8bae17643944e2786d25b925b5c5a916d537f632885091bf9388e877907f056e429a70bc47f14ad380616182bb250137f62a886ce9bc35cac5868109168d33666058d732e2e36ea667d69114e5329e079932090db156c0914819903221b4183830319c132768ad916f095a41fa64dc4f32e812f5e3188498885f)) (q (ReplayFast.packedGroup 6 0x2c5c297458d87820c7c095812d0a5d01361e383c525d223441e080250626013446883c1062624044ff85492bd901364688737078224041e183c727b2210c43c8c8d024a013428c84ef0cde1a52012c32111760dd43a089210d5200942c983b7037208cc19f452583de0eda1e0c8f511a21cdc480852506423c1c78a88d927b2210c43c81dd1e1e152c01480190236434c1e083c3078e225c34a864d27e6238428c9015173a1f622a5c5450aa62492292c8a708fe23f222cc0352011115e24184d5035e4f5a190c32112b227b42398a068643152c2c684ad0a4a0c8422b84590b2e1614331831f005200641e183c5078e158c97488b7136e115408d90da8b1b1494190845708b2165c2c28663063e0f0c1e283c7256e11542b192e9136e5c7441d452588ae2344323892f078e0f1418f89cb25d228740a8854b098612ac01480190a4a046c86c4525925e0f0c1e286c913f2284c76e971d08ce260c46a80a90732076448290a72b5d0c8622b854b0b2e16143318029078200641e385250b1a1294190458d805200641e392d5097e046c8744525805200641e384bd0956130c08d90e488af5fbc2a588d10a86115c32384ab098624144b8890107860f1c0f190a71106210c3c1882f029613541858f1c88af11642cb85850cc6234448083c3078a0f1c22b92d3256e115428c84cb311e230a22bc55d0a9611642cb85850cc62344256864b0a860f041e183c508aa3bf486d8197089617ac22b8473142d115e22b8525090616344b8873726fe25122c6c3c3078e1cb4c238885109e19dc2398a11173a26922a5c54b2fde1574bf7845911a20f041e183c71182191c50e858d251211544fc8f0711aa11fc512458d8c8e150c257858c9183165c2c2866307820f1c95183c507864a44325c8c10906234432588c393f2267426b88f08c970f0c1e283c71e0e623c32588c491830f0c1e283c713e23c1cc4788c90c9711fcaa2454b88b2165c2c2866311a20f041e183c5078e192c460854b1186191c49797270a9a4a7c946848308aa24a450948c387820f1c95692a30a4624942ab97268a97165c2c28663063e23441e089cb1382191c2a592ac9183165c2c28663063e23441e083c3078a0f1c9749491139626dc32392908c97165c2c2866311a200a41e08019078e192c9518647125e046c4828105219d192e2cb85850cc60c7c1e083c3078a0f1c32592910ac64ba44db88b79e0e20ee45b847f13891b261e183c5078e132cc47899d13f2246cbcb88f08c9711642cb85850cc60c7c468802900320f0c1e283c70c8e12bc4e592e9143a120c509988f13f2046c91244598b2e1614331831f11a20f041e283c708b24a4c94d8647094e12bc4e592e9143a16362418a1307860f1c5ce89ad120224144a281e3214e0c2c8d844598b2e161433183c5078e20ec32592c5094a16342ae85970b0a198c1e2864b10760f1c96284a50b1a12b4870819707864acc785890125960f0422585eb11a20f0c1e283c70a322e74c4786c911a21cb422c88e51342078cc23939311051166468872d063e19dc26b88f111d211649d7984689af19dc26b46c9920224144d6873703c6519a325c83b0b2e161433188d112020f0c1e283c70c8e192c25e902d0956163495886c907fa1aec48285190ffe132c5ce89450e8e26b442183e51de120ee0148019078a0f1c41d84ab0986046c86e483b8b2e1614331802900320f141e392c5095a046c87046c9878a0f1c255905a8b1b0f041e283c7252e4b0c25592cc8a5f0f0c1e389bd173a26521c9c7150de90d2e38596368643046c9ea431f863e0c844688393123e191c774872d0d3a0d2c48483552ffa1b240d492f886970c844688393123e1634490890d0436242218fc34b06423adc76588d10726165c2c288c10cc60c7401480250b260f041e283c70c8e15442c693d50a5e248415182372456481c18f9285032a112226bc30b2eed0d2e2a188d107261cb434e83951202157429784d7119a267c1a58959124222ec4f6896d0c1a214c423856d03c6310226bc5430aba135c29788d10726191c41d867721a652a449d483b9076191c396869d072a2404aed483b8b1a24841e183c5078e623c4fb8ddb12d1163634e81e91cfd0d2e1a5830926b9135e1c988d10a5e135c32385970b0a164c2c688c3129252a441d44d791a20e4c396869d072a240446689ff13f6267c4ac815713da135c3fc88530c1a25b4490834b12a114be46883930e5a1a741ca890107860f1c5ce894d119a27fc4fd815712b227b426b88530c1a25b4490834b2799135e42388310fde15b429781ab08aa135a4accf071d2d25361c988d10c8e0f0c1e38b9d05ca1cb434e88c3141e055c4a483552ffa1b240f4888512421f84a2c895e91870e4c468882d11860d544a648c3905a19d4323872d0d3a5ff436481e703d2221446489212a423c1c4ba860d13e10e4e19088c111a20f0c1e38a0d125e0e4c5ce8a13105a3b7c50e439391862304190892f072623444b88a0d072a0f0c1e2873712fa28742a28945107e213c302895908ca27e24acc60d130624841a3895892fb23041908edf125d230e4608321125e3b7c4608a1d135a0c84497839311a225c450683950e6e15144a2883f1096213c46187fb1242254618496749187230c4c149459106078c4824393878a0f1c34c86a11d32) (q (ReplayFast.packedGroup 6 0x26e48a284b92799213e332820f05de50e43f887e128c2076c17783a728ba1c14178945713851f3e1d385870b2a07f43e7860323cd1f3e17882ef0cca1e462fa89c28d9b06b449346cb935e51843f088850d9a2752178c1ff03fa0ce40ae869505de0bc42bcc5550d950bc60ff81fd067205742bc808705e20bbc399814d06761a6434a83a71d221f3ca2e81e111ad1b2e2a3892285e3242c0ff81fd0672057448c82ef0d2a274c2a7891b132e0cec34c83a70cca15e41788917074e0bbc332890b03fa1b2c8f385f513a91b2e485820f074e0bbc332839903fe09644ea872f0bea1b2c90c884f11090bc60ff81fd06720574043890b12320bbc34a89d30a9e246c4cb814d06761a641d3820f0732111490b91e5234a0bc412c87310f2115e61d386650b0e16540fe860320910e9e1778665121607fc0fe836106d615e44c6891885df199448581ff03fa2774177834706be27244c6892c85df1994107890b13ba07fc0fe891f0436272419c891b02ba05344d5892d03b623944c9830105de1fe41d348e583fe07f41078665123e086c4e4833902ba239248fc90b13ba07f48e58a270626240a177c20f073207fc0fe8301241646548e582ef04ae06da486c307061223fa332c90d0cca24ca486c1ff1219213e178884e8ccb16640ff8587054a199248ec64103fe03dc15c82e11315246e0ff81fd06760ce438a9712922f461487e823d234d242e138890a922724cc4a98c491279242e0ff890b121b627c16e490b921a242c4c8490d8b3207fc2c38664921711fc457490983fe241617d82f912031c3447ec1bb076d23d60f6947a91e3245404588b491cb61f416d48d991b2239449e8365122923961a6834f120d2366499898706a6243a297c52f1285083e107826f11b2239423a88ca91d3009c00b811e91cb08444f94325864a0bbc178937091c3141cb8d48dfb0920e1246cc20f042222fe23f8473117d0b464ea873f1446270c4a785870b2a180c0fe838b124e41242aa82d091ab6054a04957691931f54491854512391f562a4855313f91f3e3e789271446373450a47cf8e7a1f3c4968a1b02a23a423e7c5f5120e37344a547818f02241c1a4893c8f030d1c1af89148af324fc4ee8355135d0d460e5826a8423031c30b8578841f0d444858931041e258c10893ef12d5084610888de86a30d444bc8473289a259a1a8c20f04e50b4604385f2842314244b5420f92622354107821112b5083e46a878112ba237c4bf830b06a22324107896104ee3124b8889810faa0e043e7890b02060b4246ac78112ba237c4bf830b06a2083c4b081ff111639c44ad488b83fe161c2ca81fd05b644cc8e588cd047a180c91c421192fe1e044ae88df06fe0df44c0821112151e0646f81ff266225bc0968351041e258401381fd002e0bec17c897f0cde1c3438e81bb0396140c1db888b1302533c1bf890b0232256c498814f02060c4483987810476424a445c97f06a2232410789610d3a1cb44bc888b11aa24c2445c8df041e25841ca888b110a20bc427970b0c0e0f6c235896691ab1cbc2fa86c686a30d0c0ff835112b60b7416d989f119b533cc3e4351841e25841a783511216533c4c048c9919a256c46489810c9225fa464c8c9299e242a466c8c9121619040ff837d05b9232632081ff1192260446a88cd12b5235646f897f02da009c00b82a50622040c08c88d183fe428c15b9072919b0dfc16e48c982da25ac32081ff0ca261f416f895a8d9b1cbc77d420f83fe07f41078371067206e419d870b076d0846bcb896a841f07fc0fe9163121616642c3895b0d9a4f8419c8981037207140e483690422232433581ff041e454a464c39b002e4c52108c90b12b60da40ff8027002e237c08c8103042241d2366c95b03fe07f48b1890b0d2a25cc0a88027002e0d0c1ba89811262153c34d88df023252dc081878f111a26044ad859903fe161c0fe896b0cd619448b59085047a1b3234ac1690d292316308826a9187144cba5461f843618249ef861e91831c5438683711dee0cf245dc5a908123f2245bc33d06721794b06434b82ba0d2c19f48a789fe437a44bc4bf095a4962443c47f153120ee9f9888713ae3c823ecd28b080e1f623eec2b72a511f6620684011f711e1625b84a1253d1b2625984b1093a4a8a34ac1ff03fa1acc1a0464ba65206722cbc1e116ba23e22c9c5a507a1163689e925f047a474a2c2d81d1f49152e1198bdc8a5f154cbbe43c7a9ae4d5a1e2cf5b0ce63d9a1e1cf391f990f063ee87a086431c5c37a431f86ee07ac05193a8809b1cc42b64029815a5104c25402586e658da00cc8d107820c7c00c8313004900661e383c5063e4ba402683c103c6234439b89010032247c489854b2baa220a00cc04d064200642b08eb680330c7c19094c704ea1aa41e383c525d20f040f188d1120214bc00c97730b1a26843fc8545108e220a00cc9010b2e00a42c2801907860f1c334811f053e5d9c793458d86420f0446896771f2514be0f187370cee04ac3c2431f809a0f040f188d10e6e0c8418f890107860f1c4dd89170b1a3c3c2b089c10a8a220c421878310f2164c0a580f7020e25044c485190706132c76a852f09de19dc3868715183e1a422c9c3c106422344189918c809b234439b83c106420c7c480804d13764f647878843138220bc2c68c8d0616) (ReplayFast.packedGroup 6 0x1a6c4478942929724f434a894a933b16642c385950b1e19d44aa491392ae244c49b499584364daa355c6ab0922596a4bfc55d02be25fa4c6c05b2c9526262a79498930705a4a314981929a067a4bfc1eb271125f68a982b9224525e60f687410702057c97d855f27e125d6062802a92e7079cbfe4971adee4eda4b7c5b312db170c20885cc92d7139ca55867d053d00060008009021d25a67eb8409254d259ea88843b25d1258e04d80d492c3011ca9747af8f5e19ca4afc0311a3925762e2982692b713dc33a854509064fa4441495986ce4e9200cc01930f11abe00c86ae92a3006475d41678032059a094c0190251253600c947c92930064c2149458032511a4a0c019301524ee00c97be92630064be4492f803258fa494c0192ca1249600c950e92470064a7f492180324d6248fc0192745247600c93649237006497e491780324bfa015c0190055166e00c859a922b2d1455047dd8c4a1f72486c23d04924032485cff3048643da484c549187523b68c7823b203123960fe96c091bb070c38a834091b32d9487d48cd8a7a21421e6c03b07991b360ee86cc917b077445e478589661e12409c5a1102522e605e8e5a913f0d0c73c488b8ace627229cc5990a710a5e2cc8296910b171c718484f81de386a3eac6a72e9905062d28140874b04c41d247cf8e7e35fa3c8c3792edd10be307842e8f03006412a820f27f51b363988cf28d970c14476412783f6049a332c3a3160517de0eb941e8be70784bdc45398cfe5d6a297c2a52e890a5e33f8296874f12ec9a9432583ae4ce2178c0c52fc50b4639c975284b3083c4c3821b1265095e30488d484a7055ca4a4121aa2e028c99440b1824202c4051812101620b442b09662843b02f43d8412185a202c4a6782ee81c34fb448689a68167009c00b81208163038405881ff03fa0b449f088d90f0224fc16881ff119a0b6a058c0e1120e07740ff81fd05a24f8449e814f0162083c1cc80b321fa448c12c8257129e1cec192893712120bc2059c0e1120e07740ff81fd05a24f8449e814f0162094c10e80b304c307bc9d940b3920e24fc10794c90fe21efc3fc878f019607740ff81fd05a24f8449e894f0c12098405984791eee14bcbe9421d841e0e642cc85870b2a163c12b83a7126e09c449f94c90ff208740db43a7841e095c13882f183fe4cc44a3820f073216642c385950b1e24fca6487f9036e04b446e425381c20bc210ec12b11b9038605881ff03fa0b449f0820f0436038410e823b074e07fc0fe82d127c224540ff81fd05a24f8412985f703fe07f416893e1138653243fc84730f1e26d4b1996b9137d094e0ff81fd05a24f844e1859901a6034413889af29921fe423984790f1e26d44d89633137e1a9c2ad8423293a527c37a84670a721c941f3932e843b03840ff81fd05a24f84107821b122a087401180170be6021c0538253299217de13889ae84a707fc0fe82d127c21fe43f9878f0f7658cc12989bf0bd61a9c2ad86f72942270c23989b48be707fc89190fd03fa0b449f08915113e07cc7fd88f1011602344e18271135e53243fc847308f21e3c4da93291ec650bc027985d137e1d6cbe68b7281c307fc0fe82d127c2083c10d891506be17cc4d740b181c202c413882f19156074623f894e81c3038405881ff03fa0b449f0820f05e2032c49f8907129e1e0430481d12386443c3f887bf044602cc8e584791efe0aa4be942f183fe07f416893e1041e24fc48388ab0f02053c05694c9282a1fc2177c20f04aa09ca070c0b103fe07f416893e1127902c60ff81fd05a24f841078599004e07cc178889f0bee26bc3c082ef299246148e1910f01961fc43df946d136a270c3048223016602c423c89b11efe00cc030875b0e8e1d14aec80e123ba47841f393b08bef07fc0fe82d127c217ce13883a7916a11fc4e142f185e209c41d382f103fa0d4c0a780cb0bee021c5bd8f7f0cca28544e9873b0faa17ca332c1fd03ba443c0ff91c3230a0b442c380170ab647942a989d129921fe43f9878f0f7605dc12882b511763544b0c91da8bef07f41a982d1209217dc4ea866513a65ae423989cc8ccb07f40ff91c3029e0b443508549065647943f486e90f1e47a448e8b728bef07f41a98ff503ba053c168820f299253543f887e106561c142fb96b928ae28522fbc20f29921fc43df946d28ae27ca1d3c2f103fe07f416893e1074e0d1c46c901512310e9e0fe910f03fe470c013801723960aa4bf9890e85e3008c00b80a705de0bc4454847f124d0bc60ff81fd06a646148e1901f011622e448488b305ce09dc44588ae85df083c12a83a304e50b4636585f705e20bbc332820f074e086c16843a78aaa2452168c6cb05e20e9c17786651216161c2ca81fd0c06479c2fa82d08d971654c5d890b041e09540fe8665074e412405182728bef0bc417786650bee1e4448582f10bee26bc36583a705de165436698bb25051b362ae89bf03d24e822fbc6cb074e1994107859503fa086c8f285f73176479a2fbc1fd074e083c332821b221e07fc8e1816d05de16640138ff50bee065c84a80d9056a1104b2791db17224782365c2f105de1994485820f0d96246448a869d0d991b2e17883a705de1994485820f0d960bc41d382ef0cca083c0fe94390ff21fc43c787e128c21f3c42782431fea08f40bf914f0882)))) (q (q (ReplayFast.packedGroup 6 0x32041c18c330e7e0dec62a86a103d209dc62381cf0e3e0bf413a83c68ee332242a38c828ea715442a28c908c9f193c2a181c92a2e1c062b487010a8a151c3a7cda308ea2bb2380c5650ad21a5423a96088d2b2b9c2a88af68c9f150c0e081c903461c6438885670dee110c2b5864f0a323b9a327c543038207240d087190e22068c37b9571087a15ac3278567094a19ec28c82ee8cf715942b48659ab9a3672327d5710ace146478842778cf60c0413b94170755190e72a85231cb115e63ca945885df3c142918f1084b7159c2b295712b0e4bd46504259859a3952127c24f1c72381415b8e10849f58b475882b51cd109363b0895e841b141c9ec420b8cf65cb20f9c8c12fca0bf438588fc83a341ac11d9208836b06d45c684fd170d06d627f8da482a7064498b41258b5201042558658819f25ac09984e881671824a2b40178166005c45780b1036a054c4694017836a02cc45f820f073202c40ff802303fa005c05680cf1266264c0e8898b06ea0e0412c8987121e029c0a781d90116093c80d81b7203a049417482f9130907460e8873d132107461d1893301620d0cc0187f90fe21e3c3f081d1121e0e1404586952c66263a0e8c933041e02c41bd898729c21ef44c740cf8162033c0a9c37f05dd033e0da80b1019e07940ec89dd06fa24b2067c1b5041e095405880cf13920dc413940cf836a255c059820f015a22fc058821b03a205340a7815502ae054c4968a1b06fa277406787710ee61efc3fb82230e024f72067c0b106fa2774107821b114202b41a181f329921fc43f987bf0f76096c10687b9019e0934019804f041508362cc8027002e021c211944f0aba0834c1041d1841e02b4127820f073207fc0db812503a20be44d5424f841e086c05883430f8a1fa410fc2230e0a51620e8c12b120506d60e8820f04aa09cc46588ab0bea1cbc1078609016622bc058834306e20df445a821f0369074605980b105de07441be847f1321074605980b1043e093c1b8820f03a211fc49389c301165184a4b970e849f1adc058899112660e34487872f0bea1a544c4898e843f008c00b80a70d6e22fc2c385950a8615e421186030899083629d938d2761082e3a987a707c104667fc9041056e40c2059c119049e269405881ff05de0ecc05980250702082c90a9143111e0ad43a789a08417093c0ff820b0e9e234415c82cd2241082e2c385950c06269412788a90232083c0ff81f3114a24dc49e889d12ae09dc10f86430c9e4484818919124260834a8295b2816702c408c824f134a008c00b80a704160dd444780b3127a23c44598ff8911f07fc0fe921513d224dc13b893c8417008c00b80a7134a093c45482a50162161c2ca8603071a0c74447914324ce082c820488f854a02c41c6831d0b0e16543018023002e029c127888f114b22cc47240b391520a9410781ff043624dc13b80b3242a44843e0c2cd2145094e35396cc8233093c08c89a5041e16640ff85870b2a163c0fe895511520bec17c821b0e2a070c1a089c6849f046445288bf01620d0c107859903fe161c01185950b1e07f400b87c105f60be450f871503860d044e3895504a6093c50c944f014d1f0608c80b10b0e008c2ca80170f820c0c1868997126e233c4e3837306ea029c30188c6919f1f0418189371346269415280b1041e07fc0fe821b049e233c3d682ad058a42423e0c9a511ce083c0ff81fd11b6238c13b821b119e0b0c885424f914a26940588343041e086c4639385119e17ac3e082c3049d239e473888f841e2294058834304aa09cc4a7893d12960dcc1ba890712ae07640a8872f111d239e1078255016209cc1d98943004a239a4a1c20f04aa09cc05885870046165400b80a7118e250c30148c783fe07f446382c3055a3fdc489d10b048644ba463c9a5119e231c11d891184864602463c9a503fe244c81a4119914a02c410781ff03fa04641878305062223ac1d988db133a192416182ad058a442c838821b0e9e251c4638ff7011624424cec1190622236c4d2820f119e086c4a383050622238a4a3c1ff03fa0bec17c87152ef6239a4a1c37511cd244e4d282ab055242143a7900a919f07fc0fe91c90552447a3a7c0b10046005c3a741198232193446789428233269446788a5041e09540ff921522860ad485d8273054a009c00b8119016207fc1c0891312ae4cc417c88db128e2674396812503be140cac448cf934a02c40ff802303fa005c4679215228627a415a80a7032a42ea467c20f134a02c412a82731152086c1d985870046165400b86491166231c0538ff911ca23c41ba8602918f02c40128381139122ce4d288a9016207fc011801704760adc16690310e9e2342454c1ff03fa4704a28910c914b02c41a1820f073207fc0fe88cb0c12233c39a88a5118e22a445982fb05f219bc38a81c3068222d435081571156541ca2c48a9914a231c46588cf0e6a083c30489a501620d0c12a802303fa005c1828677295e22d413988ab06e60dd405389ef11a522964678695116a22fc0ff88a5134e0c4445988a905f61c54a2749a784ee083c0ff81fd114a0c0c8e0821b115522a645489a5054a009c00b88a50232040c46890ba922702c41c083731225269615285990b0e19a24d0c1ff210a42a415490ba917f268445f847513e5268645f88ca933f37b49819580911f) (q (ReplayFast.packedGroup 6 0x704a79471f83822482076c1c101d91c660e088988df7070437d47118382226a380c1c10e5107560e081d48cf7076c1a4989327d519ae234948c8c9f07044c683f48123003400280908c8700c406690008b7b09f4a1145778aee1072177c3133081073e1858672839316f442641c1a786190c0e781c114d6072417795a11dce110421f84330c9d049631181248c9f073c7918f050b9e37fa321d3c3039239721eed35d185d0bbe1fd82ef07ba3be22bec5c90b3515a6b0582768acf00cca818801049d159612489da8937127c1dfc40b16d5093e01995b8839f073c1278ec9077e3ad41648e48877f073c1278ec91c920b341df424f839e093c74f85650b5a18cc15281c114d619ac376849a8acb16b40e7824f1c663a7a127c1cf049e0abc724424f849e0ad40e78e48849f073c12783bf9c2a0704535819930ed093e75a81cf854a070453581cf077e093c73482bf28063932127c1cf049e0b0c74241cf8e3e073c17f824f0ad238241608e3c849f0a940e08a6b049e126c1df86ed0ace0b0415485651c21159e127849b038229ac1df86ed054a38141558e450acb18cca02441b848657721dfc3bf1cd20b1470243bf85820b0c71c424f8e3e073c17f81f7054a070453585652ae215a420d8567049e501c2be82c305763c6c7588eff1de63b6c1df80e7295a16f42d481992a820a7c19685631e66188474d86b70ba608f49a2457d8ad2106c0e08a6b2ae20a9472c8e691c8a394415f80e7295a12ac7269543063a0cb4aa08def1c821ecc73245678e3e073c17f85690392159a2b4c1c114d64bccade8ea31c8a0a9c72645679e520b0c72e44cd85ce19ca24ec23d1bd9126e24d849d1c2a0aec70c449d85820b1c75a449b9c92381415e8e4c890b0b9c49c441b855a0aa473444018b860fe21f2c99b0f3d0f7620084031bc50f1e24d843085df159c2b4988084ef13341f2425b819a3aaa12ccc370a8e30f2127c5670ad2104cc4041fb8b4e0adc49541d394ba151c52b41c98ace34ea0e0c24f04b6074c0e78567038207240fd93c304b234ec7738ebd1cba0c4472f41fb84b607ecaf5424f839e0f1c0e0824f04b2074c0e482771bc638b40a18ebc84ef09dc70a81491b9109de0a281471ba9096612d81fb1725093e02383c704b6093cab5825903f6150c38c87110ace15942b4811d05b234ec37b843504ee0bbc6ce43c7882a121213bcc7907b23c1422a8ef884b707ec13b856508e65ef2127c2590a861c6438885670aca15a4378825b305210d40108495049e0f1c78d84a51de50f1e25383c684b307ec1ee82592b950f762a285650aa6154460a425b83f6093c12d827708aa0f742a285530aca11bc5fd427784ee153420d425b9e1a129c12d441b8aca15a42a98c0487bb0f74253849d094a3bfc794840f1de5096e780957104b50f761ee84b3097a096cab88f111dea103c77143dd9e364dec77f42778aca15a42a28c0484b713043ca425983f615942aa8c08849f093c2a4867a849f07ec2b48c0b08e6300a0fdc543038207242b48723033e028c447824f0f8a5f6c12d824f04ee3c3412c81fa84ef150c0e481c10e46067c12787110e3210f437887f6849f096c0fd854303920704391819f2ad6093c25484bf1e0210dc771424f8a8607240e08723033e193c051824f0dd61c02127c54303920704391819f0c9e55ac12d81fb111e028c05282770ad2093c1ee864308361d3c78496070afa01523a7c569047a15f402a8d772c0e5b44747457d870215f2321c54303920704391819f04b6223c72a94872c0d096e3a787e9111e150c0e481c10e46067c05185690c86096cbed46438e9e1fa420c854303920704391819f014615942b486432bc91fa60fd84a90f8a55ac72c47c583f61f14b0f474f83f61d3c447854303920704391819f014615942a287e9153a041c51f47e98a8a07ec44785650ad211d4677810717111d3e2a181c903821c8c0cf80a307ba093c0fd888f0a8607240e08723033e028c327856908361fa41c0874e8fd315a42becd6908ea2b0a20dd7db06860b0415a96750fe21f849ab841b08ea2bb41bd8ab88837368c1bd8d48849f1adc40641fb8a8607240e08723033e028c13b85650ad21fa40fd8e291c0a093cae3843d1c1a08f471a43dd8aca15a4af2424f9c4a148caf241fb8fd2223c2a181c903821c8c0cf85670aca15a4ac392f509264dec7088e390c42164471081fb2c0e0eec712824f1c0a33d467b8ced0b4e151c1ee841b0af91fa62a181c903821c8c0cf80a50ace159444e8e2925ea38e43cac7e90f292276253849d094a38e471683d91c39223e3278383101b150c0e481c10e46067c3fbc0a30e011f1639187e9098212a425f8f1b0f8a3bca3f4ce39094e12f47148e1d0f8b10549df4795896638b2391c7230aa215143ca85690aca36a42398dc08e4719ec2a38569101a193c0ca867b070255c40e981c10f8a571c06a87228f8b150c22494070ad60bba3dcc0130042047a391c72303a609ac1394795aae2193c0ca82770a861ee424e84a7094a1f14a0387951de51f166ff8f290dd63c8c12493c08f7355c4327819504ee37ec3dc8f1109663c6c3758f17049239623dcd5710a86501c77184bd1e361e563758450878f12f4771427784ee15142b2856918f611cc64742778aca320c2a38c890c9e0d0c1c08c630ace) (ReplayFast.packedGroup 6 0x13c8d0493da4fe24f48bc4e238492403a710cf3b1ec209247d24e1d848a40fa70dc247049240da70cc249248d385670a824b047e475a70ad2390486472a703cf6d04923d024d9d5d11366090cbd249b39ff208f480e464fa4be26cc89e4333866a381c1ce88a91c0e0ccc3274e118b821a1a5f5c34706c22faa706c35f06d60d4c6a04e0980ba2532703c231045e1624bcf4d479a8e359c1aa8d349a8f0d841a38d469a4b34945c08b4f06122d9a702c35906ca0d9c5fb4dff8c760b726fec293070d3496acf8307062634926fdc415089137be3fb961a9bc7051c0a48f4896bb176c3d84a6b96ba29aa6efc04730191ad62ec86b49bb701fcb504dd5865a0a742c8963a9b9b138c380448facca123ca8f4bc18b5633d24b3c967088d2c065e08b0102122ca26e4c5a50b525d7c8c04dc58f8a19a26e0c5ad0daa2002358c3410d5a1ac26d4c83b1881369650d90f29b474d9c0bf4d9d8b5660fc71f86e50db220026bfc2870715304eafb85550a8e304a6bbc685126135264fc8fa48a63456c29884ab22dd329e65393309a7b170cc2a4d298bd225424b4c969081a101c7e14d1f8d5a0d02679c71519e534762ed808499eb22943014129813204a219ac5e5066933ce2f48a1899e31accb614cef8c0217fc50c416182c2075407583408b0f16542c38602941f006c5074335866a08c2673c7e92761338e1a0838a99ab109c3d848c383c6230a655d72b1bc22e521d7c3af264132960458bd0994307041fb4c9183d6067a581c6db160531eeb86849298f328643804c3b871606041c242b9a286448415c9072986f13c4be340cf834e033a508ca1125bd307e25f88ca981f232c26193d4981303d40154c058bb21ab42cd4c039cc21a042cd4bfb8a8e49ba49cce2312725d448bd4bd3898641924eec9dd1b012e4e0f18dfc8e07079c4b98703268d02be1cb80af1b891a5634a85450a8e2bb25c8c1e314691ac6358859a970f0a641a086b309252dde1d088a926dd2dd62398ada93af275c7ab81471fad2d769cf8f35028e3d025a2c6af2f192cbe25684c320bd03b607693b0962f3fa47f884ab1fd52c0e373870094d74e7c79d4a27a9c65712512cd73172a0c1c6964a23944612fc2609248944749142619264944312f485b4a1f898613049524a1d8a262baa50dc4b9097612d49564a198d0619fc2cd4a1782ce14fa50ac5910545178e2f1870094271f249534a11898613049554a0f804204ea506d15b20fe12fc8bb4a078e020d04394868693ff1b64372870093fb27f47d583fd1f5127f6201840924d127ee1b58b7493f3102492349d1829227424fbc1812ee91f3602d87cc93eb3df420491cc93e72fcc1a98d3c93e332941838b3693df045449249eda12e050c8e648b780ee22dc11749e380ea029a4eed55b1a3d275e0a4814321d9275692f90b9096a498a4e8c143218927367c48143213517ce39f85f2939711bc56049c9838a06f40d049c78ad6453a4e2c9c506c20d7c60749c59aee0dac5f849bd910e33e24b3c0770bce4e9c4b38430883b45244de806d0839270e26182cd083d270691d82cd215526fe36e87c4937b452422a914693775e2c49449b9858a454a4dbccab165e0c4c65a49b58e52166a4d8c0e70055134e06980d103a91346421883f105e20d426884d30e0606bc29649af935e26c45178109145126c60828107149526be51d8a99020629524d6c91d0de126ae357895c934f0e7414687f70055265e1c796db05bd038607089d911d60c2c4cb49a5810a00aa4cdc4791335044616082c522f500de01b877b0eda04424d1d5592faa377a4d0cd6d060e34a24cec2ff0b8217324cdc46f1a4d264e2d394c2839f1d640e78b769323168c2d390f4931f245c274498d8bba5cd24c5c0391d51262604d802a930f0c4c5bb4985a77611324bec729053d249e493846f124e11e4678496b9a0211cc677492d925a25ac82c823b23ed25ae11e8249204525762f1843092af514c55f49558d5e14fa4a5c25302d5251e991942326e5250e123893d848a418a49cce23059a0ad491449379ff244fc0b8907292670ad4160920e925b3ffc8b38243222524ae88d9007048645f2493cceb08e6339a490c23d226d243e2aa854717f523ee0b281610055208e29e84308f9b1394a45462984fa50d2195d7430a0e154496d4329924a035217ad66f067507ce1388c2e824f50d4b92410191f625f483a40f9850e0dc40f9406f8d42077428995f9107e20d49af83bd02a214b442087890fc2210c3eb83950e6e58ccb1a832b065218a4a5b806d020203e40939531263e208c03787cd05ea24e2483d4b528624f5a481c32d264523f62d4970691e3247c473c78104d51216156848484b700d412d48e5ade2125a469c18303a923462758133023d233e76c82b71d41232e46588cf21d212f486748cf894a129c86b48cb99c643ca463c6a906ea1bd2460c07f03a922fe34e8357316922d60f6815d06e60672459c5b100aa180a457c8af116605240a2907291673d840a38f46915f49e47b648ab99aa198a0e0c1c1131922a60e0895c914b0704715427b838209ea450c1c11ced22760e08e2e913707045e948998382393a447c1c1316121360e09850901b0704b1848018382608a3fbc1c12f611fa60e098528f8b0704c264795838259123a7c1c12cbd1ca60e0946e8e47))) (q (ReplayFast.packedGroup 6 0x557270ace151cd240fa70ed7612c02039407184d32925251e71791408caf195c4a38e1d228141860e2826aa0bf30441514e1b808e60ba419c6eb1b9519761eb80a10091195e4a38e1b1065187e34e861e8ae719742b986568e23034438848458bea078c39b8555064a0dac74f88450e0a5152499c9332169416e13297aaa0b34464120914ca09324bc10e502d86b24f32811c9d7115e0b0411e909aa03f022cb19501d9f461af47d240bb81765d1a80dc0ef067d3806700914d057e45ea4e0c9c12265403689e923505924982804cc110541251e81b9133049248e2314c629128d3c3649784649ae335c460ac5530aa23052258c4b10f9539dea71885093c31644786493d927a278473b4e4da21e393487e5007abda299a802c4a1097641f23c0c781118940068d791f1251e175494c4fff84ca1ca260fcc1f15cb11cc23f8ae49feb12bc9684feba2de41fc257917a93c3092c4f0462ba2de18ac89549359fea24d27e6c7472bb12f16304860717893e4e7c991609f5712848274f93a2b612848ac489f896e12849354101913e04027c5c1510a552f2e1f484250b35064e0e18bca8313064c0c481d4947311bc63e43df947211fc1ef41918322061c0ea4f83873e3044a584cf38e3a33ca5d5cbab0a313b8e150978b1019307e57d84751b5930460758ee293e730444f991b290470a8caae8591104524fe214816a919724fc46584c1183d140ebc084ee89eb13d42814f7f8b62229436886029eef2de4674810317f13d5e5b4847316e1178ebc587c48bbf177c2f14e8b9d1610c27a0d3632f2611bc5c54a97adba11fc2398a968d3f1a7c35d4ced99da11cc67c4f3986265e1a672c36b06be339251cca4108e628e278ecf1d14d93cd637488b2909b506c426450398e22c6c2818c7498f30e7c63c4f33ac8e34ea794d06102de43aa793c18111413c8e9d8883a9e431464998836d173935fe1718d7f05bd3c7623f8c849e3711ac31fc71d0e2e18fc4974f1788fe298a78ac4a525a53c469368d9b22993c3eb11847f2bda2b0a786c5830c0506d623981b49e174a946cd9176980f301c23a8a589e1324bc2354f0794322512770c2fb0cfe198a702ccef197306044ff4a099412324a5e5c1bb0339096e204825a850310141404215847608525d6c1e11971287e50f8bac86b738141ad4a1f86b22f2a4b1c4bb143d12762d1849c816f02dc4b1428386260a0a20dc03b08351ab63568ee09e0b077499e48c78e82231a106c7370419221602d88848053076401443898e5e0e22780c37b316532e627b983686970dcc1a542838a060a0a177c50305dd26ae0f48cb892475dc449148cd887226ac4664effa4024ae48dc85d5258d369616382c92175286e5df8c68896312c46d247cb9dfe286c3e54effa54a4aa426090d09df73bec85684a324813bf68ab90ff22aa17548884da5896e369277dc49f097242ca72ece5d08953be616f884f05c53bde17e97711235307e2548c1f25453bd617c82ff03fe28624a2d77112893bce1888d749de30c3c1868b969dd30c345c04d679b322e0c1898d669dcf1fa42754b4f99960c041868b4e9dc703bc0ea4ee1851e0cea607c0b11249254e48b84ea846f01fc11b493fa7aa303c9f188ca91b7236c4a98313127d3b7eb9f8b252f0e31a263fc31318fd01be2a4806e9807300c3804ba9987a2ea46174c2d98ba30b21adc35b2eca31aa366c3570d993b768a68df724d90d761ae8b189db7076c12f4c978f8a5212641c2872f092efe5de8363192d1dd61a4877497530d8c5d4406783c21ce412f812d306e19d40338c82964f045408b802a86bb2c9c1b18afe81ab07ac05180d486b70d741ad8bbe87531ce41d44d298e2a34a246fc8df071d3b2e74b82fe9ce32534738450f8a1e604a69cd511092e33c25f8cd3906a62fc2764cfa9245e050c85e4ebda00e08fc88d4ebb848a08e48154bd5a46a44f4122903c912b56848a943cd807622541e64bcd9c0a2f341b08bd49d730d4c5e64eb7892e20ea75aceb31d1208e47234bcb868e0d7c5e54eb1a06e44cc11d91ca9d574794823823b229d3a9e2d886629d474404751902904724012751c23f048a446274fc73127393a6e0518e99a652324274bc94129453a4e2aa86ce909b2134c2a859a82cb02144a681650715124624881229cb3473481c823b2269361e11d91ec99c739647b84c01832a338c1c7490f921e361c6004c158a8a3052716ce2d220d38d671a823d048e461272cce591f153a468e59133047a48e2476c8ed220d0d061c5838f050e0d02747cd3b17b93a167428f5d04823d8a742c23d048e3dfa73fc6fb2ec139e60c3832f0715338e1698ce2926b412449a823f048a447273bd00512864112738c8fb071539a680e8241206d39962bf858b0cc53976218853508a1396e2048b6c9cb308e47da4e558586107a715c4091c5539467288409081a47b2728cf81080e3e22727d825240539368a485d5228d391648b8e449c9302840154e4592363842720c5132bad38f606984d30382221271cd11d220e459c2ea916c8e97467492692530bab17543a54e35a1ee090487e45f98b4212f435e85f88e9701c422a874b2be538c616192269c5f475c11c92389c5b463c11c91a69c57013cbd94e29847a3d92706cf67047a3e0a5fbc5e504612fae7068beb17be0d545fb4e2580a2) (q (ReplayFast.packedGroup 6 0x298299cc51904e660d454b53378a3209ccc1a931f85962a5a98dcaa12fd211fc98d463b81ce18ea951d2e7249118eeb4e863b05353f4625b8fd0a47f1774bc2945e89cb13940ea51e383c6478a077c29f053a03bc9d54eb99d463b7a617ca1f19a63ae4617523da072107c7fc426984d25d1a75dcebb1d5538268c292a31685369697592f11c12068a4e0d197239a48fc2ea923c9373450c4ed924885970b2c15fd31f057e26e483a42bf857e0af484242cb938236948a182cb20e54cd609a82f0a65f301419f531f85820aec16190caa63b3e9c7cc84ab1f3d049689e92612486049492b503b9ff2410481c8125207526d62e489bb136937366e69330a63733841898b46a62b304414d505d9fda4194257905c87db0fb42735061a0c251a2986d49b28d14c0e0e29468a5ff4dbc1355005a00a45d425190848c270fa43098464a5fb1ec4233861307ed425e84b9322952b4b1c54a8ceaa5f325d4977c92f0f614b8eb58819ea5bf43ac96d84af259d4a6eab3815f25354b56074898ea52f130494b5293a5262a5a968cf0f183e191c5715295a52a2cda965c97508d54b1e23c847b153d4b161ce829aa587059c2a04953ac02399c4a94cd5805625d466a4ac195822b22960d56d0405017e019805e9bbb044c1fe84091bb939de2098e76998334f4c1f4b379546292c3668a90966733045998b36a5734ae448a4cc18a26330295cc3e7152d4ade4ed8e4a98f324a463c51b78da21b7440051ada36e46b47c992a91f7e169cafd51b7a36e46f445d8e4aa37b3f642558fcea36f46f425591b6a567045c48b9288a56325240ce4d4b88fe11d46a552ad949611fc5e852a38a262a82599c4fd0a262cca505c7370d21227e44f8a0a8a671fa4299423783464ea411b50d1a0fe2dac86852a1806a00fc7a3529fa512433a94ec5e30cd14a6e9dc95670b16255294cc4d9092d4a5e25e90bc85fb432c25f9272833b07140de819c823f1ee408f891b01ce0bf2560c47308fe2b02429c60910a54a5623f8c12a527307c3248ae2a5171cdc398873b1b8525d6060897486431c3c19041fb9be6169c104952703f54a06608889887271c341c94a5388e6294a8b7d28109d52a5623f8a949c9745bc255917a919f233c7255289831e06140ea4dcda5164c82299d3c70a66373493d4085830a045c0ea8085122d26960e089a4a2e3247437a463b8c7653c278acf15251245c293dc7e927711e16bcc970a8d931b243c25171b09e458278ad17f22e2457267bccfd0a8e33da364c6c91e2a12f493d4f158d923c549544d038a8a1544681528d8e1a4a32768d3211a7518e6a1a97250c711e167688785255a127c96a463986760ce431c96f683f307e4863529182be14ea478c28d11e14a3638a871d18052bae575847f1b714a2eb9294352645409e0789026a51312f42529174a5074c3433952818e2a1c743908c02a4f7129c94e4127824e557293cd14f20ea05c47fd4e4388fe13cc2848a3c96832a845a0831319b92cbe15382bb1c8515063578540962f2c5c597950120ad1a3639b868ca4ef24743794ce7873a339c974526f8e520b72460c07b118149ae08995a10e4d49a69718fcb802a5a52582c0e7101927ee4fd8fcb160927ee1af89fa9f8f2e5c238830f168534261858d08865f0cbc17c4d5387ee328400d816a997f32fc10d8d5287bb0f7425583fd1f8d3ba60f28df09aeb3e9c20592489a5f34bc1838d749a273524b6982491dd240e2665c01d019230425a7cccb169e2d9c1818d129c8f391c1578e9ca4a70d84a7446c1adfa499c36092629f970d845884e85aeba2c6a671ce8519c50f761fe8fca84b330b412c83dca44b079c0264dff9bfe46328dcc5d323713ba62048f3a9abb3574bdd8ee9154148667a984c31fb12f4e5e98feca42f0b249244a238cee3902510ca23215a288485d4d8b95ae0c4c51b4bd9811619963328bd9160a0c2c5fa4d5dafc235925bccd8b16f20c4c6ae520f84a65712904c0dd08120f0a900c24713b527761b5835f13b947c65338a75062628aa8f2d6a7163d478e0f381dd1451478643b868c9ab30d4c6ac4be986d60d545f451dda1aa050c7e151c9806a01047b051c3b036491a84dd137221a43ec2ea91389d234914ad0913e928f251c84d8e90a38344ccad0922e90b32164c1d4ee79a7a166c4a88ee6a373168c9a78208a3673e9c1668f4aa36344941569160a34b469416182ad1ebd46967ca82a91ee54686940926d095649da8c8d20d226a0adc924518d85ba562c17151858a0e2a828b6d24313b644f28b5d22f13b644ca8b1c0c90df50f0616c938e86370c6c1e08206a01b304414f47cd9c024032236c7cd08d944be1f7805c845708ac135460b8c163c125bbcb7711892c7658e8b22931302844c45091a12242b425d9248a23f1d3c2cd511d94320bfa1f8d6f107e2595c2e382fea237532c75150df8c2e437a880c23d2b4247b282cc2fb0f9a0be2814d02920b2480c11f927ea0b3092c12191e2a05340a483182412089393e82c8e4f048e08f48f150e5847a47b282cd05922f1437e063826aa1bb010c70e8115013a00aa86cd88308951e0611487809203139c48084e8a1a74ecc0dc96eea19f0044c3a50a7a86a0a8a851ca1905f524468058911223d426e12082472219425ea119724a12312dc25c90ba9cd317d45d34e2f91ca) (ReplayFast.packedGroup 6 0x2186b11847f16e90e86b3b89e1199d021611f85b3024a02140c78c07086a110c97587b1034a045497883d7002e09cc47385dd2bce44741c996f30f3a13ac69d86451e022f520c7c23f07ae110c2d98125010a0e841368719031e269238cd45f118e579a1d0c23f086a0f5c042827308d2063c75e423f824a021400b886105c60b74073823f073622644f083a1087a387402181830e310e8617182dd01ce226499b423f810a2184171801704e60e8411f8e1d21ba062c0c181c1082d08fe139812510c208fc22485db04e60b8c16e80172c0216ac2e49007180e5d6414795ef29be09ac0e288cc847f049422485db05c60b740738017305a3c3c11f863d200d08fe092844905ba0214364823f20773684b6450078b5615f211fd0070c8a4e9c11f8bd49e1f185c506c3eb19a92186042812507f63c3c430903b023a0b2c7048a0d137940eea6780a5031e1f345509345065626f2430c085024a3c3c13684490bb609f481d811d05963824430503ba99e62ea787c08504e63c3c21e84691d7a38240c7804305953c3e1398085024a0fec81d8f0f1c1234ec0c782cb25ca60d4b788013023a2144b29969ca0773b7cb80916c9e1f2f543e6931a999f50040f6946b0e1a333c8c64c41a3b608ec8214b77a8461a9c21595ee941b2834ad087ca936b4a6c2c193b8912b47a411d9152847f0a1c780418f9c120616165958325c90496222843f010a0fec00b818f04da2ddc15282e305ba061435b85ff0c021d04a67855b27665804b9281bb299645bc69d8ea3024a26d4a668c4113be46b495b80cd1f7d06160c2818f13c2021421f8b7705c60a94222843907f6005c20b85ab12525364af38f0f200e5c045718c1f14a60dac11f868b112a49ca803cea30c893c3e9a487b12772625c2b14185831e2784042843f16ee0b8c16e80e70872005c0c281170e3307b41cd84170b561c640e092f90801373616587b525c92dde0c78085087e111400b84170b5617245bb85ff299e4ecc08e81bb05964474704933d17aa3016b6c847f2dad2dde2d58085088a10e44f098bb2eea579c5bb8dcd180a24544304dcda6925bc475e90032571301616592e5261e57a4986840096ef579c2228017180a26963e688619d464cf20c7c085087e3c3c17182dd01ce09cc1d0844507f617ac00b84170b5617240c797cb134a17fc371859b0e525cdc302826516ee2184b648f0128252dde7518dcc934b16ac4f0874331765364af38b772de22314981918c831f0e842228439256215840c28117031e579c4d24f0f84e63c3c21c827308d2047498f4f0f887211a404285ab1e1d400e165969d25c93c3e2b08e3f002e579c6028ebd8f9a2a5a6e6cf0122d930166028e091a760b2c6e694dc980b3014a784ebb8f2e27764ee8664999f60b4498967b013a0562658c3132f1127c64f88cb087d70fac96549b5851615f2322d729199d140e8f195f8847f0dac11f8f97232a48bc81b86450c8e013c045959481870f5c62d40858186021428182e30736387400b80c3010a140c13689b505c60b740738eba936b0b8c16e80e7073617fc3008741113210e428c9349136922669d981bb0e820e6c46383210726226275dc9e10b5662ecaf385db1e1e37ea44cc2ff11313aae75d8ebd1d553c3e28c85632de2429a5f2c34717c9140e281808501863f2cbb082e2980f0c84bba4a53980e11fc5298c069c2f5ef42a985451c2d23c614788f08a07146413998351e1e0214061801705c60b7462d96f12c020f5c42884490bb616ac2e484133176254428181270bba5d62787c0c305ba1464061808504e660d41d08255087e150c26582a509e20fec00b82e32de2580478091c11e1e2b8c2d585c908264acc32392d10bfe1b5c371975918064c7481d905b019a400c803423fa08248ec11f91d8988331041858c46810b146404280c30e335004385967713c216acaf396f130664632042c0c3010a14648238017305a027448b827305c60e8400b89490e314ace927971f233d411e06182dd010a4bc428c8dfb0bb64a5430083930b92104cbc84f01956611fc4d140858ac2278422284390a32030c00b82e305ba563c139818f022a5bc44a482a3010a089c9594bdf87360c844638741101905664a681a281870564061840f086a536c4b08519311e039c9728a9681870564061811c93070d9450f834d17bd21d61a882fe8187411ca679047130610f40ac818b013a010c2b0832101863c04c1e40c3a8f2030c1398469152d030e972827310ea030c1354983a08e533c99c904702b21584978839325ca09cc17f94dd0c76260c1138e76902b004c40a534fa0b61c026a0c359069a0d9c6a0504782b20474823815926a6010c21e85192a5e4d3a9a9d337208e27840ac84390aba14649e3934f952e0f9cc47533788924a562ed98baa08f056497289e12d3a406eb78851882b3056421f840f086a406c1908465263d406e0ac8435081e16cc00b89e11e1a4c7a59bc29f20360a720acd33726a6146413682cb02b210f49a74159802e056427885eb152e26f499e844907ce108c465827d0c722cdc1909857276505660d294cf014a3b540f6963713c20684386815902be253424c97f6966f4ab459b9345252a022c1b59046a6a70b2c99b84390a324d3e54b9349a8420f9c0de84650e1e0eda9a2cd0708fe2a8a99ecc3908fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f685492e324460ef48c9804f22620f4401e81f5096a48a48f79035019a01b40b8808f0eca1d9c3a2875d01fa017a971d2e322614a962d48459020e56821e8d0a907a24d4c7ca92a5243e10442d792230b864d64b029034a6b3464c0279131019a49a4124983f24594d4e7ca90a922624a9490f92e3886e10d42199035245a48ac06685a304925baa952d193009e44c485485a90812552490a5269877a00f40fa806d13161d943b3876d0e8a1d743d3951aa2b3100caa443d1a44244c4854919307a2487c90a8f9502860b04201824f2a261d6c2d18747245a57cc21a922287a344c4854803d0b520ff41e888090f524562926c40b04fd473e12a827ca2b3589c90a513b80a20ffcc2e46bb88121aea88fc71124d11eb60ca87110f5937b65308a2b0606298a3dbc0cd107255ecc2e435780d61edc3b488571d0e02541ab8dec9e5316b45de8d4c9de700fc01d8ff09a3313c468c8d3a9de33f1c7948ef11de53ca6550831319bd3c7e8399135095a44ea737c975284136963868f1e977b1b7c36987c5223d1a3e39c868e97771414bee4921a39e24849264bb9a5c606925dbd187047a46ba5dac0b11b49277e01c8e6f2bc507ce5898c3908fe298417781f288db072c23646558caa277a5d9ce5f254914fe7518b0e84f713b4274870d0e2a14fc13d49ed93da3e025d8d3b10d912ebeb5f8af8961f06947948a4695ff2bfc25c8b0e95ff45642519076948f2bfc5dd847f148e2eec5d88473176602f41388baf177a144c18982ef2bda2edc1f39811177215145da534facc604729a4c2331269446e88d893c9e270a6c14e80211e25386689a8e1920714d16bb882fb0c66166a99cc37d05c54cdea5c934ea65f0a1c11a45958b2a008c218531b889609f44d94fef94124c6c58e4fe387fa366a7f0cfe31fde08f47f049e593ca50e2960c5a725812cb62d385a924910616152818493373d04431830713362cb2455c5ad115538ee92195a1227915e61ca80ad0af123960198e3a824f239409344df89be2cf2993cc7308fe29a23b5c4b7083d03d60e280f48cab19543b5905687eb433c1fa4c6198c211cc633531f8ac21be2806c81520194c6e28993f69fa31cdc7e8530f81463872906c233045e1794b454ff58bca08ca607c1eb0346045408b8c0e9e533fd4a7e8f289feb4314822817124f93f4639d8c9297632ec423c8bba9b8f110c22086f89b1b110c6e34d8180ee5232325c0a30c9534de71f95e7256d260e1f7898297c711e45f14bf58d7a3632325c1eb0c952efe5df8d8106d62fd2678c6e50db217fc6014c5388e6314c63093f51765171671f85b30b0e579c358445d8b8a11725f7cff525b92cf602d813a8e47078c0f48b3c8327064c44d81930e4516f62de8cf097c75da46334a1f88e6483450f8be3068e2fba50fc35306be34da4c1c9172fad0d3e50f8983069e30ba635d56f18d51d261dd80510e9118d627185c70c6a1a1a7c9cc571d61303e0cc8c0f25113bee38787170de5392e7e88e4b1f253ade75b82de8bf73bec2fd4fab8b466064ad9476b8ed63eaa7e8cfd11f254c3645483f6894312847de530384f2521297cc04f1f2d4b46ba1968918794b2e2dd826f2c194b16b9182e29b9337249ba51ef882a60c28aed15d047a47ba95cd1d5227e08f49314ce9a86a217c2b14cdb8b6a620a618cbcf1862336c9f78ce8a56f02c499752b38b2257a26b4cd6908e635ca958c8df06714a6eadb8ec6a42f092c7b1520d98c22ecc1a48c52a3d30b543584cfb92a213ba4becc1112f92ea63898cfa8bfb167c2fe933b264d0d6e1ad8ba8a3b754cc3ec51c19f8608f47c0500da996237a5e6d23f2bcd2ea65e68ba892fb4034bc5897ca35b09c41c74c4f84621624b59434f989e0d3c5d741fb856e07ea8b7c26b21be5f027bfc5a52b9d39c6137827c878f017473840f181e20f1a60dc7150e163dfa4c1c983185d0f1e0408537078d2efe5df836106be306a50ac32d142a5cd2817c5a711253566212821c972307a45c840f5839603d44ba4ce584fa24d2644c23d205d18a69b9862926452fa65f48d59183531966328c6b28662eba62ac23d23b5033ea5580ce979b33945e64c4787ce3c32560cac108fe5aea5c8c1e7172125f6962897c9867311c6438c891866312462a516380e603225a8cb5116d143762549240a1a72b8c853cc1f0c8e218283ed249056e4832604d237227e0abc9084b0f893e41f2362c72d0d8925364a68c0896172c2c58750478802105a313c62705c535066a0900325ca0e7439443e987d23c2275ec7610012018a5c2cb85172a11dc51d4d03ac02458c08d4cf79a0633da723c04718b538f615d92169b830b2caf492e49963103cc5749a199622682461c31111853506a6e82ca896313c42584b2f965e391a694c37521a5225624b8894975b0c4c5d64c5d9a823172667c0c5291112460b1849087db1a041f6422b8e66611205fc0bf0455217e1ba885e84d3178413449b183fe26c2033c31300cd059600d816499071cb4bf34a07873a281a247c583091d00a61cc8028982b1c746944b878dc237024d3c1ff134d00662d8801896eb0de464149a58e4238f2466c4092f6522560788b8687433054a2d423f912a412a0c7c2c3245d04967868467052225d2042c23f07ae063c62d823f024a063c22180170742021244ccae30a0e) (ReplayFast.packedGroup 6 0x3d64847827f21750a0613b90f5039e435c51187a127021ffc3a3828121c21d6c20990db2be6423a3adc1cf21ae288c13b90f50eb642142b28ff1047a428412390cb2b4216ec85d8b452c751e860e790d7008242123adc1cf21ae288c5974281839e435c511908513b642ec13b90f5039e435c51190852b4208f44674277839e435c51190851eb242ecb3995a10ffe0a9416582a9101603f413b8ff10eca423a13bc44521e610f4870827728460cb48508f312e4a43a213bd83d2646428479890e8839f3d640e7841121b6014420a90ef07f642ec0a4908500660a043ad875d0e8e1e8443d90f513220f8447282a505960aa411e80fd2142240c847827721d121ee43d81ce97c700cc10295fb0f3e11dc7e641cfa1763d642d785cd2eda170c86d908f00a2100c5f190f5039e10dc7f880cd30ba1d743d095b32109073e86d90e108ca57cc22a8811039e36125f1cf590b5e17342e190db0806014422184351fe22ea48704bc98a46267a5d4c06d005e03341f196ac968b0aa419680fc965f276c8424a2388123d62467c2cb0552428476980fc91170aa407e487ba11e222c20a887a91170fec86b888b21b6233c3ff83fb2ce64212467c7472be6438421e8ff1210a1d947ac488b882621ee7ac90ef21760fec0a49085211e093c3ad87630e8e202443d967321ad21ee1fd843508224384af990da8e97033420688928e4f0334b5e47258cfa2d1238dc30b14451c4e34d85471d3d1bc60e281bd033d15dea8c89808ab3069452343e390161d1c02884550aee0f8a1f9d0df07e645ba1ffc91719f50fd69558fdb07fe4aea1cfc02b0382245cb26827a87371d2c8eb4135826a0be2110c22125464992110c22124b212ac9224221a5ce129c92041c7a46e48cc917920b0ab248c20b9c1970df1044e2e98069044100660e381730032233c6648dc9010e1c9c0898e7528060a9470587a7100e0fd40208725073e0e6c21d88fd079e087494d83fb13350fd60e381972c0261b2157c0e92a8505ce0e38197119e044c00c83f5055e12ac73a8ecf010e233c3938019038e065c15782c902e60b7438942af810e1c9c0b980fd1db20abc3784713873a0e6c61746f19db203f443d82dd1d8e0b9c5e443f5810e233c3938087119e05cc089801907ea03f476c82af1bd2107a1fac087119e05cc08983f51d420b246e8841e87eb233c08982b71cbd071ea9c88cf010e05cc39281c707ea065421e9193043a0a9493583fb1bba433c79743f58032233c04381730e361c9438986f5111638fc051843d24d608741fd83f51bb9071eaab80cb010e233c39381730226006443d871b0e26071c1cd86f11802222c59788bb1bcd2cbe04388cf0e4e044c02085a9003205cc0e395570e360e6c600888b040e1e9c40380cb073a2cbc0518beb17c64e02597c87b1c56375a467c1cd0e42501c0058e1b269a34ea445c39d07363174467401990f60e7c1cd80872aae0064a0381130e4e16a444582a505b254e4065851f07f63f246e98dcf1bae08e43cb40198032222e1cf92f3165d006616c80b1039a1c9438981c70e42344444584eb1a7a3534a918e7500322ea2688cd3b00152cbeaab839d073e0e6c8c98b391d3a3acc7448eb5165e34428c9d557038e0e6c0ca88de8d831b0491d92370d7a48e2669c5b1236d2f06392870f0e3a2f0264ec5212e4930b60678496801f317400786b7185a0d541b08cd295ff2bfc64e433982ba18ec19c426988ca09a423348958042532c44a518b84ca5eda898d5fb232d13962728700a22b01dc7274b558cca15245aa50a9a5f246524eccfa7056e3e324e9c1ef11bd1eb616987ac923302c41a189d913a6589448c5099830249ba81ad0350492091c8085035a34e091480c5025807208ec73e4f95854a58841654f85ab860b2a61acaa103e630d230fc5f50e6a0d5430f4eaf857e22cc86449cf8c1217d44e740bf8b36247c05f44f3941e2302268c4f30906151426893f886af168c11d803905760d5c3d182089cb74a3427347ad81ce07fc194818d0f6915be0108013044e239a018d1150062462a10bc5ad0b9900c67c2803107f6102420191eb23ea16bc02fc5c30b9900c67c2827123a2017c8fe85ad0066013c06580610eb61eac3d68fc9117615bc8f5821705ca0b9c59c8d25238e105416b82d523f200c484c47ad85820aa484c8e33238d1de60b78a46806313c488a8779006247f23bcc7790f4a1eb2018c5b5222a477c15e80311cb61e9c3b0828112da47d272dc20107c209148fd844320491de68fc877902860b1425d8001222a1034a8a405fa3a2032c3d687a70ec2462c027805f029247e416195c12132501c45d91ea8f5b169c019959687a31c6413940fd81fa0f449104765819a396a07ed1931f2a013c898803308061d9490f80fd00c21d6c3ae87470f4257cc9118435086e48b4ad9903481fb03f43b2921f280e48a47ca8403226200cc8c980cd206a485413f875b0e8e57cc21b92228ecb3e542019193226203f47578b6d2b4259cc4ed80cd054a1ffc81a87470f5a57cc90d9223048e10f491643d1a3263e54027913101fa3abc1e8921f0b521024b4795a1019a0a9481a87ad25c90f4607e85af0822620a07ecf9507a242a48c99131009e03f490f8409254903f68c9804f226242a4971922301fa48ac220843f206a48b4066824924d1)) (q (ReplayFast.packedGroup 6 0x54ac064889c85670ac415981ce979b09945e64e0783ae5c225cbce071fad2c5632f86610b3527465e592ee8e9712dc25c81ce8a9b002c7ff898c891747a41c54269a9c609f4134448793a242f424384372112274485e8f4d009e41d40198b152192168c860848b07f6104485f95f310221d643b187a900c638ac103448b93a242f4c1884879fce3d3483a8b15219256cc58a90c920ea09242d187a70eda03349a58007090e0fec44944878f4e1db458a90c91072425483a82492696001c2d180392602430406680911d5a1e7c40e89d1217a16bc3a58893218a100c85f85c327761884ad489d1217a54cca9a84cb2186121c245854d0866431a4e8cf4d20ea2e5c862840b162a43242d090ab13a242240278458992f002c64b4b9780162c548648409172e431cad089db0aca0a9411e8fe7212a01dc82d82cb0cce1b7c64b4b97962a43242048035270220243b187ff0f560f24ad089db0aca08f47f39095172e104c85f954d1c5742ac7969088972f2e5c2d685cd0b7642242db960d009e5a1270ec4bd039d34be993847914e52e5e85e9075039e0b2c94b8e5e962b2e5c85e8f4d08122c548444b9788863f9c6978411217e2e5c7a684350f664302697cc2720ea073c2d38f4d2112013c2218fe7172e0b2cc3d4c278016334c4554b9787f63d345a88403217d2d462e1983e962b002c83a85a91e9a013c2f596732b4211643ff82a50f5642ac16589d1060619cc75790bf0826334a31bc637162a454c1249286962b091412591808c6f402c835824720950af60058636854f0aec15382bd20e12686023804308a10cbe0e1832e90a70e6442948f985ce25aa184c8f92b922d4c184847091f334bc5cb4421962a23e2005c00b084100662d382cd184d002e00c85af00165812390c9a116a22e320e6c5a32a25002e00c8411003210540e68721001613b469d4de78cee282a3d1c5a9007608142b287a310ae379c76b4b4f903211e45a74def809e032c4664de981b2042a00cc0190841379e23e933e9bbb1364c404421a6d254e200cc087003210826edc2a5059a0adc7f2969d2061260639e8eda804f009c00e81151301090612091729baf25d42334dd389fa57e26e8cfb308663eb21d3c3a7208931567d88fd90d7e3f5a254d2a70d7e4aa21d3d0650d7e418a13bc277074e130425492d297ef076c43849638f96258c25884bf25b5164e7bf8592944f4e9c13e98ab144d0eee204883c83930eec0e44193833a064a120c241048e3152120d1110482451259dcf37242e3dc2236c27d11362fdcbcd846d0e01026604c81831236134a594cb3b1652086c5894dcf84e20e125d4c1512905279e7cb9133215240bc91d47b380a22ea220dc7b30836279c73e4005800a0822613c03d132654ec75e87a68abf157cb92448f8b22123a2f0c6eb184d02fe01180be87d717848c5439d806a49320b0c39d02c1007e00f83ea8e4b16643924cb18b5e32c238fc0190e3d37167fa9442909b1544426446d8e3a11b2663c375198d34462ee93fc91a7062c00c88d299cb006488f416580260592664c4151ced31e62788f3291e307fc478412583fe04924a9d87d12a5047e474811e98ef16d46e248458a262112094c1eb0251123e2cc848e87d700441f54b778ab62dda0acc0b102b13176ab991bc986300646f747258b161c925a2c0b124ed27ee00c8e1c86bb27ec1ae45298d36151c29449f781764c449f0860292d74a0caec49399ff2276c81c48c188460872426c1e30a12013231bc8c1046515f62e5857c846f180440040bb8b5602ec4fb95e70c6e554411b85dd03fa098413794d128be09f491f828f16ea1aa49d6821d0b36528c3a78d3d200e1b8c27d899b246a2f5492e903d02ea291a31bc5dd04e2376c05d8b4504de08cca2f97350026008499983770236265a0c2cdab10c60c4c7a040bb84de177405d81850c6e180406a91ac8c6f5344a518185046e177413897351bb6517caf393ad201a09f43ea86e50dde55445a28233004253440fe82f9167211246ce8411109a598424a8d3b24a2495c49c925d0a4625aa0c2c26f0bba62ec2ee82330042004ca6880bb186208dc5a28601247e069c14f8637030a07bc4348718830b061459c94a31c1213ac5ea8c34986307f4c5e86011d2e17740fe911c846f09bc11b44dfb07a41ea11bc5dd317608dc13e94d11bf6147a11bc5dd03fa1bbc36b86e3046e517c91f82950b5631e211bc5192aa21774119802100261bbc91f827d046e13c45a281fd2c0210fc62e88a11e4e0a7c0d3978b2e3a39bc26f88c103de0b2c6188c77178611e440c4c7788f233e262ec6e30bba07f438e8681146d08de13781eb0bba534462e82370bba4ff44344c5da9a207ac2ee81fd29965544a2f97470026006c1bb8869113a2602613d551137e18cc132923e968b58742d885dd03fa62ecaa886d10dba1d3c2cd863304de48fa597c6ef14731ba404249cf84360d4c5bd472f8e5e273a51bc601123a300a30cc5d70c31288e672844a932311e451c406798ee2c7c6318c27190e019c6404903946e11fc5bf48e588fe358a467c23d23b121ee4e4844503391e860af8423088e255422698a729211d6e2d88602850321842a88c1e84ef0e9c96f41cf850209dc87a81cf21ae1d6c7ac876310124292140c28121de073c86b840b1eb11d6e14090ef0f42) (q (ReplayFast.packedGroup 6 0x59ec491809d14e74bc417f4351a5f65bcc99193a705f60be438e835093e351d4539839290e7528c17c486ba99e2ce41c1856110d60484139486ba99e09bc780481d93e22cacab4421f829e086c10f4623892e5bc40d34523820a042459f449f893e4ef47de84b91f9d041e0828107179d127e7a78f53093e3d42244d20720d208ec8bf40058592169c31198890a4621ac439881d0f5200142444ed198d64204162917e9cdf3d0c79b82471e79298e83f84c322f5264e23581cb09d91d4653a814b8296298a2bdc7a50af61d4242ec03310b9167618489b28a9f00f42a741d383a615542a48af68a9f264c3d3877b0f3e2074166957f0b3a153c9924e3588061eca635c2c118d538cebe285bb04f23af21e9c5a507a520364b1880d0042302460843f587ea39ba716d33b0939387671a8e2c961f24f45874d2189a62f7216ac63305aa19a2216c42d089931e654b8ae3061e2b0262bc2d518ad27564ea838318af16b4a624c0984c608ba4eac5ad13a92f362788ed093ab1584a7289d51c6606924eac0a528ea18cc1398bcd086e5bcc2348e33260e5c9476a82ff082231e4277851910c23c04322923513aa091c89e4bcd84e6029404e94750c6607fc22394c505ae24c476a89c9179a4e9c771859b084a3c044a38644979b07fca3c828d277600ac2e1805c838f1ba437581c725d61b4436e8a730e0216c406a8e1d041e18c431992fb0da21b7453987010dd616c45e694c70dd2071c97592f1041e185c32f946504da2ce454b8c091f2619120e3c6d10dba29cc38085b10dd61ba435b816d087a028c221809d014a5bcc82d94791a423dfca678ef704e6537c107865f1672071c54b8c5718113dfe319820f1c3b58dc1394d218da21b7453987010b6210f4b7980a30dd61ba43189523041e272413981ed1a4134bea6f8ad4987f1e5c8b64a738dd617fc2d880b112a218b46778e1094cf105c282491fb10a2cc2107c255041e247a0adc01302b5258e132979a90a71b8436a87008cc3197c330892e8faf26c477b47cb9a5e11ec99346cb8d522c12348c0850a3d05ce0ca817285fb499489f82b7242107e61c7835b03f24a5c17e41f9871e0d6c0fc44b189621f2c4b18e1d21d5082eb82838e82971cdc515851303c604ac1858a670296210cafc820b14ee1a445238c8d14d91a463a0838103da30fc538854514d9082e33b820a8297299c33b830b02561cdc28981e30f061f5c43c86cb02965c443488a6101ee09d432082e106fe0df41b8826d14ee291c5328a7314be3c1434e884710a5299e39b851314ce21e4b814a6794ce1fd4293420ba68e29b2097c12f072e210c41f882f0eae5d241054f598b5a1f142cd4f4d85b202c4a3a974e999b0dfc9c348a98b621b742ff88a90b3532f62da84e92aca0e0c34b4cbb9cc6396a65bc19513f532be05e81291a0900c6035806d0061327e7cc8b5393b63d825a1d16922c106860ae837303412cc6a718272950b32ec12f847f1509097e137825e86032cc45a9830116852f961d1911706be2f92598c30d060e333212fcf4d195e32ec39e8b3103c2097c3fa8879197a32bc65d873d166260e465b96f1193e144c1684f4d966232bc1898cbc9e6733e4afe8db889bb13740ea4caf84e209bc6574f2fa06a3fca5fbc73931462fda029c5a300a53cb685787b321613b6692a87b3249d09de76c8277260a073a794c79717b32f6455942439fc2090c124906e9e4f43b47f6824920fd1f06771827285730ae43e081cf056a03f23e0c2b70f813b6e2d18eda9dcf27a4166909304763f92771c61504d53b6e2cf91429bb741046ed8ff89db309dc96f81cf094e438a51bc103090d002e0058a368133002c04c4237801608da236c00b08d93b5e005905e9d9f002c84c439f80160e7a763c00b2bc1139600584e489e7002c2794cd38016334a5dec00b177909ee005827a9d7b002c7944e5b8016396a75ac00b261d3ace005933699e3002c67841938016064a388c00b0e21303e0058c0e9d5f002c9864e7f801639fa756c00b253925f6005897c9d43002c98a4e0580163812681c00b1a053a76005927a9d13002c94f4533801614ca73ec00b251139de0059280960b002c5824e6180163b9a6a9c00b1aa531de0058c769b6f002c8044c11801630420c4c00b031133d60058cf48253002c0944c1b8016306a076c00b01d9064600581908bbf002c2ef45e38016178a4ffc00b13fd32e60058cb89807002c6014b0380162c0a5c3c00b170d32860058ca09b3b002c6ce49bf801626fa269c00b09a522a600588a8914b002c45248a18016228244ec00b1139226e005889a98df002c730480d80162032400c00b10011fde00587f68f8b002c3e2479580161e523a7c00b0e9d1ca600587288df7002c37d470180161c020eac00b03a92fe649a86449213054448449cb95a231bc0458bf892af36dc4e589569b6f11ec4ab41c18016060c593818b038135366a686670b5a398c6db8e7683df07bc3a14e77801658ec68596af0372071473f86269b6f002c6a6862d0c5e199c73180772c7608cc13283710e861c024b3c26912cd126e917923522663e5c24d923287430e842a485530aaa36da737d2ab2b4245f2715c0f705c1387625f8e1c99974ec43f4c00b2f161fa2635c2c3039d2fae0058ee30042332a3bacbeb148e1dd463540c98016) (ReplayFast.packedGroup 6 0x44f492185a9081207d48cc82130472497a109d2430812153421e96bd107a032c3ff880b0eaa2b520fad243081245b207dc54d03ea494421b80fb07f6084c2c6916c842707d4928827d04de03ec92f83fb0a9a44f48b68e3b048e084a0fad19901f6497c1fd854d227a07d4921916d04732db471d858d048e032c109c2a5246a58ac098893283eb4664027854d227a03ec92f85a307f600cc208924b2be6175440891d30eb21d8c3d4807726120184ad682550196091ca9e82732f5e0dcc91a40fb8a9a110c8cc83fb227a193c2a6913d248616a41dc843d24a24664027803303ea56848b68b6d107a116415287ff0f56202c3aa8ae3042653448e9823900e248d43a2961501f6014a109c25504da084c56083591dd11d56928845308d239cc5bb464fa4860fec0658b6c8a9b46642a6913d207a1d94921864f086a497c2d188931d860fec8e9827d04de1f2a327d03d227a1d9492180cd009e1534928898b24d21d9c3b680530eba1e9cc2e95ad07f6169c66d92608a9b44f481e87550c9e08ec5ea91d32bce58740fe85dd1b3a1b9493091990afa0fec2a685a7009e0334479922696ef53448e94b658dda353244bc89721b92d5620996b293b327647b04b4b844214ec78a4a1b80824a8250ac03f007a5a8a4f8cb3900a516f62ae85bc93bf5cac4afc11d090d1cce591847f145515a639c87331b85090e1218fe1210608ec84f4405807a569c031405780ae10142b4895e937f2c9c0cf499f807a091c16395a2915308f48dc488b8492224a3b8cbe517e11d4e60d86dd0f8a22a229dc2c311150e7e5df8a1a8737231413941258ea61dc2033c39f3062105422080a30136110c21b81250822011475a80d301a20b8c06583fb054a09c413782df03fe3044015898312765f5c69d8497142a070c77f853b04ee36d45aa839b00cd21ce4f8887292434274840823d21e1203e8cd9263227e35447d1439f901e110421b9831024a1054208839f05c2218413b80f32e4a18f424b942329560a8a286c8610a1a2b8a1cfd831101e005c20a80451242316c2208437008a34ec0c58115030602741cf4921901e371c2209831024a105457190a705024b6a478ccf305f5203e00b9831082a10441fd80450b5e11044078437133e248498b844311e20dfc2e4895507423bfca1e8415082216bcb928d3b182a139a478d317101e09cc47387172c7230041c588f105bd24860228441306210540ca8437101e005c09285af0b92255416f8441032a5c94490499f88820494c1884150042586c16f80f3124309dc4304125b062104402294e31242005c09284371bae09cc1be8fca824b16bcc188411008a0b7421b8124924360c42088df487371614490840321360e6c6a88b648f83026c03b80730f8124367e5931711cd0fc61f8893a8aeb1eac3e38575297520ce385965a8e03243447643d18b4609244ef424daa761e9c004824c80bf0fec5b5405380a642b402f8fe507a242dc8f7856b21690f4602990ad00be11047f2405f9e96014c85685af07a242e4839824911260fec201805f215d0f461e880cd00a642b421a870108223cb2380c435216201b483985af005e421c027985d0ebe1da4812808f212602ecaf38b77087e2b4c2a490b687a3014c85690730b5e103420190b5215e10fc2e18b191962073c2d38ec3212602ec21a846907a1014e7a5907300a63f943b2908680a741cc4cf90b90b563d2c20483c90e02014c05890ab0472424c03b905b0bba02ecaf38d11087a20ca4cfcf4b081241cc7a583c900a6480485548338f6256841658ad5137e15f2380d0731e9610244ed449d80d616a411d825a8837170c10b41538dba1c02029c49d02a6424c20d90ad006a20cc85c9381047a20243d480531c6d20ce85680350b520f3c3ff81532126106c4ed95a105723b9c22290b7101610f485895811e621484b9290b282a7106c8568035093a054c85c85ab2bce1bbc26f95a10ca30cb415c449d881242b20a9d0ad270215944048fe50f52054a20dd087215a1274419841a893b1d947f2441ba0e642e48568041083608f4849807720b61024ad082a51a9a1b8464b4153a0e642b474095a1047a054c849441ba0e63a043d3880708124e020d0c1ed0341014e839823d039e169c15c805317862884328836d2161014e0e79073215a08f402082b904ea23f440488030ede215c24e86bd08363f940e79073215a054c02990928ca319445e18c9d133d014e2e9823d0082395c328805282a70b2c15c82a502630cb4b1d80771baa164460482a12d6236dc00a813109a6054a59fc11d039d2c1e01d803500823cda291c52318d646ca291cf612cb23d1a083c1070a462c1a595c99118d92c662098216912703342d195e311261e9c00395aa845b16440e181cb122e3b5c116833e83cb07940ef8b1894e70c446b649f196960c4c68448739a1e34fa435c12d2e310d4666e8b69060634520adc86b0ac2056c052809d0146005c48d835110e651d49e98c5705f121ce052809d12890d4600b8cef1289056e435815b06a233bc0ff8873002d0d464358b2b02b615849e9871d0e1a31dc228415b90d62cac2b0835105fe06ec0ad435190d60d44a5182fe86a321aca678b2b13e20dec2b082732de20bfc1a8894505f659549b9804718ae3bc428c86c893e315844f88a72965715841c1982d13e2)))) (q (q (ReplayFast.packedGroup 6 0x14cc13881008c1b0a5c70442e18ab65c942b082e1023a5c941d7c2712de20a5c30642e18ab6060463793c7303d040617083af0202183659c8e0901f5149e00a80a107ae3a2c2254137826e528c05b8e4888b7039ca6d41e386ee259204bcb23012e322c0f184ff192619d439b845b192a32144268bad0c8e135cbb1884318ce312c61c882f01f2542427c8c590902323c45f8a4728021574419445b990a116c64987371646078c04b8c8b129e2eb4bb1851918ce30e43a0837f0a4e25e43538a4718621bd437b9643189633bc16b82fa8a4f2c8c649809719162eb4633851908b613fc647882d0906151462c92cf25ea231a22dc0971916324c33a8b2309fe078c2a1855b2bf232146478843105e13e2168c55d2849047e4e88f08812f2c8c649809706162e7a04bcc9303c6047c3228c851cd20b44441884310f228247e88097173d0b462a88545192a1ef4647411f823e09c4633411f9926282429387f510f23a041fd82d118961a1418989e90a861fc43df87f9103639a40f584cb129e09bc6148caf18fa3afc30680b501aa028c05b94ef1d361ebc22d81c5137e047c20c804708913a067348c73289a2642734cc93148e144c6428105041a210c3c18b9f191b0c2c7034c3199260c2c0958fd1191a32125cfd6f1189527a650495ec921f0c444f44759a52a0ae2307c3b104e50ae6232860f0eb262ea14bc29705711d66232860f173e1bbc23381c52816072c0de94e30182005c13988c7299e0dfc30082fd18623f2c88e829b180a288415c89bc852f1d64161890e8183005c2d9843508d2119c2328f0d01822e7cbba83d7002e333c015951f052e34ec28c80fb04e60dfc6024b9f802e24a42c189e10a9a301a590cb9b173e17d45904b25974639a45924a2d84da2a12397ca41148a28ac519872f145900a60a880288c1711fc655417d8aaa182c045817c9cdf199c07e4c5d80ce105a250cc5d094138ee01092d49ba7410476c8fa698ef13f4a7d93db1ba526d64da9290922714ec08c8911055a244a495c92b18ee08f4124902a9c6f1044b304427884e112a3bcc24b0ef115d6173857492475c0407d48f3acf6248a435c53b11e51566043855889f313e4435457f826e44ba013c015004d07260fb81c887d315fc1f4448f8cfa123a68ac0131a2931b62c78c6c8ad31cf42b44c0980f6302258cc5c3163127560e389d490bb010442e401f803a007a392c5830e4937d62f1859a97c7100c5f14d03a19e340a0b2c02302c9002e2ff800a8f4315743d049838022260a1f1c40307c5375e29d907c977b16b45de4cf18c0233c2607cc0f2d0d0fa62c583e89bab0a948014bd38e962f4a108c2111e1d36de559872108ee268a61ec28705f1194632882ca95af232c12f490f855a0b148384759839e03f415582b888fb1d6456b41d383a6243c23e8c128bef1ec438b94368233046429d8c3d20150d8ea1c836328fe17da657d335195d35b60a28052811f3cac0474d3f80ee5eba59dce6f167609241228fb49a2b008403b88e69a23325c6d248538302214a687cb6b01f612e40294d09858a0b0c8414cfd963e11c41b0835f1732071c5844cdd8bba5a0c11844a19f7e12847e24cb188ee2e3a656d6d51e722d1c1878ba2993b0fec8ed4c77a0ce08ec9024c6d8afe16248514c3d855a3fda509d09101f51f2650987c921aa12ec9574bf589662fd2617d71d002e375a583cb071be63d940178ffc85fb1124225854d0ac502064ba802b01021ec210fc7bf0fc2087a0fac1f505f9309607d88af184a44044eb4c25a04603ea15ac0fb1f4a091c2c28f97056a30947a58c2f1f3212e472f4c2f888215ac7d14c258b0a3e941238f9718373ad4b1542b5854a04c47c682b52c2a014a03ec07d010302040ea4c018e4211cc4d1408f819600c40474b3fad262cfa5f8c0a500912f9628f80fa97ab1ce439a8c66979f4b44b4c4bc584f250122acc0f70a8605c42ac454fa47648dc919854f226518fe2328dd701ce18fa45bc0b1279201dc0c1818b136200ac45b82630df516d62da86972e4a0b6a5dfcf0d08ce18c431980f496ef189c3334b55884a3c32597c2cd0d7a130467e439d873a599a594c4872fea0b041559122960343541239076952354dc2c58b552a6a01647444a4b8492395a3b8c771222d28e620a851e873b20243b1839c93e7170c5aa498b8f321f0c11146e98dd2372a499c6eb06b22cc245cc47f17f90d6645c83590e82005c13685c9137602142ff8f5891730d642d593b3037a06ec3a080170b92021445c871d0bae24a433093450c625fe428c8d3b180a03ea45cc7b10bb63d621accad5276606f41ac8cd311430c845a8846a82a71b440a9481194962a8c5489743117d1d9e1958c3c8ecb27cc23c8be08eb311fc6ca47558dde163451c454d8b1a15323a2c1431651163637782610b1a1d1438e8181088a528c17f8b388e8b1bbc05888a119de268c45c84730e411b5e303860904be2f1461293ef1959041e08e8053020e3dda327c51f0bab141407d458d86b21bbc37480850ac21b8c36b874f04de1bbc13085ab01621ba42f5858d1d9e17fc2cd458d823a16a40298cab0b1a1824580825e8b530474b2080528b1b5f2ca09454d965e0d6637186d70b56200211cc48700a60a9c61742138cce5d0c0e741f58a763bb207dcfa10a9a03ecc1880fb0a9a) (ReplayFast.packedGroup 6 0x43c6698bc4821f521c007939111660d64139810f12de538c0e3844304aa005c2e485ad0b3617849cb834f18f2472c8ca91332152085481b410f9166071c08e88b30dba325c007939111660d6413981c7002e16b449485d704ca185c318863321464e5c1a7823916522ce4919922f095a5f6a00ccf3f02863ff41608b0707f641440879053068a413c2518019049a415c3749054868b043c82990511e7e050c7fe82c1160e0fec2e583450976415c318957920aa0734809434582860b041fd8019049a415c82a87552ac9043e8288f3f02863ff41608b0707f612d400c824d021e415c82a8cfd208509362d18145049a0f82087c14507f6006482b82c10b960b5481980d9021e1ddc3ae824f20250ca607d8143115e040c20f8fbe85eb30546798e10851310dc232417d83b23c149b3817c850b151c912426183c21e1443842598b0216442ed8f0c84af1364c349534847f11ec23c8a4083f324f4b1d8e4e83df227c8d04165829e1a749b84153922209246444123adae36f407d40c3a31a0a72047c38f2ce2560c74d403187ae123c9e8400f8176030c007858d00620984047843d02460c84221821d02a605940ad81eb28f2027c0688345113a28820b2c44304c202ec08e834f059618e44658cec82a7023c21e8031001e16340918321043a098406185eb0146028408e8dcd090e09bc0a94123811e003c01882610162030c05d85eb0dba071c64b811d0c0a24a432e809b0c664e5c29c8239069e149cb2088d51955023e00780310b1a030cb31811d001e00c4130858d2cc65f2c05d93292756030c1a785eb090e023c36e8c972c8232ac3029456811f00c400780bb26524eac13080c30b1a598c1a784872f9617acb209693195608fc75594570982182412f4031801e163406180bb0dd61864018837502464ca4c24808f082a104461680cf04ee058669d81279de203ea047c00f006202ec091932930920dec1ba86e50db21d3c37580c30c320d0c2c685ab0bd6112404785db2eb1048e018800f0b1a10f4a1186eb08860dec1ba80c30c321b641a180bb0bd6034c0688161011e5e8c24a972511be15fc32e88fa811f232c56b8ef10b52014c12b8caa8063003c06186190b1a00c413880a3070900c674c8dce801f030c007803104e20e1a018c00f178216aca6c80c33176048c94a821d13c2161c05d8271071e0bd40f580a30c4600c421f83d70f5a2ee2018c0a303d605b41fd80bb0196112458381990cba0ca406b82930a4e27c45be8fd5011e39646ed80310799003e2d594d904de030cc5d812313c202ec0078d3713ee53c40dc81c526522cdc43482710e22110cb78862906b6121c0fc8ef10a9d003e2d581650e1a1494061800f178209bcc5d8123252a08744f085eb1b82049c325848702a71c8c7048cab2c821b5ca2b412781862784c5d81231b82003c1fd80bb023a028cb318259087e38247518f1082471644a5e410181621c342e08f590725030e06181010dd6197c05881528203048c38681ef0186163480a81810726049c14296ab0cfa0a2421a8cf10a323a7408086c906110a26061858d202a060410e8449082a30040804285818606040ff872902a717fc2be41278186048c2c6839306f20e0c38681ef0302034c06889fb1cee0b7a091c0c3030227fc0a981ef0b1a40541fd80bb050a4ca4b3182e305ba049c433960102460f5c4288323311a34ec7518c3e850b030c0c089ff02a63ad417141ef83de1c34bb88eca83df17240f780c30b1a16ac1428383197233bc0ff987d05bd0a16058917083df030c0c086eb02a602c467740c39b96030a0b2c2710e8633d2061c27102ca16ac04d80a10146030c4f0858707161d0c67a8e4509a606e40e2832f1cfe3be20b2c0c31b964ca4a518bc1252a08742d594d90b0e62ec71f82a507f602ec138816502da0ddc0f5879501aa02dc4df8b27087e2fc497082df124a38bc06b8289011e30045e1408f861248f4047805282cb4ca41c58341050a0b4c146865d124a0ca40b281ef0056260c50340c39b9616ac05d8e3f10664ca495b94a3181e278415280cb0bd6213c13782712f961dd48c696f10186104437140c38186105a427c5ab017638fc99492b7252a0fec0658413082a09c43ba8e4d2b423ea49398c411c4a40ba419c0a30142372c62d46e38dc636f4c0380b316651b8e8d1926d229a22ec7d84259823a1b8c20984f1265216ac05d8bc110663cd42ae82710a321d0ca0198a51a6e2ce46a0800f1d620962419d2951bf51b8e2c6934f0c331bac37286d92c2a1d3c08e867d02b6341413786e30c320404678851882030404416cd3b01f51b8e4ff86e5114a09bcbdb944d02391b6e1c0837b29bd1a062e0983e8a6736541898d628a4f09c459c41018d021a1408085cd04e22eec1d7cd2508f2268a080c3af0e3a0c8c34086850e1a149c138826f020214cc33e800b180203ec98d97008cfb61f41c188e882030ebc99494a30a4e1c7420884e902024f4c67884350faa5e8a299c4170c6a20ec184903b01f50ebe38e83230cfa1a1438a870d1b1a105c75a89a5075e149e340871d0e1a02c40058da4875f213c77c83ae85c3245c26941018ab61584b9282e10e821b8c37385330a4e026cb009329276e0402293cdf90a4e123a299d725278e25c408042e18ab65c9417087150e2e1b6c35486a32c8e)) (q (ReplayFast.packedGroup 6 0x91c3ff82a516323e5c3d58f9b271e3dd498491cf088d057e0e38f9902be03ec7b082b5080e327a0afcf99038e3e942d085ad16323e6c0af83fb035e3e8c21d8f9d08aa06c402985b90ffe1d1caec8f7483630f047b08c9f048e3e5a0d7c3fb094a3e7c34b82a5035d057e7cc9303054a057c0d7d5a11ec1068e15a8e56833f071c7cc8f3b1f4a057c2b28f6082bf0ff420d8f9a816f2ec436480e90961023e23f8027816e302c0138ae9012e022c5008a051b72067c35b872d06d62e540af82a52d920c942aa969f02fa22f442193cd10c236cc6a781b1035e06cc43c8d7303be0dc412f808f3151067e6dd8b95033e36e40138ae92d9211ec6c481a31ae60bbc1398861306a36ba0d1c737016e302c0138ae906fe12fc9d9826d1a5a06e45428397025602b4bce8db3285e21820cfcdb9016e33e45ca811d19560852047cdb90c8253d4047415f816e3ccc333811d1956073a05cc51701f502de0138ae9033e36ec0af8d7310c211ec6c48b9503b602dc6d796c92bda150c11540b7804e2ba423d8d89016e21840af8d73033e36ec09684ff0346076c45380f72bda150c2a389c9017236ca0edc4b91ae5068e0138ae90efe1e0c415884303460a146d9415f804e2ba40af847b1b11057e136802710c202dc0cf80972d922e546dd8731004e2ba40f38a85015a0e646dc81db0a8615742b68db3107e210434d886f12b233e40af96370eae055c6a780f925da34b413a87d32e21076e6dc8b951b76009c50181db19f2199c18880850d81076e0f68e8d305a58dc3878a0c833f533c0138ae908f636245ca88611ae609ccc1a8daf05de36e205bc02710c202dc36d8dba816f2e5405b8343004e35ccb648ae908f636244308097075a076c3fa85430a8e20bc6d98577084652446d785f7025a53aa05bc343004e2ba423d8d8910c20dcc1be8097172a33e40af8a2d1a9e1a740f6802715d2079c5018579029a055c6d9855d0aee108c4da80b7033d097e1528b951b72009c5748a01140a5b240be83251a9e210c07c83710f0634b43ed830b1c0e09d4715422b8a8e15dc6d941df91de108c6d941a39086009c57481e7284e108c5428399015a1e4c0a6942f1b763c149128c0b0a8617dc2bb949129d636ba0afcb95025604b46968daf26625e841f38bab027b15742bb40b7816e150c4618db8816f0a9412a953d1a9e1adc0138ae9140602dc6d994ed289e108c30992910d5e4c8c1ea84470eb60a5a05bc69d0436077c2a38157213a475409e8578811f5bc46964031823a32ac029402784e235cc12f8097011e02dc013815b275a1ef49ad8d4f132a367a013c0b703d6028c047815f0aba068c4bf825f012e2e546b981e1140636ec11587f10f7e00c46a783872d8a009c08b8d9f12ea02e621185f680631fc43df87f910361fd43e881eb0146057c2ae81a3068625fc07b825f04aa2e5418f85bd284a5444a118cf904ea367c24b896108320c34167946d0062592411d8d8908060ff479f40b7811e025c5ca8d7303c2302c05c8dbb04561fe442380b71e0902e66b9809718160d7c047825f172a1a9c2ad842b29921fc43df85111b3e5b142378d4f1b1200c405c45118ab62304a128c3b0302277a05bcb951b7a14440188d88811f025c6b98db3011e302c1af854903b5023e6d980971ae62e54293808f1b1202dc6a793ad063e36ec67c85110a8e40b205bd4d504bd023e29380a303d636cc04b8d7304be003c05b9377011e367cb3c8d4e8a4f025c6b985430ac236ec24ac36103b5023e0518e99089a2684218895d0bce0c7c0909479011d02e612f8255012e02e46e28d38817335cc2a1855d0ab627146de93cc806309c405c8031092a15742ad96c919b1076eb6493cc8063003c50185770062367c1388d730a9e280c01882712d9235cc60593f903b620fc6dd8cd90fc2149a2a7c73f18162e5412f8cf9023a32ac2f9830d1eaa43c4bc7867b0fe2219462843ab8d4e333205cca030a8615ac0188271075500c600781eb01aa028c4bf94ed016e072c05c845100622c9c4b083d5081e33ea1d5cd730a862e5460585551b76076c67c811d19560c3402941db9ae6097c12a8b951b720c4c0ed8d4f06f253020edcd730e7e076c265834900de0eac9ae8db30fe2150c3df854f1b1215dc6cf886104be5b14642457787ce108ca48454f88f611bc5748d9f03022302293ca2526625cc413a950d1a9d14961eb84d9822e2fc225fcb9509b235cc25f8c0b02b65bc49ad8daf1b0636e225fc4bf012e13646b9825504be2ba4045890908ea36cca138d9e89b309b425fca85097e35cca6780f9276640546058d4f03722ba404b821b06a6022c23a8b7b1b3e50bc6d944bf972a36e418996b7203603ea24acb9504e212546b944b9972a12561898db886d338bc465434f926603021a2c3e705710b06667857684cb17141c542138d6e084a12bc369146d09362d7896c847304744d78052842b0c44029410d84f22d44786410b862203ea06bcbcf167d00fe467926680131ea4705803f0efa042c06b8009021a12b425c84c3042a37a43b183c9047209347b696cb00c509361e4824d01fa45d47b9863d04ae2d0c031424d8836085cbe285890b16163c75e91652b3a3dba11cc3fb0b96018c7b98f6f1ed655942ad8bd6842b12fc08641c7984e003c00b85c9021e372c2ff8b14821f) (q (ReplayFast.packedGroup 6 0x3d641da808089df16b40d184b909de13ce0e3832900ba16b413684db9a760c7c16a860f214613cc50787f717b912e60e3832900ba16b425c84db008a5ebc21b8f071a7613bc136831f2c360ecc1be8bbf0bc65012277c27329c6300226dc1c70652017426d827329c616b40d18db689b709b469d854a8973017420b88aa894b09cc6928c6d265e21d2194c32909b61e5c76f81fd0b5a12e413e827309c2129482494a32ea9138604b847318c231fc58e44b9812e09bc25c44db84da12fe320827102950ca604b832904de09b425cc47f23e10ca61948641029609c476f879711b6034c0688f830b5a026c050894101463c1c498853909a630f449f82f4894b09c43cb80d111b63b7c2d6987f023e2504baa43298b5a190419490df029609c4a5180bd1dbe1e5c46d899d03e75d5408f414bad2e025c3998273094a18241cc873b08fe29d45378311029607cc33a80f92bb6299434c869d0d4229dc538837f0ab64e1a252c47f14bd0ca6b4b805d0b5a0ca4322827129463b7c3cb82f905aa0b5c5874329ad2e16b432282712652528c76f83290f2e303c16a82f88653017413888db1dbe528c04b85ad148e300417c899d05fe30f4baa82d707f60bd42198b1d18a60ca4868446f9bc62732215ce4f2c2a2f7220dc3c317ba05244d9440594520ff623f8b0c87eb031c3d843d981f6014c2fd83d887cb014c07d85fb02be0f660a28b84878f0b5cabe43c58b5a559433180170e86158c3e28541084610ec1f58bf8872f02fc13943258d1e21fc438431f9c9e583449e41b39c9e54f449e41afa4fa45dc12392d8833f559465d4137948a144c57e40a78b2210946234083902a0f04b0d845080bb0f1c05385ad00ba005c58c851f01060eb432f8a39038e04dcb308117036504de4fd9382814f0f1c2d6805d002e2c6428f8083075a197c51c80a700920f62053c1371472147c2d6805d1632020ca718017075a0f1c32f86273142029c0168d4d054a18cc22983fb038e06bc21d8325078a067c18f8efd072e40021e2c3c52b423d6c7b388f91ebd0f167bc8fb911f23e4218fc19f1dfa400418f823d13d9067ead08e39270216843ff819f0e8e2d2483c41af888e108c1d08e9107ea06bc490915d2b4216841e241af87ea3a4478e94cd035e4ed418589db063e3f02053d661014d0f66b3081b2878f0f1c2d6805d002e2c6428f8083075a1644b308137038e0f944d083d887cb0f1c333856102390f1e2d6805d002e2c6428f8083075a1644b30813714720f1c5f883d987fe14621e3c0831632147c2d6805d002e0eb4319859121463014029860b04710f160cf8f6e875b2d542be41af835e366c50d83ad270216843ff87ab078e0f140cfcf7b033d0f1e836867320f10eb67b89167220e0eb484141af878e3f0c8da90d5035e457a1e3c3c71ef23d3c7b28fb9142a0f941f043c7872e43fc83b9155075b19ccb099524872f21742d1831f028627b484590cd17c622a218fc3e10f4e1d840e6954d2355020e1d6831f072e020c58c81c700ba005c2d686632c7a09b42f183b317f20b6c4fd8043013a06ca1d6c31f072e020c28f85c9026e2c640e3805d002e16b448e865f0e820dfc37b93b30a3206ec27782f508762fe21cbc31f0b5a199c3a0826d1d5908565718a9714a60f7c0818214864b426cad089c0863f017427882cf8c82097e5718ac117221a4c10bc31307bd020e02e81c70a3e04dc51c808304fa112c10b960d1cc6158403b9487054a61b45b283fb16321464265864504565684571886114a60f7c0828f1f20da41e418587ae8457218452983df020a2c047644083838e28e4041844b1a9a085c0e38a390106112c03b86df0456416c64b422b838e147c51c80830896017410b85611f9601dc2ad80170b9261b458c865f162a08a4c0f8bab0545020e10b851f0b922c642d693bb2b8a18cc316855b0cce020c51393a706e21d0c7594217826e28e458c81c712ce11420efd1331cbe48ba0edd0a3167106c650a9076826f18c4a4285ad2aca017400b813723de06c45eb98990afa147a0d8c0f301d23f2c1c182da826f16b4ab28631038e017400b813725ea2f5c26d801507b2112c2288e330dbe177c2be4137838e01742ad844d08a2108c20a8ad480bb017458c85ad0cd2521c28c85990c62547c67d81bb026d017658c81c70a3e0fec20a805d294611449948271089609bc13e81b10722060437696ef310a3c8449a8c01012e287c8b541b1963216b4ab28e63313e33ec28c405d8a3e172420a81c7163216b405180a10136034413782710372017426986630a32138448b88530161017606980d10142028c1fd81c300ba198c0c0988513f61464b788c010362607c4d38ed68363014c1528181310a111c74881b10a6e059c44b89ea83630a9474880530a325f2c0e184f10c8216540d888fb09de225c33787711d22014c44b8d691bd636d20dcc5910b32197cb0689fb16ee122c0e183c68367559428c8e6307fd06c6b9284db10a60b6a0d7c1430809068eb1e8ee0833f050c22c415f838e057c4918f61056a38820afc15f033e5ffc719419f838e3e9420a819e82bf071c0d1841502bd068e7d18217038e3e940cf940723de014c7328f3b1c422e1c2ac415f82be11420cfcf6102be3cec1248c9f07f6067a0afcf99038e3e940af8f611cae23f472f81a30b0a) (ReplayFast.packedGroup 6 0x51d465e970118025ebc4c289b2813f015c00c805d038e60c42828b8719b62c3a040c24d1661015e00c805d002e16b4369855b0dbe20043a78057049a10cc1eb808101f60b3c02c866108c9020612685ad00321b4c36f88010dda008c02e80491a7616444c793c70b69015e320809f00ae34ec12f80190b5a017400b86d30dbe20043a781c7013e016432f8b15082e1bb42b0855b00462f2c49782fd010217a204fc01700ba03ec69d83c5113101ee32b970080b35214a43863309b5015e00b96f1078a36da024c05d0b5a15f43188e5b1a7500662d6807b05aa015c02c809f0312068c1848e630cc655940ed82d9115617240e383fb00460e2c00c80cb04de08cc68f8299038a4ca405082a50b5a017401581b9009609346f28aff2592127a00cc09f115601ec02480590b5a0b5402b818903460c24731956503b60b6415283fb004601741398f29097209346db8aff21be56846a680191fd106260fe80e12ee20be446e838a809301ec02c809f1156015c01196f101c216b402e866705b2198c0cf82db091e09340e180491a9a064204fc0591156015c03d80230b5a017432080fb02be027cb78866705b2014c0a281890422198c6a681cc842316b404f805d0422070c16dd5650cc618b427542118c82015c02c809f2de2017407d815f00f6199c16c8053028a06240c888aa839b067c247824d009106462d685c90915062646b88eb11fe0f04471414da336498c0e6913e813f057c02e805900ae01ec1a1838f05b2014c32080fb028a5f2cc038dbd161615a44c087f310de027c46a87070e0a2fdc3638ba6813f2c9459086750649016602e809f01f634ec03d805900ba09c4455809f01f6057c13685c9002e071c2d68397076a015416c8053028a0f7a04fc05904da22ac2e4805d04e2005c0e385ad04220164126807b04da22ac2e4805d04e2005c1d981c707f6015c2d682d5004612fc73190a31eb208cc6fa845d08c6112c1d882710686021c7e59493167a07540a68d3b184a0b6c45e840480b3017413880171156071c02b80230b5a105cab28cbb105a5ebc25c805d00f6008c02a826d06e20ca41178e8e80af22ac03d80230b5a01740d1989f2aca199c3318e6305b20df41bb8059049a067c02b84b91059015e2d6805d313e01ec0d195650cc6398c33382a505b20df41bb8059049a067c0118235038e0fec065826f105a0c243cb8873103a086c237809f00ae3e247c384a31e91015e0288189231e427c901805723fd06265928b21259213dc88c409fa3ee462470681cd222501660e385ad05aa008c02e80590396035402e94df1b6e0f9202cc4170c5a13ac04f805903220624228409fa08e2534a6f809f00910f1602e85ad072e105c2dd976d12a2264a1cbc5c307ce173216dcba508fe29120edd57d00aa076a040d05b29263f2cadd827305b608a41fa82a32de2100203dc08100f602c4011805d0b5a22ac3338b77082e07044fd408180f601142d68b771d6a398c011956500ba0934058898f09de20b203dc05d00f6071c13680811446248c03d826d038e01740408a230b5a559413880b10c82052c48085c3042317341f38e6307690206138826d038e01742d68641049a55944808d3b01f624f40a5407b8b5a58f403d407f80ba16b42dd976d1cc213ea03dc0b1004601742d688ab1cca559433386631cc6071c16d862d00f6105c228807f07de5de42758b271cba528c1e2407f838e0fac02e882c80f716b4058805d049a067c41685ad00ba02c4126819f038e398c01184ef065209bc9a44023872e01fc2d680230102398c03d805d2cc2067c33184ef04de1d0c2f14081838e0e5c03d966100fe008c2d6821101020b5437086d50e9e136c1f6842c89b7428c58a8b3887db008c03b807911e23002040c211004201ec02e808117ae01fc0ad960128ea139c69d8329222a2c3a108c6ed00f601741088417088210fc03f83972cc20faca558c0087d701741f6439780f60174108841700fe00841cb808117ae0fac21f84410dda24041f6cd3b127a0ca21f5c39707d617fca4386a519990fae010807b00ba0e5c0408bd700fe09c401185ad1cb613ca1cbc05d04e201ec03f80230b5a067c73184ee8423071c2d6976d0b76008c009982f11562ef4223807908a101fe02e80fb00fe34ec03c807500ee01ec011802100ba16b40cf8505082e110c60a87d517ae139a03fc05d01f601ec0118021002616b403f8d3b305e067c0408bd71cb60fb427485910bfe528c21686ed12020e5a040c6a7313501fe03d805d14cd01ee01080130b5a170c12685cd038e01ec03f84270422026c139407f80f6071c126801b00ba1004b78807f04de300407d80811fdd0f0633b8bf68103026c98d407f80361004b78807b00ba36dc26d407b84e2020432285ad00ba008c2e1824d0b9a0fec0e3826d04e2020400d8401076a22641ef83c107d601dc03f807b0bca24f430783b309c90f067278bdd00f2111c1e08c2489b7226407d43b58b3637d4317863307665a0c11883b501f6251cb8043b58c8a06cc671814907bd02062e181c70b5a17341268023085e0f9c2cd86332146283c04087f7084d02062e1826d085e16b42e683e70046166c31990a3141e0204317827100ba071c1d8968312c60ed407d89472d2d0ed60e3802300ba16b426d83288103008c010801b0026))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc21a896f1e19030621a80c110c2307c529855715c6429c8348fdd257a38d496643d38a3220b211dcf3b1efa08ec7b042b18562377c08742c7953e329404b410f80320b7c163810f152a006421a82c7087e110c16f810f0b6602ec9948e99124e08749bb89d3180d0b1e00c82df0563043c007841101822a5a07ac43500320b7c08785b30b0e278407a82b12092249a158c0f500320b7c0878a9481eb10fc2d989e129b2161c21a801905be043c00783d7152e0d1463d80f4854f218456094e907bd08de22a8f9c821f02146ef8085280e0a94087843f03ea258402385b307f6003c2088017086a18fc571844310c20a0432685ff01fa374c72d82a91a7645ea042c019052d016659482a700a60b1c15891208077448401d80bb22163d7c00c8059224a110c9948085081a44ac21f940704e209bc83882df052e32449588744810b00ec0078059224a110c7fb8f5f0b5643e402780bb2216032cc2e875f087e1da48968643310641c202cc03b1ebe43e400c80fd01961694c60403b9ebe01641fd803b0b56579c8859295225201c400c80fd010a10542099125224e16941f187ff1079021601d8059003203f4890912b0d1643e41ce912508221d645714059b10e00ee00c80850bb603f435b8017224210f421a8ff7224a153401d85a5225a0f4c25e8809100a1d8c42d82370d1644ac02c8d9d0826449c7af80cd2275016607e9121002e1adc0428435224a16942a6912d097a176c21e8ff700760f4c402885b046e1a2c89588090ede448c16e92e52bfe442c02c923e846f16ac32985730c424b940e6859a810b08dc16e92e5010a2a5211bd1290dca005c2d583e5123a03f41ec84431fee08dc7af83fb0f66104489343d98dde44b43729121224a112425e815b0b4a005c2d585ff0b36188448e86b7224220041fd83cb100a216c32d89fb07b10f9600b85ab0b1617042df85c305f627fc7868dd505ba2a5a1ecc297054e1bac89143d1a00a3faa1e2c3c51f8a3d3c25d8fbe878b1d2c90c419f833e298c8ad43c1ade2125ca5893b0876b00ec95f43398c8e4e6a194d1910816276205cc4fb01710c961138eb2863f36144c38d5a86331cf45ea8c6885c300646e442db81d2332a16ad2d70caa092472542cf91da1c0448542ad93aa0b5c333425f86e60ce2115cc5b023908460b683d084130b649c841db8b4608220e6c5c10b7e27fc71f41b9801e02120d7c68b02920c6207ac0f525dd068e1878b8c833f1d2c83b84bb22c106465398b408313313c44d414d881e37720a5c0170cc21d4c499410185c60b7c1b8955c813f09dc41d844120ba3fac04f824917de3c9a04fc83b04ee0fec208844120ba040404f92dd11263f6204fc7fd2656027a080cf53112643b204fc4af256a54947e7408381f6014c25184bb24b502060408083023a54ac3dc804712c258dc4d8826d0e1a4b9490688d1230a30d488d84430855020e1659185154202041368083088610dc22086f90ece06bc0d9942319ed020e13682cb04e2020c49e933c810716cc21f87190a7d02060408271023a54ac3dc94cf2c6e09b4395870d01061f5c021809f25ca1f343118bcc813f461488d933c81071ee408e80f7010603a40d3960f25ca483455091851d4629845e78c2b1626079ca334083980a2162040ca1310760b8c1388c050c46241203fc5e71189016654a8a9700af104ca714049a2560ab48bd40238cc6164431786332d05006602e805704e2008c07d801700b200643a085ad04da1724416807f1bea0f9c024407f8b5a017400c805700b2071c1388023105a005c07d94cf0b2201fc1bf9477014e020c10a4023802e016400c80570e8201742d6826d0b92008c04080491bea0e5c69d40819a761644334837f00ff4ecc0dd81bd283a2262011c1c700fe008c19480972de211fc3a840238b5a006402c805704da071c1fd8741299e017401180812766393c49e81bd2792523469f8ead054a08acad088af07bd02062c8805700320dfca42407f80b2172402b826d002e00643a0805d0b5a15f458a8df50c6218cc316977905f6048c23f96d880b3006402b874100ba008c2d686412ffe16ec2e68cd3170e2004138826d27661aa47fa81bb010201fc69e81f90295015e00c80230b5a017402b826f00b216ec2e6976d19a62e1c2e1891f046602044cd96f1186e0c7c194408181f6251c28740598032020402b85c900b2038459c89a3162a06042398d590e4101662e48057003202040ad81c700ba09bc2d696f11a760ca402c834305aa52c417c95a503863a5ca51886d010e23249e6891880b302c40d9896500b1020602e801900ae03ec69d81c704de008c04086ed0162260cb8089470cae08bc05088fb05c1020602e801900ae03ec69d8df9038e008c2d68081049a0f5c24786691e9a16b402e805701f634ec01181c71bf202041eb848f0cd20a940af83fb00a60514ada84b5029902060af805d01f609bc22884471d6a09f4b8080532572051425a95b480af015c0e38081088e027c2128899059d027e04f85c90102015c00c805d038e005c01185ad0afa2c54318805901f6057c69d83c5091e26841ec409f80ae020400c805d004616b42dd85cd2eda2e1c08085c30fb24c0c28284a501f502061268057003201740e38017004616b4040809f0b920f5c16780491a761644b78974f122e) (ReplayFast.packedGroup 6 0x2cec06580611f9240d2030cb3b019600bc0309106805f2cec1258f2f1bde3ff2003c07529464ca460780cb054a0c9c0ba800707b20b840178f651e6e1a7c1da806d1eba39c47b4402f805e276c7e1402f960e076c3d388072702168c79f930106ae3eec137827d1f01001e0ba832701960a94017803304025f4c3d38007009e00643b0880705c601940a481f311264e0480b9407202507ce8df90192376169c12d9407235d00be19394a32652303c065802f220e00641fb82e100c35af48af402fa9464ca4607802f1fe600646f783f71ff900be03a832729464ca460780cb005e0c1c0278def00c21edc137875f0ed255840f983d980320fda183c0cb003244242cf86bf07b260248818e7121ed07ce8ab827d222105d603a832729464ca46078a4701960a940f98175101e10b401783072282006476d91430d7e0f64c04840e885b3d847d28d9b0b9e3e6420ec4331f39103e8868e7122710c1e4499449233907ce79d8ff9201e354481f4075a946032c183809704e2006420280bd08f202c44f380750b9607cc3cb440584e2032c4c884e113cd0c1e137801905c624d4a519329181e0c1cb00822e860f24d413e82710cae4ca4a5180b11a1630f41d785cb20923002181c09706062c741838c60880303ec2068f9887ef391c17143f5a1f61c9c89a41eb83d60ddc44d43f187de491a181c47318890c0618084711a2e0c0c66f43ef81963e94b5e919c87db109482443eb9d2e0be21eccea90ba251ca1dec3fb2de214747288969047a5b2a193c479012d0356058864b13de035204cc09919c9028e1d280a30136028474b894503aa0be461e870d129639e217dc8b914a1053603a8d5c81b303648a6814d22a210fc4e3414d81b245347b1840d00320534220824d05f505360a680d9229a454c2f5914f0df22fd20a6c411029a453c22082fb9ec63fec21991471c6a45220a6c0d90ad6453206cc0d923de3fea06cd407010e3d8c06c843f05f5036602e9153280e121c0438f6322a20364219914f034a49e437c86bd1622050c89940d980ba454c8a8859f280e121c2d784151ec600bc043914901b20ef403685d12296173412685b721fa3dec0fb879a81b345448a485d11ff6036474a8453029a107206cc3d91ff6452403680f7005e205c19380d922460174171862287b3013c87e4327a2920ef43a681f721f90bee93c81a5090e453c89981431612121c26081c722a50af61b6844a84bb010c45b42339c5a212202ccf8500b1075e290985e835b0d0c3ba835b06ba5f944ee9554825b005c50b94372b750396907844a80eb0f9469289b713525f3c30483ef0466359c0ad807501ca0f641728b6717da075c69a821b029e04b413a83270fca1f9c41787c304ba51b44b596f12e16357a096c21b266204d46af812d016a356c0d680ad157e0604c4283f70b8e0bea0d6c399131502d61cc80b52d8a1f0c3cc40758466359c0d683e51a4a0a1c3c8933306f25c5466e81c328ea01d4c0f4233af9e0f944d483ef136e06b4692861f07b22d9c69a9773108a2fb20d6c3e51a4a1c5475289b7073226a434c8d25046603940d685330626182439a8d350436187c6b386a71ac250fc3f188910cea5bc46af41ad9aca365465a81ad1a8908ce5b38b7f035a2d7a072cbe102b6351a03acd2507d65ffc119802b8086134c06980d100ea060c0728d7711e600ac38e868312760fc44608c3d1aa508ce11983eb13523494baa83ed05790fbe1ec8d6487db377c5bc8d250a3e141475183d905a60b644318135266202f497e8439016d0af6692893505a60f649988b670a36106a119c3eb07ca349405d827d07da0af40f590d90b02580411942bd84fa02ec15e858121b10fb606880d31b020fc438f43eb84e60f966ae8d2504de0f940f18d2e87cb349413781f12de20f941438965065e31b417d8ca10e3a0f6448f895687cb0f64a6f895687c7141c54243d987d60c4c48183eb1a4a35741ec973106260a1c09a83e5136e07a45bf8f41135202f41f192fd170610945ba43eb9a4a35741ec8287026a5cc427d83e508fa36546d589a9017a4bf413e84230f22364c6cc85f517f50f661f289b71aba34941ec83131a8a11f46d583eb1b26535463a43eb817a6044460871d0e1e1c5c0c0967b1d5e513c6cc933117fe09d44f243d987ca07a46ae8b8116be240c1ec8f411706060446086fe87cb09bc6c5847f2f9d0f8e1b085f501650f661898b7f04de26dcbf689a8869f16c4375961d1c7e122a064c7b901910b0606689388563056c4164281874a37f4a5842379ade34ac1838b8e842f08dc7cd4209801e03d600b85b301ea2b5421a810c83a708fc48140f58182005c21f85ff07ae1054208857d069e218444c80f5021f2b8c560821701f503d60e38741299e0d6413687e90762340c13b40c1818a2b546ef80f5087e043c22184350b665dd4a6c95e70f96527406081d318ae3aaa087c43f0b665dd40628443086a377c37887b115a9031606285b32eea10d4087841108c9043e221843f0b66579c4308c1f0c8a294c06085571d56315c104810e818b16ccbba83d7088610fc21a80171b9603043228a0d0582045407382b0818310d42d9843f0182110caf386032eea005c14087b1085e03143788b27008e560c15842818502434c24440c1888610fc00b83d915aa104406043d993c2)) (q (ReplayFast.packedGroup 6 0x1ac083814c80d701ec035802a80f7011401d8271030a003c068802b000e034c00c80a2808b09c4015800700764ca403d8185008a197416983ea80f73b2c342871d0e2a00ac74b975504de09c4003803b289a0874460842504fa0d0470285191a323484193857d029901167658e97007609c40c2800f09c21a14015975504de001c69d80450a3235a45ee801903d60e941e0811b013d011601d8271030a003c270868504de001c1a18d3b0a322f7413e96a9089900ae138803b195a11cc0158b41008a068c7ab404596820c340c8402b8076026459c8007289a0e142e5802b03fa07fc19788de8057012c33f8eca800f001c01580450076001c0ad827110320484a26855d08e6150c1818351060208dc0f483610bea494c9d08b88808b001c138803b008a0484a26855d0a863b7c6568d1908e62d0481681911ead0116003802b81aa045c3254007808a00ac003406b9d2e5d542e5804a800f01ac0078045000e026c386871d1a2101ae138803b013200ac022c045000d012e05e811e808b09c4058803b008a003c2e485cb123a300459c8797017a047c0c0865f0096621410e83230df2104c9d38d3b087640a2022c271075d001e03d806b008a00ec13883af016202f42e5811f04de09c459c8007075e003c1fd879716b202f401c80cb103a360405986ad10e6086c70e8d51221d02ce59c91e70d5a086c439407b80d601ec059826f017a09c4058803b017616bc2e58007029a3604083c3bd064d02ee74b975507da4472059d2951782087203dc07b007609c404c409b81623b2a04cccad08f2053203dc06b017a02c42e58e97023e164488e406b808a00ec035802b04e209bcb788019080a32b42398479036a0c7c5a08e01001e0afc6e684150086288a015c26f016200644b283a5000e0b74171953d05163a5c765809b09a600ac0b5800f0b9615f42148cf280d709c4600803a808b09c401d835b0eea0114138877506b600ec03581ad0e3a087475d826f050e09f419d406b84e20d741cf851306261f3c3ba835b2f9602c438a87170d6608746b884190ada20fc41a8c65000e619c050893113b9012e2c8828f04de5a0a022c965180100ee327804b0076011420a80fb082234ec00c80672c2a033c306404b801e012c4d9803b049a105413480fb04125b22025c04b00750116022800f05521752022c0450a3e1754022c03b082a03ec69d807b003202c402280d100ce15fc0948dcd1c11012e20a8922807709c401d804b001e367201dc107016600ec02580bb016248bc899806b2b420a9416592e500861c4404c863a820f012c0078c26816700ec025834300d6003c01884450bd6071c2d5843d180e09bc10e88631e8232ccbda406b801e147c119403b809602ec007932900760d0cc43858d2756545c3b2403b84de4ca4a51804b001e17ac035803100763b1c4318f4119660782035c0bb064e3964204823a80775f2c137804b001e17ac018803b18be02cc611403b809602ec0ed80cb1cb208ec01d8b6d201e012c05d823b1cb212748c1403b8096003c0838ff9009602ec72c803b04764ca41bc8587069e450c2d283f480772c1c02580bb01960e141c582a50d6e1bac2c695a1228644fc7fc910d097a01ac1e68593126e1894169803a83b73ac48b5404b83b6032c10083490096491c89a8f99238609bc00c82472a7a465c917832d23223542025d1c903b608041a480d10196034c137801905c20fbc1ab827d25960f3c3ff8747076a23346f7804b21f6467c38f89c300a50ed67b08f751f3a0ad4af984131f350d5e2c28def11b10d261fd834908124b2c2c2434987f64b2c8e14201812e11e464f820113b645046f790fa8403032c89a82e12261076e00c8dc903b60d2404b847904010d2670c8e211bde388c87d4307808608aa01fc03f22850ade1b992ed00490aa6007851e846703ec2038400842344d41669248841311cc6d085092efd03b6b7880ed092e16442c185992145080664f893911260fd20f9c0dd059e5af41e141e183c2515a0edcd4907e10746481847d152a0c4405c417580821af425e823282e317d4018403980723d8a0a9c63d1c3d00e67cb81d100723ea41618e5f2b4212dc25e84ab098627f47d88fb31f5e2a4424340398b5e05d401c8fb501ea08247cb8007294626741388b4e807300647db81751e7a09242d185eb0072054c24387fd059a1e9c98081711ba105d62218fb500323edc03384411b8e3ecc0ba815382a63e5a0bacb2f090d05c659d8f3d02e200dc26081d082a73d8c0a994071f6215ac7d94153808e05d4220843302a63cf41088fac83a300647db4175888210cc79e85cf1f59054e15282a90f6a3e3a03ad267056e484a036c91102a60742030c51f16dd00c66ca806d1ac61ce40308bfd004e2dfcbe794f7020a2eb4018842100a6363c0958d232e624cc46a1886705a6577c1a4867b008e48bc25e923a80db01b40308bfd1b2a009c5bf810506220c2c6758d2301f2350c0a793e706a6025a030cd95004e2dfca7b80611b2e191c03697cf06220c2c6758d2301f231cca548d4280db2dfca7b8be480c3056c5f2402fa98e0dec4ea86f8800f528c99480070176003c2d58019133a16ac13c85bb231a4eac3014007854a01d4003802f29464ca460783d8805f2cec170806108120194017915e80cb091c122905480c3) (q (ReplayFast.packedGroup 6 0x2dc136812701d65bc40b0801500420a4c07980e7128a199c38681b9076234ec2f080fb04b2104441d810d1b510a061d981b882c302e42e580b7024e0a8407595e70696047409380b9016e03ac1508161300206e4b5882ff0e1a579c1a586030bb65dd4a6c96f11a76188c67380fb0d2209dc1d08ed10a350586af38e3f03860bdc95b83b319e903ae30085ff1dea06ec0758eea824f02dc4f086330c7a1534a6793211a76047407d82771f8e043601385e70622134a05bc0b900325bc413981b9021a0ac44f0863f050202dc2d983d72eea239a05bc0b7033234ec7918126816f02dc0b0410d870a0e3c14a86a90c0217fc28b86e5111e0d5a077c5b1298902e60778019017103be21e85ab021a11c205cc0b90bba4ff42d5866481730e4c07796f1017213ec6ce8eb881df18ec077439381de0e4c31dd4cf310d0e4e07782730b563674bb6826b0c7621ea077c2791b3a0e4cc43854d01de2f7c00a8ca71b9a13ec7518c348727367413998870c021534077820f072621d234bd0511b0e456a34ad0df08e106f60de80c7276609ca349d4e308e11a4621c96de8d1f10d418983de8c7f2634136959a84b318fc12c875a8d073e2c00b467f8c065dd45ae467d88f6038233dc47f0a9208da337c8e5052119a621681d4866f07c419b81d48ccb61fc23840d981b24512330c4e70425128e330840e83a3128c20741b1943621740d84007800e07421a7c0070ea100be003802e85f7001c17d425d800e0972087c007021d031600380c483a7001c0e942a7800e0a9a07ac00701e90b1e00382c6825b001c09640c1800e0302007c00f069d032600380c88cc7001c5d742ad800e0ab20a5c007029504de00381368cc3001c50e447d800e11f210ac0070429029e00780a68cbf001c70b43ad801e0eb232ec00718090966007825885eb003c17a410d801e04321a2c007068908e60038238847f001c11f465b800e4a4a329c00f1c750ae600382b88c97001c3974645800e272a321c00f1629183e003860e8c7f001c3ac4639800e31e2318c00f0c7d18be0078b548c5b001cb994629800e1cca30fc00710211866003933c8a1b001c286460d800e24321cdc00707350d660038358845b003c116460b800e458a2fdc00713a917de0038bd88be7001c34845e7800e2baa2f2c00f1e35178e00387ca8bc3001c5f5411f801e047a0e0c00f0381002e007800a8afb003c2be45df800e5eba2ebc00f0f410ffe00783fe8bab003c67d45c7800e37b22e2c00f1359170600390a68b7f001c5c845bd800e5a022dcc0071a0516de0038ac08b6b003c85145ad800e3c72281c0070a0516a60038f008b4f001c95645a5800e2a522cdc007258d16660078cd48b2b003c9614593801e25d21efc00707bd163e0038e428b1b003c4a84589800e3f2a2c3c00723c515ce00391f08ad3003c3584541801e15022acc0072b75155e0038ae48a9f001c60f454b800e2a5a29fc00714a514e600388608a6f003c7834533800e3c5a293c00f1805146e00389bc8a2f003c6774511801e255227fc0072c3513ce0078a1889df001c4f144e7800e26ba270c00f1375136e003869489a7001c44344bf800e191225dc00730d9059e00781668973003c4a444b5800e537a255c00715e1129600397e8893f001c559449d801e5d3a247c0072db1122e0038ae08913001c56e4487801e24a2238c00715a9117600394cc88ab001ca494435800e2b8a217c007279110b6007891a8853003c48b4273800e09ca213c0071161108600388ac83e3001c0f8440f800e28ea203c007148110160038a7c8803001c45143f7800e2a621fac00715450fc60038a9287df001c54743ed800e2a6a1f5c007145d0fa60038a6c87b3001c53b43cd800e28aa1e1c00714e90ef60038aa4876b001c55d43af800e29921cfc00715790d760038ab686b7001c5194357801e166a1a8c007150d0d260038a488677001c52f4323800e29ea18fc00714f10c360038a8c8607001c53f4301800e2aaa178c00715050b860038ade8553001c5224299800e2b42148c007157d09c60038ad884df001c554423b800e29a211bc00715a508ce0038ace843b001c540421b800e2b6a104c00714a908060038aec83ff001c55641fd800e2b9a0f9c007158507ae0038ab883c3001c57741db800e2b220dac007153d06b60038aae8347001c52b4191800e2a2a0c2c007147906060038a3082d7001c521414d800e2ad2094c00715f904860038aa6820f001c52740e1800e296206ac0071451034e0038a4c81a3001c52d40cb800e294205ec00715f102ee0038ab08167001c57d40b1800e2a22051c007146902860038ac48137001c5654099800e297203dc007159901ae0038af68097001c5794045800e2a7201dc007147d00ae0038af4802f001c563400f802e001e01d802b04e2001c0ff80e100320be416f8eb52945001e138803b0196011460083af0f2e02f41fd800f000e09bc025842705c252340f9404b800e00ec02282711802513433283af0f2e0c242a9800f082257c4134892a800f09bc01d8271008a30041d785cb009602f41f4944d0056001c6c0806b18760a3c14c86b11312070c178406b807609c40228c01075e172c02580a1017a00ac50680190522034c37d82de808b09c401d826f1d961c74022807b017a360410e8437087a) (ReplayFast.packedGroup 6 0x3c0808dcb01da0f9c208883b0a710406076802d015e003c078c4e30b9633d43a18dcb050103b601680af001e018400585cb0c06176c20b843f07ae13b438e8dcb295613a44f081b91cce3be4080820b04f502be660800e80c300b4005806106ee05742d58d3680c3002c057827306fa58dc385870d03da00b44f0800f1d4e018421e8445014a02740968e8d085212642f984ea80c300b44f0800b015e09cc753837d2c6e1c340f6800f0be6018474692f111ea5bd2030c00b015e09cc1be802d13c215740168ea70372002c007918d00c20b72057c26d005a002c00780af2de2278400c918c815f02bc21c8469087e066400796f10016006416f955d0b522f0c29c40af84da002c01680af01da16acbba80f10c4e0d0c0079835005a0a9c2a740f1822a045c47340ed805a02bc34a40c5805a03c2057d5e70b66137a016c00b001e17fc300858d005a09ccb7880af018a1b643548dfe818b002c2ff800f0c0216340168273015e031437281b9005a09cc5a88692818b00b413985ff0c02003c293854d0016163405786f5005a002c1c197cb068609cc30b84350a7216dc29f873725ee1fe4423820c815f1b74368888f0c8500b6005837f06b1002e007800b0a3e001a005c02d0bfe18042c6854d0016001c1f39835038e09cc1a2857701e606e4a6798a513fe0ec40578ea10bca409c26e402d8016621c1f38258801f003c01680ec803b2e941aa8b62801f00b44f08519029600b4062814b023e003c2498019054a05dc016800f1a7600720bbc37d037100762b183a10039047e08f8272803b1b2400e411f8296006408f414b805a621a08fc02d1c7e27843a1800f023e1ad40a595ef031a0e940bb418d9c7e27842d598bb178233d41cd88e70d0e07140dc83d709b20d020a5c02d1c7e27842d580be823f047c01689e10296121c2b7414b801e60a40168e3f13c21d0c0a581778d0e16ac67a414b805a003c0f18965065e0a1c6bf826509fe0bf208fc02d13c2031c2d5811e805b146401640af88c2118c15c402d815e00b4003837f06f212d2057c02d0a32001c0a581b9005a06f428c800702961534450402d805a071c0dc8470805b002c1c1818d015e025cb4b802c815f0d0c005837f070606342ff86eb0c0207341ab973706f2153400781a7015e1cfc97b87f90fe21e3c3f0853f086a05dc05d81e109fa37c20bbc0f50686002c6a5808b029e05dc07b82df04ea0da49ab8658815f35ec6be81db1ad635e468d80af17e5069e1a1800b06fe0e0c0c6802d09e211c40e6827306f215342f580f50b6e105c26f94570c0a4bfa0c6c1dd0a7d00b62ff860100160dfc0e683572e6e0d0c2f585b7086a515c38386070e425202007c02d001e071c0dc4161a27239cc886400f801e00b40b089e10afa4a542ec970c82c31bac0168161000e002c209842305710586016837906fe12d40b084131a76043a0b0c02d0a3203d420b402d9b3a16ac5a885bb0c060d643498272803b2ecc8bb400f803a058400794270015007600e855d0ab6025c016813b88fe16f2016c55d003a291c0ee9697012e156c2a185eb0e7615b423f8841075e5fec1ec401d8ab62784016801d2772125c00c82df01d900b628c8007005a156c4f093b100320632078c67f08e100b628c855d087e046c8678c9d0ab6278407896012bde00b407682a501ee4ec42228dcb1a761a5c75195a1068661cc8bd85310c5604ec9aa418d88724ba42ad843f05c60d0c09d85190319007621c855b1c7e005400e85ab0b29063675b85e6801f156c4f0855d087205a407892e931520dc414693b9001e0b7a0b0c55b13c2157421c80f1112a4ba209dc55d0a8617ac39b980f0b0e04ec0b0818d1b7611fc100418d831a11fc04c96c70551063660c96c7174905866ab847f073d04ee2b6884110de1b3ca8e86470247009c23f81ea81e31acc0b493b10d2214f2076d887000e002c2098258816f077474940a189060282005c47100162784a5e854b0bd606e41a185390a9e2e4c1ef400b8a96001c02e80b725ca0a5c65b8471016e4b9414b80eb0a9a048c00580f5089203c401080ec81e302dc23886010a9a03d422492e5052e03ac2ff8123001607341ab8851092203b614b80f50a722d2c74e82db01e2099c0ea80ed2a5604ea005c6010bfe07341ab80070246153400587252c2a1ee466484e082471b7437281b8816f11c409180b70dba06e205bc1230a9a071c05b41238a9a18042ff86e52bea11c407a81cd0afa5d64394978b04da18e4110853881d70ec40c681f0816f0b2c19086cb0de9001e024854b016e16ac024800701ea105c1cb812303960be407541238b5602dc07a8417072e0124003811f0b2216d4075c91501d6048a024c5ab0032001c9728297039a01240fa854d088a0664af3838d0ad2071433f83df086a196c48784be8093001c00c856b009102de3408b510b565db4003801908e216944c984fb009303ec4358048810714ec194886a800f02dc003829f0b165f6414d81a713c215344638b3904e660fc0dc832d06f6047486f808281e715344634083810614e2077d0df04e5001e0778015301a03bc5a880cf000e2d443ec40ef81de039c05b81a701e62ce407d80830946049e23f96c881e702dc0dc81a707623044136862d315a048c69d80eb81f611fc24740b9822231ac83f40b78172)))) (q (q (ReplayFast.packedGroup 6 0x2e72004c271083209ac0b6847f02ce01141fb85070b36002c21384210e6a09ec0b9866707ea1a6cba182810c3617d42f885ed00123bbc82b95db0ce2024a004c0f71de612b49c08529101220d4004883f10990a0634d8545255e1b14256888d0fde14a213dc27104d611fc1fb8167008a1514005843b0c32029433383f50bea2842138c26b08fe0fdc0b380450a8a152c0058469088e0c7c2b086090c320fd42fa869b2e860e22135c47f07ee059c022854500161cd42d3820d02a2077441f8841106a1e2413284190896021c0bcc4e702f109960a885450a9616949e5852b07da12041f38b9d038a1974bc183ee82cf11fc1fb85070a96002c21181670896111c2ae855b07ea187c97482af0cc1059e2d2854b0846333c309850700160f241eb83d502ce175c28885950faa169c2a1848107ea0834ba18843104e1312096c3e73149047e1c0811f0ac204b435180a528ee111a130c61b1905084e65582131a0d014694790d500a23f0a12ccdff0de508b66068aa084431024291421f8d461a942be4177990205dc58f421784d22f7422e420b852e0a943288f1883f7305c04580bc83e3171c0f5c47f012d0296a67801903ea51e40a5856103f6002cb1c93d3014a01e4077827310ea07c447381eb053907ee00c81f501de002c0b984bf125601b429c84c10966090ca038bdc83eb158401793a683e304cc14b854a83d71644355843082bf11a4139409984e601dc04e87c107160e3c2b48331051e083c0af406b8c3a11fc04c94bf00d5026607085f5013107862e0843483af0aa42fa840682e305c40df41cd973217d401341c78d1e16da0e2c3eb08fe2d1a0e1c25504e506fe13881a588fe00c20bac09708fe0cea0afc5e906ad054e21682f8815702b4055966881d330bc0748630807b16bc0748411280e011c6178423084a38dc01e9566828331ac684918081fb193415980fc81eb01947fe4023804618da062cf451fbe09247b940af813a11c400c81c118b900f62c6849c800b0b3402940039ec203147cc80f50282057c7d3901d000a000c7d18fa5007a3cec0a9940701f612cc01680af065a4e9c0af803d1e76054c0628f9901ea38840a08fa7203a3e942cf85af1f3a05d4c414153818a3e6407a81411f4e40747d18fa500a6148c260802c807b03147cc80f50282057c7d3901d1f4a00140018c1b086e014c2918f9d007a39b48f782b4800b05047d180c51f3203d47d28f7d1ec216142d180051e76054c02984371f3a057c0338fa712c240745e48f9e82a7057c7b0803d01ee03147cc80f51f4a168c7be81411f4e148c80e8e12800b3d840628f9901ea3e947be85d30282057c7d3901d1f55000e0af8fa7018a3e6407a8fa502a63e742e881411f4600e43618f61133e091c164937d00a6001473688551f3e000c405896103ae1e720a9c15300a605047d180c51f32501c2b580fa82a700e40a080f7018a3e6407a8fa5086e069479d414182be03147cc844102a603147cc8047037e3d8407a8fa502823cea0dfc2a52b0602ba0bace0f0822085a0a9c153018a11047cc41539e7603147cc80f51f4a3d8429181418b9e1072062c0c500163e92062c3c902ea031479d81531f4616842f58f611c4206fc80e84bd028207ec6fb88031f1a0b2442b803926260cb49d38f9c82eb3d840ba8039048e395c1e481c682eb07347b081531f46306c7be8175037d054e0e685eb02a6070c0af8f6123923e9c47e88090f524cb401c8c1b0b0a395a0e1c1530792070a0a9c1eb079217ac0e2815f02a60af40f08d131ec202bc6fb41c5839a17ac0cb82af1ec20a940a98df7085e16120a9c3c902be07140af8fa7096e03ec0e68f3b02a63e744098a911f3507ae1e4815f2639054e1e485eb039a3d8471081bf0c8212dc98e80fb1522054c7cd80af1fc507862f58e2116a507361e485eb039a38847b08f9902be148c0e28e5e839b014c7b08f9902be5b847d341c782be07167cc8fa7263a130c25e80531cea3e8a0e1c5eb1f323d847108e56837f057c7d340c59e763df47cc80c51ec106960d28778837b1cb433a84f9105647820ddcce108fe0fc203fc0c708d2624425a807f0b960d5c14a85b48143378423f84e6802f028400b41a78e6e31da076c13901d906362378cd082ef0c4c130417380160e42079c0f310bd052e0058c1c802b005432940618b020182099c00b02e504b6005931e823f002c0df402f801600ba024c2a50091040600583810e824d82078cf95052d03b60dd822c818b08f43d140c186a6087a057d1a513b10016253800480a301448ac40618b2218ba016c5a3268615eca16400b805a621c016800b003206e41a1841304b201842f584350a9e14fc1ef85c12e5d003e23c867c801716ac00580af03960312005c00f015e072c03080c1087a110c22289fb2842002c2d884b10a71002e0608061001e02bc4fd802d13c204e409981cb0016579cbba826b04e6372c96240c1805a003c05781cb0376070c060842907ae172cbba94d901da09cc00c81b90766139420b40ed815e072c01685cb2bce231430140c1805a02bc2d581cb0386579c68e8602815f02bc00780ed005a03c403080af020227ec1fd802d00160a946e585cb2bce030408f8097004e5b2434b95a11c95047e01680af001e018407683e7086a14fc2a784bf108a0f7a080c02d015e) (q (ReplayFast.packedGroup 6 0x103c09988f7107e210441a878927ca139c0b5808d06b6217c07c864111120602046c01f01aa03f401d8549072a1a8428084af02010226005801f01aa07740e9812d055208fc1ef80fd0076101c39d8401081e04cc044835306b6006442f408991ee21043c4854900160544a5f8089011a58d407f84e706fe49fc28c83e700721d2493a41338a0e05aa096c01f01aa03f401d8549080e1cec0a8869b06d6241c74f81d102f503f6096840f01fa002c1e6801f01aa156c1d5816b2ba6028a096c01f01aa103c2a980fd07be074c211942704e6192c0b486b306e20cfcc54811f87ce09a2088c4e712bd04262ad800b07be52840b1401f803e03f6004816b008a103a00fc01f01460f3408482a906c209cc07e840e821300640a54101880e1cd428395db0cee19d41ef81d3030204b40c2401facee0aa413694010e1e103c2a8864b07be074c15b801f051a14942cc40fd880e15449e683df03a660d42c7404d832a0b72022c64d0266011402680fd0902125c0848101022211fc5cd41118c9a011402680fd090204cc24b81090202079c33a81a7268e11fc2a2812f17490406080818482130a94155815b1cdd040633a8507141621f4423883112b6135409781ab268e0aa207ec04d0a0e1cdc08080fd03ce05bc23f856d25f615145d040fd808a19340c280fd1356028a07ec045030a04040268519026603dc28387370c9a0a9407e94fb10fa20c44ad803b299e199c2ae827681fb0a9407e4101809a011428c800b0a0e19341528843107e21e4080847f030a19d440f815b0cce0aa496e8f2504c1040602680450a3204cc283864d054a2e6c40f80fd82b6199c08840458212059402280fd07be074c1f380a5311d03f6022804d01fa00bc2af94c681fb01140268481054a040408f847f01fa1484097411f82b6141c5b895ed0a8a04ba080c2a5020203f40f3847f17422d8c2a28501106e220a07ec35b0076055c2a286a10a5a20d441f811f110501360848164808b042402683fd07be074c1f3813d0c9a141c026816f108621e402298a502cd013609c82a50cce04cc07b82a9009a210443780fd07be074c084813d01a903f62039725007603f419c404d8552154408480d5080e04e424082a50cce04cc07b8507009a06a41ef81d3027a5c9401d80fd27ae50c419c4139826603dc08485070c9a04e40b383051bce21f4423816f0552035462496b506b616fc1ef81d3034222d41f3843b311d05be0f3847f11c22e920b3c18108fe2d5a09ccb9d2642147c1f383de8267141c326813302de05e42df88831086212c41388790ff6131c022848102ce04e415490e7014504e60b990e7169a2dc434281392642147c23b97f916d105ce5d2817316b5059e0bc8133036a059c0998179036a05bc2df888310961fec873847f16e106d615282a90146129464d818482f30a9432681330cce002c2838179080e0aa40da851925ba17d41e641b5826605e415482a50c9a199c0e787b9023a141cb788181091e312433b8de72d6a0d6c43b81ab06e6057412f87d305e609d41ef81d3067a60d47fa417982de141c32681e71106210c4138879098e0114240847f16ae0f7c0e997f1026611fc5d2864d054a199c0e7851902f2500c1954179854a04cc3338519010105ce99086850272147cbfc8cb082df04cc2a882a902cf11fc5d24133821204cc2a2812f02cb2c3423f80d4825f0f7c3de812e8267193415285070e6e047c26480190792073c08e813302e5047e00585bf023e161a084c64d054a05b4084811d0032073a097c03b08fe2e82022c3051bcd002602280088153210c417867907b6119c23280a90e2e04ba004c097001209cc0dd80450b4a152ca1394e3306a34041ed8cff09a2009a004c045168e2a8402281b504da3264056800b0012059408f8bd102ce20fc42080c10f12335c66385430ab634045d4802682cf08340134165a99e0b1a004c0451a0e2a84004854b02ca07b401386670c8e52a466b82d1076e0adc040870d0e1e5c94c464165808a00245e8836b13bd024e05296f2801301142a5809302da0b1c0da81dd00120ecc1a1826d19320e6405685a502de34040b28151139e1e1c3c4875719ae20d442083751a0e5bfc0b3828482df05b40058163004e04741094163884650bc129855b1d82058c2bb95a4812701140048bd1299e341c1a1837319ae1a74049416789e2120426798ad19fd024e0da802712e62a82004c3430012024a0b2c2c717a258cc6804093837653243fc878f04e601142a585a7036a509c80f8d0080130d0c0dd94c90ff2211c5508093070e382439f81e90ada00242a58d0705a2151c68040a78d3a053c1ca80a705da0bac0db9756814f1a741ca8709014e1fac174950c82bf0dccc5540a783b20592022caa1001311fc2d2873507ee141c0b380450a8a00241e483d707aa057c1fa9743014e0fb433a8483098a20a443e868c814f152c2d283e7014e59841ff8481038a1314412884c82bf16941ea83c90126152c1fb85a7041a20fc41a8265083211a42d2861310821e240a885450a0e002c139874102be05bc4cc83ea82df07741a1816f168a1904264415f83ba05440bc40938a96002c08f80a502bd002623f826b04e2002405283f48013002423f83f702ce01142a285070a961694ba181c5037a213426b83ed10860fbc1f388272dc6) (ReplayFast.packedGroup 6 0x57b428c807f306a494c9f785450a7e02cc049804a802f09cc00d84f1002e015c03d92530a32026cc1a8556813709cc00d96f1093e57b42a28473306a14fc04982e080f7015c00b82730036026c10480a508d201fc03d409b80ae09cc278820106c24f3429c942709b501ee24482ef0869015e28c8017020e09cc04d81f32de2048426b807b014a11a42db40178e7609cc00d84f100ae07cc9ec883f106a154c2db8469306a509c20c80170d05015e27893ef00ad01fec1a853880af11cc10d827300ae006a02dc00b1eca09247e1402f8036071c03f85a88037031c28f812f0016006400d802180da26cc3458bdc8037031c00d805b025e16ec70d826d0a3e00bc00596cb0fb225a409c813504920c242858b970812414200dc05b0b76006413c851f005e03c419682350026006c01082a32de260bc64e40c780b616ec00c80c7183658ec19680f0818f051401740678a2a03ea02dc51f025e002c00c805b127a195c345863680b700bc28f80c704c6006406a813d04f2097402d893b2d3a019c3ec40c78016393c2068ce2805f09b4017408786fe0022017c1a5052200c4239823321be031c017835f06c20d1c06581bf06ba07d4113866a805f00c4043829107ca4d6c239823321be08643f9886f0f760944a13802f046e539c0df408782e219bc0ab824b005f04bc1f283a90ff2211c0ad8087005e12d423840878016021c09783e507521fe4423815b089a5f2c0ae803101ae19ec17d415d806204bc23f88830531056e09785430ac25f2c441864482af11c4337817121be11a4a1381f5034a08dc48480ca829746446eb91b0828b437c245414386e20022032c00b00ca03d4125915e80b7098c02d842e82830de4004413d85ba4b94004405b8316234c02d871e8273002c6894135ade20fcca99801b1d8a04d206cc00b01b2410c1249270825f11f423c812e826700a445a412f88f602f203ac53b00e904b648989b2824b05048a0800524cd03d607a9042815302a400e4109a55e08f48f94101a54e43948ad40ff93da050c71440f185be0a5c00440d7884611c2057c09d0336061c00491ef00ee00a414b9323119602bca1d8538815f01dc004809d033647bc01482972646232c0578ed1004e533c23f84da815f002403b8297005207b4a67809d033647bc99188cb00a602bcb7883d2815f009c004829d1e263a8461989e1007e0ecc1668729221a450413385f5197d0276a6780d700ef0134004961519ca533c03b80e70cce4b9203bc04d2c1d01cead091c12b42544c5db406b8bea198a026c9fb054a010c01481ed06fa58dc0cb8183022a4ecc386870b0e1e002c03581cb00e6164c47981c10032463402680670b1616442c1863d04f2208c2a085d507f634ec28c81f9024a3c2a035c1830086075404e84290382146423580ae805300941b8802906e616249a84029820200941b8800906ea0dcc084800b00d60504291812d09e209b410a80710052364403b8c1280530dc4004837506e600a4314813f025d01c607e8518805301dc00e813f005101ae080802506e2002409691ef00a608440d8829706e60dd407884f102120fec2ac8343010e37241e787ff1012208440587a901fe45048a1910d00e2174c21d913f042a1af42fc842300d617f2038d10d07f60dc418e913902c24c2c0388453044a09541d883b30c1625f4b7885c907f2426a07fc205138600fa014c01d062203fc60b80bd198600a46df412f86e200241b98343010e291c314878b06221172096c101004a0dcc1b8837500160226004852301e20224096805301f600fc11681450a5d04b6004829718d6050445781cd033e0f442208437212d0426080802506e2002428f85050172193a080c02506e20dd433340778bea01da07fc01d0622370a03bc0a90622015623f8128804b03fc136815d004a1c2c19f960d0e1a0adc051810100ee03e4b3d82930012015412e82bf0415040607f815d004a1c2c19f826d2c1a16442c0827d00160adc051810101fe09b40ae80250e160cfcb0680a31cc60352080c197078e5a74033844681ff27ec079c01901a9035e33380d585960b8c00440a988fe007a050c47f183102362fd94c68113199c06b401d811a2e9404b801d161a0dac00f808b03b20354013873107be074c04480f31742108c07e8b9b1b7a489472988410152053c3c48b5716c605fc07c80a081fb108c1f38061311e12342be40f3812e02345d2801d161a007c398836b01165b24a5f4089803e025c0468ba5003a2c341ef808b04e62dc4a138ecd1741007606a808d174a025c00e849516e100760f6808d174a007c0f380d5004e025c5d18883008a191c421883f1082002441787bf106a21bc1be80f3003a5abc1db82b704da1c34385870f051a2cd4c1980ad043209f4111946d2e721c145c58ba109321b140448b2103a662349a040f3804e2e8c022800906fa191c00f81e72ffa1a6c34e8ba116c615740af81a1055a4a1206ac08d174a1544013408d804e02342a98545025e2c32046c09703a604245d0801f03ce009c5d196c91106011442080090f120234586808b121250345b88b6301470064079408d82b659dcaf68b70811319d427b845680771a2c00c906a803f05ac01d80a3003e0354207850727de0f3201dc3cd003e035407e803b0a92101c39d81dd0016054404481d70c36))) (q (ReplayFast.packedGroup 6 0x502060c019011e024c00b8015019e1b9c010800b01c9008600580210869023e04682730032024c00b816d0ab2023c38e870f0e2e184430a86171b1a411c2e580c10086254a060c0f1021e5d6441d8c20811f05b4067808d04e6006404980170016183406083d701e2172c04786e70876156c5818729082e11a444282f504c60cda047c4b1011d033e00c80d502da002c04580930032023477d8273002e02b4060cd1508a902b631b893d1e5e2cec32b8015073a03d2046c08d06fe0024049801704da02a40818045015a0d0c00c800b10be1d0404585c90b9617142a1817f0f0e1e3406087730cda352c06d841b00ee03b405c408d8032002c3a0808d0125032669d83e70a1902de1368044812711ec0d2408d843e1bca022c08d08fe330c022827280970024081831101250116022804b011a11fc66240b186fa0022022c08d008a11fc59a4045808a00241bf808d0016144c058830b02ea02dc23f8ca28163023423d81750a2603ec01381a4808b023402285130622533c06782a50206024e07d807b00a502360c8804b061a02c454280090a0e0234181830f01920d24af6854501260d42064c5072df1023619d80090016032442f8375011a0d241b28110819310141a696e7299e0d22058c19100960c3400580b106920f8c139837f003e0cec542820d020a210c3c18c8d064602de07c96f10a3206ca058d67704e5012e00580c90162064419d85f504e6038c05b804b00460df493f8355080a027e014893c809702c42fa86b7069207741b586cd0e263a4c04f8479080a0d44320821d06e2509407e804a816f03240c8833b04e6038c05885f50d6e002c004864906ce03a405b834881d3008cbca40e38a26007a064c0e304e6032423f80e8808b011454240e980162cd428980e900120df404b802301f60c2c65181e3036503a6188809706ce1c0c54240c98192033e23f8bc6819309cc0648009019e038c23f897712f62cd4654851302f9033e1b880f90052033c071c47f1985033e0ba847f01160dac8088b35194640dc17387da819311fc6618e271669027e239847f05e1011e00487cd00f6035201ec9d7248d005601e8107082a104400c8015008e177c62e96610429011e0838411082a006400a80a901e2172400585af008e5c0425f85ad01f60184bac809e808f29ac457841b049209a44eb811e802b041c20a8019007a104402380150151011e62e8ce4802b011c0838415003200f4005841110ce047408d9601045604540a980e3002a09b41d88371113634ec1e985b90836085c1858533012d00f608384150822006408a803d01aa03c41be80cf001234ec05c403d820e105408a81ed00ee011c1368019001600f406483df097e14341be893c807b041c02381ed082a10442d7966100c200f407498950a6e10cc1e98bb506fa197208fc50d01f50456083841104e6538c20a83df021f1434087410783a6002c28f85af0bc611c4126976d04d20a2420d40b580fe2cac05a8ed301dd03b60a48d6c817302e407d40d789ea3b7c07d40d380fe2caa063c09718be3a142cb8b1a816b0fec03f827308d22642057d7ad08be112a052d7eb137101ee03d82730136028e03f85e28137005c036c41300d901ee03b94070012026c0518279002e406c0f8807b069d028e00c901b1ba9026ea0380772806002c228407f803609ca03dc3fb0582000a038cc6302ee321a037c09708fe15ca036d4e3097d005e01382730826538c00b83de80af415495780cd1c61015640383ba80a32f9c60b80e10d3a0d544b9404b8016158c674827d315100ae6e481252b42014492340278a32008c01580a90a7e012c60b80272de22f6c185867700e2197c720404b89e2008c01580a90a7e1cec23f820901a201c40d185450a06210c43c96f12e06034a015c0a903ba008c278826d2de2015c025806d0bce0414037873b27b221043c480a300aa0dac23f8b73086a01c4015406f8bce154c0fd80a32516370c9ec836b1b4501b627881dd04da008cb788057009601b408285531106210c42087830f12323403780bb011611d4a418d2702a201c4698406f88fe5bc40378473060101be2a996f103ba01c41f381ad04d205445b98f0306d60024694814c80db00a4b78800b004e11fc0ff830b04720dc470a811f0a71015e0ee84cb09e20d4c0a780571332009c542806f08fe07fc0fe812b016a01c410d40578bce04142a9814f06a658d43c387890fc221042b686fd0e765164661404b824604140258d5508fe0ed2025c5531106210c3c18c8d077a11fc686402380f601b402b804b001624d403f826327fa06746048581022e0454011859303c101fe28f801900ae01b403d800b126a07b4a0080d5027a1c2c28c81170afe056473e80ed04da08c4b57857c80f709b402b806d001624d40f681930f72483422d8a2280db0df41b9806d076607b4406800904da006411787b9052d01b6136801906fa00241b983b300ae07b400589b3059e04b403685e1058a114c1218b05295a57a417285832eda0fec4b584131259015e03b8019267202ba025c00b014a158422391ef0899005e00b847f0096005c139801b0a3260d4b5d404b802e09cc0258518805f00bc139404b89e2009c929804b2de234ca025d3ef003657b423a8545306a369c29f80931b59005e139801b09e2005c0ed80bd0626) (q (ReplayFast.packedGroup 6 0xa4004800b0032000401c961101a90016014800900320014000826d004a011c0098edf00060efc31188588053000400c82a50052001400d83fb002e00dc171804d0b92172c01540378016014c49e876b0c6d00ae000800500360fec00b82e301ce0a9401b803b022e00ac14787810af900ae002801b002e0fec0058001018655742c8802b032e58ec3648309128d00ee00580c10cae17dc05640378002001400d83fb002e0b8c152828b078202fc01583070086062c0c184b90cd100ae005805305aa107a014c029000a09b41528019000209d401b8797165a080c3d2885b064e00ac0dc85cb00760a3c2be820f007900ee00080c32aba188424d885916d6012201bc029000a09b413a8797064e01b40154029ade20a1c145800504da000400c82e301ee0a9412a901b006e00ec0dc85c90b96372405f82030f3e1eac1e0802909421b2496b84bb11161952014cb6b00e24794014403b98ea317c58d828318e100de1fd85bb0fb254cca0783f28057025c18c823b1886317c63a8b1b03ca39acb8840119886031c0958b1a800b0014000827301e601ec03b8019001600240238013010200e402f850e800b0a94000801105ae09cc005804d1b9237cc10387a7100e001401f803a800b00440008273009a37cc15282d70016372410387a50fda1e9c40380052c6e1c341d1811702da03e414588f300d2406c02a970100560dbc62a84a904b60e9a012c4f100ba011a002c01101ce000400292f30082002403d829f0536001c01b80130b16160c13985cd004a02041fd86371caa195a020c011000a4bcc00082a5008209cc026800b1be6372410387a7100e00ee01d8055927a18dc59d966700a7019406c4049a48e22049244041800a00fe28f80170077025c23f834e800b00440008019000a002403d8007006e09cc03b80398c6e0b0c32b40378012004c020807b000e372402382050f4e00dc15d82c91aea26e201bc8070ec200e4b33840b235209fc91d40058032004400082a51dca0a2c80d8273009a002c015802d000a2fa41228247128600ec32b402da7663694bef402b9be6372410387a7100e00e401580d90c6e599c0d9402b9b92080c3d287df05ca00ac1e081ee805700e472f81df1dba06bc93940139c7a063c9394011800203ca002c13b012d000600082d30032560c0098011000a00aca56825f023900ae00082d30c4601ecb7894030d9202a408683d2800b0004169958300260044b0a8623003201ec0048049000a03bc01582d50b3900ae0048c4d012e21647e94029a612465a008c2d3065a4acc11a4005800a5bc400082d32b06004403d80ef208d0016b78800105a601ec0444001803200ac000802900160014014802b054a02a4ad0802c800b00240988c6b000a014c68782cd007d00b601b80031f7e051c7a74029805600a40048523000a102c05c402980560fec0058dc900020a940168029011e01541e24029805209b4a9e800b0bc604bc08091c30d160422015c00b0002022c01580730052276c00b80230b1209e4c3782a080e709cc04d807f13b500ae00280090002022c6e484f100f200a4136837f2a7a01cc2098017015200ac04b861d011b025c2e58275097e11741d69319051614ca039c5e300e605c48ee91c280f301e40698017097d01e603c82728117022c000802d0052023404782210011023e1528e5e811b38bc2048b6081170004002800907f637240d88207064e1e7c3d2807f0036008c3d587df07460dc42ac85892a7a09e496291c3176e0b94b788673062a54cc94780ff219900b61fd80b48003002c000808d07f600b4045809916d6148c6358125017209240768567201d00b61fd801713b500060058005011a0fec0d882751b92081c3d3877b0ec2023c0168037049e018c84680012115023e04684131b9206c400282070f4e1d841fd802b011e222c0529038811f02341fd84130056005c00281b1068609d479f85cf1f763b4c7c0808f1151001663580051cf502967f4952520990236046852318d6002c0298125059a08448208249014a15c405c40a58492292c052929917850266045841e80ab06c410380550f4d00de9bc96ce805b06c46e482070f3e20843d380031e7e3f0c7a78fc5078a3efc02d81470d1600b401b831b0d6e05b41d189e5132e3a1c7c0408d80160232047cdc9040e1e943ef87a70eda1e7c41080031bb23cfc7e18fc51f02187430d8e131b623a1caa580ab0d720764a8689e5014e1f8c18b86891121023622881b11b92081c3d38807011a23f4225836d16c21aec58b408d88963b4c06e85e281172f4c2b287c8811301fc06b4079896a3a0c86f403d84524182010c00b02da022c0498017011a00f400a8417004209b4054841b04fa112a010c00b002e005400c85cb07f609cc056874300420e3c1c58325054a08a4279863505aa023a01ec01707f6002c00c80150b96030403c8089054a00f401789970132470a01ec017002a0fec005802904da02a4a9e88af031a568411e803c8133005c1fd95a1115e02a203cc077008613fc2778079013103066e480d5085e387467189471c9e0904027814908b1023e184923c811b033c04680190126005c045800b02da023c06080150042036c1bc93a7089d036e00495850231008607780208183023c067808d04e6006404580c121be11a476993a70232) (ReplayFast.packedGroup 6 0x3001200040088027000a003c05e40058006002400880150006002400880270002001407d80290151001600180090022009c0008007003e02dc00b800d0bea0064a67801306ca040c00180090016001c002803906ea0124021804c803300040944017800e000400f804700025bc4255401380020342008c011006204bc00080070a3e005c00f40118026004409740138002007c001800900460004278812f000e012c23c80ca8003000c0048093004e001c009800308fe00240108001182e533c6e14015804e004600980068003024c008800100060024013800e8003000c05b8011001200840498c170006007400480270016000400a80770836473c22781992d920092008c0030012024c01385f50152003400580330292004200bc31100cd003e003800f00390036005800c801307ac00380090786004e054800f8a26042a004c00303d6001c27883c300120f64a678a47009602a2004c1eb0786001c054800906220d0cb9e83e88013000c003805b04ae291c0f6813300ae53e402a40078016005400c802d0012004c0078007024e01ac09b4007800e00ca007c0130012002c00c802d01f60104015804f001e005401b800d119a00aa007c0030056005401b80350772010402781f7001602dc012814301620d0c00c801b001a3724010800f01420fec05481e708fe014435c83cb027e2f9c2bc87ff02aa6192009c0030012002c00c802d0046005c007801f0006005c09780230a3a5bc400980b301c202ec2aa871a8027002c23c801302e200ca004d7010016002400a800d008200ac01b804f03d62332016c003010e1d04016885f00b100260f5801f012e1cec278851f069e172c20984bf001201842da40298a12128a012c003013e014a007c02108fe003c018401388f204bc185847f04dd000e051802f00060fec0e18029002e006401280fb002a004c027803d2392599c3ff88090f561d8c9848063019200fa014c02f01460fec0e18025005203ecb4b84cb2e3e00fc1f384be8053104c022400780520034008803b073a001a017c02f00dd011602284be80130234004404b854a012a02dc2a500f5016612c800880af0a9404e4055854a0162029c25503650136152842a80930a9440a4001800222ba023c2a5091d0116a7180448087095411740418002441201fc001226d00f60009134807700048af4039800241fa01bc00122b500ce0009140805700047b640298002441a012c00121f5006e000917a802700048a1401180023dc2006c00122f1001e0009180800b4534000c019000a000409e8cb701e1001600580151be600140018007054a000400c8dc9040e1e7c3d387a50f561f1c3b687df0026006c7bc8f911e7e3f1400882e700b61894209962f1f7e003406f868b012a380c960831706c61f7200dc01307f661bc0034013802a112c22880130b8602bc000801901e204f40028003000e006c2f18b97018a1a2c097401b833200544f980eb00fa1bec0ea85350bde158a009c0151be6001c15280191b92081c3cf87ab0022000407880052b42397c00c801508a2112c1ee82791c3d0046002800300023de47c884cd1f71001600580130002001400c8cb7027900160088033000e0a940008015000a00646e482070f4e1e9440387df003659cc00889688037491c90e91af254e4abc17381ae800b00540088007054a01746e480052b42491c8d7804f00ad001600a80250002004402e8dc90066001c15282070f3e1e9c40380290eda04f420989f30056001400d92090c1e0dc444d402b93f21024066921d235e02442ba402987764152012c015002200cc00382a5000201746e482070f3e1e9c3d588070776491c90e928f099a46ba008c007054a0094ad08011002a00cc1f087a50fbe004c0008019027a00a412a802b049208f401d8c1b007100ae0008033000e0a941f0879f2b4204f43d287df1042222c01d8c1b09fe044c01c4029800e0a94ad0803307c21e943ef827300ee222c01d402580220054009802500320fec0158001027a0fec0198007054a0f843d3876d04e6183c03b83b306e200dc2368332804b00543ec80118026000402e84f1002a03dc00382a500525684012826d000a00f42099059002100f612a8001027a32dc0198007054a0f843cf87ab11165bea012c007054a5684000805d027a32dc01983e10f3e1eac139860f06e2222c012803d0826062201ed013209a40e4266903280530fec014802b80360c9a014c3fb0026000402e813d196e0054003827307660dc401592090002017409e83fb04e60ecc0038371005200ae19a82310b022002014c00100ba00a409e4025800e0a941f0879f0f8e168c00090572066408401590130c4a174c0e48024807300048f9918723da471401c91cc8077000482b9013207240cc82880398d1605247014037806e20e4728403788121034828402b8b46415c81090530d7a384a014c013196e001c16c801508a200cc00382a507c21e9c3b6879f0f8e00042048403004a4d2c41c800d23e6461c4fa986b2389009682b9013207240cc82684851522413a009c001003203c2003c0090002001c00c92e4800f0024012807b000e0054b0a80190025009600080848027000408c8075010615940a54005802e01fa000c015000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37356 : (runProg 6 (evenMask 217) (s37356,get4 s37356 0) p37356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h76 h84 h86 h88 h102 h104 h106 h112 h116 h120 h124
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37356 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z6909 u82 82),(R u1 Z3 1)⟩,⟨(R Z885 u20 20),(R (R Z4661 u106 106) u120 120),Z7479,(R Z885 u20 20)⟩,⟨(R u40 Z1823 40),Z5156,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u102 Z2796 102),Z6088,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3866,(R Z7049 u82 82),(R u65 Z238 65)⟩,⟨Z1257,Z4803,Z7726,Z1257⟩,⟨Z2083,(R (R Z5397 u86 86) u106 106),Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z6286 u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z470,(R (R Z4116 u76 76) u124 124),(R (R Z7179 u82 82) u83 83),Z470⟩,⟨Z1395,(R Z4906 u76 76),Z1395,Z1395⟩,⟨Z2250,(R Z5578 u120 120),Z2250,Z2250⟩,⟨(R u63 Z3234 63),Z6608,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z697,Z4366,(R Z7292 u82 82),Z697⟩,⟨Z1542,(R (R Z5019 u76 76) u124 124),Z1542,Z1542⟩,⟨(R u113 Z2526 113),(R Z5752 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3433,(R Z6783 u68 68),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3703,Z6936,(R u65 Z28 65)⟩,⟨Z1046,(R (R Z4724 u120 120) u124 124),Z7604,Z1046⟩,⟨Z1897,(R Z5316 u86 86),Z1897,Z1897⟩,⟨Z2912,Z6136,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z286 102),Z3971,Z7081,(R u102 Z286 102)⟩,⟨Z1286,(R Z4824 u124 124),Z7757,Z1286⟩,⟨Z2139,Z5438,Z2139,Z2139⟩,⟨(R u63 Z3140 63),Z6406,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4168,(R (R Z7215 u82 82) u92 92),(R Z510 u106 106)⟩,⟨Z1456,(R (R Z4946 u76 76) u86 86),Z1456,Z1456⟩,⟨Z2295,Z5609,Z2295,Z2295⟩,⟨(R u127 Z3259 127),Z6682,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z720,Z4452,(R Z7344 u83 83),Z720⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5048 u76 76) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),(R (R Z5821 u106 106) u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3489,(R (R Z6824 u68 68) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R Z6981 u92 92),(R u1 Z45 1)⟩,⟨Z1085,(R (R Z4748 u76 76) u120 120),(R Z7646 u92 92),Z1085⟩,⟨(R u102 Z1968 102),(R Z5341 u86 86),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2965,(R Z6176 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),Z4020,Z7120,(R u79 Z341 79)⟩,⟨Z1302,Z4851,Z7803,Z1302⟩,⟨Z2155,(R Z5497 u124 124),Z2155,Z2155⟩,⟨Z3196,(R Z6478 u92 92),Z3196,Z3196⟩⟩,⟨⟨Z577,(R Z4276 u86 86),(R (R Z7236 u82 82) u92 92),Z577⟩,⟨Z1499,(R Z4971 u76 76),Z1499,Z1499⟩,⟨Z2347,Z5662,Z2347,Z2347⟩,⟨(R u127 Z3294 127),(R Z6726 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4496,(R Z7411 u92 92),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5088,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z5867 u120 120),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3538,(R Z6844 u68 68),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3828,Z7027,(R Z164 u20 20)⟩,⟨(R Z1154 u24 24),(R Z4785 u86 86),(R Z7681 u92 92),(R Z1154 u24 24)⟩,⟨Z2019,(R Z5365 u86 86),Z2019,Z2019⟩,⟨Z3009,(R Z6220 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z426 1),(R Z4068 u76 76),Z7151,(R u1 Z426 1)⟩,⟨(R Z1339 u82 82),(R Z4880 u120 120),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2225,(R Z5539 u120 120),Z2225,Z2225⟩,⟨Z3216,Z6546,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z656 79),Z4322,(R Z7256 u82 82),(R u79 Z656 79)⟩,⟨Z1515,(R (R Z4995 u76 76) u106 106),Z1515,Z1515⟩,⟨(R u102 Z2394 102),Z5712,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3357,(R (R (R Z6752 u68 68) u82 82) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z764 15),(R Z4564 u106 106),Z7438,(R u15 Z764 15)⟩,⟨Z1787,Z5128,Z1787,Z1787⟩,⟨(R u113 Z2739 113),(R Z6010 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,(R Z6884 u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R Z6915 u82 82),(R u1 Z9 1)⟩,⟨Z889,(R (R Z4666 u106 106) u124 124),Z7488,Z889⟩,⟨(R u40 Z1831 40),(R Z5173 u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u63 Z2815 63),(R Z6108 u83 83),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z255,Z3875,(R Z7057 u83 83),Z255⟩,⟨Z1264,(R Z4810 u120 120),Z7735,Z1264⟩,⟨Z2108,(R (R Z5402 u86 86) u106 106),Z2108,Z2108⟩,⟨Z3075,(R Z6302 u92 92),Z3075,Z3075⟩⟩,⟨⟨Z478,(R Z4128 u86 86),(R (R Z7187 u82 82) u83 83),Z478⟩,⟨Z1401,(R (R Z4914 u76 76) u106 106),Z1401,Z1401⟩,⟨(R u48 Z2255 48),Z5587,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6624,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z707,Z4376,(R Z7298 u83 83),Z707⟩,⟨Z1549,(R Z5031 u76 76),Z1549,Z1549⟩,⟨(R u113 Z2530 113),(R (R Z5771 u106 106) u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R Z6788 u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,Z6941,(R u65 Z32 65)⟩,⟨Z1064,(R Z4733 u76 76),Z7626,Z1064⟩,⟨(R u102 Z1905 102),(R (R Z5324 u86 86) u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2929 49),Z6148,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z300,Z3978,Z7106,Z300⟩,⟨Z1290,Z4828,Z7762,Z1290⟩,⟨Z2143,(R Z5451 u120 120),Z2143,Z2143⟩,⟨(R u127 Z3154 127),Z6434,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4180 u120 120),(R Z7219 u82 82),(R u15 Z517 15)⟩,⟨Z1470,(R Z4952 u76 76),Z1470,Z1470⟩,⟨(R Z2316 u47 47),(R Z5630 u124 124),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3263 127),Z6688,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4464 u124 124),(R Z7352 u83 83),(R u15 Z726 15)⟩,⟨(R Z1628 u24 24),(R Z5074 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2551 49),Z5831,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,(R Z6829 u68 68),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3763,Z6990,(R (R Z87 u68 68) u82 82)⟩,⟨Z1095,Z4753,(R Z7651 u92 92),Z1095⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5346 u86 86),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2978,(R (R Z6188 u82 82) u92 92),Z2978,Z2978⟩⟩,⟨⟨Z349,Z4032,Z7126,Z349⟩,⟨Z1306,(R Z4856 u120 120),Z7810,Z1306⟩,⟨Z2162,Z5510,Z2162,Z2162⟩,⟨Z3200,(R Z6492 u92 92),Z3200,Z3200⟩⟩,⟨⟨Z585,(R Z4292 u86 86),(R Z7240 u82 82),Z585⟩,⟨Z1503,(R (R Z4977 u76 76) u124 124),Z1503,Z1503⟩,⟨(R u48 Z2352 48),(R Z5680 u106 106),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3319,(R Z6733 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z750 79),Z4510,Z7422,(R u79 Z750 79)⟩,⟨Z1712,Z5102,Z1712,Z1712⟩,⟨(R u116 (R u84 Z2683 84) 116),(R Z5960 u68 68),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3557,(R Z6851 u68 68),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z194,Z3832,Z7033,Z194⟩,⟨Z1171,(R Z4789 u86 86),Z7688,Z1171⟩,⟨(R Z2027 u104 104),(R (R Z5371 u86 86) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6232 u82 82),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4076 u76 76),Z7162,(R u65 Z441 65)⟩,⟨Z1344,(R (R Z4886 u106 106) u120 120),Z1344,Z1344⟩,⟨Z2237,(R Z5544 u106 106),Z2237,Z2237⟩,⟨Z3220,Z6554,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z660 79),Z4340,(R Z7264 u82 82),(R u79 Z660 79)⟩,⟨Z1519,(R Z5004 u76 76),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5725 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3375,(R (R Z6756 u68 68) u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4584 u124 124),Z7443,(R u48 (R u15 Z768 15) 48)⟩,⟨Z1797,(R Z5136 u124 124),Z1797,Z1797⟩,⟨Z2750,(R Z6026 u68 68),Z2750,Z2750⟩,⟨Z3595,Z6891,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R Z6921 u83 83),(R u65 Z19 65)⟩,⟨Z937,(R Z4684 u120 120),(R Z7574 u92 92),Z937⟩,⟨(R u116 Z1847 116),(R Z5181 u124 124),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u127 Z2847 127),Z6120,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3880,Z7069,(R Z270 u38 38)⟩,⟨Z1271,Z4814,Z7740,Z1271⟩,⟨Z2128,(R Z5411 u86 86),Z2128,Z2128⟩,⟨Z3094,Z6326,Z3094,Z3094⟩⟩,⟨⟨Z484,Z4138,(R Z7192 u82 82),Z484⟩,⟨Z1410,(R Z4920 u76 76),Z1410,Z1410⟩,⟨(R u48 Z2260 48),Z5597,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3251 127),Z6656,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z711,(R Z4410 u120 120),(R (R Z7320 u83 83) u92 92),Z711⟩,⟨Z1553,(R (R Z5036 u76 76) u106 106),Z1553,Z1553⟩,⟨(R u113 Z2534 113),(R Z5777 u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R Z6808 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R Z6959 u92 92),(R u1 Z37 1)⟩,⟨(R Z1071 u86 86),(R Z4738 u76 76),(R Z7635 u92 92),(R Z1071 u86 86)⟩,⟨Z1923,(R Z5330 u86 86),Z1923,Z1923⟩,⟨(R u113 Z2946 113),Z6156,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3995,(R Z7110 u92 92),(R u15 Z314 15)⟩,⟨Z1294,(R Z4835 u120 120),Z7770,Z1294⟩,⟨Z2147,(R Z5462 u124 124),Z2147,Z2147⟩,⟨(R u127 Z3165 127),Z6448,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4254 u86 86),(R Z7226 u82 82),(R u79 Z550 79)⟩,⟨Z1480,(R (R Z4959 u76 76) u106 106),Z1480,Z1480⟩,⟨Z2326,(R Z5644 u120 120),Z2326,Z2326⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6700,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4474,(R Z7361 u83 83),(R u15 Z732 15)⟩,⟨(R u88 Z1646 88),(R Z5078 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2572 113),(R (R Z5841 u106 106) u124 124),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3506,(R Z6834 u68 68),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,Z6996,(R u1 Z92 1)⟩,⟨(R Z1100 u24 24),Z4758,(R Z7662 u92 92),(R Z1100 u24 24)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5353 u86 86),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2984,(R Z6196 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u88 Z382 88),(R Z4044 u124 124),Z7132,(R u88 Z382 88)⟩,⟨Z1311,(R Z4861 u106 106),Z7835,Z1311⟩,⟨(R Z2210 u47 47),(R Z5519 u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3208,Z6514,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4304 u86 86) u120 120),(R Z7246 u82 82),(R u15 Z622 15)⟩,⟨Z1507,(R Z4983 u76 76),Z1507,Z1507⟩,⟨(R u48 Z2360 48),(R (R Z5691 u106 106) u124 124),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3324,(R Z6742 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),(R Z4526 u106 106),(R Z7426 u92 92),(R u79 Z754 79)⟩,⟨Z1736,(R Z5112 u120 120),Z1736,Z1736⟩,⟨(R u49 Z2706 49),(R Z5978 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3566,(R Z6870 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3848,(R Z7040 u82 82),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4794 u86 86),Z7695,(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u40 Z2037 40),(R Z5376 u86 86),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u63 Z3019 63),(R Z6250 u83 83),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4092 u76 76),Z7168,(R u65 Z450 65)⟩,⟨Z1356,(R Z4892 u124 124),Z1356,Z1356⟩,⟨Z2242,(R Z5563 u120 120),Z2242,Z2242⟩,⟨Z3224,Z6566,Z3224,Z3224⟩⟩,⟨⟨Z689,Z4348,(R Z7279 u82 82),Z689⟩,⟨Z1527,(R (R Z5009 u76 76) u120 120),Z1527,Z1527⟩,⟨(R u49 Z2510 49),(R Z5733 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3392,(R (R Z6762 u68 68) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4632,Z7451,(R (R Z810 u76 76) u112 112)⟩,⟨Z1812,(R Z5141 u106 106),Z1812,Z1812⟩,⟨Z2764,(R Z6038 u83 83),Z2764,Z2764⟩,⟨Z3614,Z6900,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R Z6930 u83 83),(R u65 Z23 65)⟩,⟨Z1023,(R Z4702 u124 124),Z7586,Z1023⟩,⟨Z1871,(R Z5191 u120 120),Z1871,Z1871⟩,⟨(R Z2855 u120 120),Z6128,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z275,Z3885,Z7074,Z275⟩,⟨Z1280,(R Z4819 u106 106),Z7746,Z1280⟩,⟨(R Z2134 u106 106),(R Z5428 u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3124,Z6346,Z3124,Z3124⟩⟩,⟨⟨(R Z506 u76 76),Z4146,(R Z7197 u82 82),(R Z506 u76 76)⟩,⟨(R Z1418 u20 20),(R (R Z4941 u76 76) u86 86),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),Z5603,(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124)⟩,⟨(R u127 Z3255 127),Z6670,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z716,Z4428,(R (R Z7338 u83 83) u92 92),Z716⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5041 u76 76) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),(R Z5788 u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3464,(R (R Z6819 u68 68) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R Z6972 u92 92),(R u1 Z41 1)⟩,⟨Z1081,(R Z4743 u76 76),(R Z7641 u92 92),Z1081⟩,⟨(R u102 Z1958 102),(R (R Z5337 u86 86) u120 120),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2955 113),Z6168,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4006,(R Z7116 u92 92),(R u79 Z331 79)⟩,⟨Z1298,(R Z4842 u106 106),Z7787,Z1298⟩,⟨Z2151,(R Z5489 u106 106),Z2151,Z2151⟩,⟨Z3182,(R Z6462 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z557 79),(R Z4263 u86 86),(R (R Z7230 u82 82) u92 92),(R u79 Z557 79)⟩,⟨Z1494,(R Z4966 u76 76),Z1494,Z1494⟩,⟨Z2342,(R Z5656 u106 106),Z2342,Z2342⟩,⟨(R u63 Z3271 63),(R Z6716 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4486 u106 106),(R Z7388 u83 83),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5083 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2607 49),(R (R (R Z5850 u106 106) u120 120) u124 124),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3527,(R Z6839 u68 68),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,Z7007,(R u65 Z127 65)⟩,⟨Z1142,(R Z4765 u120 120),(R Z7674 u92 92),Z1142⟩,⟨(R u40 Z1983 40),(R (R Z5360 u86 86) u120 120),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2989,(R Z6212 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z414 1),(R Z4052 u76 76),Z7139,(R u1 Z414 1)⟩,⟨Z1333,Z4867,Z7844,Z1333⟩,⟨Z2217,Z5531,Z2217,Z2217⟩,⟨Z3212,Z6530,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z645 79),(R Z4312 u86 86),(R Z7251 u82 82),(R u79 Z645 79)⟩,⟨Z1511,(R (R Z4989 u76 76) u124 124),Z1511,Z1511⟩,⟨(R Z2373 u38 38),(R Z5707 u124 124),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3328,(R Z6747 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z760 15),(R Z4546 u124 124),(R Z7433 u92 92),(R u15 Z760 15)⟩,⟨(R Z1762 u106 106),Z5116,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2731 113),(R Z5989 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3578,(R Z6877 u68 68),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3860,(R Z7044 u82 82),(R u65 Z227 65)⟩,⟨Z1241,Z4799,Z7721,Z1241⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5391 u86 86),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u63 Z3036 63),(R Z6270 u83 83),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z460,(R Z4100 u76 76),(R (R Z7175 u82 82) u83 83),Z460⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z4901 u120 120) u124 124),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2246,(R (R Z5569 u106 106) u120 120),Z2246,Z2246⟩,⟨Z3228,Z6584,Z3228,Z3228⟩⟩,⟨⟨Z693,(R Z4358 u120 120),(R Z7285 u82 82),Z693⟩,⟨Z1533,(R (R Z5014 u76 76) u106 106),Z1533,Z1533⟩,⟨(R u49 Z2515 49),(R Z5740 u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,(R (R Z6769 u68 68) u83 83),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4648,Z7463,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,(R Z5150 u106 106),Z1817,Z1817⟩,⟨(R Z2774 u38 38),Z6062,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3618,(R (R Z6905 u82 82) u92 92),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R Z6911 u82 82),(R u1 Z4 1)⟩,⟨(R Z886 u20 20),(R (R Z4662 u106 106) u120 120),Z7481,(R Z886 u20 20)⟩,⟨(R u40 Z1825 40),(R Z5165 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6102 u82 82),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R Z7051 u82 82),(R u65 Z239 65)⟩,⟨Z1259,Z4805,Z7728,Z1259⟩,⟨Z2084,(R (R Z5398 u86 86) u106 106),Z2084,Z2084⟩,⟨(R u127 Z3062 127),(R Z6290 u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z471,(R Z4118 u76 76),(R (R Z7180 u82 82) u83 83),Z471⟩,⟨Z1397,(R Z4908 u76 76),Z1397,Z1397⟩,⟨Z2252,Z5580,Z2252,Z2252⟩,⟨(R u63 Z3237 63),Z6610,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z702,Z4368,(R (R Z7295 u83 83) u92 92),Z702⟩,⟨Z1545,(R Z5020 u76 76),Z1545,Z1545⟩,⟨(R u113 Z2527 113),(R Z5765 u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3434,(R Z6784 u68 68),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3706,Z6937,(R u65 Z29 65)⟩,⟨Z1048,(R Z4726 u120 120),Z7611,Z1048⟩,⟨(R u102 Z1899 102),(R Z5317 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2920 49),Z6138,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z288 102),(R Z3973 u76 76),(R Z7095 u92 92),(R u102 Z288 102)⟩,⟨Z1287,Z4825,Z7758,Z1287⟩,⟨Z2140,(R Z5440 u120 120),Z2140,Z2140⟩,⟨(R u127 Z3151 127),Z6408,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4170,(R Z7216 u82 82),(R (R Z511 u76 76) u106 106)⟩,⟨Z1464,(R (R (R Z4949 u76 76) u86 86) u120 120),Z1464,Z1464⟩,⟨Z2300,(R Z5614 u120 120),Z2300,Z2300⟩,⟨(R u127 Z3260 127),Z6684,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z721,(R Z4458 u120 120),(R Z7348 u83 83),Z721⟩,⟨Z1606,(R (R (R Z5054 u76 76) u120 120) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2548 49),(R Z5822 u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,(R (R Z6825 u68 68) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,Z6982,(R u65 Z66 65)⟩,⟨Z1086,(R (R Z4749 u76 76) u124 124),(R Z7647 u92 92),Z1086⟩,⟨(R u102 Z1969 102),(R Z5342 u86 86),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2972,(R Z6182 u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z343 79),(R Z4024 u106 106),Z7122,(R u79 Z343 79)⟩,⟨Z1303,(R Z4852 u106 106),Z7804,Z1303⟩,⟨Z2156,(R (R Z5506 u120 120) u124 124),Z2156,Z2156⟩,⟨Z3197,(R Z6480 u92 92),Z3197,Z3197⟩⟩,⟨⟨Z579,(R (R Z4286 u86 86) u106 106),(R (R Z7237 u82 82) u92 92),Z579⟩,⟨Z1500,(R (R Z4972 u76 76) u106 106),Z1500,Z1500⟩,⟨Z2348,(R Z5669 u120 120),Z2348,Z2348⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),(R Z6729 u68 68),(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4502 u120 120),Z7412,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5089,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z5872 u120 120) u124 124),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3540,(R Z6846 u68 68),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3829,Z7029,(R Z165 u20 20)⟩,⟨(R u88 Z1158 88),(R Z4786 u86 86),(R Z7683 u92 92),(R u88 Z1158 88)⟩,⟨Z2022,(R (R Z5366 u86 86) u106 106),Z2022,Z2022⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6226 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4070 u76 76),Z7158,(R u65 Z434 65)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z4881 u124 124),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2229,(R Z5540 u124 124),Z2229,Z2229⟩,⟨Z3217,Z6548,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z657 79),Z4326,(R Z7260 u82 82),(R u79 Z657 79)⟩,⟨Z1516,(R (R Z4999 u76 76) u120 120),Z1516,Z1516⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5714 u120 120),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3359,(R (R Z6753 u68 68) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4568,Z7439,(R u48 (R u15 Z765 15) 48)⟩,⟨Z1788,Z5130,Z1788,Z1788⟩,⟨(R u113 Z2743 113),(R Z6012 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3591,Z6886,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R Z6916 u82 82),(R u1 Z11 1)⟩,⟨Z934,(R (R Z4668 u106 106) u124 124),(R Z7567 u92 92),Z934⟩,⟨Z1833,(R (R Z5175 u106 106) u120 120),Z1833,Z1833⟩,⟨(R u63 Z2824 63),Z6110,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z261,Z3876,(R Z7058 u83 83),Z261⟩,⟨Z1265,(R Z4811 u124 124),Z7736,Z1265⟩,⟨Z2109,(R (R Z5405 u86 86) u120 120),Z2109,Z2109⟩,⟨Z3087,Z6306,Z3087,Z3087⟩⟩,⟨⟨Z480,Z4130,(R Z7189 u82 82),Z480⟩,⟨Z1404,(R Z4915 u76 76),Z1404,Z1404⟩,⟨Z2256,(R Z5591 u106 106),Z2256,Z2256⟩,⟨(R u127 Z3248 127),Z6625,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z708,Z4378,(R Z7299 u83 83),Z708⟩,⟨(R Z1550 u86 86),(R (R Z5033 u76 76) u120 120),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2531 113),(R (R Z5772 u106 106) u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3454,(R Z6791 u68 68),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,Z6942,(R u65 Z34 65)⟩,⟨Z1065,(R (R Z4735 u76 76) u86 86),Z7629,Z1065⟩,⟨(R u102 Z1906 102),(R Z5327 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2932 49),Z6150,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3986 u86 86),(R Z7107 u92 92),(R u15 Z302 15)⟩,⟨Z1291,Z4830,Z7764,Z1291⟩,⟨Z2144,Z5454,Z2144,Z2144⟩,⟨(R u127 Z3162 127),Z6436,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4182 u124 124),(R Z7222 u82 82),(R u15 Z518 15)⟩,⟨Z1471,(R Z4953 u76 76),Z1471,Z1471⟩,⟨(R Z2317 u47 47),Z5631,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3264,Z6694,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),Z4466,(R Z7353 u83 83),(R u15 Z727 15)⟩,⟨Z1629,(R Z5075 u86 86),Z1629,Z1629⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R Z5835 u120 120) u124 124),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3498,(R Z6830 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3764,Z6991,Z88⟩,⟨Z1096,Z4754,(R Z7655 u92 92),Z1096⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5349 u86 86) u120 120),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2979,(R Z6190 u82 82),Z2979,Z2979⟩⟩,⟨⟨Z353,(R Z4038 u120 120),Z7127,Z353⟩,⟨Z1307,(R Z4857 u124 124),Z7811,Z1307⟩,⟨Z2189,Z5511,Z2189,Z2189⟩,⟨Z3201,Z6494,Z3201,Z3201⟩⟩,⟨⟨Z588,(R Z4294 u86 86),(R Z7242 u82 82),Z588⟩,⟨Z1504,(R Z4979 u76 76),Z1504,Z1504⟩,⟨Z2354,(R Z5684 u120 120),Z2354,Z2354⟩,⟨Z3320,(R (R Z6736 u68 68) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z751 79),Z4512,(R Z7423 u92 92),(R u79 Z751 79)⟩,⟨(R Z1733 u38 38),Z5103,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 (R u84 Z2689 84) 116),(R (R Z5962 u68 68) u82 82),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3559,(R Z6855 u68 68),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3842,Z7036,(R u1 Z200 1)⟩,⟨(R Z1181 u83 83),(R Z4791 u86 86),Z7691,(R Z1181 u83 83)⟩,⟨(R Z2028 u104 104),(R Z5372 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3016 u106 106),(R Z6234 u83 83),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4078 u76 76),Z7163,(R u65 Z446 65)⟩,⟨Z1345,(R (R Z4887 u106 106) u124 124),Z1345,Z1345⟩,⟨Z2238,(R Z5548 u120 120),Z2238,Z2238⟩,⟨Z3221,Z6556,Z3221,Z3221⟩⟩,⟨⟨Z669,(R Z4342 u106 106),(R Z7267 u82 82),Z669⟩,⟨Z1520,(R (R Z5005 u76 76) u106 106),Z1520,Z1520⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z5729 u120 120),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3376,(R (R Z6758 u68 68) u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z786 79),(R Z4622 u106 106),Z7445,(R u79 Z786 79)⟩,⟨Z1798,Z5137,Z1798,Z1798⟩,⟨Z2753,Z6030,Z2753,Z2753⟩,⟨Z3596,Z6895,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R Z6922 u83 83),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),Z4692,(R Z7576 u92 92),(R Z938 u20 20)⟩,⟨(R u116 Z1852 116),(R Z5184 u120 120),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u127 Z2849 127),(R Z6122 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3881,(R Z7070 u92 92),(R Z271 u38 38)⟩,⟨Z1273,Z4815,Z7742,Z1273⟩,⟨(R Z2130 u106 106),(R (R (R Z5415 u86 86) u120 120) u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3095 u52 52),Z6330,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z485,Z4140,(R Z7193 u82 82),Z485⟩,⟨Z1413,(R (R Z4938 u76 76) u86 86),Z1413,Z1413⟩,⟨(R u48 Z2261 48),Z5598,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3252 127),Z6658,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z713,Z4418,(R Z7331 u83 83),Z713⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5037 u76 76) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),(R Z5781 u124 124),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,(R Z6813 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,Z6961,(R u1 Z38 1)⟩,⟨(R Z1072 u86 86),(R Z4739 u76 76),(R Z7637 u92 92),(R Z1072 u86 86)⟩,⟨(R u102 Z1955 102),(R (R Z5333 u86 86) u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2947 113),Z6162,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3998,(R Z7112 u92 92),(R u15 Z317 15)⟩,⟨Z1295,(R Z4836 u124 124),Z7775,Z1295⟩,⟨Z2148,Z5465,Z2148,Z2148⟩,⟨(R u127 Z3166 127),(R Z6450 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4258 u86 86),(R (R Z7227 u82 82) u92 92),(R u79 Z551 79)⟩,⟨Z1481,(R Z4960 u76 76),Z1481,Z1481⟩,⟨Z2327,(R (R Z5650 u120 120) u124 124),Z2327,Z2327⟩,⟨(R u63 Z3268 63),Z6712,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z733 15),Z4476,(R Z7365 u83 83),(R u15 Z733 15)⟩,⟨(R u88 Z1647 88),(R Z5080 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2573 113),(R (R Z5844 u106 106) u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3517,(R Z6835 u68 68),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,Z6997,(R u1 Z100 1)⟩,⟨(R Z1102 u24 24),Z4760,(R Z7665 u92 92),(R Z1102 u24 24)⟩,⟨Z1977,(R Z5355 u86 86),Z1977,Z1977⟩,⟨Z2986,(R Z6202 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u88 Z393 88),Z4046,Z7133,(R u88 Z393 88)⟩,⟨Z1320,Z4863,Z7836,Z1320⟩,⟨(R Z2211 u47 47),Z5521,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3209,Z6518,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4306 u86 86) u124 124),(R Z7247 u82 82),(R u15 Z630 15)⟩,⟨Z1508,(R (R Z4984 u76 76) u106 106),Z1508,Z1508⟩,⟨(R u48 Z2361 48),(R Z5692 u106 106),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3325,(R Z6743 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z755 79),Z4534,(R Z7429 u92 92),(R u79 Z755 79)⟩,⟨(R Z1737 u38 38),(R Z5113 u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2707 49),(R (R Z5982 u68 68) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,(R Z6873 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3849,(R (R Z7041 u82 82) u92 92),(R u65 Z221 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R Z4796 u86 86) u120 120),Z7696,(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z5379 u86 86) u120 120),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u63 Z3023 63),(R Z6254 u83 83),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4094 u76 76) u106 106),Z7169,(R u65 Z452 65)⟩,⟨Z1364,(R Z4895 u120 120),Z1364,Z1364⟩,⟨(R u48 Z2243 48),(R Z5564 u124 124),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3225,Z6568,Z3225,Z3225⟩⟩,⟨⟨Z690,Z4350,(R Z7281 u82 82),Z690⟩,⟨Z1529,(R (R Z5010 u76 76) u124 124),Z1529,Z1529⟩,⟨(R u49 Z2511 49),(R (R Z5735 u106 106) u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3395,(R (R Z6763 u68 68) u82 82),Z3395,Z3395⟩⟩,⟨⟨Z811,(R Z4638 u120 120),Z7452,Z811⟩,⟨Z1813,(R Z5145 u120 120),Z1813,Z1813⟩,⟨Z2766,Z6050,Z2766,Z2766⟩,⟨Z3615,(R (R Z6901 u82 82) u83 83),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,Z6933,(R u65 Z24 65)⟩,⟨Z1025,Z4706,Z7587,Z1025⟩,⟨Z1885,(R Z5192 u124 124),Z1885,Z1885⟩,⟨(R u40 Z2862 40),Z6130,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u102 Z277 102),Z3886,Z7077,(R u102 Z277 102)⟩,⟨Z1282,Z4820,Z7747,Z1282⟩,⟨Z2135,Z5431,Z2135,Z2135⟩,⟨(R u63 Z3127 63),Z6348,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4160,(R Z7198 u82 82),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1420 u20 20),(R (R Z4942 u76 76) u86 86),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z5605 u120 120),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3256 127),Z6672,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z717,Z4432,(R (R Z7339 u83 83) u92 92),Z717⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5044 u76 76) u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),(R Z5817 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,(R (R Z6820 u68 68) u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3745,(R Z6976 u92 92),(R u1 Z42 1)⟩,⟨Z1082,(R (R Z4744 u76 76) u106 106),(R Z7642 u92 92),Z1082⟩,⟨(R u102 Z1959 102),(R (R Z5338 u86 86) u124 124),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2956 113),(R (R Z6170 u82 82) u83 83),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4008,(R Z7117 u92 92),(R u79 Z334 79)⟩,⟨Z1299,(R Z4847 u124 124),Z7792,Z1299⟩,⟨Z2152,(R (R Z5491 u106 106) u120 120),Z2152,Z2152⟩,⟨Z3188,(R Z6470 u92 92),Z3188,Z3188⟩⟩,⟨⟨(R Z562 u76 76),(R Z4264 u86 86),(R (R Z7232 u82 82) u92 92),(R Z562 u76 76)⟩,⟨Z1495,(R Z4967 u76 76),Z1495,Z1495⟩,⟨Z2343,Z5658,Z2343,Z2343⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z6719 u68 68) u92 92),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4488 u106 106),(R Z7390 u83 83),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5085 u86 86) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),(R (R Z5851 u106 106) u120 120),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3528,(R Z6840 u68 68),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,Z7010,(R u65 Z129 65)⟩,⟨(R Z1150 u24 24),(R Z4766 u124 124),(R Z7677 u92 92),(R Z1150 u24 24)⟩,⟨(R Z2003 u47 47),(R (R Z5361 u86 86) u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2990,(R Z6214 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4058 u76 76) u86 86),Z7144,(R u1 Z415 1)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4876 u106 106),Z7845,(R (R Z1335 u82 82) u92 92)⟩,⟨Z2218,Z5532,Z2218,Z2218⟩,⟨Z3213,Z6532,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z646 79),Z4314,(R Z7252 u82 82),(R u79 Z646 79)⟩,⟨Z1512,(R Z4990 u76 76),Z1512,Z1512⟩,⟨(R u102 Z2382 102),Z5709,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3351,(R (R (R Z6748 u68 68) u82 82) u83 83),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z761 15),(R Z4548 u124 124),Z7434,(R u15 Z761 15)⟩,⟨Z1765,(R Z5124 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2732 113),(R Z5990 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3579,(R Z6879 u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3861,(R Z7045 u82 82),(R u65 Z232 65)⟩,⟨Z1242,Z4800,Z7722,Z1242⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5392 u86 86),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u63 Z3037 63),(R Z6274 u83 83),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z462,(R Z4104 u76 76),(R (R (R Z7176 u82 82) u83 83) u92 92),Z462⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z4902 u120 120),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u48 Z2247 48),(R (R Z5570 u106 106) u124 124),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3229,Z6588,Z3229,Z3229⟩⟩,⟨⟨Z694,(R Z4359 u120 120),(R Z7286 u82 82),Z694⟩,⟨Z1536,(R Z5015 u76 76),Z1536,Z1536⟩,⟨(R u49 Z2518 49),(R Z5744 u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3418,(R (R Z6774 u68 68) u83 83),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4652 u106 106),Z7466,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1818,Z5152,Z1818,Z1818⟩,⟨(R Z2776 u38 38),Z6080,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3619,(R Z6906 u82 82),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R Z6912 u82 82),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R (R Z4663 u106 106) u120 120),Z7484,(R Z887 u20 20)⟩,⟨Z1827,Z5167,Z1827,Z1827⟩,⟨Z2806,(R Z6104 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z244,Z3873,(R Z7052 u82 82),Z244⟩,⟨Z1260,(R Z4806 u106 106),Z7729,Z1260⟩,⟨Z2096,(R (R (R Z5400 u86 86) u106 106) u120 120),Z2096,Z2096⟩,⟨(R u127 Z3063 127),(R Z6292 u83 83),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z472,(R Z4120 u76 76),(R (R Z7183 u82 82) u83 83),Z472⟩,⟨Z1398,(R Z4910 u76 76),Z1398,Z1398⟩,⟨(R u48 Z2253 48),(R (R Z5584 u120 120) u124 124),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u63 Z3238 63),Z6612,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z704,Z4370,(R Z7296 u83 83),Z704⟩,⟨(R Z1547 u86 86),(R (R Z5029 u76 76) u106 106),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2528 113),(R Z5766 u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3437,(R Z6785 u68 68),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,Z6938,(R u65 Z30 65)⟩,⟨Z1049,(R Z4728 u120 120),Z7618,Z1049⟩,⟨(R u102 Z1900 102),(R Z5319 u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2921 49),Z6140,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z291 102),(R Z3974 u76 76),Z7096,(R u102 Z291 102)⟩,⟨Z1288,Z4826,Z7759,Z1288⟩,⟨Z2141,(R Z5441 u124 124),Z2141,Z2141⟩,⟨(R u127 Z3152 127),Z6410,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,Z4172,(R Z7217 u82 82),Z512⟩,⟨Z1465,(R (R (R Z4950 u76 76) u86 86) u124 124),Z1465,Z1465⟩,⟨Z2312,(R Z5615 u124 124),Z2312,Z2312⟩,⟨(R u127 Z3261 127),Z6685,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z722,(R Z4460 u120 120),(R Z7349 u83 83),Z722⟩,⟨Z1625,(R (R Z5055 u76 76) u120 120),Z1625,Z1625⟩,⟨(R u49 Z2549 49),(R Z5826 u124 124),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,(R (R Z6827 u68 68) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,Z6987,(R u65 Z68 65)⟩,⟨Z1093,(R Z4750 u76 76),(R Z7648 u92 92),Z1093⟩,⟨(R u102 Z1970 102),(R Z5344 u86 86),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2976,(R Z6184 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z344 79),Z4028,Z7123,(R u79 Z344 79)⟩,⟨Z1304,Z4853,Z7807,Z1304⟩,⟨Z2157,(R Z5507 u120 120),Z2157,Z2157⟩,⟨Z3198,(R Z6486 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z580,(R (R Z4288 u86 86) u106 106),(R Z7238 u82 82),Z580⟩,⟨Z1501,(R Z4973 u76 76),Z1501,Z1501⟩,⟨(R u48 Z2349 48),(R Z5670 u124 124),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3317,(R Z6730 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z748 79),(R Z4504 u120 120),Z7413,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5094,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R Z5954 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,(R Z6847 u68 68),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3830,Z7030,(R Z166 u20 20)⟩,⟨(R u88 Z1159 88),(R Z4787 u86 86),(R Z7684 u92 92),(R u88 Z1159 88)⟩,⟨(R Z2024 u104 104),(R Z5368 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3013 u124 124),(R Z6228 u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4072 u76 76),Z7159,(R u65 Z437 65)⟩,⟨Z1341,Z4882,Z1341,Z1341⟩,⟨Z2235,Z5541,Z2235,Z2235⟩,⟨Z3218,Z6550,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z658 79),Z4332,(R Z7261 u82 82),(R u79 Z658 79)⟩,⟨Z1517,(R (R Z5000 u76 76) u124 124),Z1517,Z1517⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5715 u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,(R (R Z6754 u68 68) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z766 15),Z4572,Z7440,(R u15 Z766 15)⟩,⟨Z1789,(R Z5131 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2744 113),(R Z6016 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3593,(R Z6889 u92 92),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R Z6917 u83 83),(R u1 Z12 1)⟩,⟨Z935,(R Z4672 u106 106),(R Z7568 u92 92),Z935⟩,⟨(R u40 Z1836 40),(R (R Z5176 u106 106) u124 124),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u63 Z2826 63),Z6112,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z264,Z3878,(R Z7063 u83 83),Z264⟩,⟨Z1267,Z4812,Z7737,Z1267⟩,⟨Z2121,(R (R Z5406 u86 86) u124 124),Z2121,Z2121⟩,⟨(R Z3092 u52 52),Z6310,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z482,Z4132,(R (R Z7190 u82 82) u92 92),Z482⟩,⟨Z1406,(R (R Z4918 u76 76) u120 120),Z1406,Z1406⟩,⟨Z2258,(R Z5595 u120 120),Z2258,Z2258⟩,⟨(R u127 Z3249 127),Z6628,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z709,Z4384,(R Z7302 u83 83),Z709⟩,⟨(R Z1551 u86 86),(R (R Z5034 u76 76) u124 124),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2532 113),(R Z5773 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3455,(R (R Z6806 u68 68) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3718,Z6944,Z35⟩,⟨Z1069,(R Z4736 u76 76),Z7632,Z1069⟩,⟨(R u102 Z1907 102),(R Z5328 u86 86),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2940 113),Z6152,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3993,(R Z7108 u92 92),(R u15 Z308 15)⟩,⟨Z1292,(R Z4831 u106 106),Z7765,Z1292⟩,⟨Z2145,Z5456,Z2145,Z2145⟩,⟨(R u127 Z3163 127),Z6442,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4186,(R Z7223 u82 82),(R u15 Z519 15)⟩,⟨Z1478,(R Z4955 u76 76),Z1478,Z1478⟩,⟨(R Z2318 u47 47),(R (R Z5635 u106 106) u120 120),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3265 63),Z6696,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4468,(R Z7357 u83 83),(R u15 Z728 15)⟩,⟨(R Z1630 u24 24),(R Z5076 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z5836 u120 120),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3500,(R Z6831 u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,Z6992,(R u1 Z89 1)⟩,⟨(R Z1097 u24 24),Z4755,(R Z7658 u92 92),(R Z1097 u24 24)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5350 u86 86) u124 124),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2981,(R Z6192 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u40 Z366 40),(R Z4040 u120 120),Z7128,(R u40 Z366 40)⟩,⟨Z1308,Z4858,Z7814,Z1308⟩,⟨Z2191,(R Z5514 u106 106),Z2191,Z2191⟩,⟨Z3202,Z6502,Z3202,Z3202⟩⟩,⟨⟨Z618,(R Z4296 u86 86),(R Z7243 u82 82),Z618⟩,⟨Z1505,(R Z4980 u76 76),Z1505,Z1505⟩,⟨Z2355,(R Z5688 u106 106),Z2355,Z2355⟩,⟨Z3321,(R Z6737 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z752 79),Z4522,(R Z7424 u92 92),(R u79 Z752 79)⟩,⟨(R Z1734 u38 38),Z5104,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R (R u116 Z2694 116) u120 120) u124 124),(R (R Z5966 u68 68) u83 83),(R (R (R u116 Z2694 116) u120 120) u124 124),(R (R (R u116 Z2694 116) u120 120) u124 124)⟩,⟨Z3561,(R Z6858 u68 68),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3845,(R (R Z7037 u82 82) u83 83),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z4792 u86 86) u106 106),Z7692,(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2029,(R Z5374 u86 86),Z2029,Z2029⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6242 u83 83),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4080 u76 76),Z7165,(R u65 Z447 65)⟩,⟨Z1351,(R Z4888 u106 106),Z1351,Z1351⟩,⟨Z2240,(R Z5559 u106 106),Z2240,Z2240⟩,⟨Z3222,Z6562,Z3222,Z3222⟩⟩,⟨⟨Z671,(R Z4344 u106 106),(R Z7270 u82 82),Z671⟩,⟨Z1525,(R Z5006 u76 76),Z1525,Z1525⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z5730 u124 124),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3378,(R (R Z6759 u68 68) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z787 79),(R Z4624 u106 106),Z7448,(R u79 Z787 79)⟩,⟨Z1799,Z5138,Z1799,Z1799⟩,⟨Z2755,(R Z6034 u82 82),Z2755,Z2755⟩,⟨Z3602,Z6896,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R Z6923 u83 83),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R Z4698 u120 120),(R Z7577 u92 92),(R Z940 u20 20)⟩,⟨(R u116 Z1858 116),Z5186,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u127 Z2850 127),(R Z6124 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3882,Z7071,(R Z272 u38 38)⟩,⟨Z1274,Z4816,Z7743,Z1274⟩,⟨(R Z2131 u106 106),(R (R Z5416 u86 86) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3096 u52 52),Z6334,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z491,Z4142,(R Z7194 u82 82),Z491⟩,⟨(R Z1415 u20 20),(R (R Z4939 u76 76) u86 86),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2262,Z5600,Z2262,Z2262⟩,⟨(R u127 Z3253 127),Z6660,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z714,Z4424,(R (R Z7332 u83 83) u92 92),Z714⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),(R (R Z5786 u120 120) u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3462,(R Z6817 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,Z6970,(R u1 Z39 1)⟩,⟨(R Z1074 u86 86),(R Z4740 u76 76),(R Z7638 u92 92),(R Z1074 u86 86)⟩,⟨(R u102 Z1956 102),(R Z5334 u86 86),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2952 113),Z6164,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4002,(R Z7113 u92 92),(R u15 Z320 15)⟩,⟨Z1296,Z4837,Z7782,Z1296⟩,⟨Z2149,(R Z5471 u124 124),Z2149,Z2149⟩,⟨Z3175,(R Z6452 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),(R Z4259 u86 86),(R (R Z7228 u82 82) u92 92),(R u79 Z555 79)⟩,⟨Z1482,(R (R Z4963 u76 76) u120 120),Z1482,Z1482⟩,⟨Z2330,Z5653,Z2330,Z2330⟩,⟨(R u63 Z3269 63),(R Z6713 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4482,(R Z7368 u83 83),(R u15 Z738 15)⟩,⟨(R u88 Z1652 88),(R (R Z5081 u86 86) u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2575 113),(R (R Z5845 u106 106) u124 124),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3519,(R Z6837 u68 68),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3810,Z6999,(R u1 Z102 1)⟩,⟨Z1129,(R Z4761 u106 106),(R Z7666 u92 92),Z1129⟩,⟨(R u40 Z1978 40),(R (R Z5356 u86 86) u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2987,(R Z6204 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4048,Z7135,(R (R Z401 u68 68) u104 104)⟩,⟨Z1321,(R Z4865 u120 120),Z7839,Z1321⟩,⟨(R Z2212 u47 47),(R Z5525 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3210,Z6520,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4308 u86 86) u124 124),(R Z7248 u82 82),(R u15 Z632 15)⟩,⟨Z1509,(R Z4986 u76 76),Z1509,Z1509⟩,⟨(R u48 Z2364 48),(R (R Z5705 u120 120) u124 124),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3326,(R Z6744 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z757 79),(R Z4542 u120 120),(R Z7430 u92 92),(R u79 Z757 79)⟩,⟨(R u102 Z1750 102),Z5114,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2719 49),(R (R Z5984 u68 68) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3574,(R Z6874 u68 68),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3854,(R Z7042 u82 82),(R u65 Z225 65)⟩,⟨Z1235,(R (R Z4797 u86 86) u124 124),Z7703,Z1235⟩,⟨(R u48 (R u40 Z2039 40) 48),(R (R Z5380 u86 86) u124 124),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u63 Z3024 63),(R Z6258 u83 83),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,(R (R Z4096 u76 76) u106 106),Z7172,Z455⟩,⟨Z1366,(R Z4896 u124 124),Z1366,Z1366⟩,⟨Z2244,(R Z5566 u106 106),Z2244,Z2244⟩,⟨Z3226,Z6580,Z3226,Z3226⟩⟩,⟨⟨Z691,Z4352,(R Z7282 u82 82),Z691⟩,⟨Z1530,(R Z5011 u76 76),Z1530,Z1530⟩,⟨(R u49 Z2512 49),(R (R Z5736 u106 106) u124 124),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3412,(R (R (R Z6767 u68 68) u83 83) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4640 u120 120),Z7453,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1814,(R Z5146 u124 124),Z1814,Z1814⟩,⟨Z2768,(R Z6054 u92 92),Z2768,Z2768⟩,⟨Z3616,(R Z6902 u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R Z6934 u92 92),(R u65 Z25 65)⟩,⟨Z1026,Z4708,Z7595,Z1026⟩,⟨(R Z1894 u38 38),(R Z5313 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u40 Z2873 40),Z6132,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u102 Z282 102),(R Z3911 u86 86),Z7078,(R u102 Z282 102)⟩,⟨Z1283,Z4821,Z7754,Z1283⟩,⟨Z2137,Z5432,Z2137,Z2137⟩,⟨(R u63 Z3128 63),(R Z6402 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4162 u106 106),(R Z7200 u82 82),(R (R Z508 u76 76) u106 106)⟩,⟨Z1447,(R (R Z4944 u76 76) u86 86),Z1447,Z1447⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R Z5606 u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨(R u127 Z3257 127),Z6674,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z718,Z4440,(R (R Z7341 u83 83) u92 92),Z718⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5045 u76 76) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,(R Z5818 u106 106),Z2541,Z2541⟩,⟨Z3467,(R (R Z6821 u68 68) u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R Z6977 u92 92),(R u1 Z43 1)⟩,⟨Z1083,(R Z4745 u76 76),(R Z7643 u92 92),Z1083⟩,⟨(R u102 Z1960 102),(R Z5339 u86 86),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2958 113),(R (R Z6172 u82 82) u83 83),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4012,Z7118,(R u79 Z335 79)⟩,⟨Z1300,Z4848,Z7793,Z1300⟩,⟨Z2153,(R (R Z5492 u106 106) u124 124),Z2153,Z2153⟩,⟨Z3194,(R Z6474 u92 92),Z3194,Z3194⟩⟩,⟨⟨Z568,(R Z4266 u86 86),(R (R Z7233 u82 82) u92 92),Z568⟩,⟨Z1496,(R Z4968 u76 76),Z1496,Z1496⟩,⟨Z2344,(R Z5660 u120 120),Z2344,Z2344⟩,⟨(R u63 Z3273 63),(R Z6720 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4492,(R Z7391 u83 83),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5086 u86 86) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R (R Z5860 u120 120) u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3531,(R Z6842 u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3826,Z7022,(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1151 u24 24),Z4767,(R Z7678 u92 92),(R Z1151 u24 24)⟩,⟨Z2015,(R Z5362 u86 86),Z2015,Z2015⟩,⟨Z2991,(R Z6216 u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4060 u76 76) u86 86),Z7146,(R u1 Z420 1)⟩,⟨(R (R Z1336 u82 82) u92 92),Z4877,Z7848,(R (R Z1336 u82 82) u92 92)⟩,⟨Z2219,Z5534,Z2219,Z2219⟩,⟨Z3214,Z6534,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z647 79),Z4318,(R Z7253 u82 82),(R u79 Z647 79)⟩,⟨Z1513,(R Z4991 u76 76),Z1513,Z1513⟩,⟨(R u102 Z2383 102),(R Z5710 u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3352,(R (R Z6749 u68 68) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4550,Z7435,(R u48 (R u15 Z762 15) 48)⟩,⟨Z1782,(R Z5125 u124 124),Z1782,Z1782⟩,⟨(R u113 Z2733 113),(R Z5994 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3582,(R Z6880 u68 68),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3863,(R Z7047 u82 82),(R u65 Z233 65)⟩,⟨Z1247,Z4801,Z7723,Z1247⟩,⟨(R u40 Z2049 40),(R (R Z5394 u86 86) u120 120),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3056 127),(R Z6278 u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z463,(R (R Z4112 u76 76) u120 120),(R (R Z7177 u82 82) u83 83),Z463⟩,⟨(R Z1390 u92 92),(R Z4903 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u48 Z2248 48),(R Z5571 u106 106),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3232 63),Z6597,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z695,(R Z4360 u120 120),(R Z7288 u82 82),Z695⟩,⟨Z1538,(R Z5016 u76 76),Z1538,Z1538⟩,⟨(R u49 Z2524 49),(R (R Z5750 u120 120) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,(R (R Z6781 u68 68) u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4654 u106 106),Z7467,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1819 40),(R Z5154 u120 120),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2778 u38 38),Z6082,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3620,(R Z6907 u82 82),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R Z6913 u82 82),(R u1 Z8 1)⟩,⟨(R Z888 u20 20),(R (R Z4664 u106 106) u120 120),Z7485,(R Z888 u20 20)⟩,⟨(R u40 Z1829 40),(R Z5169 u120 120),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u63 Z2814 63),(R Z6106 u83 83),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z3874,(R (R Z7056 u83 83) u92 92),Z247⟩,⟨Z1262,Z4808,Z7732,Z1262⟩,⟨Z2107,(R (R (R Z5401 u86 86) u106 106) u124 124),Z2107,Z2107⟩,⟨(R Z3068 u124 124),Z6298,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z475,(R Z4126 u86 86),(R (R Z7186 u82 82) u83 83),Z475⟩,⟨Z1400,(R Z4911 u76 76),Z1400,Z1400⟩,⟨(R u48 Z2254 48),(R Z5585 u120 120),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3241 63),Z6616,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z705,Z4374,(R Z7297 u83 83),Z705⟩,⟨(R Z1548 u86 86),(R Z5030 u76 76),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2529 113),(R Z5769 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,(R Z6787 u68 68),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,Z6940,(R u65 Z31 65)⟩,⟨Z1063,(R Z4730 u124 124),Z7625,Z1063⟩,⟨(R u102 Z1901 102),(R (R Z5320 u86 86) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2927 49),Z6146,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z294 u86 86),(R Z3976 u76 76),Z7102,(R Z294 u86 86)⟩,⟨Z1289,Z4827,Z7761,Z1289⟩,⟨Z2142,Z5442,Z2142,Z2142⟩,⟨(R u127 Z3153 127),Z6430,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4178 u120 120),(R Z7218 u82 82),(R u15 Z513 15)⟩,⟨Z1468,(R (R Z4951 u76 76) u86 86),Z1468,Z1468⟩,⟨Z2314,(R Z5629 u120 120),Z2314,Z2314⟩,⟨(R u127 Z3262 127),Z6686,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z723,(R Z4462 u124 124),(R Z7351 u83 83),Z723⟩,⟨(R Z1627 u24 24),(R (R Z5056 u76 76) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2550 49),(R Z5829 u120 120),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,(R (R Z6828 u68 68) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,Z6988,(R u65 Z70 65)⟩,⟨Z1094,(R Z4752 u86 86),(R Z7650 u92 92),Z1094⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5345 u86 86) u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2977,(R (R Z6186 u82 82) u92 92),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z346 79),Z4030,Z7124,(R u79 Z346 79)⟩,⟨Z1305,Z4854,Z7808,Z1305⟩,⟨Z2159,Z5509,Z2159,Z2159⟩,⟨Z3199,(R Z6490 u92 92),Z3199,Z3199⟩⟩,⟨⟨Z581,(R Z4290 u86 86),(R Z7239 u82 82),Z581⟩,⟨Z1502,(R (R Z4976 u76 76) u120 120),Z1502,Z1502⟩,⟨(R u48 Z2351 48),Z5671,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3318,(R (R Z6731 u68 68) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z749 79),(R Z4506 u124 124),Z7415,(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5099 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),(R Z5958 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,(R Z6850 u68 68),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3831,Z7032,(R Z167 u20 20)⟩,⟨(R u88 Z1165 88),(R Z4788 u86 86),(R Z7687 u92 92),(R u88 Z1165 88)⟩,⟨(R Z2025 u104 104),(R (R Z5370 u86 86) u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z6230 u82 82),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4074 u76 76),Z7161,(R u65 Z440 65)⟩,⟨Z1343,(R Z4884 u106 106),Z1343,Z1343⟩,⟨Z2236,Z5543,Z2236,Z2236⟩,⟨Z3219,Z6552,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z659 79),Z4338,(R Z7263 u82 82),(R u79 Z659 79)⟩,⟨Z1518,(R Z5002 u76 76),Z1518,Z1518⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5716,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3373,(R (R Z6755 u68 68) u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4580 u120 120),Z7442,(R u48 (R u15 Z767 15) 48)⟩,⟨Z1796,(R Z5135 u120 120),Z1796,Z1796⟩,⟨(R u113 Z2745 113),(R Z6022 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3594,Z6890,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R (R Z6920 u83 83) u92 92),(R u1 Z18 1)⟩,⟨Z936,Z4676,(R Z7573 u92 92),Z936⟩,⟨Z1846,(R Z5177 u106 106),Z1846,Z1846⟩,⟨(R u127 Z2846 127),Z6118,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3879,(R Z7067 u83 83),(R Z269 u38 38)⟩,⟨Z1268,Z4813,Z7739,Z1268⟩,⟨Z2125,(R (R Z5409 u86 86) u120 120),Z2125,Z2125⟩,⟨(R Z3093 u52 52),Z6320,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z483,Z4134,(R Z7191 u82 82),Z483⟩,⟨Z1407,(R (R Z4919 u76 76) u124 124),Z1407,Z1407⟩,⟨(R u48 Z2259 48),(R Z5596 u124 124),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3250 127),Z6654,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z710,Z4402,(R Z7305 u83 83),Z710⟩,⟨(R Z1552 u86 86),(R Z5035 u76 76),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2533 113),(R Z5776 u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R Z6807 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,Z6945,(R u1 Z36 1)⟩,⟨(R Z1070 u86 86),(R Z4737 u76 76),(R Z7633 u92 92),(R Z1070 u86 86)⟩,⟨Z1913,(R Z5329 u86 86),Z1913,Z1913⟩,⟨(R u113 Z2943 113),Z6154,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3994,(R Z7109 u92 92),(R u15 Z309 15)⟩,⟨Z1293,Z4833,Z7768,Z1293⟩,⟨Z2146,(R Z5457 u106 106),Z2146,Z2146⟩,⟨(R u127 Z3164 127),Z6446,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4188,(R Z7225 u82 82),(R u15 Z531 15)⟩,⟨Z1479,(R Z4956 u76 76),Z1479,Z1479⟩,⟨(R Z2319 u47 47),(R (R Z5636 u106 106) u124 124),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3266 63),Z6698,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4470,(R Z7360 u83 83),(R u15 Z731 15)⟩,⟨(R Z1631 u24 24),(R Z5077 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z5840 u106 106) u120 120),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3505,(R Z6833 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,Z6995,(R u1 Z91 1)⟩,⟨(R Z1098 u24 24),Z4757,(R Z7659 u92 92),(R Z1098 u24 24)⟩,⟨(R u102 Z1975 102),(R Z5352 u86 86),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2983,(R Z6194 u82 82),Z2983,Z2983⟩⟩,⟨⟨(R Z374 u24 24),(R Z4042 u124 124),Z7131,(R Z374 u24 24)⟩,⟨Z1309,Z4860,Z7833,Z1309⟩,⟨Z2193,(R Z5518 u120 120),Z2193,Z2193⟩,⟨Z3203,Z6510,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4302 u86 86) u120 120),(R Z7244 u82 82),(R u15 Z621 15)⟩,⟨Z1506,(R Z4981 u76 76),Z1506,Z1506⟩,⟨Z2358,(R (R Z5690 u106 106) u120 120),Z2358,Z2358⟩,⟨Z3323,(R Z6738 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z753 79),Z4524,(R Z7425 u92 92),(R u79 Z753 79)⟩,⟨(R Z1735 u38 38),Z5105,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2700,(R Z5970 u68 68),Z2700,Z2700⟩,⟨Z3564,(R Z6869 u68 68),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3847,(R Z7038 u82 82),(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4793 u86 86),Z7693,(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R (R Z5375 u86 86) u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z3018,(R (R Z6246 u83 83) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),(R Z4084 u76 76),Z7166,(R u65 Z449 65)⟩,⟨Z1355,(R Z4891 u120 120),Z1355,Z1355⟩,⟨Z2241,Z5561,Z2241,Z2241⟩,⟨Z3223,Z6565,Z3223,Z3223⟩⟩,⟨⟨Z688,Z4346,(R Z7278 u82 82),Z688⟩,⟨Z1526,(R Z5007 u76 76),Z1526,Z1526⟩,⟨(R u49 Z2509 49),Z5731,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3380,(R (R Z6760 u68 68) u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z792 79),Z4628,Z7449,(R u79 Z792 79)⟩,⟨Z1800,Z5140,Z1800,Z1800⟩,⟨Z2757,(R Z6036 u82 82),Z2757,Z2757⟩,⟨Z3613,Z6899,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R Z6927 u83 83),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),(R Z4700 u120 120),Z7584,(R Z941 u20 20)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5190 u120 120) u124 124),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z2852 127),Z6126,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3883,Z7072,(R Z273 u38 38)⟩,⟨Z1277,Z4818,Z7744,Z1277⟩,⟨(R Z2133 u106 106),(R (R Z5417 u86 86) u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3097 u52 52),Z6336,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z502,Z4144,(R Z7196 u82 82),Z502⟩,⟨(R Z1416 u20 20),(R (R Z4940 u76 76) u86 86),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5601 u106 106),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3254 127),Z6668,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z715,Z4426,(R (R Z7333 u83 83) u92 92),Z715⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),(R Z5787 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3463,(R (R Z6818 u68 68) u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R Z6971 u92 92),(R u1 Z40 1)⟩,⟨Z1075,(R Z4741 u76 76),(R Z7639 u92 92),Z1075⟩,⟨(R u102 Z1957 102),(R Z5335 u86 86),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2953 113),Z6166,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4004,(R Z7114 u92 92),(R u79 Z328 79)⟩,⟨Z1297,Z4839,Z7786,Z1297⟩,⟨Z2150,(R Z5488 u106 106),Z2150,Z2150⟩,⟨Z3177,(R Z6454 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),(R Z4262 u86 86),(R (R Z7229 u82 82) u92 92),(R u79 Z556 79)⟩,⟨Z1490,(R (R Z4964 u76 76) u124 124),Z1490,Z1490⟩,⟨Z2339,Z5655,Z2339,Z2339⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z6714 u68 68) u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4484,(R Z7383 u83 83),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1655 u92 92),(R Z5082 u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2594,(R Z5846 u106 106),Z2594,Z2594⟩,⟨Z3521,(R Z6838 u68 68),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,Z7000,(R u1 Z104 1)⟩,⟨Z1141,Z4763,(R Z7673 u92 92),Z1141⟩,⟨(R u40 Z1980 40),(R Z5358 u86 86),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2988,(R Z6210 u82 82),Z2988,Z2988⟩⟩,⟨⟨Z406,(R Z4050 u76 76),Z7136,Z406⟩,⟨Z1324,(R Z4866 u124 124),Z7842,Z1324⟩,⟨(R Z2214 u47 47),(R Z5529 u120 120),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3211,Z6526,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z634 15),(R Z4310 u86 86),(R Z7249 u82 82),(R u15 Z634 15)⟩,⟨Z1510,(R (R Z4988 u76 76) u120 120),Z1510,Z1510⟩,⟨Z2367,(R Z5706 u120 120),Z2367,Z2367⟩,⟨Z3327,(R Z6746 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z759 15),(R Z4544 u120 120),(R Z7432 u92 92),(R u15 Z759 15)⟩,⟨(R u102 Z1751 102),Z5115,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2727 113),(R Z5986 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3575,(R Z6876 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3858,(R Z7043 u82 82),(R u65 Z226 65)⟩,⟨Z1236,(R Z4798 u86 86),Z7718,Z1236⟩,⟨(R u40 Z2040 40),(R (R Z5390 u86 86) u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3025 63),(R Z6262 u83 83),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R Z4098 u76 76),(R (R Z7173 u82 82) u83 83),Z459⟩,⟨Z1383,Z4897,Z1383,Z1383⟩,⟨Z2245,(R Z5567 u106 106),Z2245,Z2245⟩,⟨Z3227,Z6582,Z3227,Z3227⟩⟩,⟨⟨Z692,(R Z4357 u120 120),(R Z7283 u82 82),Z692⟩,⟨Z1532,(R Z5013 u76 76),Z1532,Z1532⟩,⟨(R u49 Z2514 49),(R Z5737 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3413,(R (R Z6768 u68 68) u83 83),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4644 u124 124),Z7459,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1815,Z5147,Z1815,Z1815⟩,⟨Z2771,Z6058,Z2771,Z2771⟩,⟨Z3617,(R Z6904 u82 82),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3701,Z6935,(R u65 Z26 65)⟩,⟨Z1038,(R (R Z4722 u120 120) u124 124),Z7596,Z1038⟩,⟨(R Z1896 u38 38),(R Z5314 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6134,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z284,Z3927,Z7080,Z284⟩,⟨Z1285,(R Z4823 u120 120),Z7755,Z1285⟩,⟨Z2138,(R Z5436 u106 106),Z2138,Z2138⟩,⟨(R u63 Z3136 63),(R Z6404 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4164 u106 106),(R Z7201 u82 82),(R (R Z509 u76 76) u106 106)⟩,⟨Z1452,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1452,Z1452⟩,⟨(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),Z5607,(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124)⟩,⟨(R u127 Z3258 127),Z6676,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z719,(R Z4444 u106 106),(R (R Z7342 u83 83) u92 92),Z719⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5046 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),(R (R Z5820 u106 106) u120 120),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3488,(R (R Z6823 u68 68) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R Z6980 u92 92),(R u1 Z44 1)⟩,⟨Z1084,(R Z4746 u76 76),(R Z7644 u92 92),Z1084⟩,⟨(R u102 Z1967 102),(R Z5340 u86 86),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2961,(R Z6174 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),Z4018,Z7119,(R u79 Z340 79)⟩,⟨Z1301,Z4849,Z7796,Z1301⟩,⟨Z2154,(R Z5493 u106 106),Z2154,Z2154⟩,⟨Z3195,(R Z6476 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z573,(R Z4270 u86 86),(R (R Z7234 u82 82) u92 92),Z573⟩,⟨Z1497,(R Z4969 u76 76),Z1497,Z1497⟩,⟨Z2345,(R Z5661 u124 124),Z2345,Z2345⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6721 u68 68),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4494,(R Z7397 u83 83),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5087 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z5866 u120 120) u124 124),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3536,(R Z6843 u68 68),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3827,Z7026,(R Z162 u20 20)⟩,⟨(R Z1153 u24 24),(R Z4784 u86 86),(R Z7680 u92 92),(R Z1153 u24 24)⟩,⟨Z2016,(R Z5363 u86 86),Z2016,Z2016⟩,⟨Z2998,(R Z6218 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z423 1),(R Z4062 u76 76),Z7147,(R u1 Z423 1)⟩,⟨(R (R Z1338 u82 82) u92 92),Z4878,Z7851,(R (R Z1338 u82 82) u92 92)⟩,⟨Z2224,(R Z5535 u106 106),Z2224,Z2224⟩,⟨Z3215,Z6538,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z648 79),Z4320,(R Z7255 u82 82),(R u79 Z648 79)⟩,⟨Z1514,(R Z4992 u76 76),Z1514,Z1514⟩,⟨Z2384,Z5711,Z2384,Z2384⟩,⟨Z3353,(R (R Z6751 u68 68) u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z763 15),Z4560,Z7436,(R u15 Z763 15)⟩,⟨Z1783,Z5127,Z1783,Z1783⟩,⟨(R u113 Z2738 113),(R Z6006 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3585,(R Z6883 u68 68),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3864,(R Z7048 u82 82),(R u65 Z237 65)⟩,⟨Z1256,Z4802,Z7725,Z1256⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R Z5395 u86 86) u124 124),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u127 Z3057 127),(R Z6280 u83 83),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z466,(R (R Z4114 u76 76) u124 124),(R (R Z7178 u82 82) u83 83),Z466⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z4905 u76 76) u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u48 Z2249 48),(R Z5574 u120 120),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 Z3233 63),Z6600,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z696,(R Z4362 u124 124),(R Z7289 u82 82),Z696⟩,⟨Z1539,(R (R Z5018 u76 76) u120 120),Z1539,Z1539⟩,⟨(R u113 Z2525 113),(R Z5751 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3432,(R Z6782 u68 68),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4656 u106 106),Z7477,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1822,(R Z5155 u124 124),Z1822,Z1822⟩,⟨(R u102 Z2787 102),Z6084,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3632,(R Z6908 u82 82),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37356 ok37356)
