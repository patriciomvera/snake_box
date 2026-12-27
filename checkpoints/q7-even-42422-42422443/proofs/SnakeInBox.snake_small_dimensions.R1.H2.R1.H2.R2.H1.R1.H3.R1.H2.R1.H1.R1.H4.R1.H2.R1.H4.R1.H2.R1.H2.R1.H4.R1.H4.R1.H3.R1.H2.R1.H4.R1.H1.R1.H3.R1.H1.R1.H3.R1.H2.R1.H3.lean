import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s21993 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819744752580083736) (lf 57349) (lf 57349)) (node (lf 8929061900174174208146) (lf 9298275989428408090648) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1794139) (lf 14966997074) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 1098981670956761148) (lf 2072701) (lf 2072701))) (node (node (lf 13490135177) (lf 981891933230809140) (lf 13490135177) (lf 13490135177)) (node (lf 1126002723126591642) (lf 918836583665713198) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990887) (lf 891789696731217932) (lf 1990887) (lf 1990887)) (lf 3293443)) (node (node (lf 3691175955) (lf 918817891967762448) (lf 3691175955) (lf 3691175955)) (node (lf 48933166964745) (lf 963870383332311094) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 97862440861716) (lf 16040943819) (lf 16040943819)) (lf 3178821)) (node (node (lf 6509830169) (lf 918817891967926296) (lf 6509830169) (lf 6509830169)) (node (lf 1062970472097415308) (lf 1004411577682149384) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104933028083) (lf 129749620555812) (lf 139104933028083) (lf 139104933028083)) (lf 3342697))) (node (node (node (lf 1597575) (lf 98959536521251) (lf 1597575) (lf 1597575)) (node (lf 7852171285) (lf 927840484519739436) (lf 7852171285) (lf 7852171285)) (node (lf 68725987057741) (lf 76974940848136) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067180253) (lf 8707809066472044118084) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7453250302387237781643) (lf 1008913531129298998) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 516155) (lf 981897974504865838) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 7748479264659274694668) (lf 7852564549) (lf 7852564549)) (lf 3457297)) (node (node (lf 5972893717) (lf 7516553232) (lf 5972893717) (lf 5972893717)) (node (lf 127556839309448) (lf 927851481917931592) (lf 127556839309448) (lf 127556839309448)) (node (lf 110016824868412175078228012) (lf 127550328864788) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3260747)) (node (node (lf 10847144912193109418018) (lf 1134990677302951960) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 63228026183699) (lf 778260) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147447) (lf 7231970447087142141994) (lf 8121147447) (lf 8121147447)) (lf 3178869))) (node (node (node (lf 4630814725) (lf 117660831105068) (lf 4630814725) (lf 4630814725)) (node (lf 65424633258007) (lf 1008916274136809516) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980353229) (lf 7231889363602151653384) (lf 16980353229) (lf 16980353229)) (node (lf 1007727) (lf 129755928952906) (lf 1007727) (lf 1007727))) (node (node (lf 13892706443) (lf 981896882039767116) (lf 13892706443) (lf 13892706443)) (node (lf 11953832472922519257092) (lf 9150422829054728552500) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577798375) (lf 127552744914956) (lf 16577798375) (lf 16577798375)) (lf 3260709)) (node (node (lf 1532059) (lf 981883680853491728) (lf 1532059) (lf 1532059)) (node (lf 8634058124478226456770) (lf 8265105227498765598796) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911055) (lf 882803388063301668) (lf 16040911055) (lf 16040911055)) (lf 3359063)) (node (node (lf 90068884532267569981440010) (lf 7600959361861928157208) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14765670596) (lf 1004400584578973734) (lf 14765670596) (lf 14765670596)) (node (lf 66528440393817) (lf 8707809052178392956970) (lf 66528440393817) (lf 66528440393817)) (lf 3441021))) (node (node (node (lf 13355901063) (lf 112163272884270) (lf 13355901063) (lf 13355901063)) (node (lf 1531963) (lf 1135030259721961516) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450662432) (lf 129751499767816) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067569) (lf 1099008059235991640) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161207443) (lf 1117012565295038554) (lf 14161207443) (lf 14161207443)) (node (lf 98531217821735768159698950) (lf 8043744285419708792884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 127550328438804) (lf 136904835915977) (lf 136904835915977)) (lf 3506479)) (node (node (lf 270351) (lf 1117002666804314128) (lf 270351) (lf 270351)) (node (lf 12249124504285601153036) (lf 9150566962934502342742) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846332147) (lf 945863679390810148) (lf 16846332147) (lf 16846332147)) (lf 3408225)) (node (node (lf 11068532857727317475340) (lf 9150512885654113337368) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1108007568553951382) (lf 1004411581708681284) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200477928) (lf 134152364916786) (lf 140754200477928) (lf 140754200477928)) (lf 119859854393360)))) (node (node (node (node (lf 90119) (lf 918823944382414872) (lf 90119) (lf 90119)) (node (lf 3557187621) (lf 109955994992684) (lf 3557187621) (lf 3557187621)) (node (lf 104576584825608357357961242) (lf 14967079004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 891820484265033796) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2885787659) (lf 98966986162228) (lf 2885787659) (lf 2885787659)) (node (lf 68723570860077) (lf 1116994970222805038) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925315) (lf 1062926485121433612) (lf 1925315) (lf 1925315)) (lf 3482023)) (node (node (lf 12282175639) (lf 1008889885857349648) (lf 12282175639) (lf 12282175639)) (node (lf 57729259970569) (lf 1116992771199991862) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 103359999082516) (lf 15772246187) (lf 15772246187)) (lf 3293509)) (node (node (lf 319523) (lf 1008889885857513496) (lf 319523) (lf 319523)) (node (lf 12322920488879339945998) (lf 122604674023432) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662517) (lf 1099005860212703268) (lf 16443662517) (lf 16443662517)) (lf 3260781))) (node (node (node (lf 1335443) (lf 100066497314860) (lf 1335443) (lf 1335443)) (node (lf 64324987297813) (lf 98963563118636) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101305051) (lf 882780298318872584) (lf 15101305051) (lf 15101305051)) (node (lf 139104664527069) (lf 8707908145663846449220) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 42334217707533) (lf 981891933633462330) (lf 42334217707533) (lf 42334217707533)) (node (lf 2097340) (lf 1117012562409111598) (lf 2097340) (lf 2097340)) (node (lf 16443580645) (lf 107761535320076) (lf 16443580645) (lf 16443580645)) (lf 3178773)) (node (node (lf 10268885128) (lf 102258474074128) (lf 10268885128) (lf 10268885128)) (node (lf 50033081278475) (lf 963880278936961096) (lf 50033081278475) (lf 50033081278475)) (node (lf 138554371817700) (lf 91265370996772) (lf 138554371817700) (lf 138554371817700)) (lf 3359055)) (node (node (lf 1035927981061849222) (lf 8043591147639215128600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512453668770955282) (lf 134155384815636) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113038991888536552793096246) (lf 8560136020396645777450) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 3342709))) (node (node (node (lf 107761535877253) (lf 123158389325868) (lf 107761535877253) (lf 107761535877253)) (node (lf 135801968320663) (lf 981896874993221676) (lf 135801968320663) (lf 135801968320663)) (node (lf 778331) (lf 8560054936911655288840) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 127557442535506) (lf 2105595) (lf 2105595))) (node (node (lf 1224988445433233416) (lf 1135019269370642508) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 13758963909) (lf 900818889037381684) (lf 13758963909) (lf 13758963909)) (node (lf 16040911015) (lf 8707809035685718540300) (lf 16040911015) (lf 16040911015)) (lf 3211559)) (node (node (lf 14698111115) (lf 1135006070465789968) (lf 14698111115) (lf 14698111115)) (node (lf 8634058124478159274122) (lf 9298140910026889052236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662171752) (lf 945853783786012708) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3211609)) (node (node (lf 1053944578863022218) (lf 9150485864056349065240) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16376365252) (lf 14966636582) (lf 16376365252) (lf 16376365252)) (node (lf 8658034805) (lf 103366038880306) (lf 8658034805) (lf 8658034805)) (lf 3441023))) (node (node (node (lf 13745036271623) (lf 123158389325870) (lf 13745036271623) (lf 13745036271623)) (node (lf 94905178124558541550665754) (lf 837768490630152238) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 747674506507747340) (lf 843877) (lf 843877)) (lf 8657969249)) (node (node (lf 945853788618670227) (lf 1135030262339436640) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 118210990497927) (lf 8265123228703135580212) (lf 118210990497927) (lf 118210990497927)) (node (lf 16712016101) (lf 882796790993436692) (lf 16712016101) (lf 16712016101)) (lf 3227955)) (node (node (lf 778267) (lf 1117010363385823248) (lf 778267) (lf 778267)) (node (lf 130306960629963) (lf 9298167937122211463254) (lf 130306960629963) (lf 130306960629963)) (node (lf 16577880243) (lf 909835981346619428) (lf 16577880243) (lf 16577880243)) (lf 3514795)) (node (node (lf 32439284441139) (lf 963853890657894424) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769431) (lf 1004418178778546244) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615675) (lf 7305793462074738245692) (lf 8389615675) (lf 8389615675)) (lf 136352529055760)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008913529116033048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140480991253) (lf 123151745138732) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191345281055680184474) (lf 15838576735) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419804) (lf 909834882774548548) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 9597722763) (lf 1135006073083625524) (lf 9597722763) (lf 9597722763)) (node (lf 1423205656064065580) (lf 109958679560238) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 8929278100447367282850) (lf 7748398199865981878284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260681)) (node (node (lf 12282159239) (lf 3087368208) (lf 12282159239) (lf 12282159239)) (node (lf 128106595147973) (lf 9150485882748046737466) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722712109) (lf 1044942872669356052) (lf 62129722712109) (lf 62129722712109)) (lf 3227975)) (node (node (lf 1400995) (lf 810731499300438040) (lf 1400995) (lf 1400995)) (node (lf 1071978770998051014) (lf 9396019212) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905641205941) (lf 882796792335859750) (lf 136905641205941) (lf 136905641205941)) (lf 3375473))) (node (node (node (lf 1409359877) (lf 109962102112300) (lf 1409359877) (lf 1409359877)) (node (lf 134153036538034) (lf 1008906378532012076) (lf 134153036538034) (lf 134153036538034)) (node (lf 1810651) (lf 846751500763168776) (lf 1810651) (lf 1810651)) (node (lf 9445872513900345131228) (lf 127556637229126) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 112159649513604) (lf 1116994973108994106) (lf 112159649513604) (lf 112159649513604)) (node (lf 614467) (lf 136347495825454) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 7453376395475658784780) (lf 16443547845) (lf 16443547845)) (lf 3424537)) (node (node (lf 1253512) (lf 7516569616) (lf 1253512) (lf 1253512)) (node (lf 99740291233316286277107722) (lf 9150566955237920948296) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554371768524) (lf 891806189405683748) (lf 138554371768524) (lf 138554371768524)) (lf 3490127)) (node (node (lf 1908873) (lf 8264961083723387158552) (lf 1908873) (lf 1908873)) (node (lf 16309248211) (lf 122608700391460) (lf 16309248211) (lf 16309248211)) (node (lf 16712130743) (lf 7748515309948968140842) (lf 16712130743) (lf 16712130743)) (lf 3424633))) (node (node (node (lf 79187223900077411688054791) (lf 13087146028) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 135252212498582) (lf 1135019264605519916) (lf 135252212498582) (lf 135252212498582)) (node (lf 1827035) (lf 8707709954294892953608) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 16375513176) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 981902379597906006) (lf 1204243) (lf 1204243)) (node (lf 8412634141899923931268) (lf 8265060178308352278580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 91262015537172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162411)) (node (node (lf 14832607373) (lf 100063074762768) (lf 14832607373) (lf 14832607373)) (node (lf 42336231399437) (lf 1117004865827897420) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986913395) (lf 12616957988) (lf 7986913395) (lf 7986913395)) (lf 3490139)) (node (node (lf 33538124898317) (lf 8265060162915189489688) (lf 33538124898317) (lf 33538124898317)) (node (lf 65426915254343) (lf 1099000915765919782) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121032793) (lf 7748515314347014651954) (lf 8121032793) (lf 8121032793)) (lf 107214463729699))) (node (node (node (lf 9740205138888510980100) (lf 136350381572142) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 138001394393267) (lf 981883680853491758) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 891789696731086860) (lf 942187) (lf 942187)) (lf 17249018081)) (node (node (lf 10182836929063844724740) (lf 138551552344176) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8486430125394151096454) (lf 1008905280094470196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255283307) (lf 882798990016725012) (lf 8255283307) (lf 8255283307)) (lf 3309881)) (node (node (lf 86441664369572614215221262) (lf 1135030259721961488) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 121509793800333) (lf 1117015860944175200) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007157) (lf 945866977925742628) (lf 2007157) (lf 2007157)) (lf 3228003)) (node (node (lf 92487031319405306755432466) (lf 981868289167409176) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526426882073) (lf 14966898758) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599003) (lf 7453376421863937851452) (lf 16980599003) (lf 16980599003)) (lf 89620398571544)))) (node (node (node (node (lf 1335429) (lf 3087368227) (lf 1335429) (lf 1335429)) (node (lf 4094074901) (lf 819754091852234796) (lf 4094074901) (lf 4094074901)) (node (lf 1810525) (lf 122609640079442) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 127556503011396) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11476787339) (lf 900819991971561526) (lf 11476787339) (lf 11476787339)) (node (lf 12685107381) (lf 981896874993221678) (lf 12685107381) (lf 12685107381)) (node (lf 7047258149) (lf 7305712370893166362636) (lf 7047258149) (lf 7047258149)) (lf 3244301)) (node (node (lf 1253401) (lf 112155286667280) (lf 1253401) (lf 1253401)) (node (lf 127556839325892) (lf 918844282663174216) (lf 127556839325892) (lf 127556839325892)) (node (lf 68727060930605) (lf 720916) (lf 68727060930605) (lf 68727060930605)) (lf 3490121)) (node (node (lf 10773348923200854310916) (lf 981868287690653720) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8781650092016033906830) (lf 122607492284436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298276040563618513076) (lf 1044926379995103270) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 112161125400620) (lf 2483134469) (lf 2483134469)) (node (lf 1499191) (lf 1008908577555300396) (lf 1499191) (lf 1499191)) (node (lf 1843421) (lf 74772696563720) (lf 1843421) (lf 1843421)) (node (lf 9445872510601273245884) (lf 8707908146763358076998) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3154255887) (lf 109964249923656) (lf 3154255887) (lf 3154255887)) (node (lf 1663171) (lf 7600896326860307644468) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 909804096448970764) (lf 7449927719) (lf 7449927719)) (lf 3522847)) (node (node (lf 3959644171) (lf 900818886352863248) (lf 3959644171) (lf 3959644171)) (node (lf 113813212455051) (lf 1117002666804641864) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211023) (lf 1044928579017981988) (lf 7584211023) (lf 7584211023)) (lf 3227987)) (node (node (lf 58827831894059) (lf 8264979098121896673304) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832787653) (lf 122609640030244) (lf 14832787653) (lf 14832787653)) (node (lf 16577781943) (lf 8707755008982864412714) (lf 16577781943) (lf 16577781943)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 98966985670702) (lf 13355786375) (lf 13355786375)) (node (lf 8120623129) (lf 1117010363385823276) (lf 8120623129) (lf 8120623129)) (node (lf 53332555800609) (lf 108860778528776) (lf 53332555800609) (lf 53332555800609)) (node (lf 2023647) (lf 134155988795496) (lf 2023647) (lf 2023647))) (node (node (lf 5570256915) (lf 1135024766928781398) (lf 5570256915) (lf 5570256915)) (node (lf 98531217821735768226848834) (lf 8043708256622689763380) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282160193960349040712) (lf 108856349065236) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391789)) (node (node (lf 120958896783500) (lf 1116994970222805008) (lf 120958896783500) (lf 120958896783500)) (node (lf 59929625468997) (lf 9150548944137946316878) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255332435) (lf 1062952873400696868) (lf 8255332435) (lf 8255332435)) (lf 3293533)) (node (node (lf 59927477723173) (lf 7896134288639582126104) (lf 59927477723173) (lf 59927477723173)) (node (lf 135804116164807) (lf 11946156082) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284712) (lf 891810588660383794) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 98966985670672))) (node (node (node (lf 13490004103) (lf 138551552344110) (lf 13490004103) (lf 13490004103)) (node (lf 846779546229620890) (lf 1135006070465789998) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1990885) (lf 1062926485121302540) (lf 1990885) (lf 1990885)) (lf 3187075)) (node (node (lf 1677910035) (lf 810731499300257808) (lf 1677910035) (lf 1677910035)) (node (lf 48933166964805) (lf 1135006070466281524) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960235) (lf 882803388063301652) (lf 16040960235) (lf 16040960235)) (lf 3244349)) (node (node (lf 1237135) (lf 810731499300421656) (lf 1237135) (lf 1237135)) (node (lf 990904631520952460) (lf 122604673466376) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13724936103172250681396) (lf 15838576676) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3178857)) (node (node (lf 133603213598867) (lf 9150593950447406153752) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426767385) (lf 1099000917913403462) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846250203) (lf 127555966140476) (lf 16846250203) (lf 16846250203)) (lf 89620398587928))))) (node (node (node (node (node (lf 90117) (lf 837759151089598488) (lf 90117) (lf 90117)) (node (lf 8929061901273685835922) (lf 98959536537644) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 778328) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084845) (lf 8707854098070271393852) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 900803497552822404) (lf 1008905283517022260) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1548349) (lf 981886979388424238) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 9395535884) (lf 1892547) (lf 1892547)) (lf 3318163)) (node (node (lf 5838921751) (lf 927825091356721168) (lf 5838921751) (lf 5838921751)) (node (lf 57729259986953) (lf 9298122883533751631926) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 1044932977064558612) (lf 16040943787) (lf 16040943787)) (lf 3195205)) (node (node (lf 6509830161) (lf 927825091356885016) (lf 6509830161) (lf 6509830161)) (node (lf 43435743043599) (lf 9127583752) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712114419) (lf 134148203937828) (lf 16712114419) (lf 16712114419)) (lf 3178861))) (node (node (node (lf 1204363) (lf 98966985670700) (lf 1204363) (lf 1204363)) (node (lf 33538661720085) (lf 963869282075574316) (lf 33538661720085) (lf 33538661720085)) (node (lf 12839492374438441861196) (lf 74769206771720) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 139105067180221) (lf 1044942872669519940) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1155085) (lf 100066497790006) (lf 1155085) (lf 1155085)) (node (lf 516151) (lf 1117005965339246638) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 846753701665669132) (lf 7852564517) (lf 7852564517)) (lf 3490065)) (node (node (lf 5972893705) (lf 136347495268368) (lf 5972893705) (lf 5972893705)) (node (lf 1663051) (lf 9150512912042392404040) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 129749620555796) (lf 139104127639757) (lf 139104127639757)) (lf 3293515)) (node (node (lf 10847144912192639614982) (lf 6862999526919656341528) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12470512453668972421186) (lf 1826836) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986896983) (lf 103365502009386) (lf 7986896983) (lf 7986896983)) (lf 3195253))) (node (node (node (lf 9463472261) (lf 119857706909740) (lf 9463472261) (lf 9463472261)) (node (lf 65424633159703) (lf 109958679560236) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810637) (lf 7305676339897124077576) (lf 1810637) (lf 1810637)) (node (lf 974959) (lf 8707809069770579001418) (lf 974959) (lf 974959))) (node (node (lf 13892706439) (lf 1008918479804039244) (lf 13892706439) (lf 13892706439)) (node (lf 97926681079912863791333380) (lf 9297996781644673400884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 129751768203276) (lf 15638257863) (lf 15638257863)) (lf 3309861)) (node (node (lf 1794203) (lf 1008905279020367888) (lf 1794203) (lf 1794203)) (node (lf 8043708269824413548682) (lf 9150548943038434689100) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407344877774) (lf 891810587452260388) (lf 131407344877774) (lf 131407344877774)) (lf 3424599)) (node (node (lf 102266058326154) (lf 7896107267041817853976) (lf 102266058326154) (lf 102266058326154)) (node (lf 16376365266) (lf 1004410480183771174) (lf 16376365266) (lf 16376365266)) (node (lf 8121147509) (lf 1062942977796276266) (lf 8121147509) (lf 8121147509)) (lf 3506557))) (node (node (node (lf 13356032135) (lf 113260637044782) (lf 13356032135) (lf 13356032135)) (node (lf 33539064487979) (lf 136347495825452) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101313244) (lf 1062924286098604040) (lf 15101313244) (lf 15101313244)) (node (lf 8658067553) (lf 8707908158857985982556) (lf 8658067553) (lf 8658067553))) (node (node (lf 12013756563) (lf 123156241973344) (lf 12013756563) (lf 12013756563)) (node (lf 118211393167559) (lf 8265105214304626065460) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016103) (lf 129749620129812) (lf 16712016103) (lf 16712016103)) (lf 3522863)) (node (node (lf 516129) (lf 1135017065582231568) (lf 516129) (lf 516129)) (node (lf 12249124504285601103884) (lf 9298140915524447191126) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16443662547) (lf 107758045659172) (lf 16443662547) (lf 16443662547)) (lf 3440993)) (node (node (lf 11142328850567594852366) (lf 9298086838244058185752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553853078) (lf 13153894463) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754200461544) (lf 1044932977064869938) (lf 140754200461544) (lf 140754200461544)) (lf 10939662352)))) (node (node (node (node (lf 155655) (lf 918841536568459288) (lf 155655) (lf 155655)) (node (lf 3557187605) (lf 112155286683692) (lf 3557187605) (lf 3557187605)) (node (lf 104576584825608357357895706) (lf 15570108511) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 8707755023276515573828) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5033271307) (lf 98963563241524) (lf 5033271307) (lf 5033271307)) (node (lf 68723570810925) (lf 1135009369000722478) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925283) (lf 91268860657676) (lf 1925283) (lf 1925283)) (lf 3383707)) (node (node (lf 14429659287) (lf 83570400100368) (lf 14429659287) (lf 14429659287)) (node (lf 57730333745161) (lf 1135007169977909302) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 891820483057057812) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342661)) (node (node (lf 352291) (lf 83570400264216) (lf 352291) (lf 352291)) (node (lf 12322920488879339913230) (lf 1099000913752653832) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104933028069) (lf 1099008059235991588) (lf 139104933028069) (lf 139104933028069)) (lf 3309933))) (node (node (node (lf 1597587) (lf 107214597963820) (lf 1597587) (lf 1597587)) (node (lf 134702859460787) (lf 1116991671687872556) (lf 134702859460787) (lf 134702859460787)) (node (lf 123709890977997) (lf 9126969352) (lf 123709890977997) (lf 123709890977997)) (node (lf 139104664527037) (lf 8707773038774536716358) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 9887797121270128132100) (lf 1008908582051905594) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1597507) (lf 123152819290158) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 7748515293456293724172) (lf 15638241477) (lf 15638241477)) (lf 3277077)) (node (node (lf 1253526) (lf 109955994992656) (lf 1253526) (lf 1253526)) (node (lf 99740291233317385855918146) (lf 9150548940839411433544) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 130307833233612) (lf 801734195516096548) (lf 130307833233612) (lf 130307833233612)) (lf 3408207)) (node (node (lf 1368201) (lf 8264952076524132401176) (lf 1368201) (lf 1368201)) (node (lf 14698602707) (lf 122606686879780) (lf 14698602707) (lf 14698602707)) (node (lf 16712130803) (lf 8707709972986590625834) (lf 16712130803) (lf 16712130803)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 7516553251) (lf 2617319431) (lf 2617319431)) (node (lf 100617260679318) (lf 1008918473160097836) (lf 100617260679318) (lf 100617260679318)) (node (lf 778327) (lf 8707628889501600137224) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 14764703832) (lf 2105591) (lf 2105591))) (node (node (lf 1224996691971784716) (lf 113260637323342) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 15369576645) (lf 9298059832039456702516) (lf 15369576645) (lf 15369576645)) (node (lf 16577781959) (lf 1044912086343942156) (lf 16577781959) (lf 16577781959)) (lf 3227943)) (node (node (lf 14698373275) (lf 900819985864507408) (lf 14698373275) (lf 14698373275)) (node (lf 1679437) (lf 1008918474234003532) (lf 1679437) (lf 1679437)) (node (lf 1657395039200723052) (lf 1062947375842476068) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3277145)) (node (node (lf 33538124898341) (lf 9298059816646293913624) (lf 33538124898341) (lf 33538124898341)) (node (lf 1761367) (lf 1004418176765280294) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 9002857882564526833714) (lf 66528306077785) (lf 66528306077785)) (lf 3473791))) (node (node (node (lf 13745036271621) (lf 10939662382) (lf 13745036271621) (lf 13745036271621)) (node (lf 94905178124558541550600218) (lf 900818886352863278) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 765688905285664780) (lf 876645) (lf 876645)) (lf 17249050873)) (node (node (lf 10182836929063844724740) (lf 1135030264486920288) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 127007486173319) (lf 981883682330198068) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638241481) (lf 11140382740) (lf 15638241481) (lf 15638241481)) (lf 3178809)) (node (node (lf 188431) (lf 1008926169741606928) (lf 188431) (lf 188431)) (node (lf 121509793849485) (lf 1117010363386036310) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846315731) (lf 13288128548) (lf 16846315731) (lf 16846315731)) (lf 3539297)) (node (node (lf 63225878437907) (lf 9150548914451132366872) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332287348761) (lf 122608700555332) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255332443) (lf 107764756545596) (lf 8255332443) (lf 8255332443)) (lf 138549404860432)))) (node (node (node (node (lf 1106053) (lf 107212585173016) (lf 1106053) (lf 1106053)) (node (lf 64324987412517) (lf 7516569644) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029675162) (lf 15839518828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 115461874925636) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10403029131) (lf 1135006070465912884) (lf 10403029131) (lf 10403029131)) (node (lf 12685107381) (lf 1117002666804314158) (lf 12685107381) (lf 12685107381)) (node (lf 7315726437) (lf 765688908372852748) (lf 7315726437) (lf 7315726437)) (lf 3293449)) (node (node (lf 14429642887) (lf 98959536521232) (lf 14429642887) (lf 14429642887)) (node (lf 110514274869385) (lf 9150593969139103825978) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930661) (lf 1062957271447273492) (lf 68727060930661) (lf 68727060930661)) (lf 3260743)) (node (node (lf 1466531) (lf 918817891967942680) (lf 1466531) (lf 1466531)) (node (lf 999912930287337614) (lf 14966423564) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712114357) (lf 891803991590617126) (lf 16712114357) (lf 16712114357)) (lf 3408241))) (node (node (node (lf 2483101701) (lf 109955995164716) (lf 2483101701) (lf 2483101701)) (node (lf 16376045746) (lf 100063074762796) (lf 16376045746) (lf 16376045746)) (node (lf 14832853197) (lf 882780298319003656) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345000124) (lf 129755660517446) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1171471) (lf 1135009371618508858) (lf 1171471) (lf 1171471)) (node (lf 680003) (lf 1135043453861691438) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 8707754992490189996044) (lf 7986815079) (lf 7986815079)) (lf 3359007)) (node (node (lf 1269787) (lf 136347495284752) (lf 1269787) (lf 1269787)) (node (lf 99740291233317385788735498) (lf 1008916275210747976) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 11408850980) (lf 1957999) (lf 1957999)) (lf 3539279)) (node (node (lf 15570616456) (lf 819738702581776408) (lf 15570616456) (lf 15570616456)) (node (lf 14698569875) (lf 122608834625572) (lf 14698569875) (lf 14698569875)) (node (lf 16577880279) (lf 8560172049193664806954) (lf 16577880279) (lf 16577880279)) (lf 3449251))) (node (node (node (lf 9597689991) (lf 136350381572140) (lf 9597689991) (lf 9597689991)) (node (lf 1107986125593821334) (lf 113257214492716) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827031) (lf 7305793433487435923464) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 127558113624156) (lf 2056431) (lf 2056431))) (node (node (lf 1812111379) (lf 1008923977362178134) (lf 1812111379) (lf 1812111379)) (node (lf 1630279) (lf 918833287546896436) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 93461307228180) (lf 1908841) (lf 1908841)) (lf 3244331)) (node (node (lf 12617728140) (lf 1116992771199516688) (lf 12617728140) (lf 12617728140)) (node (lf 59929625469003) (lf 1135019264605814860) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679251) (lf 103359999082532) (lf 7852679251) (lf 7852679251)) (lf 3178845)) (node (node (lf 59927477723179) (lf 918817894384107544) (lf 59927477723179) (lf 59927477723179)) (node (lf 48934106488855) (lf 11409285162) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950943320) (lf 882803389405626418) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 89620398407696))) (node (node (node (lf 9740205143286557491204) (lf 136347495456814) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103916399583387) (lf 1008905279020367918) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 9395404812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2105593)) (node (node (lf 1243022085866012676) (lf 1135043458626453624) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8486466154191170060422) (lf 9150593965840568942644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 11408850964) (lf 7315742795) (lf 7315742795)) (lf 3359035)) (node (node (lf 1269911) (lf 136347495825424) (lf 1269911) (lf 1269911)) (node (lf 130305886822541) (lf 1135030259722092640) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727597867123) (lf 720932) (lf 68727597867123) (lf 68727597867123)) (lf 3260771)) (node (node (lf 102816619602099) (lf 9150566928849641881624) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526963769417) (lf 1004418178912763974) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980598971) (lf 7748542341442337062972) (lf 16980598971) (lf 16980598971)) (lf 83567380365336)))) (node (node (node (node (lf 1597573) (lf 10939121708) (lf 1597573) (lf 1597573)) (node (lf 7852236853) (lf 837768490630152236) (lf 7852236853) (lf 7852236853)) (node (lf 53332555817037) (lf 127550328922200) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792886373586534460) (lf 129755526299716) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11476885643) (lf 918841538581725238) (lf 11476885643) (lf 11476885643)) (node (lf 1548469) (lf 1008918473160097838) (lf 1548469) (lf 1548469)) (node (lf 7852630117) (lf 9002812825677532119052) (lf 7852630117) (lf 7852630117)) (lf 3293453)) (node (node (lf 1677910037) (lf 113254932512784) (lf 1677910037) (lf 1677910037)) (node (lf 110514207752328) (lf 9150503904843137646664) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129722466349) (lf 15570108436) (lf 62129722466349) (lf 62129722466349)) (lf 3162443)) (node (node (lf 10773348927598900822020) (lf 1008889885857529880) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728595) (lf 122608163454996) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1098969576328855590) (lf 2023543) (lf 2023543)) (lf 3506545))) (node (node (node (lf 4630618117) (lf 112155286855724) (lf 4630618117) (lf 4630618117)) (node (lf 3691405351) (lf 102262098051116) (lf 3691405351) (lf 3691405351)) (node (lf 139103322218701) (lf 1044909887320260616) (lf 139103322218701) (lf 139103322218701)) (node (lf 1056879) (lf 13556711498) (lf 1056879) (lf 1056879))) (node (node (lf 5301739535) (lf 1117002671837872200) (lf 5301739535) (lf 5301739535)) (node (lf 1728707) (lf 8043618184630142189620) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 115458116829196) (lf 7986798631) (lf 7986798631)) (lf 3178789)) (node (node (lf 6107389979) (lf 918833285130780688) (lf 6107389979) (lf 6107389979)) (node (lf 129207314784459) (lf 1135017065582559304) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584210991) (lf 1062942977795899428) (lf 7584210991) (lf 7584210991)) (lf 3277139)) (node (node (lf 90068884532267570048622626) (lf 837753101091291160) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16443482323) (lf 14965997604) (lf 16443482323) (lf 16443482323)) (node (lf 16577650871) (lf 11409227818) (lf 16577650871) (lf 16577650871)) (lf 3375485))) (node (node (node (lf 11208351879) (lf 100066497314862) (lf 11208351879) (lf 11208351879)) (node (lf 8120606745) (lf 119854284357676) (lf 8120606745) (lf 8120606745)) (node (lf 12987084341976450695256) (lf 8707754990291166740488) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1958111) (lf 134156257230956) (lf 1958111) (lf 1958111))) (node (node (lf 5570453523) (lf 1008926176385433690) (lf 5570453523) (lf 5570453523)) (node (lf 98530627489893313900199942) (lf 8265069185507607035956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757368004680) (lf 294932) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3359023)) (node (node (lf 14765490316) (lf 963880277192015888) (lf 14765490316) (lf 14765490316)) (node (lf 51132458639373) (lf 8265123242996786741326) (lf 51132458639373) (lf 51132458639373)) (node (lf 7718199347) (lf 1098981670956531748) (lf 7718199347) (lf 7718199347)) (lf 3342685)) (node (node (lf 59926403915789) (lf 8043708241229526974488) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116066455) (lf 14966734898) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284712) (lf 111062620389426) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 100066497314832))) (node (node (node (lf 10268778629) (lf 837768497676632116) (lf 10268778629) (lf 10268778629)) (node (lf 1126003273486450858) (lf 1008906378532012078) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1876163) (lf 765688905285795852) (lf 1876163) (lf 1876163)) (lf 3219847)) (node (node (lf 1677910023) (lf 819738698689216528) (lf 1677910023) (lf 1677910023)) (node (lf 57729259987013) (lf 9298276004821570879540) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846266603) (lf 891810587452260372) (lf 16846266603) (lf 16846266603)) (lf 3277117)) (node (node (lf 1826967) (lf 819738698689380376) (lf 1826967) (lf 1826967)) (node (lf 1062962225558880396) (lf 122604673597448) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13724918087124272316468) (lf 16375513124) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3211625)) (node (node (lf 6863008549520194945170) (lf 9298167903037351002136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12691900407449987498056) (lf 13556768842) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16846250171) (lf 129754989428796) (lf 16846250171) (lf 16846250171)) (lf 83567380381720))))) (node (node (node (node (node (lf 155653) (lf 878304192119652376) (lf 155653) (lf 155653)) (node (lf 1482805) (lf 100059182383148) (lf 1482805) (lf 1482805)) (node (lf 67626206978123) (lf 1826904) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732019293) (lf 7453376426261984362564) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1138699) (lf 1008913530995081268) (lf 1138699) (lf 1138699)) (node (lf 33539064504365) (lf 1008908577555300398) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892515) (lf 945832893064970252) (lf 1892515) (lf 1892515)) (lf 3326211)) (node (node (lf 10268893331) (lf 963853888912556048) (lf 10268893331) (lf 10268893331)) (node (lf 57730333745221) (lf 1008906379606097974) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846250187) (lf 1062947375842476052) (lf 16846250187) (lf 16846250187)) (lf 3227973)) (node (node (lf 1335331) (lf 963853888912719896) (lf 1335331) (lf 1335331)) (node (lf 12322920488879339946054) (lf 14966390792) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 136905641320629) (lf 1062970465587003428) (lf 136905641320629) (lf 136905641320629)) (lf 3195245))) (node (node (node (lf 1335435) (lf 98960543219756) (lf 1335435) (lf 1335435)) (node (lf 64325524299813) (lf 981883680853491756) (lf 64325524299813) (lf 64325524299813)) (node (lf 1567305453124927564) (lf 765686706262409224) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 141304224719085) (lf 1062957271447437380) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 24740152582155) (lf 1116992774085738550) (lf 24740152582155) (lf 24740152582155)) (node (lf 516143) (lf 1008923970718318638) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 8707709956493916209164) (lf 6778560549) (lf 6778560549)) (lf 3522833)) (node (node (lf 84628054144109948558278664) (lf 138546786959376) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 50033081294923) (lf 8043744296414825070664) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104127590605) (lf 1062977062656868372) (lf 139104127590605) (lf 139104127590605)) (lf 3342667)) (node (node (lf 12282290311) (lf 7527082313574408159256) (lf 12282290311) (lf 12282290311)) (node (lf 12470404365078690807826) (lf 122609640030228) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986896951) (lf 846770194340085802) (lf 7986896951) (lf 7986896951)) (lf 3277173))) (node (node (node (lf 13221568645) (lf 119859854393388) (lf 13221568645) (lf 13221568645)) (node (lf 100617327796375) (lf 1117002666804314156) (lf 100617327796375) (lf 100617327796375)) (node (lf 2072797) (lf 93467615510536) (lf 2072797) (lf 2072797)) (node (lf 909407) (lf 1062960569982320714) (lf 909407) (lf 909407))) (node (node (lf 113259295359110) (lf 112163273179212) (lf 113259295359110) (lf 113259295359110)) (node (lf 11953940559313576148996) (lf 8043681235024925491252) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 134149814779916) (lf 15638257831) (lf 15638257831)) (lf 3326245)) (node (node (lf 12550627475) (lf 98963563118608) (lf 12550627475) (lf 12550627475)) (node (lf 8634004080183119200394) (lf 9298122895628379537484) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856946281) (lf 909824986230177828) (lf 62129856946281) (lf 62129856946281)) (lf 3473751)) (node (node (lf 128655344099490) (lf 8265042148516679974936) (lf 128655344099490) (lf 128655344099490)) (node (lf 16376283332) (lf 1004413778718703654) (lf 16376283332) (lf 16376283332)) (node (lf 66528440295513) (lf 8707854088174666743850) (lf 66528440295513) (lf 66528440295513)) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 117658683621422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 67624059232299) (lf 138546787516460) (lf 67624059232299) (lf 67624059232299)) (node (lf 140752589668572) (lf 8707908112678497615880) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658034801) (lf 9003074078436385194076) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161240211) (lf 123158389456992) (lf 14161240211) (lf 14161240211)) (node (lf 127007486189767) (lf 963869283820683316) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257865) (lf 134148203511828) (lf 15638257865) (lf 15638257865)) (lf 3162419)) (node (node (lf 778273) (lf 981902372551442448) (lf 778273) (lf 778273)) (node (lf 130305886871749) (lf 1008923971792142422) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662515) (lf 1044942872669356068) (lf 16443662515) (lf 16443662515)) (lf 3473761)) (node (node (lf 11142328850567594819598) (lf 8043744270026546003992) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 13154115652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 9003056040948131495986) (lf 2056315) (lf 2056315)) (lf 13087146000)))) (node (node (node (node (lf 155659) (lf 963859940656201752) (lf 155659) (lf 155659)) (node (lf 7852171315) (lf 113254932529196) (lf 7852171315) (lf 7852171315)) (node (lf 121510733439179) (lf 15571083368) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329235005) (lf 111063828348996) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2885902347) (lf 107214464221236) (lf 2885902347) (lf 2885902347)) (node (lf 1423171021246464044) (lf 963880277192015918) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1990851) (lf 6936741460621285212172) (lf 1990851) (lf 1990851)) (lf 3490055)) (node (node (lf 12282159251) (lf 1116976278524854288) (lf 12282159251) (lf 12282159251)) (node (lf 12101532535098123534404) (lf 9298276005921082507318) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1941613) (lf 13153894420) (lf 1941613) (lf 1941613)) (lf 3162439)) (node (node (lf 417827) (lf 1116976278525018136) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 1004393985764278284) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980582645) (lf 97867675353126) (lf 16980582645) (lf 16980582645)) (lf 3342701))) (node (node (node (lf 7158066364012550996100) (lf 102265520603180) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12617949362) (lf 1135006070465789996) (lf 12617949362) (lf 12617949362)) (node (lf 14832853197) (lf 1062924286098046984) (lf 14832853197) (lf 14832853197)) (node (lf 139104664395965) (lf 115462009143366) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 13758472331) (lf 102265521045562) (lf 13758472331) (lf 13758472331)) (node (lf 565315) (lf 1117015860944044078) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 882782498684698636) (lf 16443613413) (lf 16443613413)) (lf 3293461)) (node (node (lf 10268885128) (lf 112155286683664) (lf 10268885128) (lf 10268885128)) (node (lf 99739700883462732043010058) (lf 9298122893429356281928) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 138554371817676) (lf 846770192460890148) (lf 138554371817676) (lf 138554371817676)) (lf 3440975)) (node (node (lf 1908903) (lf 810731503327019032) (lf 1908903) (lf 1908903)) (node (lf 16309215443) (lf 122607492284452) (lf 16309215443) (lf 16309215443)) (node (lf 16712130791) (lf 7305793452179133595690) (lf 16712130791) (lf 16712130791)) (lf 3277175))) (node (node (node (lf 4764803079) (lf 10939662380) (lf 4764803079) (lf 4764803079)) (node (lf 135252212596902) (lf 112157702848556) (lf 135252212596902) (lf 135252212596902)) (node (lf 778319) (lf 103363220307976) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 15570108504) (lf 2105583) (lf 2105583))) (node (node (lf 1224996691971784712) (lf 1135020366734786638) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 13490495621) (lf 7896125296833490157620) (lf 13490495621) (lf 13490495621)) (node (lf 16577781927) (lf 1062926485121859596) (lf 16577781927) (lf 16577781927)) (lf 3309863)) (node (node (lf 12684845197) (lf 963870381587218448) (lf 12684845197) (lf 12684845197)) (node (lf 51132458688581) (lf 9150593979034708475980) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723048) (lf 1098976173398310948) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3359067)) (node (node (lf 24741897609229) (lf 7896125281440327368728) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106587207) (lf 122606687289382) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121131113) (lf 7305793456577180106802) (lf 8121131113) (lf 8121131113)) (lf 3506559))) (node (node (node (lf 40133852274697) (lf 13087146030) (lf 40133852274697) (lf 40133852274697)) (node (lf 103916399648939) (lf 918833285130780718) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 801717702841499660) (lf 942181) (lf 942181)) (lf 17249050849)) (node (node (lf 1243006692703223812) (lf 136350381572208) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8486466157489772093634) (lf 9150566944242804670516) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712016073) (lf 1062940778772611092) (lf 16712016073) (lf 16712016073)) (lf 3211577)) (node (node (lf 516111) (lf 123152819290128) (lf 516111) (lf 516111)) (node (lf 130305886871693) (lf 9298276023513268551766) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846315699) (lf 108857557303332) (lf 16846315699) (lf 16846315699)) (lf 3162467)) (node (node (lf 92484965266054652776169490) (lf 9298122867041077215256) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 66526426882121) (lf 1004413780866187334) (lf 66526426882121) (lf 66526426882121)) (node (lf 8255332411) (lf 7748515319844572790844) (lf 8255332411) (lf 8255332411)) (lf 138551552344080)))) (node (node (node (node (lf 1138821) (lf 1116999920173121560) (lf 1138821) (lf 1138821)) (node (lf 64324987412501) (lf 136347495284780) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029609626) (lf 16375513183) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 13154058308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11476770955) (lf 1135014320561684532) (lf 11476770955) (lf 11476770955)) (node (lf 1548475) (lf 1135017065582231598) (lf 1548475) (lf 1548475)) (node (lf 7852597349) (lf 8707628891700623392780) (lf 7852597349) (lf 7852597349)) (lf 3326217)) (node (node (lf 14429905047) (lf 100059182366736) (lf 14429905047) (lf 14429905047)) (node (lf 128106595147913) (lf 7896125307828606435400) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722662957) (lf 108857557303316) (lf 62129722662957) (lf 62129722662957)) (lf 3293511)) (node (node (lf 10773132750418740527108) (lf 927825091356901400) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1071978770998050958) (lf 14965571604) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980549813) (lf 11140792358) (lf 16980549813) (lf 16980549813)) (lf 3441009))) (node (node (node (lf 4630585349) (lf 109964249595948) (lf 4630585349) (lf 4630585349)) (node (lf 134153036538034) (lf 1116992771199516716) (lf 134153036538034) (lf 134153036538034)) (node (lf 16980353243) (lf 891787497707962376) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513899808129212) (lf 945864779305205830) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1140973579) (lf 963880284506996808) (lf 1140973579) (lf 1140973579)) (node (lf 1614019) (lf 7379535397975390371892) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 111060070252556) (lf 7047274567) (lf 7047274567)) (lf 3473695)) (node (node (lf 3959644179) (lf 819754091852234768) (lf 3959644179) (lf 3959644179)) (node (lf 120410416455883) (lf 9150593976835685220424) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211051) (lf 93464394285092) (lf 7584211051) (lf 7584211051)) (lf 3162451)) (node (node (lf 1400875) (lf 7527109335172172431384) (lf 1400875) (lf 1400875)) (node (lf 16309182611) (lf 778276) (lf 16309182611) (lf 16309182611)) (node (lf 16577880247) (lf 8707746001783609655338) (lf 16577880247) (lf 16577880247)) (lf 3506553))) (node (node (node (lf 10134560903) (lf 136352529055788) (lf 10134560903) (lf 10134560903)) (node (lf 3691421721) (lf 1008923970718318636) (lf 3691421721) (lf 3691421721)) (node (lf 1827023) (lf 107761266884616) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 129757136912476) (lf 2056415) (lf 2056415))) (node (node (lf 3422724115) (lf 117658683834454) (lf 3422724115) (lf 3422724115)) (node (lf 47834058006599) (lf 9298077846437966217268) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 97859890610196) (lf 66528037642313) (lf 66528037642313)) (lf 3309867)) (node (node (lf 14765211788) (lf 1135007169977434128) (lf 14765211788) (lf 14765211788)) (node (lf 51132458688525) (lf 9298276018015710412876) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679219) (lf 990895278289027108) (lf 7852679219) (lf 7852679219)) (lf 3244381)) (node (node (lf 59926403964941) (lf 9150503878454858579992) (lf 59926403964941) (lf 59926403964941)) (node (lf 103367511432038939215151126) (lf 14966669354) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554793) (lf 7453376416366379712562) (lf 136905775554793) (lf 136905775554793)) (lf 10939105296))) (node (node (node (lf 10268778631) (lf 136352529055790) (lf 10268778631) (lf 10268778631)) (node (lf 138001394393259) (lf 98963563118638) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 76971719688204) (lf 1892581) (lf 1892581)) (lf 2105569)) (node (node (lf 1243022086067363844) (lf 83565836697616) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 8486466157489704943750) (lf 9298167918430513791028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 93464394285076) (lf 7315742763) (lf 7315742763)) (lf 3391803)) (node (node (lf 1269903) (lf 1135043453861691408) (lf 1269903) (lf 1269903)) (node (lf 130306960629901) (lf 9298276029010826690656) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727597867061) (lf 14764703780) (lf 68727597867061) (lf 68727597867061)) (lf 3309923)) (node (node (lf 100617462112403) (lf 9298140881439586730008) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332287234073) (lf 122608834773062) (lf 53332287234073) (lf 53332287234073)) (node (lf 16846315739) (lf 12617187388) (lf 16846315739) (lf 16846315739)) (lf 107212584615960)))) (node (node (node (node (lf 1138823) (lf 4496670764) (lf 1138823) (lf 1138823)) (node (lf 3557072917) (lf 900818886352863276) (lf 3557072917) (lf 3557072917)) (node (lf 68725987057755) (lf 129757338239064) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 134153572876356) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 13624369291) (lf 963870386754863158) (lf 13624369291) (lf 13624369291)) (node (lf 16980091061) (lf 112157702848558) (lf 16980091061) (lf 16980091061)) (node (lf 7315693637) (lf 7305757406889440149516) (lf 7315693637) (lf 7315693637)) (lf 3326221)) (node (node (lf 1677893641) (lf 117653515894800) (lf 1677893641) (lf 1677893641)) (node (lf 1044945627757707400) (lf 9298077857433082495048) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792233005) (lf 15838576660) (lf 68726792233005) (lf 68726792233005)) (lf 3195211)) (node (node (lf 88255274414894044026257412) (lf 83570400280600) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 50033618214931) (lf 122608700391444) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147507) (lf 97867943788586) (lf 8121147507) (lf 8121147507)) (lf 3539313))) (node (node (node (lf 2483200005) (lf 112163272884268) (lf 2483200005) (lf 2483200005)) (node (lf 7986405415) (lf 918844280247222316) (lf 7986405415) (lf 7986405415)) (node (lf 15101305037) (lf 1062924286098178056) (lf 15101305037) (lf 15101305037)) (node (lf 1056863) (lf 120959835799626) (lf 1056863) (lf 1056863))) (node (node (lf 3154239495) (lf 1135017070347386952) (lf 3154239495) (lf 3154239495)) (node (lf 1613893) (lf 8264979113515059462196) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 9395961868) (lf 6912794663) (lf 6912794663)) (lf 3195173)) (node (node (lf 1269907) (lf 927840484519739408) (lf 1269907) (lf 1269907)) (node (lf 120410282221707) (lf 9298276015816687157320) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449731119) (lf 1098971775351734308) (lf 7449731119) (lf 7449731119)) (lf 3293523)) (node (node (lf 90068884478223274941366282) (lf 9150422813661565763608) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16443400389) (lf 129757338239012) (lf 16443400389) (lf 16443400389)) (node (lf 9150697582724241866934) (lf 120957688315946) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3391869))) (node (node (node (lf 13355835527) (lf 102265520603182) (lf 13355835527) (lf 13355835527)) (node (lf 1405189058061565976) (lf 123152819290156) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 106390194929471084095537184) (lf 9127526408) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153058960071049438) (lf 1062970465587003480) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 82814444134824463330082835) (lf 119857707090010) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 98531217785703672605851654) (lf 927840486801653812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044872) (lf 115454224138260) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3408175)) (node (node (lf 270363) (lf 1008916274136809488) (lf 270363) (lf 270363)) (node (lf 59928551661581) (lf 8265123247394833252438) (lf 59928551661581) (lf 59928551661581)) (node (lf 111830139851395719213236274) (lf 891820483057057828) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3318163)) (node (node (lf 59927477723149) (lf 8265069170114444247064) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108007568553951430) (lf 122607492595762) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140754200477940) (lf 11946098738) (lf 140754200477940) (lf 140754200477940)) (lf 102265520603152))) (node (node (node (lf 110511187370117) (lf 963877534721294388) (lf 110511187370117) (lf 110511187370117)) (node (lf 1126003273486450842) (lf 100063074762798) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876131) (lf 801717702841630732) (lf 1876131) (lf 1876131)) (lf 3227907)) (node (node (lf 3691192343) (lf 837753097467133968) (lf 3691192343) (lf 3691192343)) (node (lf 40136939708425) (lf 900819988549009462) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 11945787412) (lf 15906726091) (lf 15906726091)) (lf 3350935)) (node (node (lf 122056126677134) (lf 837753097467297816) (lf 122056126677134) (lf 122056126677134)) (node (lf 1062970472097464460) (lf 1004400582565707784) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13724936101522781798452) (lf 120952453791780) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3260777)) (node (node (lf 8929061901273753084066) (lf 1116976278525575192) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12691792317210438467608) (lf 14966931530) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16846119099) (lf 134153036005436) (lf 16846119099) (lf 16846119099)) (lf 107212584632344))))) (node (node (node (node (node (lf 286725) (lf 900827138058944536) (lf 286725) (lf 286725)) (node (lf 4094074931) (lf 102258474074156) (lf 4094074931) (lf 4094074931)) (node (lf 51133398212635) (lf 14764728412) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926889558125) (lf 108864805060676) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1812045835) (lf 98963563118627) (lf 1812045835) (lf 1812045835)) (node (lf 68723570860085) (lf 102262098051118) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 76971719819276) (lf 1990891) (lf 1990891)) (lf 3350935)) (node (node (lf 10268893319) (lf 981868287690473488) (lf 10268893319) (lf 10268893319)) (node (lf 48933166948361) (lf 9298167919530025418806) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846250155) (lf 12616957972) (lf 16846250155) (lf 16846250155)) (lf 3260741)) (node (node (lf 303139) (lf 981868287690637336) (lf 303139) (lf 303139)) (node (lf 12322848423038629232654) (lf 1004418174752014344) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16980549875) (lf 1062977062656868388) (lf 16980549875) (lf 16980549875)) (lf 3244397))) (node (node (node (lf 1597579) (lf 107214463729708) (lf 1597579) (lf 1597579)) (node (lf 64325524299797) (lf 1008905279020367916) (lf 64325524299797) (lf 64325524299797)) (node (lf 1567320846287716428) (lf 846751500763037704) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 141304224653501) (lf 8707854102468317904964) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 24740152582149) (lf 963877535123947578) (lf 24740152582149) (lf 24740152582149)) (node (lf 2105533) (lf 1117010363385823278) (lf 2105533) (lf 2105533)) (node (lf 15906709733) (lf 7305793435686459179020) (lf 15906709733) (lf 15906709733)) (lf 3522835)) (node (node (lf 10268885128) (lf 98959536537616) (lf 10268885128) (lf 10268885128)) (node (lf 58829979639883) (lf 8265105225299742343240) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135037413930598604) (lf 11140382756) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3391821)) (node (node (lf 15503646887) (lf 7896017195049270280216) (lf 15503646887) (lf 15503646887)) (node (lf 12470512451469747699730) (lf 14965997588) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986667575) (lf 8117414162626811232298) (lf 7986667575) (lf 7986667575)) (lf 3309941))) (node (node (node (lf 13221601413) (lf 123156241842220) (lf 13221601413) (lf 13221601413)) (node (lf 135801968418983) (lf 1135017065582231596) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 765686709349597192) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 14093582418) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10035172900632860393480) (lf 1117004870861127756) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11953940561512599404548) (lf 8265042163909842763828) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 8560235083095773691916) (lf 16040911047) (lf 16040911047)) (lf 3162407)) (node (node (lf 14698111123) (lf 1116991671687872528) (lf 14698111123) (lf 14698111123)) (node (lf 8634058123378647646346) (lf 981896876469731404) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577380161132323242088) (lf 11945787428) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178841)) (node (node (lf 128654337392778) (lf 900803495874592792) (lf 128654337392778) (lf 128654337392778)) (node (lf 134155184259268) (lf 11140849702) (lf 134155184259268) (lf 134155184259268)) (node (lf 8121147497) (lf 8707908131370195288106) (lf 8121147497) (lf 8121147497)) (lf 3383707))) (node (node (node (lf 1122313) (lf 119859854393390) (lf 1122313) (lf 1122313)) (node (lf 67623924883483) (lf 1135043453861691436) (lf 67623924883483) (lf 67623924883483)) (node (lf 17181712606) (lf 76968230027276) (lf 17181712606) (lf 17181712606)) (node (lf 8658034785) (lf 9003074085033454960744) (lf 8658034785) (lf 8658034785))) (node (node (lf 14161436819) (lf 1117015865977405536) (lf 14161436819) (lf 14161436819)) (node (lf 113812943986823) (lf 9298122882434240004148) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835899593) (lf 801731996492808212) (lf 136904835899593) (lf 136904835899593)) (lf 3195187)) (node (node (lf 221199) (lf 1008923970718318608) (lf 221199) (lf 221199)) (node (lf 112713566560397) (lf 9150593984532266614870) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 1062957271447273508) (lf 16577880275) (lf 16577880275)) (lf 3490145)) (node (node (lf 1466419) (lf 8265105198911463276568) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 14966882372) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389615707) (lf 9003074055346641010738) (lf 8389615707) (lf 8389615707)) (lf 136350381572112)))) (node (node (node (node (lf 286739) (lf 963877532842246168) (lf 286739) (lf 286739)) (node (lf 33538661834789) (lf 117653515911212) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029675210) (lf 15838576703) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68726792364093) (lf 7748542345840383574084) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5033517067) (lf 1135006070465789987) (lf 5033517067) (lf 5033517067)) (node (lf 11658900734477227950124) (lf 981894675969933358) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1990819) (lf 93467883945996) (lf 1990819) (lf 1990819)) (lf 3211529)) (node (node (lf 14429642899) (lf 1134990677302771728) (lf 14429642899) (lf 14429642899)) (node (lf 12101532535098123534344) (lf 900822187572265018) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 68727060930667) (lf 107758045659156) (lf 68727060930667) (lf 68727060930667)) (lf 3211591)) (node (node (lf 1368227) (lf 1134990677302935576) (lf 1368227) (lf 1368227)) (node (lf 131405532684431) (lf 1004411577950584844) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712114405) (lf 107763280150566) (lf 16712114405) (lf 16712114405)) (lf 3285391))) (node (node (node (lf 872488965) (lf 109955994976291) (lf 872488965) (lf 872488965)) (node (lf 134153036538034) (lf 963870381587218476) (lf 134153036538034) (lf 134153036538034)) (node (lf 16980353243) (lf 765686706262540296) (lf 16980353243) (lf 16980353243)) (node (lf 139104127525053) (lf 13288276038) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 13758472325) (lf 107214866874426) (lf 13758472325) (lf 13758472325)) (node (lf 581699) (lf 1135030259721961518) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 8560172032700990390284) (lf 15906676933) (lf 15906676933)) (lf 3326229)) (node (node (lf 10268885128) (lf 117653515911184) (lf 10268885128) (lf 10268885128)) (node (lf 99740291179273090748661770) (lf 981894677446475848) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135037413930598604) (lf 882798990016725028) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3457359)) (node (node (lf 15637733513) (lf 9297969744653746339864) (lf 15637733513) (lf 15637733513)) (node (lf 14430134419) (lf 122608163455012) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 107763548586026) (lf 16712130775) (lf 16712130775)) (lf 3375481))) (node (node (node (lf 4765048839) (lf 7516741676) (lf 4765048839) (lf 4765048839)) (node (lf 135252212596886) (lf 1117004865827602476) (lf 135252212596886) (lf 135252212596886)) (node (lf 1843423) (lf 846751502642413576) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 15838576728) (lf 2105567) (lf 2105567))) (node (node (lf 1224996691971768328) (lf 1135020368882270286) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 13758931077) (lf 8043699249423435006004) (lf 13758931077) (lf 13758931077)) (node (lf 15503777959) (lf 9003056020057410568204) (lf 15503777959) (lf 15503777959)) (lf 3326247)) (node (node (lf 14832328845) (lf 1008906378532012048) (lf 14832328845) (lf 14832328845)) (node (lf 59928551710789) (lf 9298167931624653324364) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200706664) (lf 882808885621522468) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3391835)) (node (node (lf 59926403964965) (lf 8043699234030272217112) (lf 59926403964965) (lf 59926403964965)) (node (lf 48934106587159) (lf 1004423674323501094) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121131097) (lf 107764085456946) (lf 8121131097) (lf 8121131097)) (lf 10939293740))) (node (node (node (lf 9739988966106397196292) (lf 136347495284771) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103916399648923) (lf 927840484519739438) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 882782497342128140) (lf 942183) (lf 942183)) (lf 2105597)) (node (node (lf 1243022086067363858) (lf 138549404860528) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 7896134315035445444742) (lf 9298140896832749518900) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129425608) (lf 801734195516096532) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3277113)) (node (node (lf 778255) (lf 1117015860944044048) (lf 778255) (lf 778255)) (node (lf 130306960629957) (lf 1008926170815397978) (lf 130306960629957) (lf 130306960629957)) (node (lf 16309182643) (lf 1044943972181000228) (lf 16309182643) (lf 16309182643)) (lf 3195235)) (node (node (lf 92487031301390908245950482) (lf 8265123213309972791320) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106505241) (lf 13288333382) (lf 48934106505241) (lf 48934106505241)) (node (lf 8255135803) (lf 8707746011679214305340) (lf 8255135803) (lf 8255135803)) (lf 83565836787736)))) (node (node (node (node (lf 1204357) (lf 1135014318682636312) (lf 1204357) (lf 1204357)) (node (lf 4094074917) (lf 138546786975788) (lf 4094074917) (lf 4094074917)) (node (lf 9224371956382669815962) (lf 16376389748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 120959433146436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13624254603) (lf 837769597188259894) (lf 13624254603) (lf 13624254603)) (node (lf 16980091067) (lf 963882476215304238) (lf 16980091067) (lf 16980091067)) (node (lf 7047258181) (lf 7231925394598193938444) (lf 7047258181) (lf 7047258181)) (lf 3178765)) (node (node (lf 7896026202252887867526) (lf 109955994976272) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 128106595131529) (lf 8265060189303468556360) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930637) (lf 1044943972181000212) (lf 68727060930637) (lf 68727060930637)) (lf 3457353)) (node (node (lf 10773348927599370608674) (lf 963853888912736280) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1071978770998018190) (lf 122606686879764) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443547829) (lf 945847187119161382) (lf 16443547829) (lf 16443547829)) (lf 3457393))) (node (node (node (lf 1409392645) (lf 112155286667299) (lf 1409392645) (lf 1409392645)) (node (lf 16376103093) (lf 1135007169977434156) (lf 16376103093) (lf 16376103093)) (node (lf 15101305037) (lf 9127100424) (lf 15101305037) (lf 15101305037)) (node (lf 9335178535360133824700) (lf 1062958370959065158) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1140973575) (lf 1008916280780783688) (lf 1140973575) (lf 1140973575)) (node (lf 1630403) (lf 7527109350565335220276) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 7748542315054057996300) (lf 7047274535) (lf 7047274535)) (lf 3490079)) (node (node (lf 6107127827) (lf 837768490630152208) (lf 6107127827) (lf 6107127827)) (node (lf 129206509478091) (lf 9298167929425630068808) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211047) (lf 990885382684229668) (lf 7584211047) (lf 7584211047)) (lf 3195219)) (node (node (lf 32438747504683) (lf 8043618169236979400728) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056095482002) (lf 1826852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 8560181056392919564330) (lf 16577781975) (lf 16577781975)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 138549404860460) (lf 11208302727) (lf 11208302727)) (node (lf 8120623157) (lf 117655261069356) (lf 8120623157) (lf 8120623157)) (node (lf 1843297) (lf 8707745983091911983112) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 129757942218856) (lf 2023663) (lf 2023663))) (node (node (lf 5570207763) (lf 1117010368419266646) (lf 5570207763) (lf 5570207763)) (node (lf 47833655336967) (lf 7896134304032744914996) (lf 47833655336967) (lf 47833655336967)) (node (lf 108807751488355205487820872) (lf 107756703219732) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326251)) (node (node (lf 14765490330) (lf 102262098051088) (lf 14765490330) (lf 14765490330)) (node (lf 59928551710733) (lf 8265105228598277226574) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896947) (lf 1044938474622779428) (lf 7986896947) (lf 7986896947)) (lf 3277149)) (node (node (lf 33538124849165) (lf 9298077831044803428376) (lf 33538124849165) (lf 33538124849165)) (node (lf 103367511432038939215052822) (lf 1004411580500721714) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956283625) (lf 7748524321546269409330) (lf 141303956283625) (lf 141303956283625)) (lf 13086588944))) (node (node (node (lf 110511187370119) (lf 138549404860462) (lf 110511187370119) (lf 110511187370119)) (node (lf 138001260109995) (lf 1116991671687872558) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 1044912086343385100) (lf 1925349) (lf 1925349)) (lf 3162371)) (node (node (lf 1237015) (lf 83565970915344) (lf 1237015) (lf 1237015)) (node (lf 1646665) (lf 1116991671688364084) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 1062942977795899412) (lf 7181262891) (lf 7181262891)) (lf 3506491)) (node (node (lf 1826971) (lf 83565971079192) (lf 1826971) (lf 1826971)) (node (lf 1062970472097464516) (lf 1135043453861691504) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13724936103172250681444) (lf 15570108452) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3342691)) (node (node (lf 102816485367955) (lf 1008889886931681304) (lf 102816485367955) (lf 102816485367955)) (node (lf 66526963769369) (lf 1004423676470984774) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846315707) (lf 120958896275516) (lf 16846315707) (lf 16846315707)) (lf 83565971005464)))) (node (node (node (node (lf 1204359) (lf 13086605356) (lf 1204359) (lf 1204359)) (node (lf 7852171301) (lf 918833285130780716) (lf 7852171301) (lf 7852171301)) (node (lf 68725718605901) (lf 134155384815704) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245757) (lf 945863679793578052) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 13624500363) (lf 963877534855512118) (lf 13624500363) (lf 13624500363)) (node (lf 2072765) (lf 1117004865827602478) (lf 2072765) (lf 2072765)) (node (lf 7315693605) (lf 103363488743436) (lf 7315693605) (lf 7315693605)) (lf 3375377)) (node (node (lf 48929945329673) (lf 123151745122320) (lf 48929945329673) (lf 48929945329673)) (node (lf 127556839325832) (lf 7896134315027861192776) (lf 127556839325832) (lf 127556839325832)) (node (lf 110016382146554406048989228) (lf 16375513108) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3244363)) (node (node (lf 1368103) (lf 1116976278525034520) (lf 1368103) (lf 1368103)) (node (lf 63227757748243) (lf 122608834625556) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147479) (lf 9002812842170206535722) (lf 8121147479) (lf 8121147479)) (lf 3424627))) (node (node (node (lf 4630683653) (lf 113260637044780) (lf 4630683653) (lf 4630683653)) (node (lf 65424633258023) (lf 963880277192015916) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980386013) (lf 6936741458422261956616) (lf 16980386013) (lf 16980386013)) (node (lf 1007735) (lf 127556905664586) (lf 1007735) (lf 1007735))) (node (node (lf 5301985295) (lf 963882483530252364) (lf 5301985295) (lf 5301985295)) (node (lf 11953940561512800755778) (lf 837768494254080052) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040927463) (lf 120955675049996) (lf 16040927463) (lf 16040927463)) (lf 3227941)) (node (node (lf 1269899) (lf 963869282075574288) (lf 1269899) (lf 1269899)) (node (lf 129206509461643) (lf 8043744298613848326220) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943823) (lf 846774590507466788) (lf 16040943823) (lf 16040943823)) (lf 3342675)) (node (node (lf 90068884532266470469812234) (lf 9297996766251510611992) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16443482309) (lf 134155384815652) (lf 16443482309) (lf 16443482309)) (node (lf 2039929) (lf 129753781469226) (lf 2039929) (lf 2039929)) (lf 3416479))) (node (node (node (lf 11208417415) (lf 109964249595950) (lf 11208417415) (lf 11208417415)) (node (lf 171531867422744) (lf 1117015860944044076) (lf 171531867422744) (lf 171531867422744)) (node (lf 12987084341976450695200) (lf 127552476479496) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 1062977062656868440) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013723795) (lf 119859854573658) (lf 12013723795) (lf 12013723795)) (node (lf 98531217821732469624815622) (lf 9298086853637220974644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196226605860028488) (lf 5905874964) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3457327)) (node (node (lf 270359) (lf 109958679560208) (lf 270359) (lf 270359)) (node (lf 59929625468941) (lf 981902374027870294) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577896691) (lf 13153894436) (lf 16577896691) (lf 16577896691)) (lf 3375457)) (node (node (lf 11068532865973856059428) (lf 927825093638864920) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 999917328870719638) (lf 12617244732) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905708437736) (lf 129754318340146) (lf 136905708437736) (lf 136905708437736)) (lf 109964249595920))) (node (node (node (lf 13490004101) (lf 981883685752750132) (lf 13490004101) (lf 13490004101)) (node (lf 1126003273486385306) (lf 1135007169977434158) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1925351) (lf 846753699786424332) (lf 1925351) (lf 1925351)) (lf 3285391)) (node (node (lf 5838675991) (lf 900803493189845008) (lf 5838675991) (lf 5838675991)) (node (lf 57730333745223) (lf 9298059833138968330294) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 945853783786012692) (lf 15906726059) (lf 15906726059)) (lf 3547567)) (node (node (lf 2214797329) (lf 900803493190008856) (lf 2214797329) (lf 2214797329)) (node (lf 8707854107422429315212) (lf 1004410478170505224) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13724936103172250566708) (lf 127550328864804) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3309929)) (node (node (lf 8929043885775664726162) (lf 1134990677303492632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12691900403601495359512) (lf 14093639762) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9298289549712696230074) (lf 1062952873400926268) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 878300893584719896))))))
set_option maxRecDepth 524288 in
private def p21993 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a663d586988e931ee43a446ed8f721bb235bc7b70d6d19de3db86768e6b1edc39a46478f96191a3b9c7cd0c8d1dbe3e486468edb1f1432345a98f5a16a22aec79f0ab911ce3b984728d731dbc23946b78eda11ca35ac77708e51ace3ba847282e31adc0b846a78d6a05c2346c6b902e11a16359817081bb1a9c06e40518d1a0142008c68500211a0634080108cfb19f400846778cee00422f1c1870936178a134c2a104d109ae150826a8813112420443d588960f521ebc44b07ad0e1e2268386870b11341c2438b889a0e2a196c2b106590cc6158833086570ac419543a985660ea222ec44708b9116e223845a9e37064478d4f0783223c1a795c1831dbd3bbe27b8eee86870ae41a14ed98ade3b62762c2b91d893aa624f8ea89d7b0a8475e434585720d1275ac2af1d693a3e15a8e8e873311541cc41c38322070a0e3c191038d07160c881c485a30ad4168440f88a2103a1a4c2b906910d0615c8340872711541c9439188aa0e421cbc455072d06a60c781a8839306440e44dcb8132372a0fdc19303f507fe0c981fe876f0aec1db42f3856e0bca1f2c45307c90f8e22983e287c3114c1f042038326080a0fec19303f908060c9820085eb0adc17a42f1856e0bc2176c2b705d90bbe15b82ee868f0ae41a343dd88a60f721efc45307bd105e228841688271144209441188a2104220ac4510829118e227846288cb113c2324f17856e3c5a77ec1911df93a6e2298e9a9d77064c75d4f2989521662358c7630f661ac2793c03f05893c960798f238d960b12790c05b02f93c7e0a081528e1315ec16287090f4d3c7606a8f0a9e3702640e34f198d5a1e9a78bc063099e0bd2162c2ad05893c562d88f138212093a230c44708c13c46084824a9e1f174c786c7630f631ecc3d84f0b855a00fc07886cb05893c2615d82b507893c1e15c850909211b5e37e86d69e0b049c781c17302ad133626684c90cb907be0c681ee9e0317cc13e4e858cde0aa2349c75d0d251b6e14e82a88d0f3a1436d44bb8172079211fc4bb0aae08fc23981a30d0e1dda77fc14102b13bf6284809f03913bee24b84da87ff0f341ff4ef9831602240df467983aa19e2593c3f9164d3bde1f883eb07de2cd277ac6510c9217825a9cb4716a610745a54ef38cc21852778c03b058d3bbe0c5808f037d3bb62b183c0858f1274163467986ba127427a82ad0316022401d86788e131d743844eeb82e604ba774c0d7007a08a474e87719d2a03c2356c75d0d591b4e256862b0b311b2e38586af8dfa1aba350c47f090217fa31ac675055104ce33786348203060c33484470a760a9405c82610ebe1d943e387990d661b6c3e286a10f2e3b9c0f280cb019a152c2a681b5096e012c044802f09ea124c0df86d50da61d743d586810ee21b2c0088473034604042d281710c8e04cc2f2827e9dcf14ec15280b903c53b9633085e70a2e107c30b854b1dc71ef43df87929dc314ec28c854a9dbf111c334845e9dbb126c30585209db719d423341bd811e06f2372c7b70dc92d3e76d85190a362d3a76dca4b0a2e298276cc0e7076d1a3e34787029daf00d41614ed59c2a0d7465e4343812e0d0a769c7c70db53b46085812e9d9f19a4223853907161534766ce850e513b2e2808542868b025c1a24ec99d96386c7648e0c9d973b2c1a8834f19853b2e720835d19693b261ab834f19513b1e29d854c9d8b025c1a34ec39d86386c1ad8cc29d870d641af8ca89d8332fc72a835d1c2d3afe25384fd0a551d9e3b487669d7b17bc09d82689d7715bc07381fe9d5711cc75585209d73085406a80f29d6f12640cd4eb5897a013c16f4eb38d7a1a3e3dc868e8bc708940ec819c8bbf178c32585de9d631e1c35f4eaf8c120d7c2904ead8e1a1c0215fc2ad057d3aae3c187b70ed93aa60c3803903b60672753c04301613a9615682c68f0f1eac3c34ea18c1615f2368cea10da11a0e38486830d86066233cc1bf0da219e438082c69d4716ec08a824e8e371c6c750c7b70e013a7e06b80f29d3b128c114819c9d3716ec08a83e09d330acc2a980d707513a5e0798e958d821aae3c786aa9d2702ac38d87b70d2d3a462ea85d70cb93a3e02382d088cf113c23346cf85721b3a746c4f306a61482367c509013e0d12003c007000a1b3a745c095038d34de019803119b518e60e98d368c6f18dc32486389d13018401646cf8aaa07ba1cac45507291a1e34386ce8e2b1d7438a4e878c8e15343e28e858f8e1e42741c7b70e351c3633c870c9d031edc3684e7f8e1e1c7239dc10b02f919fe33f873a8ef7136c33dc67b0ef539f626d846f0aed1c3e33d870e9cf71c7c3d587388d931b243dc86e69cf31c6c3db87829cef1ee436447238d061c8a363c7b70d8d1ba637487ab0da539d625b84da9ce7033c738c7651cdf1e643504531821e044c016452d8a6211dc2964e6d822204340164e6b820e0414016468b817203320b6c16d02ce17a413586170de61f1c3dd46898a7619a422480b90306117c3af87650d161a243a686a10f2e102c06583570a95372e0c781c29b9305cc0ac49d593aa2d341f58b429ab7193c32682b705720e620ccc187033134fe7358d3e840f356c10382171a8d356e6e482091aa134fe69f8d5b0412372a735c21b040e085c6a64d3f841a087c69f4e6980b6017c0be412d821204b2160c2ad0581) (ReplayFast.packedGroup 6 0x3bde25282c496db0fdc1f58b6c96cf39b401681f5049d2d2e5a58b4f14b92d2e5a78b730a3a2d2a4f3cb2713f227141f689e6964f3bdc5938b669fdb297c52083f913112cae59583f51fd9186e28c861a9fe704541f24ff18bce3a72595cfef16560fdc4e14fef87d20fac4e44fed87e60f9c4f54feb827a054a072c3f713a9038607280e102f939167228ccd06a238927f4c51b0a2e299a7f3c3ab07b93f960a0827e8677050c19d84149fc7110c05782cf07013f863df81289fbf110c7b98fc500592bde0e3853f15ed3d0609f80c11e813f760db8f569fb702547ec4f5b9eb60b0a7ecc4ff038d3f5e2f7813b1fab1bcc1354f558bde3d5237ac5ef0de93e563b68f949fa739c40654fa18cd2060c7d046a78d4e032a7e8c3ab07c11f3622383eb01fe1f342304fcf895a16627e6c04b03453f2e28381c89f93179c30b4fc781721e743d64fc5827a05527e1c1e91d793f0608a83e29f7f1ddc36e4fbd82160f8a745c45d1d1618527ddc17f1f4105b60db816c9d3b198c74e433d867a0eac32884129f730aec15c84108deb06dc77386f504d53ede0db8ee68f7f110c0b98107020a05547b987be867b0eac20883e1067a14c27dac33d1f67052420a4fb1826201ec735812a8e9f14e434f86a30e521e6c3a74f77866a3ec2396cf770e593ec6324864d082a05d41ca46f58dea1b727d7c53b033e12ea79ec5191e793eb60408ed09f0b0e2c1c484b51f0a0cc27d5c6ad0da93ea609a82689eb7136c57dc67b0e052bde284839495e7132c1794ac1821204aa53bc1c7038614247ad4a2b8e861d8a0acc15915823a124a3c1b504fd05660ac8edb15e5056657b8afb128e28ac0ac8a769f4f39c47c04fa58176032a7d1cf7105893e8629c80bb0f893e7e28b8f829f3b1d043af84609f371d9c22f4f998d0e152a7cbc13d027e00b23a7c38b05fe1532353ce6f0d4d1cae3a7872a9f2b1e442a54f93827a055a38dc71b05891e3629d80b90e661ca435286e30f221e320acc66903063e2c795851902b2028c7c14f8b8a7602e43af87651da639bc3c7878d9dce3e2c0654689827617bc344469d8d3a1e327c8c5b30cb93e3e1928f8d8a7a0e222b4c5690cb9078e29e81e29f1707542a54f8989b63e1e33d86bc9f0b1c8c3594aed8756104c32883e082b32b0420c841d15da05627c1c0b90a761f127c0c0b901953dfe331845e9efb06d47734f7b89fe071239dc4530e751c5e38b87649ef306dc1354f778e860f5a21fc66d087d10f621e84629eeb01b40664ac1853e2b027a2c1431e893cc6798854a95832bec57b8283052a28ac5608f2f14ed3dce0578154887719b421d84649ee31b143854f6f80da0fd40678f6d9ce211827b5c0b9036e032c7738f699da61a7a7b3c5ef064a102a7b2ce6d04a13d8e05f838a9ec314643e244178bfa105a7afc3e705aa3d762d3810307ad3cde29c8f3683f317dc0a281f905013d6e0a584149eb3076c6474f57827617bc1354c939926076c6e14f558276102a7a9c10904a13d4619a84109e9f198c210851d1d3b3a7422f4f4d89860e427a5c14308293d2626782f29e8f179c2054f45866a10527a1ceb10a413d0619c80a09e7b198479e8f2a9e5f17a43d6853b036e1e4476986f31e5e078a0b6c5e90c2e05b43dd8ed303c53cfe3cd854c8a9f052c2fe84148a93153c31d85489e7b1d843b287770f1e185c320854a9e770b241c0443f887e119279cc7670dc13cde05d83889e6b39bc0664f338a720b541c54f319de21182797c16704d53cb622f8ef18ece1e6a3cec79d01993ba6394869e9dc314f40f24ed78f3a1532761c67f0e0d3b062f384089d733b8c30b4eb782f204ba757c45d1d3b185c745c7770ec139f67958e739ce20332576c14315d91f36342875e8f97060c0548e7308bd1f26029805502f91f1e34086b28f8b032c2a5879d8d4a1e72384c4a10e111efe056802c8f7b0b8c1f147b9817603323dbc0e70ade08020efc6d903bd1ece24a8e7c8d13106c344423f831208fa3d6c6611dc11eae24d8eae8f4b3b0c760479f86ba3bc225dc2a509751e660c38ee8858f0ab41634797855a3b5a0dec4f703791da601e8e9c8ebb061c75b4751807e3ae20f6c1911d1506360c681ec832b061c0ca41e3854a078a0ddc18b037506fe0c581be8383062c0e0433385620cca22fc44708bd0b6615782d885bf0abc16f41a38312068a0d0c1890341079615281e4865f0ac4197419b830e066a0cbc187032d06760c3819c83e306340f842c3855a0b0a37fc03f05810e9e15983a685b70abc16d42dd855e0b72170c2af05c10e8e15983a2874b0acc1d2440b8892102a1c4c44d07111a3637f868c81bb1bfc06e46e38dfe1b8a352c6ff0d4905c63b4817080a31da402847318ed21cc238cc7690ea11a8e3b486a28dfb1da438c40118dfa0042362c6fd0d891a7637e869c8d2b1bf434a46818eba1a023acc75d0eb11a6e3ae869a8e7b1d7439e478f8f321e5a397c7990e5d1c5e3cc87168dbf1e6436f455d8f6615723a1c7b30e851dde3df87bc8e9f1efc3a747278f7e1c9a37ac7bf0de91b663df86d88edb1f1c3b646858f8e1a123a6c7c70e991d063e387408e531f1c39446f38f8e1bca2d4c78f0b511dd63c787a48eaf1e3c3ab474b8f1e1d2a37dc78f0df51bbe3c786ee8eab1eac3aa471f8f561c7a37cc7ab0df1)) (q (ReplayFast.packedGroup 6 0x427e28c86610a9541d605d85390715072604a81c8a0af164c2ef503b8a722e3a80fc1831ff13e7633381811f3a3fd25f5c2fb1e4d2c965f58b25167f0efc6044b25964a10640bb8154964b2fac1de8bd1077e30145928b3f18012d8e20e89d6967f0efc60490bb089e114c0bb8451079a2ff42018b5d167e0d4c2108c1316c63fbe3158156964b42ec6048b251802100c5fe4b2585fe114c2288c01079a0b245924beb97d62e8a78cc45308a230662b183b697d72fac0d58bc897d72fac090811d17112fae0bd812917a20b4c269831d17ce2fac24b803f058a1c2c357864f089e114c32c89c3138a3c6407680d7183217847f74f1988a2114c01f82c50e161abc076856301a20eda76cc0d7204d3ac62b285989d2f00f483a4bf9895a13fc5e24bf7843a066a369c4ad0da618ac24385288753100c1d48eb097e700041624bed859202c235bc45308aa1ada5e8c45308aa2f2478b8bf09787114c22a8bc2979f110c0aa4bcb807a3a5a5e2c62b0a510b7601e82dc9783035c80f49eb974627ac10e8bec971b0edc1e249f380820c1482b49eb974612dc25a8bf70ba21964269864f0bc205ec229845108aa0484095881513d6035c06a8bcb1db22f5c78b8bc093d705ec09584b5096e2fdc090865909a6193c2f085d1089e27e422989eb07ce272422889f308d211bc22a8f0b17f20b244ea909f08362f145e78343077e2e345e880371e3240ea5e5c45308aa2f2c78b8bf2971b114c22a8b8c97db114c22a8beca00300cc0259000a06712bc0239032a177114422a836706852fae17f82fb17d540160e880aa89af143c26b4afb860a401457d82c28af7154c2bd50b995f60b125f6c4b7096a1ade5d58f1717650e8633b83a10d6d2f162298455096e12d45e28f1717d93db67b680cc97f3114c22a84b7096a2f0e5e18f1717c12fde2298455179a3c5c5fa4bd188a611545e88f1717f12f3e2298455096e12d45e78f1717ed42de27f8528a16b3bc42a550b384c63bba37cc4a50df11dbe2e987b10edd42c61b58342a15f0fdc5ac47518d5e1d42749ce93066142b6279835308060caa855c45308aa016418982eea1530d4475247ab83aa1eaa853d0850e150d262288455013e14241a450a58aca080284fc44f08a24294192909ea14b113c22a89dd07d2278280ec44f08a24072851c45308a21362341c0410d0542861ad8ea4a13f27bc1f489f2a13b165431941e3817e078a5a2c45308a22cfc20e8b449f771a6422f470387fa1d243814b8f8cd23cac34ccef10a9919f634c867c80e31c2c34a807120bd136615d8ed885bb08a40cd40718e0619ec38586950e021c3425a82dd009a13647dd8070971b2e3c78b8b8ca137114422a834189fa0d0284cc05905dd425e2fe814b04fd3d260318f4892d30c1424b906e92cf259c4b4473d8d5a1cf407883f1074d3ac604583551d6111c60ed8768875311c41d4509589860bc274bc1d71d2d424e74f83a90e6a1aa2848c22503ae0672847c4ff0a553a5e1118e96a11b15dc28b84d6a11714241a350899f0e0662197c08b09e60cba16ec4b50606013416e4ef989ea075477c5087896e3f32197c357065d421635780f09fe716ec7f946f980820672147c19d051e1be435f508381b6083c0f886c903393a5e74b819ca103129483ec04103351b2637286ba834341f435d819b08da11a40f786c9034141f636386e520f91a0e3418ea4a0ff047c039507d834211bc0f7507b8cee1aa283cc017004602c283bc01d016141d674b819a9d43154c7505047a08e1ea2839c5cd0af541261b69048a0e3076c0cc47ab89ea1eaa758c4030661147e758851ea0df174426d46e984c61ba2836c0ab0d3a3a3236ac6d50d3640ba835c123200541a60cd8f710585419e10f819aa0cb1c34831c7010589412e0e2904b0385418680886870975416e020905b0335417e0268072a0bb121c2cc505b8d7a19ec77d50598082415e7d1819aa0ab07f40fd8481003e06a2829cfa3033103964ea8b4101ca27324eac3cb13aa0fa41f889d0a0a312647c4875c92cf0fc41fb896692d325a448683eb12dd3ace7598198a09f113405f8170a09b133c03181a89d2b00f410e811d1d29412e23f801d0351412627e8ec4a08f1b140cd5045824601ca821c08b0d861a6c0555041896a0b6281fc05905e540f604784f7066140ee2e5857aa073039c2b78202a06f13f42934317862e40d602282d0a0670dcc16846e9800600140df86e903e13c6678c80f0a06315940fe502f811202aa816c307058940ae04a81c29d2b03c474a875ca0530c0c25a804d05bd409e01e80f11d2a066a77dc2fb096a3bea812c0411ded408e26182f2a04306c42f0501f824203c280ec9ab135326a420e89aea037067480cc57b202f1dd436050158aaa15ea809ce711fed404629d854a9feb0fc47fa500f854217a43b6500d80821a0c15f4cf1808200f467845698ada15a2805c5e90c2d065601e8194a01312c474750078b3e0fb42e94f8d817e3e323a2c35d1a1d1cbe3088f9b0f85102e3b3871908be0574205463b81761d143a0872f0ebe0e2c31d8ff6a00b0c1477d50038066128c10f900180e63acc0cd4e8982fa03847444fff8cd616342ee4e8b8cc63a2a7fec67108c93fee2f482689ff3198c20e845e88cf19c42334fa583063e927fbc18308c13fd607f859f07a9) (q (ReplayFast.packedGroup 6 0x5cc209470588461d543824cb5869a32d28c7c1cd1b4541a6252804120d1463601f804119b5324e649918ca2173d646df50b58cd242d48854f2d8cd23cb42a545478cd2151c22f4f59a31e073c7ac518f990607546994d2d83aa07746964c93992634d40ea8c86a31b370c66681cd1b011f1e02787c69f471be425280411f45462e24e84971b0d38a624c849f094a38a284ec29d213946262aa857c9f77154c2be406f809601ba765c6691f7531366268df9061237aa649c1cf192537be08e8cde871b0e347654db59ace36d40e58deea30f072c6ff4709807e1c227a1c1db1e8530a601e8c28a30b127c0cd4dab8cd21a626acca4f07ee2602652cca51b5607346ac5183836e078a8c0d10d09aa1a628bfc4d50a994036252900ca2fb0f8c4f3517ba2163bc67788548a2f312bc190517783023cc63348f30a2eb12dc8285173931a0fd452250e19fda0fdc8705171856e0ad418d516f81ce0f128b6c4ad1d6145ae210845ea2d3013c0d144298852118a8b3c2231a3d3c8672885cd1c992dae04081268cb7196c5b58f210351031e063845ea27f07cc89f827c85c3013c17051658086020a759ceb300e52e362168b8c875b195c1d686b0a2a73854727834f1c752a9e1f58aa6954b0fdc1f88aa492cf04644b34f87a2a6317238bcf87032d0c3e38b830ea2c7010401e8d0ea1f743ec8b2916313ed45961fb83f116c9458e1f489e8a2c3145c74e515f8aca07fa5b5c05f16d545761d783e0a2b7317471783031c9945666298b66958b2b2c563841d1589455e62e8e1505fa38ba8aacc5d1c2a0c247265153823a34628a8cfc113cd453e2558f76965711d48a749e79656279a63ad12918e922d68a9915122aa0fa445a5153a2a6239a8aac3f322a12a361f983e91519454e46b83e71175454646983ed116d453e23b854296d7194c32d864d16d54536049809102f909be071826f03f5452e28181c6a293026c0be4b6b899a06a2594cb2916d60f9c59c4b2987e60fa45945147810204c28a2cf0502ae01ec03a813d027e00b48a1c193045945060f38ebca27f05cc127513d8cbe0fdc210845c959f108420e8acea277140c0e251398a32146c56a43b188620ec289bc481090e150a867c27b219e09f289ac173050144ce17183dca26313e4294512f8886056a896c18f032609327bbc4bf09dd0eb617183ac8d6315047bb41258d6204921d8c3b1219120ae15d82b710823fcc415512b87c20f7408982f0a2530aec15b83dc90ab13b42f047f58fe21fd4248485390a621542484849908e21242484a59a252297c1f38a58a2530fcc1f68a549adf35bc17e8d648adf15bc1e24c758a620f8a3a2cd230e8a31d21d6c3ad07b9449e331842108b544960858fd0a247393470a82fb1c5d1cae7b3872b1ee51cb605f81030e59448619183768e5b0b542d3872ca23f050c2198414a23b10d47a5467d8cfa02aa88dc26d038944663338460a22f008c00f80c4a22b07cc7515113822a094a875ca5f04b228c26f0cde121d5444632686570bb543be14b829d04011cb6396838aa18743bc59983f916e134868618d769a2b343c68a82fb1a41430e8618d5ea21f167c1eb510d8cd21182885c66908b5442618483031ab9441e61b8d5f061235da882c4b520a1440e0208ea485c312f41705101822a094271bc01f01051bf637e879a9c4b389417d8e36a1ff02546224e3987ea3fda632cc651c520bf471c40c79ce2031a87ec3011c61439e87390e4a1e3038c87850fb96e227f41f58b6a92a7254c87d88f904ae23ea87dc25904b624d24a9c95302b209544864b099612096c12b89b296132c2412a89fca1f3361c61e83091acd43de0228082a1eb146428d8b1ca1e7052c14050f184de0802877c3f507ee2ce2876c66703020fdc23050eb9af608346a350e993120fa44c250e787ee0fc452a50e5931a297c1f58a588e2b1b3438a8eb4a1a7005486947178e2e1182871c031186543861f9897ea1bf28b428b8a1ea1bb0b541eb50db86060c247054f9d9f3a288a84ac0e1076d0c5618a805921291a3e34787969e1b3c3423050d98f621e522a3c7650f1e151a86bc0950161435683d80f2a1a7007404150d180b20bc20f8c55501aa07c2867c09b038d01be019806e95f7125c57d50838ab6420a3e6c1810f993dbe0bf8f6ea0e71254839500581124012854c03f215127ce24b89f29d43089c7504ff1883a3fc2830c53b20c1416e24b905a8c37198430d4f2f85123cba862c4bf218942ee0c190ba9f3b0fa47ce5071807241c25fbc03d17ed2f162568bc4a14300ec8544beb892e2faa238c18708e125a625b8968a09f00ec8504f8f854a413a7b9c0bf1f1d3d9e09d8f669e8b110c7b94c538222314a19dc43306751e7e2198f44855b0ab43cf41bd831606f23b4c1870ed11b6e33786da9f8316ec7e050cd897e130432e431789560c5a865c431075643260a18412a18f05cc0aa50c589f2129c24850bf80ba05f2629c1a504a10e1e05d838693ab314c4ea90bf060638624eac9d518a9314e86289d518a5431685f8e06a1870bec6b550c181aa3a5a6f0d0c1042208a46f050c19a3e084c67e50bf86120bf471849d598be0bec62c406f9d6601ba407c56904012036406880f092127362df89d516820fdc4e650bd8eaa1ce27bbc53f092110ae2158f7708c942ee05c8fd31e55) (ReplayFast.packedGroup 6 0x48cc4188db383563642418c2b5056e382425e80270056008400d88312466123423d84890906065c0d880810d761af471187f50d8e19ec6d9916899730d7465c5233856a0adc8ab923284fb07cc126824b0ca209f2919d17102623e1c40352319db622da430c21f20b11a3e29d886080e71a3c039522f8ca219242ee5169897a45a23f0c419083a1f82916c183019548ae0c18fd39fa6117a0b6c28902d948a60c18f2ca44f0ad415c83768c2f106430b522588623ee2911c5190a2e20f27f9c29f240122864508ff311a51f867dc87e0906b0ad441a5221869e38f28c0c5391e613d7e3b28e6f1f4937161f991809b4f0adc15d810b07bd35562d791288c770b547af83e70c7518e631c8e031b4e073c6aa46399b8a18e46c24dc5839607646e24fb982863ee27b4cfa51ed2078a90fc29b02ad487628b8f2ca43712b42955219821604aa90bc97907ea28722c8c5910bbd485626585bb207d0c3e33484d507e60c3a8aec4cb0b5e40fa19ec42d067913e627c84fb0cb9414e25290529c03087c10b8e009ab33564525505d88ee4172880c0e71d3538a610e90589acf16bc8ae4d658cae19342f0433f81820cfa2c5ce292202359c2498d648b0316042c58490a0a7010482952139afe17346c152118ce647f2907c4cb0b5e0bd2906c0d301e50cfe19f8394a3870da481b5059894a416288ccedb123d444e2d783e0a11b47948da504583064462791cf2301dd40a62dd91128dab1b5477c47138246417a1cfc04b20890ace02682b30e1a19dc1cf90288d73133c75181a88a13027c28481c68aef470c38944d7890211e4277400f879a12d415785cb0aa64234007800b05be1c4c386870f0eea1de435c84d70aed42362a984b509360f342e583a70e6e1cd433d87a12119482e2d88f529ddb3bb42cc5209877e055a903c08b06aa02aa902c36f062d3e462298f909d3b108474e50938ad2080a848c14707661042160c35105812f2e2519090819f035c5e5822308da424a064c0c902c2033a346c2a301fa1a3213ec17304f9480e1458f3c9de33bc47954fbf8a3217a40db86131f7e3b9a900c673055147fe3348f9aa293070c04c9148a3fb16c42f0480b87ea118234cc53b0cd21a648d748098cd23e2c8d741ef9016202401640db81b607ba8fdc499032d325627184e90921322664481cb192947e67f48a630a3a2dda293c48b08fa149a8fbc4d51cad47d623f847709dd47ce0fa824aa3e33e5c0a9451f893e147c838472d8a7a1cb23e3c4f50a411a7634e902e831306243e351ef88a6115418882eca08f128c8238fbaa3db129c29451eb808200fc66a51e9895e40da8f3c0b90d4d3c0614b8f00a3cb163c2c1849085db130c17651dd82924772761c0431d85476e8ed91d50829478e38682d8a3c312b42934771832a00f406a8770a3bf0cd41bb51d5857212b48ea51b18c9a192c8d851dd828e00b27beced31ef90f961c883930cae05e41f244178296105a8edc5f50bf212428ecd1a12379413e250904e800711342248002a3af13ec27e840ea3ab13f424851c5889a112404784f70665422e8e2908b0845474e04b8ea68e230b8c18d42c386da025c05840038e221c3438f8701065a000c16151c1889a11248e051d1845203ba8e7c5530892112c1d144238892111c2114ec3812e00b2163c4490896154c76182c6884718242114ec39d860e8a8e6c3fd009a1d1c38682daa397112c223811f07fa442439a8746a3931d2c38951c78122025c1ca51c5889a1124279832aa08311342259040a3871d2c1fe51c181160cb273dce7b221142f688490bd08494426224844b01ae0e92845ce830ea539a602682da9b67096426d4a2b9d0202340df81350ced07be2ad81ee866313cc19843d7a21a28ac1eb4d6f8b621972620c09f2115006600c8025016130ee73481a8986b36b46d98303188130ce61991091add30ce61d8c3305f630d28dfc5b707c53f2e13a8fcaa03715a40fe456b8946406a2b3c56b0ace19722afc5610abe1972770c0bf1dc146f625384ee8b5716b42d58490a377190430941c989fe07228dcc673233946de29c854aa36b16bc2ec51b38b5e46c617187bd02f20e5a887c0ff07e2443a8d7c6691fed46b63328ff70ec61d943d8878f0ba6190c2a651ab85323f928d4c0af02b5469e265865ca1b343342774c19879230641e0500789aa14ec86c9006a34b14ec0f2868722ff19948bf510b89aa442a41ac2bb078120c641888350059468e2b28202a34311d423f8528a217442c2a64d5783a6355a86cd0d90a990176179805d0729467e27d8528a33b0a6c154519b9d461edc74d51818cca46028ccc29f1d09465e0d581269db3111431bc5950c6d2c965928c0c81eb129476c40ef81ea0014077518b82ce0e2288ec0d701aa3742885d0d90ba540b6018902c9d43126c7505101894a462a7b1c53d1ec543a6019875ca0e3127c83843b18bea0ec2873c5f1223943962dd9100867717e419d4071860601c21d0c2b307413a2615b8e888e7b035c39e433d9f720cf26d5cdab221934b687290e721d104960c08124994b31ec6524c7f9eb2442c66181cd1af131ee63d8c7e991b07347d14c7b83ba074c0ec8c7a98ff34b463f81cf191934b60ed8d2c9c6338c470382ff1c3138c617c83051c61465665e8e3b06a238522a1c4bf0a85464e77e8378a323)))) (q (q (ReplayFast.packedGroup 6 0x20d2160c81f054a14ec27b877285733c2402882c111e6199c15c85471fee1fb22a3c7651cde0a6c90f919d02b605d46ad80a3119e3e943f642b980a211ec0138489056a0ae422186cb246614bc7538cac89ef167c2d0882a858315c4028847b004e12241608443246620c429781c71b210b0627b82c11f7210743318867243e050445487e105123efc46f44f78cc601442a3845b1f72198c3b08777243e050427b8519082e185414488ae8c33050490f45479f72198c028848d08f6009c244848300361fd442281810bce1174745876105061ddc0ad86110a1a489c05842c19f72107442240f5a1de3a12028c835087203d416088b500a2054490043cfa3fe1e6a07ac43901ea0b0615a82b70636110c02880271d4d03d607a8da71aaa0b0440340bd89da177a028c0bd00a20f3c1a5847b0912111429744f78c22105e2f485e711510fe6152886883df14ec4344051888610e405e844b00a2079c0158021004e006c46183e907d6231c0f78f151136169c1fc86010d950fe646288c31192198c0f38f1511360a8c20c868f086223042f3876d1e121eec2b892230c210f3e15a82b705760fe41e7841706ae151c65543f9856e0aec1fc84f706a233241e68cb28a8f0f346534417856a0adc15c82bb0c310f3e1ae834f079d0fe615a82b7057638841e68e0a879f0adc15c82bb19620f3465b42c1916e0fdc45d42ab8a72151a05ec0bd056e0aec1ef8d55091a11ec15a8445058205cc14d815281eb355407a83f507f2239a07acda71aaa20441f98814817b123423d8489090602f446b843911a622d41fb9147101902f607a8051017a111446c8283091a11ec2448483055620340c08443086222fc46888410a3a3fc2155c2b505760aac20b887c8557079c78a889f03d20aaa05ec4392402234c246847b0912120c3ff4051891a11ec244848300a202f41e7843911a648043ffc8d707ee19e440646cb8886111446443cf80a210e41e784430d96480446343cf80a210e41e784450d961ffc1f588270cf22052413c05124011ffe246847b0912120c47388eb0fa2221414588488fa3164c78446cb87e20fa4408867982a619de0b9812a89ef0adc15c82bb1c860f3471544178b260f121e7c3cf082e0d4427b46199c1e0f3470244f7856a0adc15d8ded079a37a220bc2b7057632741e68ca0879f0adc15c82bb1be20f346f940bd80a244a432582a880a30ad415d8051040a02f46aa839d0c5a0f121cec48d08f60ad415d82c18b320f1209bc5b10bb903d621c88d2817b02f4028820505061064246847b0912120c21c8431088a3c242b8813701ea236440688d311a2198c56085e7113e18543dd86f31f860aae14a88a6826f1234015813681eb0aac10e82b7057635241e68d42817b0144102848d005611ec24484831e1218b42cc80f507d6119c22188eb11860a54424852f0402147405e42ab856e0aec67f83cd19f503d60288205091a00ac07a8137852a080207ac051056a03d46a0821d19f103d6028828308ce110c21888d3117e23440c0844511b203d4636821d18f903d61ae8ff081e313b48fe40bd9a96087468240519e121234015847b0ae218b464b85990d9607fc100826d112a0aec15c84171102179c1308d5510fa1f44141841905560adc09b83cd079e0e7407880f5190233646b48d3100760484045867909ee2f043ff86190d5204c490587c31d0219dc033819f00a202f40e040f59aaa21f41e682b7058231c409080f48583355443e82b715821ffc1f583ef110a3e8c21b81cd03b614b46dc40f1856a0adc15c8ca71aba36b47028d0b024200e40e680f11f563bba09bc2bb0572105c4408283056a04dc6d88cab1ac207344134137912a179c20c82b9057635144468ef319221f0c6428d7119ba1c64090803b0582102438581372109324623d848905763e8c64c8c910a52073c6644d45856e0aec17c8e2c993311ec24482bb1f4607340ed85291b81325e11586cb856a0aec6cb8c99079a1b2c6a08c9719f200e488e8bc10d521aac39a86c1074e11b45fb46cb9b2e32648f582f90d96416466a46cb85f20ae406b8d9918fa35145e086cb0581366617c84a502423c2a64cc2b5056e0ae46ea8dcd1a8633ec64c91eb094a42a43658bc09b2f0ad415b82bb1ba235246eb8cff05f238a26c8cea719251b9e6dd81cd19791b260ed8d5281b7036c105820919bd036e37392331b22036c0d586c881b736443739233056e06c406d86bb0ef242046b68efb1afd036e15b82bb0d8e1b948b480db1c693646919823b035636440d88d988d930aec6948d97094a036c364907c8dcf48cc15a86e7047636ca373c2b50576387c15b8e092466036c3738e7722d236ca850c5b10499416e11d90a101b5364e35d823b0d8e45a26c8c2b5056e34a46c8905b1b2542863738e7722d13d7e7418701214109e60a082789c8b3d7c8d74831906232e415a82b7224532e60d89232907b004439283328d0712943414831907a20c47258fb9091a11ec2448483108a3b6c20d8848906320c44138d73056a32e41118e11a0a6343a65cccb902a237d265cc83d056a0ae48ca4cad9c8a32e47088357195920f691c883ca477119c2cc5239856a0aec91bc443078120c641882051f4635ca91ac2b5056e0c6265cc34f197120c615a8d6324660ad441884990362388a418c2b5040a) (q (ReplayFast.packedGroup 6 0x19a4223804f0e661a9406680cb00961f3c45b404f846a02e429d818310ea22d437081e51dce143c28985190cd2111c15281851e6e41d4158808f009e167418188b71f4a42ec34f841d0c0a1db47c285a50b46137a2cec2350dc23b9c79b808f056241d405c853b03ca12dc2878513030621d43348447054a06143ff887d05fe1074302903d1f0a1dcc38e859d0ef522de37b823f050608d41528185005e1b5481785e90d2e1dcc51581b8916b143c28c81830ece1a8c3988ff9019a032c0178f3701163a4a455c8b50a7a3b6c3eec23f046a23a414a88ab108d1b7e11f8235052a1f743ea40fd81fa03fc26f4695836e226a0f1cf8d1ec6078c7708301207a1c9438e86950e1e417c1f58eb48a7b3b6c3f18235119614f422688e3047e0a9445a88ef0cc60a5442688ad0bd206dc0f186e10dbe1d9c39886471fee407c7b1859b07a223741698fe711a922d614f823e916306dc45648af847e08d414a829f11521fac3eecf2f0fb922a611f829f052a08d44548183087a23a4455cf2f115522a611a8f811ed61a8c459879b0f59229e03090be9143108476f489f8cde427244dcd9d041234ca44ac29f028610d40ab488d8742418a442c0c300592206218814302ad21f60c18e7c8b670f747e085b303fd21e633085171f9121de10b819690eb108490e479d82fe01b438ac79d22fd137e38a916889bb137c23484dc90e300c483f4581898e469a1dac3b50aca03a200dc01b0b0121b600d908c90d7006c64a486980364792433c01b23b5219600d8ec290c7006c8ee485f803647c242ec01b1f2d16ae00d85aa90b7006c7b243ad80360eb242cc01b22b1214600d91448d63006c358484980364312422c01b16cd210600d8fe09073006c7ef47bf80361efa41ac01b1f6120c600d8e6c9057006c7354531803614c2016c01b0059124600d84908d1f107c29c85170cc2179c34787c30c21209e1438fc286830da41a0481f88863cea40dc5bf21c1205e3308f9e9017060440546b980c61ae240ac49920cd204e01c8bca902312645fb480d821a47ca404c36523d114fe04a8fca867f14fc19f465b971a0f22063c183018d1326264865a900f08d443d81b710451bd609d86f4900b11140ad423fa33208fa3fec0a90a361f12015c66900551fe629d86691f323b9a135c89704f622c20dcc269037209aa374c143086205522adc55b0dd2420a13dc193031e428211fc193045a08fc3fc827b11111fe6247819308fa34fc3fad2010b3109ee11a819303220aa4324827b10f63cbc411423fa402123c0c9847d2286166469f8890837306e411f47e98b1a177a3efc6690a723b5c7d247d199c6082c6a5437f85920dfa3e0c4d30365184e23e848b032200642958c7f108d0e2e00c838a897b351c1058cda8913123c23e923a871711f424581910a5631fc41c4279a31e327a11ac2350912216a11ac193031e40a443290a1049a092c2cd865702f212f4438838b046a09e442e85e90cbe21ac309848d1035184e30987f9089609e442e82a10f821eec3a1876d221e14e4169839710c5184e0c9818f09123c4442d44898912120c42c448d8cc2146430944898912480413c885d03d208d40c9848b103621ac2468d4d178a1f446a5448d90d611f4245821d0fbe12348cc85288fbf206c3e8c519097b466443b448d83263412244c8710906095c42c448383260a6c116438b8506064c1c5822d10b10e2e13c885d050a206a11ac23510b2466443b857510e209e442e819308fa122c0c790a110b607a440d886b0a52146410f8d4a846b15c40c9829b046909e60c9819104f10b56325829305510aee16a87290e820e2c32190dc856f0a5484b4133853e04ca15ac4b70932136a06dd157056a036c17c8c58831312f40c442b598aa036e18083071c0d01460bc812a8057060c7c14027838e324a00dc2bb0036009c2df8051091a00ac15a82b70fa248cc06d81ab0362482c0ff8dd31bc60bec6ec447b81660e6200dc01b091a11ec24484830fea006c40987fd0fd220147979199102d0aee15d805110621f7c42f88b907f248c200dc807036248d400d4807a2e2006a3f6c53b0fd91ffe05d8f6c8ddb1bb435e4021861236da00dc0210232014400d47ed833e07923f4c0270ce61f5a3f2c1ad23f91f862d8825088bb198c22e47d7852a0aa2039c03500e51b2e26a86988a8f060c82280a91f4d13de0bc839885770adc15a831900a232e2013c027056a0aec22283c088730a5c74244178cca401a13cc29504f10fe60c18808873b060489e42c19fca0ae632482a883df060c7394027873a0ad415d802708720f02013c3f90572451c0f7802709121b2c14d82a909ee19240e392252356105c331844700a23fdc3af87650ece1bcc3c782c10a8e21b445788df02760a247bc454780a2202428c88750a8e1522160c48d08f61224241885305822142365c18309ef01443f487df0fc21f943eb84d50a3245ea1fcc1ef07f2060c3f643f98572451c45e88f303de21e4478853b1b8907be473883511d6489446d83f90cbe110c46181ef11c90ae615c84f70d96489446d46cb857213dc47282b909ee239c1fc88eb0cbe20d422181ef11850fe615b82bb0b3e168445041ef8bce112428b81ef07f21db43c8901110d11a3e3988719064a462c7a3454790da135442f401b8036020c91944f78872) (ReplayFast.packedGroup 6 0x122620c83c321462e8c8608bda8427128c109918889070fcc1f48b2c8857440c7b89080880f0fac1fa8b2c880b2e2408e8ba687a742042528f7122050d0e05d85391ec10b7e01e905085ab05ec095417796c6273a099c41902ee05545d182df0832113c099840705aa2d2c60942d588320b7c0998407214610ac1a1845105aa106416f8133080e0f4c5a2844f16a60f9c1f5840502f62c745b589d6885710ac20c8177243d10ae16a844f08a2109e0458ad4880f1954327863120f23c621a1cbdd04222eea099c13308a211541a18bfc82670b7c60082d508a2100c5a38a4902662d24202c519182504ce20c865502650f4e524841d14a10b7e20c86550c9e14b416f838b853e18ca16fc52d083205dc7f742d585aa0b7c198d1990a590ca6349887085ab426c16a4327809601345e84013802641da16fcc1306a62ff216ac45108aa0d0c609835f17250ae67b3874d0ebe449a159c2d5057244fa13dc6631de61f0c3b3845a84d7148c29285aa84a7094c4f083e913b1094e1f590ae846b16cc08783de81172b3c568841f15d1013e35d918480330064045823f09060a7c44840198032022c24187d880330064045804f047e0a0c11a829b052a2224411887b100e146437a87f910fe10ac441423d82ea0552106cf9b0ded006630085270032022c11f819118fe0a6c41141df8a3a060c74e41858cc2145c80841698d2e40ba045c253030a013c11f8283046a123c0c9847d0916063c2428191011608e4850824d049623b43288173050209ac42986f503be23843cf80188117094c045823503260644159823d02d2213410688a2847b08d4247819308fa122c2428191114a214c106c1e9036e0b7c10f8d2a82d3022c0b484d30bbd05a61598185047e05a414f823c83bf0614045823f050608d40db820d1dce0b7c28686dd043e077a11ec47d091614a413d885682d308d429d8661047a1e447698ee7036e20a40f48168847b1984763823482d317a411f8283046a3b4c37984bb04d208f40b4900e85670acc11f829510590c0e2d785dc856708fc23e848b054e1f5c14f88ad0a5209ee10680a3115e0062106c193032209ec10f820d18fa34ac0ea8d4a84f7022c16f827b039a07546c5427b8116064c1818c9a84a708fc11a81930322095c12d82a7056609ec2ba821f041a34ac0db825284f7095c12d82b3011608d416f81b70652228c193825704b620040c781b304f6020426a88988653064c0c78191049a3c441258651226a200a193c08b05be096c12b823f046a064c245818f056606dc19391ed052e225c7888802864f095c12d82b301160b7c0c983031a9a073c6f343038116082c1048ce485bf064c0c88d9f041234f2159c193031e20a478887f084f7064c6f282091b11094e11f87d7053e22ca0c2c1850fce094c12d87d284a7064c0c78f1104ae1f6a121c1b10261061613d87db0116177c0d8813104aa1f4a045c205047e123c23e808b053e1662045c58d011503de33b815481170614045827b091608fc5e2823503260644339889b0486028c3eb825301ee0acc458884c856708d405c922d0d3e3b4c223853b0cd222a425d882910ae20b411e900e84a71f744714243809e08d40c88c7f105221343ea884710ae02e412a87f104860df419a81311086019c20e887c8487106443e81e380ce04c20c2c08b091608fc5e28235032216341c580190c2631fc42687d510ae14ec0c1887481ef1f8c36f87ea811f02e443e408b8ce21194102823f0c5a1222027c2350a7a22ac027808f0116060c05c86690a761ccc394878d0dc61a943af87911dce0334065845f20221534017835f09ea124c34e8520811714f4027808f03c622ac0c182350cd2111c29d8f3720ea022c7b9833101ee3cb47988405080e094a07bc23507a60c9c19482b10172061407b8f2b10fa42ec81d875f005e013424984b50e9a148475587830bd628ac159840881ef08d41e98183080a101c07b8fa5060639bc3b2910c81ef0ac40c18235017219a4223853b047e0a0c15280f70d3244343ff84930ebe00bc0268ed30de61db436a81b903c903de1698669088e08d429d82a50326063c16f854d1d0e1e6c3c8859b07a23e3c76980f70486079216fc493096a0bfc74687830f161e14386869b0cf640bc26d800107d20b7a1e9c329030602e4334853b1dce3da43708ed30ece1a8c3c8845f019a40442a6802f092641b2198c8ab011e060c29e8669088e08d40c883f91f16117c20284070606028c7ac825385a608d429d82a50326063c830854b1f2a1e6c2cd83d11f1e03dc121c24304a60f8c44e4303830608d405c8669088e14ec1528fa50d4e1a7c3a783d31da61db40f2824309bd022e047853d009e078c79b88ab030608d4334853b01161b843cd8ee7202215342498331207a0c0c3908f8b0eae109c22f433186a60d5c85d43038f8e39e481e41e383c608fa045c235047e022c0f1c29f1199022e0c180b90d46032c334876708be3cdc0458355084e1d4c7418331207a1fe2047c04f047e0a7c3f5404f8a7a1b7c45581830a7a19a411a804f1f0602e429d854b0f361a8c066802f0f223b4c39880a3047e0a0c7f88f3110ea180423e848b032214a463f823503c620fa027c519046a14ec0c18875017219a441f88b51e7e08d405c853b030621d445a86e103ca3b9c28785130a32))) (q (ReplayFast.packedGroup 6 0x1f1e63290db18ae0bec62d4021986a1f1c0108c428f8f0bec17e8c488d9f1b3c764478d82460474691478b984e04846274785823a34223c1cc47023a33d23bdc17502ad1d460a7817c8e9f1b8466d4733843a409a354c6a91bf91c4e023837301611b7e1c180b0821b42940fe810d0dbd1c26415812a8dff0efc11b46e39f7a1972370c21d044235ea36fc7e104a2130427742dd89460b7236ec53107bd1b462a990188d6f47241fd46ab8b5e44aa099c86902651aa61148d06862b0c540ff43a99af235d43078d5081e7035c01b83a90d5203ca352c7b70a9e136234ec1d90d2f075c6664691843a082467e465d94b2291451f83e9148119661ed8af28cab0484686464f9c62448a319c593046d0ace14982b28c633c1c27f837a8c5b09b43db45eb894a440a02fc05f00b605f22edc4951ce917662508f26852f17cc14b86328b67026c0be45818b62176a2b4c141052a054a2b3c55b148628f428b8a468abf08a47d1455ba1ea2c6428e8b3a8a4f128c10890150f521b145fb450f90ba05f227cc5af0bc1133626681230242308a266cdef1871065e24f8196801f003c4534455801e1602229c00f2035114600784f8889f003c8a443ff801e424a1e6c00f101d0e9e00790d88707003c8a64371801e159a1a4c00f0abd0d060078c3a864f003c6b74325801e433218ac00f0ad10bc60078e8881c3003c07042d5801e1f22162c00f09990aae0078e9084a7003c32e417d801e05f20bdc00f0ace4252099c5ab0bb904be00788a705e104a6007818f0c3a189429184cd0921031e24b82c4801f301409480c7079a300409480c7001e0be41ff813318120eec8518c1717b62e8c2aa85eb07e21c22094c129181a003c1828bb70c62003a094c12908aa0c545f840c7801e0be409780c717fa0d242d9800f07fe2edc5c98c8d17a904be1ff864f08a6196422a8ad7163e1674094808104a5031e0998c09089e114c1c180c7025e0b5422180e4825f0e0c063800f05f20ffc0998c0908a604bc2218acc825f04a432786590b2617640d7800f182e2f242508eb51d5a0afa063c00f02f6114c2288351069e0c940638b61025e04ac4f2412f88a611442278b5d07fe2b84099864f0cb206042c985d909a60aac5af40c788a611442278b5d0252019c0998667018e2592007c1290266302432784530cb2114422a812f17ce42ac007834106de48141dc8c0d0bb2305c5f88bfd180a30042e583cd16862d841928b5884a7113c229845504a62d5a007cbe7001e3014193862d18010c9e0978be7182e154c0998c0906e22e4c09490ab17e20f345d180d7006e156c1d3400f97ce04a4855812f0c9e114c32c8317181a17646028c1717e2304c1938c0105fe172c24a83cd001e2d0a193c62d17cd094e229845504a504be2878be6825304cc60483270252149c5bf4129864e2e240978129171504be5db8041064e2e2409783ff026630241dd8b871dee1c2c3578bc116f1149e1df8327171204bc34b8b8a825f0bdc193817b0c9e113c2298659025e2e244f385270bc10c9e3488c050246195460b8bb7064e400a348cc05026630241dd8bb700660ffc32a83bf20b20ffc5f4869d173a1a443558bc08d3b0e7c3898bc28b6704cc604845108aa42c2293c2f70a4d04a65bd857102521a5c5bf80411dee1c2c5bc83c507361d442d9469796f60ffc0998c0907722de45c3803d0aa6035c2ad83a7079a2e048f786968ab70ffc39f86af1d3d04a60bd864f089e114c32c82f70252279c2ec85278a4e156c5c04697981a27ac2e590508ce30fa40ac465585ee0c2c1808c0d0a4e2fc2318c3ff20b118b609983b9181117ae25085ea8b67114c2288b7d09b22e1a287c133167d122636882c4880b242448283e912190ffe28783ff164a12a40998c09077608140bd845308aa1014095862d09123c5c0d78631174e2e945ca8b9f16f208241e68123060216cc5cc463187fe2c9424481af02663024202862d02f604ac25483bb040a114c10e820b17762ee435b8b7b175a04841e683010b673ac427689c289132e5c10e8baa87ff122432c817b033e094420281331812143c31683bb040a2eec5dc8b950242082c5d6856503fe007c1df8bb10c6212a42d98eb1176616fc1ff4631972a143c0998c09040a1014316865904162eb41df8bb1007e2eec3278c0d0bc227ac2e8916d15f647e45de450f8a1e2efc1108b948a1f087410f8ba887ff0be428791c907fd04ce0998ba302423012099c133174630345db821d1022184e36186058d5a03ba2f5c2151e39168e184905887533a0c39a83a8880b101410e8217173510165ca8219175d04ce2d18133080a0b2417b834b0832114c2288c190782034400f90a30b662f845cf8bd7041616945fa45b388a611542c345a5824200fc85386fe8b470b4c0998405059206c418d458789860bd2202c4050b0e048409181b116f1161e2028bb7089e1964229817b0256279c7ff864f0bba164c80e8489843a2e8a202c17b0c9e04ac5d38489177608740d88405233a4072244cbbb0cb22e9c0bd81ad179a149c5fa82510c9e00f410e84890b0e165415482970c5607f460e8bdd1b264612244cc1f094612222cec5930bb910ae252821d0855156e1808b848a7b098c2ad452788a611541764521807e3c8a272c4e50921143e1e68eb4891f2894513841d1459) (q (ReplayFast.packedGroup 6 0x320c69981d11aa1176e2e685da93eb106c4fa407d80fa01de03b802c96cf3c842e785d11cb12d8e3c6827e905b20b470c4ad1835a4392566c5390a762652172c2e50a820e42179cad107d22b32137c3950726150417941fd83fa09bc3ee4b618d620e525afd0f102a900de5af8037007a320a5afccdb007231ca2b7d16f0add2c9600b8e3695cb22141cb48d591aa35ca3f5c02d110a1faa553cb251ae507de0fb88de954b131c81f49978d5e03ba429c853154a265c4cf4aa590a62a94553461d87d22b921d3c61d0c4a0e9a5acc6411e59265e1f483f7132d2d5e7088cde96a700d401f8c22969b3d2474d904c969305d40a94b47a2aa2d1c182830b18a92d1e70c830718bd2d1675d83c0968314ec3b94b3f8c1a411a313c6270cc619a45bb488581822212596d0170af12c968298e1492cb172c2bc48d791ae1eda298c96507fd134632684d08143028429842b98c960ae2591c08b15e91aa60a184108a0b0a948f342b98ca2195c15c42258d5208946bd822719b50d16282834492f725ec12a825b14692c7e149920096372d341f68b40962f199c7868b158cce174a2bec51d0af916ce04c85b29057073c67947c7815e02b441540218f8e00840e78c3281870e5446980c305e52bee03681831ce6202a45ac50906f122a645a88a888bb060c22e497b92f6263412b897895e7108439748bf82f222fa376c9fb07e62802176c1792225017602e82ec84bf097c376819a8cdb19b4296406180c20e62570c2a70fe2094a56bc7851d0916d605c8e7284a316d41284acf849a01841254a499ae6393c0e78dba914f292445381d9039e3692524ca491b011b9e3738d729537110c1e44a978b6a0932124c2a70fe2412c89d8dcb04a60924139457f92ca080a2bcc57f08da15e252ccecd20e9294604a914a879f0f3c2a44a499a6a074c6a949a787ce0fd44d34a45851614642468ee30a9128ae29d8f3091df23bc460421b9c02354c10d8d8291e73aec1e148e995a22b4c43e893a91a71ac41c846c99a1e358c1088dd28d3b121c47446978d2e1b2434e4225844a459a354c6a91aa122b64698a2b11e51b260ee86c8915722b445581db03ba354251fc4a31ccd22be63d88ae94570d6c65a41f985ca0cdc2484145828a07e24f5c14d02f9201e32b880693cb00fc79248e391c614b24ecc6512195273e25684510c3a14a24e1c94311f20fac49f49a589323e240cc4985a2be259607180df02f91f4e2c691e0869344dc1a445018a021f4a479cca906aa383215ac2b509324222478ca9707d62a6a477c673060523b631488008cb70104476463188fe11dc24386308adf15bc32d48b9807622e2476c039007a31ba475c53b22ed23a623c852891cf47541bc40f39a3232f471d8e4b01e6391a472c6b1072d238e256862508a214aa094c5250251217e11f885e91c344e486f4879806e48322b6c41f10f107f62b681fc8c4f199431342978cde0a5a087c10f1acd237e03f807911bb0064016483d856220f246dc18b14550b0614a82c08dab075436a40cf807a033a28fc1db0a3d2116896884485bf12dc16f46cf86961b3a46cced51c9d235e84b84d891ab0f4c70a48d39c7a32fc1a88e1691a3092c12881930b69216e896885a919f006c2ee48cd94f62ab412b8a7291970ed47e748c98a620f82070c3c101c23062397c6630e5d0ae615c8252918f25fc522825b143907f613881fc9187289c0ac8f9d12f1230646088c31312230c1f78a54918b439451848c391820f9c1fa8984918325fc52083eb147d206e40d91731fd919c651386711445115622a87e290c7218c20848bf82e6028441848bd8cc63aba45dcdbd039a35d245bcb15116e2c6a45cc03f18cd21660878858916f0fa458b48b39166076445981cf1b5122a661e88a91895227644e81cf03b2368a45ac8b5185e074c61848b5839e076461f48b39aae34e2458c22b1d6122be6528c8903a2075c69d48ad998635e40eb8dfa8d3b321c34e8ca29157320c0ec8c9e9153072c62848a7a30e370a452cdbf039637ea451c2c901c9227669981d31aa10ba6174802c913736bc6af81cf1c35226662281cf186d0abe28381c483130abc0c446979bfe1a5c6c0489782b226941fb8ad0912312c416848898386045c2274883821616f2395cb1115262cc43958b228e9f1d3c370c6e1043e347a43fc1210246309243dc6671e1e3fda438c3370a1521661d783de878b0b241e24857894e14aa429c99b154a2ab2426c9fd0c4f199c32f8b728c47129c8de91a10c4e188c1d348478cae19342ee45fb8b7621622fbc5f70bf621aa421d1011d4520fe26191be900f1944403427384e6113a416c5cd1c3920a67128e5e904718ac256880f88a214a23f8c5070fe1201e28585b4878f40e41e345fd8bfa43ca401c095052a070a400c4ad20ba14a208bc01d022d1ffe20885fe8fe309d40e247eb86720e523f3c64b10b1160633985808fc7003c17947dd858a0d023edc499204d0c9e3358326846b3aec11a47d981d200b23c6c4fb0bee124215ccf910b6e1242140c421057107e60fc82810bf612422dcc78d185a048463145b58b7216d4248440592ce10123eac04717d91f4e28282528f9f3f5c3af4125824a202a3e4c77520e51e2e164852c822f008c08b427384e605f23c2c6230c4e094a32cc78b02461e12030c0610cb1) (ReplayFast.packedGroup 6 0x74e67181d319a521e643c8db4914b0ae4464440d881a310243cc87903b22dfa43ccd2f03a6353a415c8a51af1085668e882b19b500c610a8cdb006230da41cd13b15c11cfe84f85190cc23ae2030c509089e0abc89d806104a51cf640d85af11811aa61fa88ea83cb14ec0f245798b7e15e2341c4b505fe136a2bec49b0d0611c2107c49f041d0d5e71f834f06ae35dc24f86a90afa32bc1dc83bf199631dc6638ccf0d060b72364c22b214915f671f834f1c32393435483bf1cb235dc24f83b91a36392401e86830bc615f2354ce3f06a6394a352c2350d4915f60a88df88aa708a424d85531d321cfc39a86c50f4215f43b446838d821dd4361803d0452154c39e857a8a87129c8bc43cb893e0f2a1edc17507b5140e2818542875f005c1d7458f972629da2a0c045176d018632b806081871ac4061410d8952043202ec4c300b914be0a1843109d700643cf83350ca61aa484884e7073200647a282f1015a2f3a273cf451109139634186c8899f13ac27244a58cca198459e44858bbe2df21c8c9e711a90c3e0e4919282db19840b642eb917632fa172c58f09ce177a10ac033007a30aa069c0d320f621e2060cd19177a35ca041c0830a820e4426184cf0365020e2a0839105d60b9404183950182121410a916500861c22128c2511aee125c6af42518932129470c42158a820e441758395018205d4265848508fe11d40a98785107214ba041c541072a05e41c882eb05ca2f5c2a0839502f204ac17284750a820e4417583950182020c81a8ec9099e130c23f8179090a094410a8067016612045928467047a106482b81ff097a23a210ac2151db615041ca80c102f20e4417582e508fe11d41878ad701062f5e095916497ab404c9164083890a020c1bd4ad78a820e44265847f08ea2b5c2944083808a020a187c06705a640d4753852b1d9231fc48c8a4f147a292c5268183061d020e41a808296931dec1ba8b4897a3110c3bd42158a8211fc2848214979b12b4294450b9dea359428542c380860b0a1e5c35703b60f2a4fad16500a601543a841d183a234b20bbc177084227d25e5c307093a01ca396c30b08de11b483745ed8bda07ac7d443a7895a0e9a371c12b02621b8c33c413d8e5a287203ec01902a63fac03e8eea80ef00640ab815b1dd6024c09e804300ed1b8e00c80430f8e435a2acc3910dc60e4a1edc17304e5052e1ed82528293052c0a48558976713f45d94bc980720ad20c4c159144e0624511416d8a7614640b645b3822e16ca09bc673026d1b7e0bc86df00863ada5e1c64f21a22d1a5dfc2b907b92ef61118df48d731ae47a445a5841603542d24bbb860e41625dcc4a30066419a5dbc0590626020a5d9c4af06ca14aa5ccd21504992e5e4898b5f91ea095448a462f8c5e0dbc2964521823e0c1c29048c386ce3a3a3e6cf391dcd19be63a82e9875e0ba22acc02d034a080a278c53b1b5510d60258b9687af2d7c0ad43cb8072410c5cc438b886a17c4337838a831328a42df8979140614ec15280ff0b3e0f2c1fb81810cce115c22390ed11860f5c3af87651da61db4737878f1226156429d82a50302404405c86991dce033491681e509e21f34249808900d603640c4406182f201825d8c5390a762a8a5d7c5d10b9e36225d6c76502d63cd2133c2671dcd1e7605c853b0f392eae1698fc0857702ec3dc82bb0d3d2ea61f49044974f13f490d4ba598d631e40e78c66919f19ac1358523119d25ee102897a974743ac4c4404f8d8e013a5cfce1b1c1a0d4c70b4b9d86b248825c2d023170921b6273886c973701d47754b99807206625cbc0331d65085678d839483e308540f84b9588820a5a074c17501d12d8e3338b629727141c0e34b638cd2298a37ed1a1216e2d8a263c3b706f90e36263838c861b13548bf86fd06192e3650e897914460fbc3964b55a3f22d5428c8b50971704140954b89893e3d0c8384063831e018c0164b63847e2d8a5c3c223204d28865a3902301b5187630e8158939f194432489ce8e5b28845118a190e5a280a5c2cf49036528fe51f8d870936362251fc499092a124c6c5420f89ea083a0cdc19b230a28fa5b2cb3316ca0fb45b840e982f203a444248af8a1222ba1dbc50918fd05ee0bd9117076d0bce17981589703198c2304b7f839e3682591cd2506ba31da48dcced06ba31a21d7c023075e232211acfc1046920166418cc5045231ca05fc0b9017e246a062c09101891a4657383eb15e912f634884bc8fb32dfc0ac408b81162c8a162c2c50351197e2d8880489a3192c26846118cbe1842213c85d0fb1022e213808b08362bba5bfc94307d224fa5becb67044a0562270c5ab0bc2138409940a181420f7a13cc1ad04f11c5e24c871709b50d0e3308342841f072c1074145805205125bdc0ad1e812b9614a8efe8c4f115c31346e38a063c6a0dcc63f037104362b2810c8a7b1b8c40d412587ea0492107c20f0a79219e25688669147228c4f3487b87e621ea54dc8df06350f261e482c915360f223f5cae50fd52dae0ac8a2707ee25e23c6c78d1fc92b961738ae4814305cc0bc80a085eb1fac17a48bf89fe3c6a402c8bf049d0f6e1ed817c8e2704840918c2a84f306ac19041d183a22dac13c43c9900a14b41e48713027e11140ab43c9888a0f225bcc4450a592016402852c96d7075c0e58c8e83a3))))) (q (q (q (ReplayFast.packedGroup 6 0x60c1f985b520890b8689d83cd0046070a16dce71235d0b663158625055101d67828f030ef601d2001c00311d50b1e0018504855b000c7ca422980063a1a113c0030d1906be001876e831f000c807417180061a9a0b7c00302e105960018684819f000c32340c780061dca026c0030ed900ee781824e8013096447a4005948e2494036898e8007300c5da800917062e840018307023e0012004cba10362302c0908ba1000600fc2258447060a1c0c063400380062fbc5f28ba10076002417b831305f5002601d8229077e301c258844d2066230c0b78c1117f639ec85640058896111c381902480072e8400280030012089c60d4009800a1134225844705f204840674005800a2f92001c16500060d2c0028be51806304424e82f9009a0afc380870d05c206bc5e3400386960014114844d0892112c1b68be518062fec17c800308d611a41958e7f05b1000e22684490896000c1aa82db00120cb20b2c229014600ec0c78c11174e05942964213909212a48de82130921063e0d8804d800a2f946018b83093a01343868701205a2e820b7c2c70075001601d82c7180600145f2803b09620ab439b870f05c21ce438f82d304522e845e3816f031e2e0c02b82fd06ce230c18b82f72082302a17ec03b04520efc603804709620e6c2268bfb10c64714856835917a6304421f90b6855b44245d04005889a11242258c0305f20bf41d283a3000a0ab217ec44d08961cdc33f870f0e0e0b6416d846917e50ab6005846d20ca0b6a114cba100760ab45ff83bb05fa0af42248447090e301c1148424855b2e4417e803b221219fc38382ad182212b4185862907160d448e18bfa86170bf488487390eaa0af42248447090e109460342fd97ca0bf41a58ba10076112422383bf077a301c85e8bfe85fb0bf45f28353180600ec25882f7206a2e0c1858c0a86a70bf417b8be517220da401d83bf06ca2e846038c1106be1124223842500760d4c3a9436586ca13f440487d3074d0da65f28b9100762fec1df836886b72f14245801b23e90bf65f282fd18050d6622684490896111c5ad83e516b90bee17d8b8285fb2e8417e8b830362302c5da83590d7620421acc03b06a71cd488482c685fb2e8401d82fba3960b1e1de8bfe819f033c1fe846923c61d1a063c305018d089e17d82fd17d5084e27d82aa82df112c223811f060215dc226844b1cd1033e226844b088e0be41fe87470e961c34383816e8077084c01d8b91019e304460a822717fe473c39a87a106b22e82113c213044e0ee45f24227842630540678c11093600ec5c88bb50082089c752870b0d8a178c1a94227858e2ffc1a5834f17f610345e981cf1742157c3b482f70d861ab411391d1170604644fa42c78082112416385531741089e24d815117422f7c113852118050d66750835382a22f7a109cc15019e3044603821317ca0d6421182298eae1c1c1c54213980e033c6088c1500762e445d083fb0c121124238847508ee12ac1658c0b176a08a42be83530aa62fec5ff8ec50756300c1ad821317de40fc5c1457d8c12108c3ac87a712ca300a1fdc34b06ce0fea238ce8f08e2302c2be831318060d6c5f7457d9706302c3048213180511c617b844d0896111c18b831118062e0c5f7811f23990fee8458bfa8427172c225844706160fec3a587490efa1e8c3d9403b982a033c608803b180e2ed42be8bff0bd61d6c3ab87590d8a1e243d38ea910261eac109820517be2f4c3168bd8807730540678c11176a18bc5f2803b09360d74752870b0d8a11c45d0462f8afa0ee45ff457d98062e842be8bb485c3113422582e086b7112c22382ff06b517ae1af842286b7172c35b904086ab1134225871d1d061c3c380816f97e60b6a067c0cf06b605bc60a8b9117f62f9425085ea819f0d6c0b7844917422e445fd8355180e0ee45ff8bb5019e18bc5ef4369980e0d56224844706aa18f48e0435b82de30545c8835b17662f921adc35b18162ed401d83690d8220521b4c44b088e1d2c60185cb060a0fea1adc4fd23da13f4300835b180e0da442b435b8892111c827835b0e0918f63908757084917ae1a88f5f2381121e5c88c0706b62f9217ecead208105be7ed80a30a1a0bf40b781650a5a0d2c5e98bfb238a3a0c380838b8bd62ed20b7c0a30a1a0594296837317c90596322844902ca05bc31e8447087e439c5b787c512d50bf6824836d071614b2026c44d0896013417e82da889f071441c844f08fe121c084888291c310c4864450f91c228a4569851d15f1084e304821286af0d5c72b42ef82820a540ab407d82a604fc03e407b9a160bfc6884075803201ec03a850e801f003c177438786460e1a5dbc043026121ae4358ef48ee31464796421184221dc25d7cba503aa076c669419b8eba066a5cec30b21f92e4e7e883ab232126364c684d513152dfe104821d1a0633e417d8cfa96fb082410e8d02968305fc7ba47e58ce61f9490547138e263e1a099c5e109d204ca570c74f206212f256bc5af1fa107e60fc8b60851f21749044223844600f4147401b894e175c2ea84e308a2006c4074a778c52110c296434d973a39041a68e548ab314242ac48eb854a2d02421cbaf2425018e421806291d301d403d802c91af125c7ad48c192d20c1485c40eb81aa03aa45dc3250bc108d611a88d683a7074c0ec81cb19ed) (ReplayFast.packedGroup 6 0x40fc77587e2842719cc2be401b8036084c00c8a7706520d6c1ce82d90a5a2f348d480ad06760f0417484d904590ba62f583d905d10e7614d801a86b7006c53b8329003216541d243298426006c2ca878a8427006c1ce8329234246f42c2821286530d6c11f401b86520d6c194839d00360e4a1cec3a70c56006e11f801a865313b416c880081e7228c079411f893e047c194918486a3107422e42d78592157a140c963166e0fdc127cb3b148e0fe454a4195a3f61be40ca8d10821317d42fc886a82070fbc0bb40f18ce646d2066c4c32379021e2e580f114c646e451480871316119c52e8219148603c453191b9145219cc04380cd131503c631285cb010e262c0788259146503c6043898b01e229341ce85e314ae0fc43b1825b14521d0c88782d30ebe1d34210818101fe0acc8ce8a3b0c9a0a840818a5b05023d5409d8a53064611ec0b241038bc6295c043898b01e229341ce876304b628a48ce86490e863fd41cd88e081e3110c07880871316006412d8259145228cc90f919d053646a409f87e681e3298c8dc8a29010e262c21e8a5d2332299410c8a430ce6033612a80f11465021e76d861b1452021c53187e50ce62c7c1a8859317160ffc11940878c3628a436d8a650c5e248452e81830bc6295c5d4875f0eca1bcc737863d0552192c0438a33021204b4159824f00ce28ec0f385770199021e30d892114ba178c52b83e90c7a18bc6838ba90eca39bc3b187430ebe060c427884b0546040c7ae914714860b5c50980b9245a0594066802f010d18f614d8a288c3729742f18a570c7a298c1f48b631242060c7fb87651cde095c519812d00ce186a31ec13100ce18f43b28e6f124229740c1861a8c7b19143f2892114ba060c31e8443149a0bb4532858d0e9d18f64908a5d030618f42c68f7f14c907e60fc88e48c8b04ac3f28a5d0032106431e858d14ca10843df8a4c8c7b08144798de08c5f0a0c316c1310102003a312cedb14b9178e2f19219131517ae42c82c91535178e76d8a5d0bc6298c876875f0e52189412c8a330b76045450985eb0f7a294a312c9211db629742f18b630302290c0368e390eca39bc30dc0cd0172284a2f5cbab1ec5178e76d85b514ba290c8cc8a65043246e451445cba33229922dac5af0ce621522cec7bf025513468fc84d08afb16ac2f0416d9216243c47a88fd02da23da2bbc1671ff5157e21691de878f08ac1e341e3a056126a064c1e30191086e10d8d731bea31747258e511c8e00cc59f455386822e6c0d4433986720dea290c3bf02b511f6629884487df293448c8a3d14161e74527435988fa0d6215dc3ef05750ebe2d688ba86e302640e1432ba33222c20c9c041065500a601483ae81a70d242484087810e034a0bdc37102f505260c981488a0b0bdc51044f196522d92270c23f0f190b9617284e0862b0c541238270879b0a9c14f919d0fae0f3410084792261135e5bf8d2089a32d5452744b59dd23e92217c5f1085e227a24ec42122c10bb6331916a836b198c71c41779326260476d89d12332275c4e989010a3214ec3fc8f2f245206d44da82b702ed08c68a0823081071ac404182ec89372274415448b843a085c68342218442087c6714487815a1c2223ac497118111c627f90cf038911b66c791691c0d11ae05c8699235e134c3af8ed30fda06ca0f2c53b0d3e1a8c769879b03ca15340cf87c088d31e9481b88ac88cb196c45c8d5e84d719ac1358252813b2214016809d0729113625a88d6889700640218709062d027604e817c889316c442d43e58b061ac41554063a1ca018c63a42198cc6081408c825504322e5c71c87651cde2d0405c8a048433096c10c818107ea115c49183e509a6484210cc66300da38e47b7875f0eca028c3798e6f1682059c0b580b9024a082c10c85691ff6281a223c9d92249108e0578048850f30f48298c5683d317a40f4828704d10e4e26b8f28865b12d44d2413d91a60e4c2b1856501d1030636882dc801f04c433c80c103620aa43268649047e014433b812b106a1cec04a8097238e09fc007863524021974742823f1e061f1c44084190a5a0cb41ab85d116aa1cac17f8e32818308fc33c8bb7027a217406080510e7504f65db801d0e11030609881b10552192c11f8679176e108c3268e8510ba06ac09587090dc61f1c8e3852d001e030472788a709a204f42b38bc3201208da21dd2190cb90e7e0908732800f048c2e7823b04ba1bac37886e50d26001c1cf4437843e17348824425898613ba176c39505da030a211c12d03563d4a206cac100a226121fecddd1c5e391c82d8d9486db0db475f43fb80822d4a01fc03f007a438a085c10b15d90c96350832487cb244448f84f112410f8e4c588f512ee1a644c441cd975e2e9467181cd19ed09c6129827107990ee623183b908762de21dcc4370a590e9629691a10d3a239a1d1c66d16f211921cbc29b046d0e2e255914f1e9a13ba1b4c3bd0ffd0d96500899f1e5e26f21aecc731a1a0d7468e4329a04e1b0c005832886bf09b481542bb81fe05fc03682ba86b311d423b886c86ab3bd43ee4353a13e0a2c771861a86a3193432b859c818b287456585191591016e02d80c4869b199c5ea4179872e05e41f1432d916e2c6c1f383f316850026491800912290cae0198c28862f4594185c14d05a90bf61a68b9e85f7)) (q (ReplayFast.packedGroup 6 0x4220d7cd0d1abe204436186ad043a00f45e08e1482f3357c0e78dcf1a1a03fc108416f8b9e38520a5c5d11c2904fe0688e96827b0eec70941178b8617242e68228821b1e642bd8425036220b2084c0ef01ff195470a40e9a16e14b46d780d38696401204ece071c32193c196409b81d22d8204cc1ad049901be22180f680cb3f6c45a4027843a08246824025846e08cc14990388037177c5b38de102b100568cc80250212005414d8392802b06c408484a9004a0cac00a81ad0036009c18883bd059a0efc863823d00ca00642134027803600543ea401b804a0424254801b02a2053490f8eec8037006c40f82430952009c234855e804f009400a8109048610c42af8ec9068e0a6c82e402583621c4c04c8edb004e0094121809d00de27ec04d831b01b6271204dc01b002a042412184a9098613bc17380d302ee145c04d8e4e80df08fc0138099021a02740d6801b1db6042412180ff080a01bc48740ff847e009c0868025002a042412184a909a603fc5008117098613bc17380d301ca05da08bc31b01b62722086c1090952043418d91f51eee0ae40bc410d89860b8c27740ff8ae246b41f48edb13ce27b418d82e701a62734072c51708423bc2069c23f015e110c5e8885d005a3c0c1da81f8813b009c04c8edb0212090c2b884d313ee242c0c1809d0212090c4fe857109a62b444d985a110f61c444e3409d93ee27f487d89e90b3e2c5a04ccedb004e00940518109048615c426981b10036043404c831b05a602744fb89ff13be242c42680bb1f4a060c91583a50d3e10640bb8729070e0dda04ec09d13ba242452c845c813b0274486890f120614e41f88ecf0f3605843988ecb10ea0e1420c912102ed02763ef89e313c246b404e809b9af237ec10b809a813b14644c1409b9c3631845dd8d788133042412184a909a613bc26180db138e27044e287df11fd009e00a8109077a0c4411f8025008e1b7401387d523e900968978109048615c42698edb0036148404c80251d9222bc07f4099836214840ad8049095204241dd823f002a2294464905d0c964672012c0e50d2e03fa00ac0150362026418d8109077e00948cc813f243e4172012c1b10132005418d83bd004a12a45df81ae81333b6c00a80250212006c8fa82430362026c15380bf02de026406d809c817f126c0f688aa813b206c553409ba33200540848393095213bc26081ad23ea0094121809b05520cac1498a97064a3f9c08b409b8212006c25484ef098206b48fa8025048620fc8be809c813312a48fa83bd177d005608484c3003612a427782f7062206c4169801d048615c42698edb002a161c5688099010e2e8c4bd809b16d616540698977130602fc76740d382460fdc1438c55186e3fa4806409b810e0f8c1f2837c813312a41218109004a130c0d8831109de0bdc00d8015003a161c56880d3035a04f45248503012a026c04c85070d2e0a9c0a5413d827a048c0e2849b113631fc1958097069e083c1a585a50429083e0bb815105f9071604a86cf0c6205da09ecc61186e076c0e790ff1841034e76d849101a615842b282a7219e071424d85650ac625ec107858916d5005608484c31db606b400d84a909de0c440128243067e0b8c2488565152e045c00a838d07063b2419c80e5013b04f40b74015804a008c00e80150139009e01381af803605bc0d681b10212090c2548edb027a279c87d840510a6228c267851b0e2602a42b28589005612f44d5413d89d20cac54b85b3022e0e0c6494027803605bc0848243095206bc133834b004e0efc023836708c6228c27482a7053604f41a48f28804f099c1a58109035e006c0b782431db6228c0134267835e006c0b781c718fe011c05841af803605bc0d881090486036c18d83931db606bc4f3855b1c9d06be1a582051db60e420b7cedb055503fe696808707c60df4152853b07ca297c5d1911914aa199412d817f0172167c07f8189035e174c15987b50f5e28e40b78ed304cd0f9629d81811b550df64888a11235a2852155c1b1048604242698d2d0e260f8a099c87f0f050426084810d83621c4a084c01909c617542eb81090a0204ca084c57d003216142c885930a2604240d684ed0556043425e41098486134c0848b8f0a762642084c601084226a40bb8109223d0aae0c1801b048612a426985f705560f94299857710ea106420e81770a9e276c1be80a30fbd144e2be85850b22164c0d681b109da006c12188ff11f201bc1f384bd120a2b44087915e80df31746ca8e4f1ae6144c28c806e8b23164c0d684ed0bae090c2c689af097a1f5c0864585848613b40d685d5133a262c9008295053626ec41c810d0d2a26b22bec2432402119c4fb85d51ffe27ec4cd89891e5e0a544dc434f9b1a373c6ed8ddf00960d3c5e54577959a3b2a2afc71302ed13a645381ed0d2d12ae453902b0d2d11ee487897107ee25d222ec9dd07e227e2147c23f008e0a3a107cddd1b76391c7278df5041e35ca0e9c1d31a0d0fc629c83f0807f00fc66b442598aa0ffe08e8d0c87e319942a6404f98aa357c6c78dcf006608ec104804f08d90fbe1f38ff687b313a42c8412791d2049a092c18310162eb409243a788421f2a1d2c66308423f4a1cec2d90a5901c66bb80711ad50d6e25b88d6862312ac1888424857726ac56d82bb15c50ca6051815a85d3) (q (ReplayFast.packedGroup 6 0x1aac32f808d171a1b9c17589c3158a269c15d408da28e02340228130811b090c00c85df09621674168408581f203ec340406586120032031c3d30019015e5ac872e809f146c1e7404389c6177a01ccf2f137100ce5a683dd1d360f7c2db8173068100b60368124804b1a444d7400d803a386c6af8025195200346d783cb0a123832012c00d1b5e357c012802d1bd60d7c1048dce805b085c6af40259abe007470d802d004a31540198d0d1c2a2d1c08f402d801a36bc04a801d004a38640c88d5f00863a9c68680391bd6013c1bb814f05aa00b406880ff0fb5013e6af801d1c3607640128251001a36bc1b58efd1c2e09843078222807300346d78d0d012a010c01282510322357c185813f005900760128e190296019401c801d004a357c0068daf009e015c0ac80631bd6021465481d7013a02340d9847103e64132046cd5f00c6013c02b80251c3201940068daf0356363c8ba82f71fb2003c8694085801a3f6c6d740659abe00f46864063809e007402b829302b1015e0068daf1abe085c1048deb04da373a027c00d1ef636ba01cc01d004a00346d78d5f139e3874416821f02b2015c0e4801d004a357c4e7882d001a36bc70e821f02b2015c01c847909fe013c29685ff08660c3a02bc27704ea08ba027cd5f004a38644e78e1d043e11943ae86c30d3632a40068daf0072194c32886210f0a14942f88e171bd631040eb92071c1900e6847919f0c4217cc187401d804a00346d780391dea007201cc6572296294488888e3013e12b41bc8629226100760128e191abe00346d788bf09fe06443398fdb1fb214241298465003a0e542d5920f095a381c32784371c3900960068daf1abe005470e80250b7e087c01c84a7011a42da01cc0391b9e357c01285bf002a38742938d0c807300346d78015004a06b470d80391abe076c65481d91bd629440278e1d043e16fc251826d20720214709404f8a7e02543f090e508920c9c088804309da1414211855a8073386c6af8025002a387410f8039032e1b043ba85790c1618246f581511c2d00e60438e1b002a38746af821f004a16fc65484650072182c30386031bd615ac00a8e1d1abe087c75486bb1d06134c0068daf17c615542a88dcf045209b429c8efd065e383201cce1b002a38746af821f19523aa436087750af200960d88025002a387401c847f098613140274039807211dc0128e1b002a38740068daf1abe2f8c28481ed1c1a0dec7648ca909e62e2428f81db0c06282c0318a4e809f31546af8bb90d7e1e1c70d800d1b5e013c2ac8509223607b470688ab1bd61b3c2798edc8073357c62a80151c3a13bc0d682f71b1e012c8358e14804b00346d784ff094e47b4295844100c900366af800d1c3600e46f58025002a3874251821f00b2015c8de81ad03620bdc6c78c5507fe400202bc0250362015a02cc4c1097e1e148d040579abe009400a8e1d18aa00cc2df821f0946016470a4025804a177c01c8deb1abe094468680ab1b9e08ac060823922be034402b40c19c32357c68688110d821bbc10e80250b7e083a055cd0d01aa357c1288057873e3852012c00d1c36357c70c80391bd60094256832b1b9e015c0d58d0d18aa035474a40579c32052c0068e1b007237ac01284ad0656373c6c7823b1abe082470c81b31a1a00f440882df01aa068435d82f70c9e1b945cc818d036e28d2012cd5f04a23874416821f02b2015c0d980250f021b145fb8d0c804b00e46f5829d1c32363c70e800d1c36176c327882d05ee02ac70991a1207e439401240ab9abe087c12880858182343202bce1d1abe38640d58c55043e43a435e867b0d821dd48398e190e5a385201ccd5f0396085c02b8e1d007218040428e19105a2cb48fd40858072015c6af8217010a02363008e1d1abe06c462a8b2d177102166af81cb00ae3874251800d1c3621dc361869b0d763a045f18087010a38341b68ebf1952119406940859dde06f413280638a76045a01ccd5f00ae38740068e1b039600e4654852d06ea385c306806302de299a031c2831abe085c70e860d0c6628b201ccd5f00ae387440986c30d36022401c81cb001a386c296834b0155015e02b8ca91abe072c0068e1b042e005470c91fb0d861a6c1418465095a056c31480e880af357c10b801500ae357c62a80331c32094470a85d100b3048c12f4057801a386c6af8217002a38640e591fb0d763a0c7408283047e010c1618e0d21663bbc6e7826100ae385c1ce834b015a40f420084031c2640e426c85bb00c5015e00a8e19035e04f2006c10909ea357c0e7849f1a1a00f402b821d084a067435d8e81037e003439940579abe343401e810909ea073c24f821d033a1aec3618e810d5a3be40df81bb19520034042808d00ae03ac6f580591226409c0bf811b058d03ae6af8d0d007a08740ce86c10df60a3202ccd5f1a1a087401e822b1b9e03fc07540578032010c6af8d0d007a08740ce86bb0dca1b1c70e810d03e2384c6e780e7005a016402b846d04723aec18582368213357c0e7849f04c205e4084810d1c2640e411c8d5f1c3a34343b486c10dde087c0e2820f81fe09720e2c2391abe387468687690d761b1c2e7882d0362315421281ad1b1e021c7e6916909720c3421a410d9abe387468687690d821dd410f810c8213343400a8e191abe204436186ad043a) (ReplayFast.packedGroup 6 0x35ac6bb8843089900ce11b8006803f10b4198401d8466001a00dc2a704e1005e1a58062800f005c00e801b06620d2c00f82f7006606b404d8006806706c400d401f8036007c06680170662026c0d6809d0696007406d80079bc200348348d471ae635ec61b80071a4d007e00b809b003a19cc181801b094e010c019814b09fa007c423809d00ba036a019c01d245e0cc4423821f0d39007e00e922f0662211c10f80171bc2045c00d84a71db642dc26980170a1a24e45658ac7143a29ac7978ef1156a17f4562401b803a005c00d401d802e007c04180150632007c06f803300f218ac36982a7104616bc256801717f24684198807f2262085c0a280d10356020c17b801524220d2c00e825115c2463483489e50462235206fc017003e020c061c0150641007e01986d3054e208c2d78bc50c5612b48988331003e030c221833b02f60f02061c4fd0d3a468406140339d0a08fa00fc033002f005c00f81ff22be07ec1988b950d39007e00b80df0662007c0d49055090204448d040df81be027400b8ebb01c20cc41b781150785038606f809d036600548b740df802e3aec19880df017a00544e78d65043e1e2c91b40df802e037c19882c911da2d1206fc331002e3aec1e2401781c20cc409480f5034e04b400b802301be039c071844911960f120d3c1ad048e06ac908854322da203c15383c8825b038409684ad079a0f22096c12904020cc407a90b7058103d629285230296069c46880df01e904a68cc869c82231104094829681c33b6c0708fdb013a0cc40888015022a159490881291f9d044604e812d06620dcc09b811103662d1c0d2821b170a0b048cd421ba2a235cc72888611c29044609b809d025a0cc41ba80cd0c4608d48a8821a81c3466434e833108860f5a04ec09d0486093418b81ab164a0cc412984ad0da62f1419d8443047a431c0888239006616bc0704253813a093459283cd0362090c00d424d813a0cc433b801884870a6c04ed199013a12b485b91a106622d24270823f045a1a74007919d0c9615fc8978c5322c908fe256869d0fe902760d8809c83df07bc8d740f9888603e211dc41d1e7903ee28480fa847319cc09e423199c211d4668422f8a1a08bc22184c6845f143414f850f054e31fc07984bc832725544ba82570536252201fc3fb032600fa097ca272176280a00cc019025d03a600c80e88453006433741278032049a109c0190425088e00c8486843f0064135421780320bd20fcc01903f1084600c84e6841f006446741f3803217ea0f8c01905c9076600c87ea83af006444241c980321f1a061c0190185071600c86dc837f006440341bd803221a20ddc01910cd06be00c88648343006442e419d80320eb20cbc01905e1064600c833c831b00643df4179803220d20b7c0191061052e00c8490827f177409ec0150bc1009e01387d080f7345403d82f9060a345a07ec2ef205503661528ed30e823b8426f916901fa3fd4366816501b21a02097c7bf0886055442083830895049659e82811395047e05483a4823719cc2d790211da1045e08f8edb1666046c597812f1632045c4af8a4305de060c58785ef00ea0a0c14f8f4f1675045e08f89c7024a04f45878141243e045a09ed199023e049408d8b2f1db62ccc0978b1908362cec043855b051214b47014125853e2cec0928a42825f04bc8cc8b3a825f0064521859d024b3b6c59989c70302046c597841d0bce047c4af8125159246e414d861921862c3c1a882890ebe3a2c3798571046104964e3825b167219cc09287d7161d049676d8b33138e046c597828b04b62ce42f3813b024a04bc7bc8a90825f10742f386630de61eec30a8571026d049612a8afc823f111459d8edb1666257c0c1844316322a4405c83a50152021a08dcedb023e2ccc44a8b3b0cc6046c4af818316320bb421087610eee220414a8b0f0ace402a08fcb3312be14bc5908881052a290c587811f1f4a1a7c76991831521047e21681430146055208dc2831101045e9008ac904b62ce208ac0150365044619587e122bd0436389897e821308148348c3681ff226463040fb8a9e163c1578fb281f308dc1198299078d03ce13682e081db0d2c46a400b801603b2077c4b1065503ae07780eb197a320c61083071c5231ca077ccbd0362330407781ab191503be07582bd08ca11d2075ccbd18e6048463980eb198a320c16e86c30d5a201407740eb990631cc0758c83043a31ca075c0f301d632a2079c0f3024232f2079d0270932005466040eb81ae0ef465d40e982863d1419e40d3853209f2060d0e5022a465a055d15b173a316417f8c5e81430bdc82c800c813b08dc242409ba3321e2c296837306de12bc85b919f1012020c11984bd08c6056c1418f4b05de026c1758ac5013e03dc296836f08c6027204fc949128610744a0409d8a5a0dcc25790b706de0bac04e8af115d22af437a8a72813b26a41fa86e681371434516848f144a244c5138a1b01ee17bc0c192171179020e01982d90f1500ce16c8015077a0efc0418801045a3b6c257801910121a7429682cf01360d2c8d090b7206612f4153880f006604bc05085bd158203ca019c01902e619dc01981b30496150405085bc806700cc0794083895e202400a83bd00320efc2c985831dea020c25e8ffd1012103c25790b7003240cc29691a1059e)))) (q (q (ReplayFast.packedGroup 6 0x49c2108519023206041fb89c3009e015c0ac84d30ae203c2093c4210a3242d429d89268217027c28c801d1bf60a240d380cf083210740ab82ef02862aea067c01d0886395204fc0cf128a069c8cc8af905060a5455f85e903be2b4c331810b013e29d42978aeb083a08347ee40438f3e194c21981431ea20cd47a290910085033e0678127027b46644a44127819e069c334810b0506466414a8ac314f21bd47b58f8b15de028c22f814308320552067c1a70506033c79e84210832042c28c8ff1013e04f407b80a3005629b45388335039202b48488126827b0a540d38283019e3cf42108419021614647f8809f027a3cbc5368a710f3e0cd40a180fb0ca610448488f4516f6010e0218197073104f63348ab71576268c534879f066a050c05c865321223d1457d81d91569033e14a80ce8217069c0c1894523320a544a480cf82de249a063c1c913d5027e1538283034e031c4a2893d0cd214e48cc8295129224dc84f82a10bd21e6c3c887930e7e01343b386f30eee106404f859b091a050c067910d02ba06047fd88f90216079c78985a71269033e2b8859b0b8217740ac40c7818e466414a8171019e2b7c55c8f2f14dd033e0d381710cd2050c14a919903060a9c141801d0a7202ec3fe81cd014604f456a850f156e3cf484f8f31181e17a420c878f019e06ec2cd813e839b05c414a9199034e060c1a18ac31ed629e20b8c295034e2afc56e817101463e9434f8ed3230629d20b8c283034e466457c8295157e17a40c18f4f15a604f6219814302a9031e0d3818305060a548cc80c7157e2b745758af90bd204ec05d86631ff210747f8875f245607547ea40c7834e031c56f823b15b1031e29c813d0f36031c84f8aee827b069c3348183003a1d9c351873108c2117c7d287b920ea3cdc20c808b01460c04191837f1589031e05d8539034e19a40c186f70f36427c8db854d111e224c56185150a220a8409d85ef1eae3af406381d50aae12cc09e80c302e211cc2e283d1048216a2085c8f9021624fa0ddc2f30216225a060c0c1101626ba0d3ca73034e466457a8a2715e2250c3d68f2f0f222af476982a902823b9c3248946835f0a247fd41a7834e0a5455e41a7944e2bc48cc8af51e5e29ca066c4bb009600bc066419d87562b5c0b98410833704dc00a921082f746cc8d88359033905be49b8f2f122505b62968e5482d338a467541658ce61f5c02e40e3807a210c0198a3f0626038c66d874f1ad635dc09086830c0a1dfa071cd73007b2d9c370803305ee038c01e816520b2388a0b2d1630dc241448ba819b08de06ac36087c91b3500f607182f7062639447268e2f1a3200f421b40e381c605942ef86e102b208dc019829d1a3a0b2426840e382ca1b842ef815904660bdc07190591a21038e0ac803305ee27cc68981ab19d212dc8ba87170cb6073c0718cf082cb0484370803d0066184c0cd414b94e6266c12a8a7a8293242c4a2825512a1051e10e81cc828b24240b6890f083a241a075c15101d504f657c894915ea391456f412d921e14644854107820a146408b410581823b6c59b40c1820a03044e58963022e2a54091812c8183045c4b180c103de258c05c8a948183030408289cb080e16bc339813d060504164b181170262019c082808f1529041620c81310182115c00e812b01ee01c40468105020e06bc17e8b1c8183115c59e8147028a120c0608124828f2cf457f825904ae272c565829b001d05161278962825b0fe452341298b5e044605780ad045104260438a4b1416246441b808502ed0406059922a81f3243c4ff8a0113f61b2c4d040f582de092a076c6e10442362a071c09503ee40aa070c37508c5011e02390d681bf0ba426184cb0bc1036e27185ad0bc1035e0f28b4081a300bc034867c8113007472740858a7602e41528183221a07bc1fc8a2b0d32007c3af876b00d201ac7698ee7097613d40448085019b236c0b44085844e059484380850d9901be051806e818712d483a409d8202117a04dc4a11f75020e33183a680e302bc1114063803a0dcc1d1405d840a2b8202cc3f30699010e0ba8210806b07243a84033877200768cc8007003a0cc401982990282445437e84af095a03e2019d1990d3a001c00e83310536110c8978f93235202b40f982030459007600e800680633cbc47e402393fe0a244dd401f85b648b200ec33100620b2400f80c3003a0cc200fc33100620b2400f801d8ade007200fc0310662007c1648033004629dc60c4033a33212b485b8031179a0cc400f81292342451c0d8905703560b2410288df101a16f422882a7045a13641e0837503a203b41984031813a04c414d9199006248048ec4031a0ae279c04e801f045a13647238d731a321c4c6fa8e4d01ae12645c3401f806200cc1e4801f006200cc19880350592468434e8015139e06ec7da814711be0c8201ac0070b2a0f22019c29b000d00c6198803100660164311820f067647b2019c031002a00ca018c01f000e10bc8d0869d0062050c0dd4031806600c414e800680630cc400f804309fa1a7427d841523ae0ecc04e81b300620b3c0a4809a806302740d98f49000e0814198834b0a1a094401a864f06f200342c98117021241a425280a3057e00c40384043800e02742948bc5095e06cc7a48035840a0274198834b001a193c0849069006a) (q (ReplayFast.packedGroup 6 0x1a60188edb1311013e4c6897e806300bc01880a90fde1fcc0c1866912ee14ec43a898f053e22544c3841b0d1202744be4031805e00c428d802b009e46644d0404f805e146c01587fb0fee060c17684212406047c3b8808300ae1d840278f3d000602d429b8535092a1b6414491b901e2267c2b986b4806300bc0c19199131e205c4bb402f805e19cc8cc88f5121e242c47b87d70061012e76d80ce805f01a44858edb121219a40258003121a4664487857500d605dc28b8421005e241c2f3868f15e61844481815d0f861d9c38c840b08b63b04191840507360b8c89983df0cae13da017cedb12124664487806b02ee108448585170096000c486857500d20bdc00e83b1086239942cc82cb1b0a389c829802f06a501ae8cc890f1db624244868069121619a400e844300d62414202859f00ea241c0a182d711ea240c09685392302427c0af81630f2a1e4402687430bca0f541cd841280eb24340358edb080a012c0019199121e15d4484890b0bce107447a828b04f501ae02580031db6242448684432332243c2ba801d01d2241c20e88f5025a397473280150ba2398a034c0692332243a034c06b1db623fc484804b0006242c3ca87b100ea24342ba83f309aa2c5431f806880eb1e6c398876700ea058476d88ff121624243348077224e116c0bb8419083a241c0a180e9120a3ccc275890280ef1e4c3bb807502ba3b6c47f890b1212007422c83e7120a01dc0bb85171caa10c4483856d00fb0a0c9004077821e16bc3c886f30f361c640258003088603a44838ec107363a6c1f088fb02e6044c0f48f4511fa23740568ae480eb3b6c47f8909121601d41f3890500d61e6c3b38ff91142241c074817680eb3b6c4848b810eca1e3c035c90b11ea1eb447b4069948a23d202cc2950c69012e14d863500961b6c221921f0c32050c0a2404b9db60a6c00e804b1db2243a025c90b02ee242433488f50a3646e4486804b051223f415982ef11f610c415185a1120e179c01782ac809724244858421003a146c7018431120e3b94017c53b11ed0096051810080073b6c00140119dea005491740038022000c4bc802f02b2009412c8a18804b004401281a71226000c017818900963cac3af8ed321ca3ebc501402f8022244c025802f1405000e00881a7003a000c339811b011a288c8cc9147025604c450e80df031a06c41f3850f1051000e0088003144a244c012804b025e028c37440038022466451685e702b2069c489802500963cac3b386692432288c2cf80031405012e008804b2332123a025c059009600444898025034e225444086e9088e28b405186710842007c50f80b3018d01660258011034e3fcc9009147145a123c0a180190842287a025c1a70022244c4108825004a25e402c8ff3145a123c2108a1f01d2288c1f5804a80b300444bc8b6b002220844128913004a069c8cc8a2d0842012e0428a02805f009429d81a703063cac85d808f0ebe1d945c78f2d0f1e124c012853b1da612ec0258ee709ea1bcc01780111fe619cc0d38669104a28b40c286d5019a0aa40c78283037100960438011802225140d38a75017200940ac806915a602a42a3805900d6187408b8fad135901a6008809f00d226b4221807480d34664034406b83063e9c8764069804a05640d386670022251453a80b90306221c4458af915f643b408b875f0eca1ca4737868b019601ac03480a500ee2b747b1825901b101de008809f034e007416b881f08863f8c57580ad1f26075c20e8af70c71009604f92008023027c742801100fa069c04f9139004a031403b808b01360f9c90c8ae68137252400f80b300ea00d433c408ba272252405181dd03aa056c78f841908662b0c79587cf15dd01de4a481830cd203047c58a78804b01f40089139013e069c221808b013601dc0d389af004a0fdc0bd8158813703744a4408b802244e403e8443013e2b7c194807d129202ec00891390886027c0d3801d1f4a007c34f872900ee3cdc4d7802506460fdc1bf812902b1004604f80110832026c03b81a700fa46644a4808b01bb0fe453c408ba33201f44d78011013610640d3809f003a0fdc01281590b5e022c2d780e91fa20eac5c9819d1b9244cc1a2408b81160b2408883808137027c742801100fa041420c81a70cd2027c4a48075135e0ca47b74011834e037479581830cd23e2c0088a6d034e01f406e81830cd23cac7c58a79003a026a06ec01100fa00744a4893b0137110472a401180fa069c09e866903063cac9148ef101521f2c3b1875f0ec21dac7c586430c8214e429b853524561bcc3a686d90e4e059c0b580b5016e34dc1b0836305620c2424b809b01ba1024199883d0e4a1c8c07886b303d617b4008855c81bb223438d83328137061c0c581e08023125c18482b102161b1407890e903c2062c1318011024e0ccc3908e830eea1c0404d85d901b9049e20483a10f42026a085c7250f520ccc04d840881e31b5c36281c121d2078203ec1a70cd21464085807d030603c47958f3d24523bc402b87611f160a2429a84950db21c9c53680a90106047c1b180b51a6e0c2409385a303c1049e24481c081e3180404f81a7003a1064210808b028648040dd8e4e80fb069c04f810b1276049c07888f900ea48040ac87d907e6054c0a7807d1271054e0a986df0e7503c60d3810b1276) (ReplayFast.packedGroup 6 0x2812057c25b14bd02b641d8108814b021c5338a61124a1b2c50b4097812e016204ec0b903dd025e8d1809680e74264327401f82ce04d409c801f01a207ba037c7cd235d016e0198d0519aa076c6364055853a000a029c3970005010e4b8851912d900ae037802b0ce6010c029807304da0dc489d81370a61014e02980628087014c015800b022a19cc039804300ea211c09b839708a5014e037802b00b6023401990f7062e0154029827318fd016e052809d002a00ac339805b22ba178202dc0150c9e016a053d15d09ad0296031809d805646e404a40998b26000a032cc6100ca395a037d2010055018e0058114808700cc63f402d806622aa015c05b1db601bc8cc802d013200ac04e8ab3155a267c3308f6e805701bc8cc809900ba00ac5448ab3155a0a242f4851903063e8479e849d1fe22a8c20c8a9f155203dc0568042805702e405286690056018c5aa40a596ea3cbc5894099926625d4797895900bb01d42b4402d8146466402d8edb00de017404c80a7014a02745598aad10de21cc4cf86610a32060c0da83f5005a2bec3af8f3102ce02dc37986410ad22a24144826901aa082c86a409d80b6026405c804b00da05fc7e38b750cd22bea04cc96f126625d401785190d51017605186790536000c2b48ac100b901be5b889731562060c05c919916ee189c08f8afb16a2008c0378063a456106402fc07101ed016e76d805b0ce61f5c8dc80032332041c019800b00be018c08a80ec80c7000c59280ed214a009a02fc00300661f940769031004d016e8cc811712c22cd40c18105020e016c02380671f8e2a4a02dc961022e134c7788419083a2cc454980fb1e5e0adc58840478366002e76d800b008e0a54124400b801600744554047803a002c63f4021839e082410e8cee8017002c02382788017016c010800b00ea40aa010c01d01c20e72005c05b002a002c02f850b00420f64109402180be016c00a92110041017e0d5805f00ea3b6c09880212336279c524402180ea000c0d5804700b60054818904d004e00848cc810680bf0a6c03a902b00b6025c0d58015008e18d400e858b10f2074c031834b1152017c08e87970e1602641028996813301d43db9236812f08b4103800280c706ac31a801d03a622a408e81310061017e4548879061222cc6fc8dc7039643e2023c04700c601d40f1404780c6016c02f90090356451c01885b9008e06ac01884cd039e04ca02fc14d00b6018c00a800b069601d41538edb0492017c0d58131012e48440778ea31146292204bc3bf03520b1423f84810c3e0da202dc05b00b1024e05780ad11b9016e005809300b6025c1c780730536054435283c2812f01cc04c815101ce0f0a049c073054e01d40a6817d048a1324298407384663784001403f8162024c90f400b806606ac04b83b706ce00342848215012e0edc1b381ad0b160d2c01f85090856441c752870b0d5e03fc08e800b00e5025e0d58509013a025c19881790062133409981cf0b71027e02c829b01290276284833118fd0266153829b00060c546f04031806205da04ac74f000501d614a806b82821f5c324827f03da480421c806b0566000c82e822480d705043eb864904fe07b423f834102821f5c324827f012a0bbc02c83bf0776045491b8ea680b3089411b80028097008c017804b00b2028c03a806b1306265401585192332278a035c075006205dc221843d00b2028c00e8023005e02ec29c8fa11f4a030c3ef801f0d3e0bfc394838906460ddc164897f020e03f40354075806205dc221843d004626244cd82ef1372466479789fa8097012c02cc03102ee110c5728fc5225e0a6c001874f0d9212f2025c03102ee10f4011802f014602b4021804b131225dc4c390bb083a46644c7404b806205dc0568043087a110c011804b05de028c0178059030646644d08f6b137d01ae14f849a80b30074017899b13de27ec4dc806b0de9012e0188177015a010c051843d003a110c0118519009602644cd89ef00ea01641bb920105920e2c4fc91f713890266017802b083a266203ac03102ee0cdc021843d003a008c4cd89ef017e01660178283052a1bd44dc404b80461464018804b02ed008e0188177010e3b6c02c89f1088600bc4fb8183233227fc331841d1ff21d7c3b086f30eee01d46fb89ff0516008c03bc619000501d62f38283052a0a6c30a89bb000615c42ba813b035e209c4fe81e7136616c404c858080d70a0c14280698c6e000a02ccedb006205dc02c80a3005e27dc0c18143067602bc056889513fe010c33189df1f4a39bc3b28461032227a487d83ef0ce607c408b4059806205dc2168edb003a131c0434031806201648cc89fe80b300bc0188edb13ee060c04380a9074a02e44ce403180d61994034851b005e01dc018843f00b226fc4d090110d0e3eda02cc059006301dc018807481171b6c001407780d200c403b84290116266a04dc419243e000a045c02f1e5e1eb44dc87911efa0ada03bc069006201dc4f7867513323cbc3eb89b680ef0d2c300852d00d601a428d802f015200c420f8077011605b40758dfa81170a0c31a40778bce199428d899b054a14ec7978ee5055a26e414585a100060acc4d84075a33227ea035c03100d201ac14f82951db627ec01c899a80d701a4018920100d618041b2805913f101ae500843f13f1))) (q (ReplayFast.packedGroup 6 0x4c400d8291007a00dc826800913aa0c7429e802c806f00340fa81a5012600da01ec0070262021c00e8031002e109428b806520a500de003804910bd00d648b802d88d62902013c00700c5008624580028037313432c802512fd0066017846b13110036006822b003201d401b4019854e001c024800d002a04c4115856521e204540fe9211048a091c195817d0036039c19080188037006c0eb8b2a8033002c0038b4d13aa231a006c29b0059001e006800309160064003803501760034001921102c90066003800d00061b8400a821d041200cc17b81ab004a096c00c8075100600dc0138b7d19f2339c0108041056900de36487b7246e41e200cc007001a000c012825b054e06ac3708015043a082401982f70032051c079805a806b02ec0068003007a038a00cc4650b16066435e867b006a403400c8744806b31bc6888bc919d1001e0068003091600340038035062e000c20684bc800f0034001800703561b842458037007b03bc25e4037806e02342df802b001a000c370821d0412011405d8b2521a61504224915f16fa339c6808cfb05fe0ad2003c00d0006122c01a803f036200340038003009a014433b82a7081a1cec013803d028e113c3f8843908aa2dfc083403d801a000c01a804d081a014433b873b007e3b6c01e865d09c901360068007007e06c400190d3035600d4153804d028e2c940068003118e08744bd807b21ca48545528271159d013615380f3038e070c1ed8f0120b900fe01f81b1007a00d433985bf00560034001840d0bc2029c104821d201a33e201fc5bf0056003400181b1164a00d43398edb242217848af873d014e08745ab403d801a001c001821d06b900d6006802d8dc2000a00bcd59015900360068081001a005c01981b1007a00b401890570b2a00d40908d1b1a3a17442684035808a0ef41df81ab0626081401f815b01de0ff2016c00d0592005a00ccb2312d2246a00bc00d040a0282006cedb0019004e332853b2215003600b800d008a22441cb400d840a005c0068041003a06c400c91d31d4e004c0d590d301224864137807320d205a48a9847506ad006600b829b0cf200740168633103623640814017803a005c00c836700e201d40228b2521a60c5c0e18237012e12c40df847c8033005c01a86770032003a01ac1ab00ce011400e90d30a82007c1cb83bd077e164c0e289e702b60a4c11581c301ea324c01a4017840a005a01ac009174602740434025a28e012a00fc05d00fa007c01a919912ee009476d867302361f949008a0f140a0a0c50880870182285c48885e9093a282c8a38a090c7628340308b7b02f1009601a9199017e00940414035803e3b6c0259147158200ac00785bf004a0a6c466401f803e466401a8edb155d00d6026801f006a3fcc02685bf0056285a026c0252332020a01ac4ed0fd213b400f80bd242229fc12a8098803f046403e82a10bd23b6c00e80890cc2028c28c8289006a007c0c0849d0b7e19cc01584ed0b6a02f49088ef51aca17842b8859b091a1f0c3dd81f10ece013429c80a9111221c419d8ff1154102a647891af125900d60518edb023200d42df802b09da48448dc814a806b3b6c556807d01460a2404485190016007408c8035053637fc429825921ca29ea01ac0351559028e76d8a11003e46e40018219141213b49088255140902265558087003e16fc01584ed242229f412a80c480fb01f454480251db62a1203ed1991516119c4948a87150a060c2df867300fa281c01585191e7a3fc405e80db08422a0c540833b0379020e00f8ab2804b007c8cc8083004a2682041d199003e285c1fb803b08ae007402bc05d095500ee14d803584b6000a012c01f23322b048a38a7f001e095c05b401f88ae007400f89311266244428c8035004a0a6c6ff8289125201d434b4025803e24cc48880351262146422b801d000615d4012403587e60fa41fb892b125e3eb40174025800624cc4988e61002a397c26a825b1256451c017401f803e00945588a150056146401a80030536015c8ce8a9f0c9600ea02bc02b05ee14640c1842101ca21d445080a9023e020c79e80570a6a14dc3b080b50512125426d86d901e21e0201dc4570076214c088912e8077115c0444035803e2ac450a8519005600940c18457003a480c210841d153e2aa407482d710a62ec47984025942a451c015401f803e01740128087150e17a414491470cee077c00780191539009601a81830cc600948d78f310ec21d9432087771cde00ec05180c8807719e407b82830c2d00d68a392191519009656086630a2e14645058a0504ae000c14d88510cf210640128034803f007c001825b0095007e02580cb21da1d7c1fb8663003e00ec28c860b016246b415985450b8e063c503403ba1da1d943c787610eee0a6c0c1866308ae00748db85490a9613542e686410c222bcc20c841d243e396c3bd81430b12165c5508a9903f22a3a00fc0cb21da1d943c787610eee198c00f85490a9617348dd401f819643b43af86f307ee0a6c154864b0a2e1464505881d103202c41598a07003e3fec0f384430075032e22b801d133a0fdc12d80030536021c005825914fa034c25540b1816225da063d057000503168dc80028187060c0c0802e818324440c180bf9db6284205dc015013d02de14d80028167145c08240b184b2) (q (ReplayFast.packedGroup 6 0x4664002800112ea00344aa400b80060004017825500120fac00580610b6a2532005c0050002002c872800d12cd003e002800112de00344a74009a332001401585bf003e0004019800304b6095c017800f24320174560894d089e064c4a583ed004d000676d80090006004c000800900060954012400180220014000919916ee2c2c006c00d242100460088009002b000c009c25b004900460048003004a0954004801f004a001400080112332002c5ba8b0d07f243945b640118012007c0128001000a00342da92110fd22c0c58383eb07f1000676d8009002200048a38012800300248a3801f01720044011817f000a002401980030002047c28e8b71005a003412a80148003008c3898023000a002c00181b104aa000400a90fb21ca2c2200ac5b524222c041f58b0480030bdc02d804d09ba12dc3bc86c7034645a4000803d06b60c4c0244011803e00140048519004a05fc00381231f8d002676d80050056007c0048011022e00548cc8b730262019c17d40158022001401580138026000a008c009000a00ac0088015233204141f983ed24322da200ac01100120014015801f00060fe412b919915822c1a008c009000a00ac2df801f233204943ce80368013001401585bf0022002400a921909e100560028009022e00440078003005615d4300801f0066002c016803f022a019c17d8b4b00e20192004c003000a00ac2ba8519001200cc01080150061004e12d80228023012c002802b04b6000a004c0050a32001e019802c800b3b6c0028003000e248c12d80250012466449240098006001400389230aea007c48f8087122e086420b802f24322472003c005000600240038ff31249002601284ed023248445af40078ce6036c002891f0006245c10c802f0236023417480bb0c9d00160038005003e00940bf80b9010e005c009800916c60062004c005004a001c0578002800f00140128007000613b490887e904aa28da002c009000a10ec00480072332029408240058012007c05c8007010e206c0028074801319cc00f8007002216bc00480df011a027c00a858d0c9e0412004c73d00110046339813e801302e40438009000b07bc8cc80048013466453040078022001c00f80250026005c00d8024800f0044003801f0c5a206c004808680234804003c011003e009400380170026006e0bf80b9010e198400cc1e502461a2a00bc01f010e000c00d80ae8027046400f8087000606ac12d897b14be4394696801a80230044003843b003e02e400380870006006c52f8a410aea469420b8013033e29542d088c48023001c043881b003e002603a80090d3201b44c64009810e14ec00c4007800e13b415384f92422007c01280b90e26021c001806704aa28c451783eb03dd001e1538011075e001c08d80df011a1f94043801f0aa614ec04f8015022a193c0338a410306023c43a841900be28f2003c2a7010e198400385e10e7a0022003c01f0362001c00b803480332904417883312fe030c03940178172021c06b801880073b6c001801500a500362df84ed0055001e00a84ed11dd000e0458003000e005c006801d07ee0fa41f9802f004a48644ad401d8056009408c80290072146400e812100b100e6063847a8053031c4b94027805a011428c81b712ad005e00e801700aa111403440178016007402180c712de005c4ae8025005a259c8728259129d005e4b6801d23ed001e001801f018e005c0128007004e018c32580b70232002c0d9806700f201fc0d0803921f64394014805d012d00e605c809b10f9009e0458007004a05fc00581b300ce009c5b88fc716e900c62e88050802f031c001801f0056003400b818307e6022c08b8105008e019c7e34017802e02dc0078031004627140458443006e01dc01c40178016046459390e5016e1c4c02e8b25012d00360018007803a02dc02b400380060094003891f018e248c1fb8008800f007c0018025018e003401d83f7000e022c5334007810e00940bf81190a76007443a8017016e110c003403b810e003400f801b817207bc033846a801b031c0018025001a009c52f400d818e000c012808714be0074016808b007629845a7801b0c1e110c0204003810e000c48f8917018e248c1f984d50099000e00f80c7000602dc3164003810e000c03a80c30d3228ac027808700de062c0368833010a022c0064075810e29044c4879d14bd01b60bf806d010e14ec03a891f1b8a248a03ac0870a7602e40f7871514bd00d601a808680330064043407390ea021201bc6ed01f1009e09085d1006d000e013800280d708140a44065840a08ba003c0070751018e8ce800280c308144a9405b800e34a202cc00719c501460038d86809b001c6bf4049800e358a022c0071a6901060038d7c807f001c6c1403d800e35b201bc00719c100b60038d808043001c6c5401b800e354a004cd73000f02ec00380090e260092004c01b000e06cc00486b88037001c0d9800b00360082013d05710350086098831f0219006e00380aa801b02cc08b4009801a000c245801b0aca003400480bb000e03bc15390f1036648441aa401b812a0036004829b001a01ac15482370c964824147856502ea314c2bf400d8536002437f815a8013002400680208013081400f800d000e016400a8027022a065436086fb0c6a0aa4900864b010e) (ReplayFast.packedGroup 1 0x80050006001c4b94003800a00240008003228e066c0354005800a001e00a8008800b3b6c0049147000a0004001802f04aa003c00580070a32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21993 : (runProg 6 (evenMask 217) (s21993,get4 s21993 0) p21993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h40 h74 h78 h82 h84 h86 h88 h92 h96 h104 h106 h108
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s21993 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4070,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1286,Z5056,Z1286,Z1286⟩,⟨Z2295,(R (R Z6632 u40 40) u104 104),Z2295,Z2295⟩,⟨Z3177,(R Z7726 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u84 Z187 84),Z4404,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1499 u95 95),(R Z5445 u87 87),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2531 113),(R Z6908 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3325⟩,⟨⟨(R u15 Z524 15),(R Z4742 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1827,(R Z5640 u120 120),Z1827,Z1827⟩,⟨(R u113 Z2738 113),(R (R Z7102 u74 74) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3632⟩,⟨⟨(R u15 Z765 15),(R Z4943 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1976 u104 104),Z5996,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2992,(R (R Z7285 u82 82) u108 108),Z2992,Z2992⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4257 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z1304 28),(R Z5332 u86 86),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2362,(R (R Z6724 u40 40) u104 104),Z2362,Z2362⟩,⟨Z3211,Z7757,Z3211,Z3211⟩⟩,⟨⟨Z244,Z4456,Z244,Z244⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5483 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z6986,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3395⟩,⟨⟨(R u28 Z581 28),(R (R (R Z4796 u72 72) u86 86) u120 120),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5765 u120 120),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2778,(R (R Z7164 u74 74) u108 108),Z2778,Z2778⟩,Z3666⟩,⟨⟨(R Z939 u20 20),(R Z4965 u87 87),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2102,(R (R (R Z6143 u40 40) u74 74) u104 104),Z2102,Z2102⟩,⟨(R u63 Z3025 63),Z7434,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4292 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1357,(R Z5378 u86 86),Z1357,Z1357⟩,⟨(R u106 Z2391 106),Z6783,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3238 63),(R (R Z7801 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4604,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1734 u42 42),Z5530,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2622 113),(R (R Z7019 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3493⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4821 u72 72),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1918,Z5803,Z1918,Z1918⟩,⟨(R u127 Z2849 127),(R Z7217 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3716⟩,⟨⟨Z1049,Z5013,Z1049,Z1049⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z6244,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z3074,Z7477,Z3074,Z3074⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4336 u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1447,(R Z5414 u86 86),Z1447,Z1447⟩,⟨(R Z2479 u40 40),(R (R Z6867 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3266 63),(R Z7848 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4702,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1791,Z5572,Z1791,Z1791⟩,⟨Z2681,(R (R Z7050 u74 74) u82 82),Z2681,Z2681⟩,Z3542⟩,⟨⟨(R u15 Z728 15),(R Z4866 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1948 u40 40),Z5855,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2943 113),(R Z7251 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3759⟩,⟨⟨(R Z1099 u24 24),Z5034,(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R Z2238 u108 108),Z6536,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3122 u92 92) u108 108),(R (R Z7617 u40 40) u104 104),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩,(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4086,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u28 Z1290 28),(R (R Z5317 u86 86) u87 87),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2318,(R (R Z6640 u40 40) u104 104),Z2318,Z2318⟩,⟨Z3194,(R Z7736 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z200 1),(R Z4410 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1509,(R Z5452 u87 87),Z1509,Z1509⟩,⟨(R u113 Z2535 113),(R Z6915 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3335⟩,⟨⟨(R u79 Z544 79),(R Z4747 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1834,(R Z5650 u120 120),Z1834,Z1834⟩,⟨(R u113 Z2745 113),(R (R Z7123 u74 74) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4948 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u40 40),(R Z6012 u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3001 106),(R Z7291 u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4262 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1308,(R (R Z5337 u86 86) u120 120),Z1308,Z1308⟩,⟨(R u106 Z2375 106),(R Z6738 u74 74),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3220,Z7766,Z3220,Z3220⟩⟩,⟨⟨Z263,Z4496,Z263,Z263⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96),(R Z5501 u87 87),(R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96)⟩,⟨(R u113 Z2569 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3412⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R Z4801 u72 72) u87 87),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1886,(R Z5776 u120 120),Z1886,Z1886⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z7183 u82 82) u108 108),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3680⟩,⟨⟨(R Z969 u87 87),Z4974,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2108 u42 42),(R Z6168 u74 74),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3042,Z7441,Z3042,Z3042⟩,Z3849⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R Z4300 u86 86),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1387,(R Z5385 u86 86),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6790,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z7820 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4620,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u106 Z1749 106),(R Z5548 u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2633 113),Z7025,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3500⟩,⟨⟨(R u79 Z659 79),(R Z4825 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1923,Z5810,Z1923,Z1923⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7221 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3726⟩,⟨⟨(R Z1074 u86 86),Z5019,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R Z6268 u40 40) u104 104),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u28 Z3084 28),(R (R Z7581 u40 40) u104 104),(R u28 Z3084 28),(R u28 Z3084 28)⟩,Z3883⟩⟩,⟨⟨⟨Z146,(R Z4356 u87 87),Z146,Z146⟩,⟨Z1470,(R Z5419 u87 87),Z1470,Z1470⟩,⟨(R u49 Z2509 49),(R Z6885 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z455 u74 74),Z4718,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1800,Z5577,Z1800,Z1800⟩,⟨(R u84 Z2688 84),(R Z7058 u74 74),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3557⟩,⟨⟨(R u15 Z734 15),(R Z4892 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1958,Z5859,Z1958,Z1958⟩,⟨(R u113 Z2953 113),(R Z7257 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3763⟩,⟨⟨Z1236,(R Z5044 u120 120),Z1236,Z1236⟩,⟨Z2248,Z6548,Z2248,Z2248⟩,⟨(R u63 Z3128 63),Z7688,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4108,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1296,(R (R Z5323 u86 86) u87 87),Z1296,Z1296⟩,⟨Z2343,(R (R Z6647 u40 40) u104 104),Z2343,Z2343⟩,⟨Z3198,(R Z7743 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z221 65),Z4418,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5470 u87 87) u120 120),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u113 Z2540 113),Z6940,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3355⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4784 u72 72) u86 86) u87 87),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1847,Z5670,Z1847,Z1847⟩,⟨Z2757,(R Z7134 u74 74),Z2757,Z2757⟩,Z3645⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4952 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2024 u104 104),(R (R Z6075 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3006,(R Z7357 u108 108),Z3006,Z3006⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4274 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1337 u74 74) u92 92),(R Z5348 u86 86),(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6753 u82 82),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3224,(R (R Z7779 u40 40) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4506,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5506 u87 87) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z7001,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3434⟩,⟨⟨(R (R (R (R Z617 u74 74) u80 80) u92 92) u108 108),(R (R (R Z4810 u72 72) u87 87) u120 120),(R (R (R (R Z617 u74 74) u80 80) u92 92) u108 108),(R (R (R (R Z617 u74 74) u80 80) u92 92) u108 108)⟩,⟨Z1896,Z5781,Z1896,Z1896⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z7193 u82 82),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3686⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),Z4987,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u106 Z2115 106),(R Z6196 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3051 127),Z7447,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3860⟩⟩,⟨⟨⟨Z113,(R (R Z4304 u86 86) u120 120),Z113,Z113⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5389 u86 86),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6837,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R (R (R Z7826 u40 40) u104 104) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z406,Z4676,Z406,Z406⟩,⟨Z1761,Z5555,Z1761,Z1761⟩,⟨Z2645,(R (R Z7037 u74 74) u82 82),Z2645,Z2645⟩,Z3517⟩,⟨⟨(R u78 Z717 78),(R (R Z4835 u72 72) u120 120),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1931,(R Z5814 u120 120),Z1931,Z1931⟩,⟨(R u49 Z2914 49),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3739⟩,⟨⟨Z1084,Z5025,Z1084,Z1084⟩,⟨Z2197,Z6292,Z2197,Z2197⟩,⟨(R u28 Z3091 28),Z7591,(R u28 Z3091 28),(R u28 Z3091 28)⟩,Z3918⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4362 u87 87),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1480,(R Z5426 u87 87),Z1480,Z1480⟩,⟨(R u49 Z2518 49),(R Z6892 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z483 u42 42),(R Z4728 u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1814,(R Z5581 u120 120),Z1814,Z1814⟩,⟨(R u49 Z2705 49),(R Z7072 u74 74),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3586⟩,⟨⟨(R u15 Z741 15),(R Z4900 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1968,(R Z5869 u120 120),Z1968,Z1968⟩,⟨Z2965,(R Z7266 u82 82),Z2965,Z2965⟩,Z3769⟩,⟨⟨Z1260,(R Z5048 u120 120),Z1260,Z1260⟩,⟨Z2252,(R (R Z6576 u40 40) u104 104),Z2252,Z2252⟩,⟨(R u127 Z3153 127),Z7697,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4058 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4253 u86 86) u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z1300 28),(R Z5327 u86 86),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2348,(R Z6656 u108 108),Z2348,Z2348⟩,⟨Z3202,(R (R Z7751 u40 40) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z232 65),Z4430,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u78 Z1532 78),(R Z5476 u87 87),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u49 Z2545 49),Z6962,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3375⟩,⟨⟨Z565,(R (R Z4790 u72 72) u86 86),Z565,Z565⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5758 u120 120),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2768,(R (R (R (R Z7153 u40 40) u74 74) u104 104) u108 108),Z2768,Z2768⟩,Z3658⟩,⟨⟨(R Z887 u20 20),(R Z4961 u87 87),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2029,(R Z6120 u74 74),Z2029,Z2029⟩,⟨Z3013,(R Z7389 u108 108),Z3013,Z3013⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4278 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1341,(R Z5359 u86 86),Z1341,Z1341⟩,⟨(R u106 (R u78 Z2387 78) 106),(R (R Z6759 u82 82) u108 108),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨Z3229,Z7794,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z308 15),(R Z4580 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5524,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2607 49),(R Z7011 u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3467⟩,⟨⟨(R u15 Z632 15),(R Z4816 u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1901,(R Z5786 u120 120),Z1901,Z1901⟩,⟨(R u63 Z2814 63),(R Z7199 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3701⟩,⟨⟨Z1038,Z4998,Z1038,Z1038⟩,⟨(R u106 Z2167 106),(R Z6212 u82 82),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3062 127),Z7459,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4314 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 Z1404 28),(R Z5406 u86 86),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2467,(R (R Z6849 u40 40) u104 104),Z2467,Z2467⟩,⟨(R u127 Z3258 127),(R (R Z7831 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4692,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1786,Z5561,Z1786,Z1786⟩,⟨(R Z2670 u20 20),(R (R Z7044 u74 74) u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3528⟩,⟨⟨(R (R u78 Z721 78) u80 80),(R Z4847 u72 72),(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨Z1941,Z5826,Z1941,Z1941⟩,⟨(R u49 Z2929 49),(R Z7246 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3747⟩,⟨⟨Z1094,Z5030,Z1094,Z1094⟩,⟨Z2229,(R (R Z6423 u40 40) u104 104),Z2229,Z2229⟩,⟨(R Z3118 u108 108),(R Z7600 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4368 u87 87),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1494 u95 95),(R Z5430 u87 87),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2527 113),(R Z6899 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3318⟩,⟨⟨(R u15 Z513 15),(R Z4737 u72 72),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1820,(R Z5585 u120 120),Z1820,Z1820⟩,⟨(R u113 Z2727 113),(R Z7097 u74 74),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3601⟩,⟨⟨(R u79 Z751 79),(R Z4938 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1972 u104 104),(R Z5960 u74 74),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2988 u42 42),(R (R (R Z7276 u40 40) u82 82) u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3793⟩,⟨⟨Z1280,Z5052,Z1280,Z1280⟩,⟨Z2262,Z6600,Z2262,Z2262⟩,⟨(R u127 Z3164 127),(R (R Z7715 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4062 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4074,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1287,(R (R Z5313 u86 86) u87 87),Z1287,Z1287⟩,⟨Z2300,(R (R (R Z6635 u40 40) u104 104) u108 108),Z2300,Z2300⟩,⟨Z3182,Z7728,Z3182,Z3182⟩⟩,⟨⟨(R Z189 u72 72),Z4406,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1500,(R Z5449 u87 87),Z1500,Z1500⟩,⟨(R u113 Z2532 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3326⟩,⟨⟨(R u15 Z531 15),(R Z4743 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1828,Z5642,Z1828,Z1828⟩,⟨(R u113 Z2739 113),(R Z7104 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3633⟩,⟨⟨(R u15 Z767 15),(R Z4944 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1990,(R (R Z6003 u40 40) u104 104),Z1990,Z1990⟩,⟨(R u106 Z2994 106),(R (R Z7286 u82 82) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4258 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1305,(R Z5334 u86 86),Z1305,Z1305⟩,⟨(R Z2369 u42 42),(R (R Z6731 u74 74) u82 82),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3212,(R Z7760 u108 108),Z3212,Z3212⟩⟩,⟨⟨Z247,(R Z4458 u120 120),Z247,Z247⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5486 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6987 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3397⟩,⟨⟨(R u28 Z585 28),(R (R Z4797 u72 72) u86 86),(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1871,Z5766,Z1871,Z1871⟩,⟨Z2787,(R (R Z7165 u74 74) u108 108),Z2787,Z2787⟩,Z3668⟩,⟨⟨(R Z941 u20 20),Z4967,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2104 u42 42),(R (R (R Z6144 u40 40) u74 74) u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3030 63),(R (R Z7437 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4294 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1361,(R (R Z5379 u86 86) u120 120),Z1361,Z1361⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6784,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R u63 Z3241 63),Z7806,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4608,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1735,Z5531,Z1735,Z1735⟩,⟨(R u113 Z2623 113),(R (R Z7020 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3495⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4822 u72 72),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1919,Z5805,Z1919,Z1919⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7218 u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3719⟩,⟨⟨(R (R Z1070 u86 86) u87 87),Z5015,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z6256,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u28 Z3075 28),(R Z7481 u108 108),(R u28 Z3075 28),(R u28 Z3075 28)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4338 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1452,(R (R Z5415 u86 86) u120 120),Z1452,Z1452⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),(R Z6876 u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,⟨(R u63 Z3267 63),Z7849,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4710 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1796,Z5573,Z1796,Z1796⟩,⟨(R u84 Z2682 84),(R (R Z7051 u74 74) u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3543⟩,⟨⟨(R u15 Z729 15),(R Z4867 u72 72),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1950 u40 40),Z5856,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2946 113),(R (R Z7252 u82 82) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3760⟩,⟨⟨(R Z1153 u24 24),Z5035,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2240 u108 108),(R (R Z6541 u40 40) u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z7624 u108 108),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩,(R (R Z4038 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4088,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u28 Z1291 28),(R (R Z5318 u86 86) u87 87),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2319,(R (R Z6643 u40 40) u104 104),Z2319,Z2319⟩,⟨Z3195,Z7739,Z3195,Z3195⟩⟩,⟨⟨(R u1 Z201 1),(R Z4411 u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1518,(R Z5453 u87 87),Z1518,Z1518⟩,⟨(R u113 Z2536 113),(R (R Z6925 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3341⟩,⟨⟨(R u79 Z545 79),(R (R Z4748 u72 72) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1838,(R Z5651 u120 120),Z1838,Z1838⟩,⟨Z2750,(R Z7128 u74 74),Z2750,Z2750⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4949 u86 86) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u40 40),Z6028,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3002,(R Z7292 u82 82),Z3002,Z3002⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4264 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1321,(R Z5338 u86 86),Z1321,Z1321⟩,⟨Z2376,(R (R (R Z6741 u40 40) u74 74) u104 104),Z2376,Z2376⟩,⟨Z3221,Z7774,Z3221,Z3221⟩⟩,⟨⟨(R Z272 u14 14),Z4498,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1659,(R (R Z5503 u87 87) u120 120),Z1659,Z1659⟩,⟨(R u113 Z2570 113),Z6995,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3417⟩,⟨⟨(R (R (R (R Z614 u74 74) u80 80) u92 92) u108 108),(R (R Z4803 u72 72) u87 87),(R (R (R (R Z614 u74 74) u80 80) u92 92) u108 108),(R (R (R (R Z614 u74 74) u80 80) u92 92) u108 108)⟩,⟨Z1892,Z5777,Z1892,Z1892⟩,⟨(R (R Z2802 u86 86) u120 120),(R Z7189 u82 82),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,Z3682⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z4975,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u106 Z2110 106),(R Z6172 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3045 127),Z7442,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4301 u86 86) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5386 u86 86),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6791,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R (R (R Z7823 u40 40) u104 104) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4638 u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u106 Z1752 106),Z5550,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2634 113),(R Z7028 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3501⟩,⟨⟨(R u79 Z660 79),(R Z4828 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1924,(R Z5811 u120 120),Z1924,Z1924⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7225 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3729⟩,⟨⟨Z1081,Z5020,Z1081,Z1081⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨Z3085,Z7587,Z3085,Z3085⟩,Z3884⟩⟩,⟨⟨⟨Z152,(R (R Z4358 u87 87) u120 120),Z152,Z152⟩,⟨Z1471,(R Z5421 u87 87),Z1471,Z1471⟩,⟨(R u49 Z2510 49),(R Z6886 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z480 u14 14),Z4720,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1810,(R Z5578 u120 120),Z1810,Z1810⟩,⟨(R u84 Z2689 84),(R (R (R Z7061 u40 40) u74 74) u104 104),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3581⟩,⟨⟨(R u15 Z735 15),(R Z4894 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1959,(R Z5860 u120 120),Z1959,Z1959⟩,⟨(R u113 Z2955 113),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3764⟩,⟨⟨Z1254,Z5045,Z1254,Z1254⟩,⟨Z2249,(R Z6552 u108 108),Z2249,Z2249⟩,⟨(R u63 Z3136 63),(R (R Z7690 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4046 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4112 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1297,(R (R (R Z5324 u86 86) u87 87) u120 120),Z1297,Z1297⟩,⟨Z2344,(R (R Z6648 u40 40) u104 104),Z2344,Z2344⟩,⟨Z3199,(R (R Z7748 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z225 65),Z4419,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1527 96),(R Z5471 u87 87),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u49 Z2542 49),(R Z6941 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3357⟩,⟨⟨(R u79 Z556 79),(R (R Z4785 u72 72) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1848,Z5703,Z1848,Z1848⟩,⟨Z2764,(R Z7135 u74 74),Z2764,Z2764⟩,Z3647⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4957 u87 87),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2025 u104 104),(R (R Z6076 u40 40) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z3007 106),(R Z7365 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4275 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u92 92),(R (R Z5349 u86 86) u120 120),(R (R (R Z1338 u74 74) u82 82) u92 92),(R (R (R Z1338 u74 74) u82 82) u92 92)⟩,⟨(R u78 Z2383 78),(R Z6754 u82 82),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3226,(R (R Z7780 u40 40) u104 104),Z3226,Z3226⟩⟩,⟨⟨Z300,Z4510,Z300,Z300⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5508 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),Z7007,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3460⟩,⟨⟨Z618,(R (R Z4811 u72 72) u87 87),Z618,Z618⟩,⟨Z1897,(R Z5783 u120 120),Z1897,Z1897⟩,⟨Z2806,(R (R (R Z7195 u40 40) u82 82) u104 104),Z2806,Z2806⟩,Z3688⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z4988 u120 120),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u106 Z2116 106),(R Z6200 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3056 127),Z7450,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4306 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1393 u95 95),(R (R Z5394 u86 86) u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6839,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7827 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4680,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1765,(R Z5556 u120 120),Z1765,Z1765⟩,⟨Z2647,(R (R Z7038 u74 74) u82 82),Z2647,Z2647⟩,Z3521⟩,⟨⟨(R (R u78 (R Z718 u74 74) 78) u80 80),(R Z4836 u72 72),(R (R u78 (R Z718 u74 74) 78) u80 80),(R (R u78 (R Z718 u74 74) 78) u80 80)⟩,⟨Z1932,(R Z5815 u120 120),Z1932,Z1932⟩,⟨(R u49 Z2920 49),(R (R Z7243 u82 82) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3742⟩,⟨⟨Z1085,(R Z5026 u120 120),Z1085,Z1085⟩,⟨Z2198,(R (R Z6323 u40 40) u104 104),Z2198,Z2198⟩,⟨Z3092,(R Z7592 u108 108),Z3092,Z3092⟩,(R Z3974 u72 72)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4363 u87 87),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1481,(R Z5427 u87 87),Z1481,Z1481⟩,⟨(R u49 Z2524 49),(R (R (R Z6894 u40 40) u74 74) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4732,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1815,Z5582,Z1815,Z1815⟩,⟨(R u49 Z2706 49),(R (R (R Z7075 u40 40) u74 74) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3589⟩,⟨⟨(R u79 Z747 79),(R (R Z4901 u72 72) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1969,(R Z5870 u120 120),Z1969,Z1969⟩,⟨Z2966,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),Z2966,Z2966⟩,Z3771⟩,⟨⟨Z1262,Z5049,Z1262,Z1262⟩,⟨Z2259,Z6580,Z2259,Z2259⟩,⟨(R u127 Z3154 127),Z7706,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4059 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4254 u86 86) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z1301 28),(R Z5328 u86 86),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2350,(R Z6679 u108 108),Z2350,Z2350⟩,⟨Z3203,(R (R Z7752 u40 40) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z237 65),Z4436,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5477 u87 87),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u49 Z2546 49),Z6970,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3378⟩,⟨⟨(R u28 Z568 28),(R (R Z4791 u72 72) u86 86),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5759,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2769,(R (R (R Z7155 u40 40) u74 74) u104 104),Z2769,Z2769⟩,Z3661⟩,⟨⟨(R Z888 u20 20),(R Z4962 u87 87),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2083,(R Z6128 u74 74),Z2083,Z2083⟩,⟨Z3018,(R Z7391 u108 108),Z3018,Z3018⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4279 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z1343 28),(R (R Z5360 u86 86) u120 120),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2388,(R Z6761 u82 82),Z2388,Z2388⟩,⟨(R u63 Z3234 63),(R (R (R Z7798 u40 40) u104 104) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4584,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5527,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2609 49),(R (R Z7016 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3488⟩,⟨⟨(R u15 Z634 15),(R Z4817 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1905,(R Z5787 u120 120),Z1905,Z1905⟩,⟨(R u63 Z2815 63),(R Z7200 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3703⟩,⟨⟨Z1045,(R Z4999 u120 120),Z1045,Z1045⟩,⟨(R u106 Z2168 106),(R (R Z6216 u82 82) u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3063 127),(R (R (R Z7469 u40 40) u104 104) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4318 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 Z1410 28),(R (R Z5409 u86 86) u120 120),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2475 u40 40),Z6854,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3260 127),(R (R Z7832 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4696,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1787,Z5562,Z1787,Z1787⟩,⟨(R Z2671 u20 20),(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3536⟩,⟨⟨(R (R u78 (R Z723 u74 74) 78) u80 80),(R Z4862 u72 72),(R (R u78 (R Z723 u74 74) 78) u80 80),(R (R u78 (R Z723 u74 74) 78) u80 80)⟩,⟨Z1942,Z5828,Z1942,Z1942⟩,⟨(R u49 Z2932 49),(R Z7247 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3749⟩,⟨⟨Z1095,Z5031,Z1095,Z1095⟩,⟨Z2235,(R (R Z6424 u40 40) u104 104),Z2235,Z2235⟩,⟨(R Z3119 u92 92),(R (R Z7605 u40 40) u104 104),(R Z3119 u92 92),(R Z3119 u92 92)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4374,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1495 u95 95),(R Z5439 u87 87),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2528 113),(R Z6902 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3320⟩,⟨⟨(R u15 Z517 15),(R Z4738 u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1821,Z5586,Z1821,Z1821⟩,⟨(R u113 Z2731 113),(R Z7098 u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3602⟩,⟨⟨(R u79 Z753 79),(R Z4939 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1973 u104 104),(R Z5964 u82 82),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2989 u42 42),(R (R (R Z7277 u40 40) u82 82) u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3794⟩,⟨⟨Z1282,Z5053,Z1282,Z1282⟩,⟨(R Z2263 u42 42),(R (R Z6603 u40 40) u104 104),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3165 127),(R (R Z7716 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4063 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4076,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1288,(R (R Z5314 u86 86) u87 87),Z1288,Z1288⟩,⟨Z2303,(R (R (R Z6636 u40 40) u104 104) u108 108),Z2303,Z2303⟩,⟨Z3185,Z7733,Z3185,Z3185⟩⟩,⟨⟨Z194,Z4408,Z194,Z194⟩,⟨Z1505,(R Z5450 u87 87),Z1505,Z1505⟩,⟨(R u113 Z2533 113),(R Z6911 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3327⟩,⟨⟨(R u79 Z539 79),(R Z4745 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1832,(R Z5647 u120 120),Z1832,Z1832⟩,⟨(R u113 Z2743 113),(R Z7105 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3635⟩,⟨⟨Z811,(R Z4946 u86 86),Z811,Z811⟩,⟨(R Z1998 u40 40),(R (R Z6004 u40 40) u104 104),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2995,(R Z7288 u82 82),Z2995,Z2995⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4259 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1306,(R Z5335 u86 86),Z1306,Z1306⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z6733 u74 74),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3214,(R Z7761 u108 108),Z3214,Z3214⟩⟩,⟨⟨Z250,Z4462,Z250,Z250⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5495 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),Z6990,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3399⟩,⟨⟨Z587,(R (R Z4798 u72 72) u86 86),Z587,Z587⟩,⟨Z1873,Z5774,Z1873,Z1873⟩,⟨Z2796,(R Z7170 u74 74),Z2796,Z2796⟩,Z3670⟩,⟨⟨(R u84 Z951 84),Z4970,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2105 u42 42),(R Z6148 u74 74),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3031 63),(R Z7439 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4296 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1381,(R Z5380 u86 86),Z1381,Z1381⟩,⟨(R u106 (R u78 Z2393 78) 106),(R (R Z6786 u40 40) u104 104),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u63 Z3244 63),(R Z7810 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4612 u120 120),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1736 u42 42),Z5546,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2624 113),(R (R Z7021 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3496⟩,⟨⟨(R u79 Z656 79),(R (R Z4823 u72 72) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1920,Z5806,Z1920,Z1920⟩,⟨Z2860,(R Z7219 u82 82),Z2860,Z2860⟩,Z3721⟩,⟨⟨(R (R Z1071 u86 86) u87 87),Z5017,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z6264,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3079,Z7484,Z3079,Z3079⟩,Z3880⟩⟩,⟨⟨⟨Z139,(R Z4346 u87 87),Z139,Z139⟩,⟨Z1456,(R (R Z5416 u86 86) u120 120),Z1456,Z1456⟩,⟨(R (R Z2504 u80 80) u104 104),Z6881,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨(R u63 Z3269 63),Z7851,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4712 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1797,(R Z5574 u120 120),Z1797,Z1797⟩,⟨(R u84 Z2683 84),(R (R Z7052 u74 74) u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3553⟩,⟨⟨(R u15 Z730 15),(R Z4889 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1956,(R Z5857 u120 120),Z1956,Z1956⟩,⟨(R u113 Z2947 113),(R Z7254 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3761⟩,⟨⟨(R Z1154 u24 24),Z5042,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,(R (R Z6543 u40 40) u104 104),Z2241,Z2241⟩,⟨Z3124,Z7631,Z3124,Z3124⟩,(R (R Z4040 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4098,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z1292 28),(R (R Z5319 u86 86) u87 87),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2326,(R (R Z6644 u40 40) u104 104),Z2326,Z2326⟩,⟨Z3196,(R (R Z7741 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z211 1),(R Z4412 u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5467 u87 87),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u113 Z2537 113),Z6935,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3347⟩,⟨⟨(R u79 Z550 79),(R Z4749 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1839 u40 40),Z5652,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2753,(R (R (R Z7130 u40 40) u74 74) u104 104),Z2753,Z2753⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4950 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,Z6040,Z2015,Z2015⟩,⟨(R u106 Z3003 106),(R (R Z7325 u40 40) u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4266 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u92 92),(R Z5339 u86 86),(R (R (R Z1335 u74 74) u82 82) u92 92),(R (R (R Z1335 u74 74) u82 82) u92 92)⟩,⟨(R u106 Z2379 106),(R Z6746 u74 74),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3222,(R (R Z7776 u40 40) u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u78 Z282 78),(R Z4502 u120 120),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5504 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6996 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3418⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),(R (R Z4804 u72 72) u87 87),(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,⟨Z1893,Z5778,Z1893,Z1893⟩,⟨(R (R Z2803 u86 86) u120 120),(R Z7191 u82 82),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,Z3683⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z4976 u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u106 Z2112 106),(R Z6184 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3049 127),Z7444,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4302 u86 86) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5387 u86 86) u120 120),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6832 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R (R (R Z7824 u40 40) u104 104) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4646,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u106 Z1753 106),Z5553,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2635 113),(R Z7029 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3505⟩,⟨⟨(R u78 Z705 78),(R Z4832 u72 72),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1929,Z5812,Z1929,Z1929⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7226 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3733⟩,⟨⟨Z1082,Z5023,Z1082,Z1082⟩,⟨Z2191,(R Z6276 u108 108),Z2191,Z2191⟩,⟨(R u28 Z3086 28),Z7588,(R u28 Z3086 28),(R u28 Z3086 28)⟩,Z3885⟩⟩,⟨⟨⟨Z159,(R (R Z4360 u87 87) u120 120),Z159,Z159⟩,⟨Z1478,(R Z5422 u87 87),Z1478,Z1478⟩,⟨(R u49 Z2511 49),(R Z6888 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R (R Z481 u14 14) u42 42),(R Z4722 u120 120),(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1812,Z5579,Z1812,Z1812⟩,⟨(R u84 Z2693 84),(R Z7066 u74 74),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3582⟩,⟨⟨(R u15 Z738 15),(R (R Z4898 u72 72) u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1960,Z5862,Z1960,Z1960⟩,⟨(R u113 Z2956 113),(R (R Z7260 u82 82) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3765⟩,⟨⟨Z1256,Z5046,Z1256,Z1256⟩,⟨Z2250,Z6572,Z2250,Z2250⟩,⟨(R u63 Z3137 63),Z7691,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4116,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1298,(R (R Z5325 u86 86) u87 87),Z1298,Z1298⟩,⟨Z2345,(R (R Z6651 u40 40) u104 104),Z2345,Z2345⟩,⟨Z3200,(R (R (R Z7749 u40 40) u104 104) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z226 65),Z4420,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5472 u87 87),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u49 Z2543 49),Z6944,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3359⟩,⟨⟨(R u79 Z557 79),(R (R Z4786 u72 72) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1854,Z5755,Z1854,Z1854⟩,⟨Z2766,(R (R Z7140 u74 74) u108 108),Z2766,Z2766⟩,Z3649⟩,⟨⟨(R Z885 u20 20),(R Z4958 u87 87),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2027 u104 104),(R (R Z6104 u74 74) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3010 106),(R (R (R Z7378 u40 40) u104 104) u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4276 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1339 u74 74) u82 82),(R Z5350 u86 86),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨(R u78 Z2384 78),(R Z6755 u82 82),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3227,(R Z7782 u108 108),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z302 15),Z4568,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5522,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3464⟩,⟨⟨(R u15 Z630 15),(R Z4813 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1899,Z5784,Z1899,Z1899⟩,⟨(R u63 Z2808 63),(R (R Z7197 u82 82) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3697⟩,⟨⟨Z1023,Z4993,Z1023,Z1023⟩,⟨(R u106 Z2119 106),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3057 127),Z7451,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4308 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 Z1397 28),(R Z5404 u86 86),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6841 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z7828 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4682 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1770,Z5558,Z1770,Z1770⟩,⟨Z2664,(R (R Z7040 u74 74) u82 82),Z2664,Z2664⟩,Z3524⟩,⟨⟨(R (R u78 (R Z719 u74 74) 78) u80 80),(R Z4837 u72 72),(R (R u78 (R Z719 u74 74) 78) u80 80),(R (R u78 (R Z719 u74 74) 78) u80 80)⟩,⟨Z1933,Z5816,Z1933,Z1933⟩,⟨(R u49 Z2921 49),(R Z7244 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3745⟩,⟨⟨Z1086,Z5027,Z1086,Z1086⟩,⟨Z2212,(R (R Z6324 u40 40) u104 104),Z2212,Z2212⟩,⟨Z3099,Z7597,Z3099,Z3099⟩,(R (R Z3986 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4364 u87 87),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1482,(R (R Z5428 u87 87) u120 120),Z1482,Z1482⟩,⟨(R u113 Z2525 113),(R (R Z6896 u74 74) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R (R Z485 u14 14) u42 42),(R (R Z4735 u72 72) u86 86),(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨Z1817,Z5583,Z1817,Z1817⟩,⟨(R u49 Z2707 49),(R (R Z7077 u74 74) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3591⟩,⟨⟨(R u79 Z748 79),(R Z4903 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1970,Z5871,Z1970,Z1970⟩,⟨Z2978,(R (R (R Z7274 u40 40) u82 82) u104 104),Z2978,Z2978⟩,Z3773⟩,⟨⟨Z1264,Z5050,Z1264,Z1264⟩,⟨Z2260,(R Z6584 u108 108),Z2260,Z2260⟩,⟨(R u127 Z3162 127),(R (R (R Z7713 u40 40) u104 104) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4060 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4255 u86 86) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z1302 28),(R Z5330 u86 86),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2351,(R Z6684 u108 108),Z2351,Z2351⟩,⟨Z3208,(R (R Z7753 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z238 65),Z4446,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1539 96),(R (R Z5478 u87 87) u120 120),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u49 Z2547 49),Z6983,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3380⟩,⟨⟨(R u28 Z579 28),(R (R Z4793 u72 72) u86 86),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R Z1868 u108 108),Z5760,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2773,(R (R (R Z7156 u40 40) u74 74) u104 104),Z2773,Z2773⟩,Z3663⟩,⟨⟨Z889,(R (R Z4963 u87 87) u120 120),Z889,Z889⟩,⟨Z2096,(R Z6132 u74 74),Z2096,Z2096⟩,⟨(R u63 Z3019 63),(R (R Z7416 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4280 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z1350 28),(R Z5373 u86 86),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u78 Z2389 78),(R Z6762 u82 82),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u63 Z3235 63),(R (R Z7799 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4588,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1712,Z5528,Z1712,Z1712⟩,⟨(R u49 Z2610 49),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3489⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4818 u72 72),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1906,Z5788,Z1906,Z1906⟩,⟨(R u63 Z2826 63),(R Z7201 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3704⟩,⟨⟨Z1046,Z5000,Z1046,Z1046⟩,⟨(R u106 Z2170 106),(R Z6228 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3068,(R (R Z7470 u40 40) u104 104),Z3068,Z3068⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4322 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u28 (R Z1418 u20 20) 28),(R (R Z5412 u86 86) u120 120),(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨Z2477,(R (R (R Z6864 u40 40) u104 104) u108 108),Z2477,Z2477⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7844 u108 108),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z429,(R Z4698 u120 120),Z429,Z429⟩,⟨Z1788,(R Z5563 u120 120),Z1788,Z1788⟩,⟨(R Z2672 u20 20),(R (R Z7047 u74 74) u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3538⟩,⟨⟨(R u15 Z726 15),(R Z4864 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1943,Z5853,Z1943,Z1943⟩,⟨Z2935,(R Z7248 u82 82),Z2935,Z2935⟩,Z3756⟩,⟨⟨Z1096,Z5032,Z1096,Z1096⟩,⟨(R Z2236 u108 108),(R Z6432 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R (R Z7613 u40 40) u104 104) u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨Z182,Z4400,Z182,Z182⟩,⟨(R Z1496 u95 95),(R (R Z5440 u87 87) u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2529 113),(R Z6904 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3321⟩,⟨⟨(R u15 Z518 15),(R Z4739 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1822,(R Z5614 u120 120),Z1822,Z1822⟩,⟨(R u113 Z2732 113),(R (R (R Z7100 u40 40) u74 74) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3613⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4940 u86 86),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R Z1974 u104 104),Z5980,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2990 u42 42),(R (R Z7283 u82 82) u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3797⟩,⟨⟨Z1283,(R Z5054 u120 120),Z1283,Z1283⟩,⟨(R Z2264 u42 42),(R (R Z6604 u40 40) u104 104),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 Z3166 127),(R (R Z7717 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4064 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4084,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z1289 28),(R (R Z5315 u86 86) u87 87),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2304,(R (R Z6639 u40 40) u104 104),Z2304,Z2304⟩,⟨Z3188,(R (R Z7734 u40 40) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u1 Z199 1),(R Z4409 u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1507,(R (R Z5451 u87 87) u120 120),Z1507,Z1507⟩,⟨(R u113 Z2534 113),(R (R Z6912 u82 82) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3328⟩,⟨⟨(R u79 Z543 79),(R Z4746 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1833,Z5649,Z1833,Z1833⟩,⟨(R u113 Z2744 113),(R (R (R Z7121 u40 40) u74 74) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4947 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1999 u40 40),Z6008,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u106 Z2997 106),(R Z7290 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4260 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1307,(R Z5336 u86 86),Z1307,Z1307⟩,⟨(R (R Z2373 u14 14) u42 42),(R Z6737 u74 74),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨Z3218,Z7764,Z3218,Z3218⟩⟩,⟨⟨Z259,Z4492,Z259,Z259⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5497 u87 87),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2568 113),Z6992,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3410⟩,⟨⟨(R (R (R Z612 u74 74) u80 80) u92 92),(R (R Z4799 u72 72) u87 87),(R (R (R Z612 u74 74) u80 80) u92 92),(R (R (R Z612 u74 74) u80 80) u92 92)⟩,⟨Z1885,Z5775,Z1885,Z1885⟩,⟨(R Z2800 u120 120),(R (R (R Z7181 u40 40) u82 82) u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3672⟩,⟨⟨(R u84 Z952 84),Z4973,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2107 u42 42),(R (R Z6152 u74 74) u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3037 63),Z7440,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4298 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1382,(R Z5381 u86 86),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6788 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),(R (R (R Z7818 u40 40) u104 104) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4616,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1737 u42 42),Z5547,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2632 113),Z7024,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3498⟩,⟨⟨(R u79 Z657 79),(R Z4824 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1922,(R Z5808 u120 120),Z1922,Z1922⟩,⟨(R Z2880 u40 40),(R (R (R Z7220 u40 40) u82 82) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3725⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R Z5018 u120 120),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R (R Z6267 u40 40) u104 104),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u28 Z3080 28),Z7486,(R u28 Z3080 28),(R u28 Z3080 28)⟩,Z3881⟩⟩,⟨⟨⟨Z141,(R Z4352 u87 87),Z141,Z141⟩,⟨Z1467,(R Z5417 u86 86),Z1467,Z1467⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R Z6884 u74 74) u82 82),(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,⟨(R u63 Z3270 63),Z7852,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4716,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1798,Z5576,Z1798,Z1798⟩,⟨Z2687,(R Z7055 u74 74),Z2687,Z2687⟩,Z3555⟩,⟨⟨(R u15 Z732 15),(R Z4890 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1957,Z5858,Z1957,Z1957⟩,⟨(R u113 Z2952 113),(R Z7255 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3762⟩,⟨⟨Z1235,Z5043,Z1235,Z1235⟩,⟨Z2247,(R (R Z6544 u40 40) u104 104),Z2247,Z2247⟩,⟨(R u63 Z3127 63),Z7632,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4042 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4100,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1293,(R (R Z5321 u86 86) u87 87),Z1293,Z1293⟩,⟨Z2342,(R (R Z6645 u40 40) u104 104),Z2342,Z2342⟩,⟨Z3197,Z7742,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z213 1),Z4417,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1525 u14 14),(R Z5468 u87 87),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u113 Z2538 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3352⟩,⟨⟨(R u79 Z551 79),(R Z4750 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1843 u40 40),(R Z5669 u120 120),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2755,(R (R Z7132 u74 74) u108 108),Z2755,Z2755⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4951 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2022,Z6068,Z2022,Z2022⟩,⟨(R u106 Z3005 106),(R (R Z7355 u40 40) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4273 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5346 u86 86),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u106 Z2380 106),(R Z6749 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3223,(R (R (R Z7777 u40 40) u104 104) u108 108),Z3223,Z3223⟩⟩,⟨⟨(R u78 Z291 78),(R Z4504 u120 120),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5505 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2573 113),Z6998,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3420⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z4807 u72 72) u87 87),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1894,(R Z5780 u120 120),Z1894,Z1894⟩,⟨(R Z2804 u86 86),(R Z7192 u82 82),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3684⟩,⟨⟨(R u84 Z1006 84),Z4978,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u106 Z2113 106),(R Z6192 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3050 127),(R (R Z7446 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4303 u86 86) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5388 u86 86),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6834 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),(R (R (R Z7825 u40 40) u104 104) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4648,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u106 Z1756 106),Z5554,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2636 113),Z7035,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3506⟩,⟨⟨(R u78 Z706 78),(R Z4834 u72 72),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1930,Z5813,Z1930,Z1930⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7238 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3735⟩,⟨⟨Z1083,Z5024,Z1083,Z1083⟩,⟨Z2193,Z6280,Z2193,Z2193⟩,⟨(R u28 Z3087 28),(R (R Z7590 u40 40) u104 104),(R u28 Z3087 28),(R u28 Z3087 28)⟩,(R Z3911 u86 86)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4361 u87 87),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1479,(R Z5423 u87 87),Z1479,Z1479⟩,⟨(R u49 Z2515 49),(R Z6891 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R (R Z482 u14 14) u42 42),(R Z4726 u120 120),(R (R Z482 u14 14) u42 42),(R (R Z482 u14 14) u42 42)⟩,⟨Z1813,Z5580,Z1813,Z1813⟩,⟨(R Z2694 u120 120),(R Z7069 u74 74),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3585⟩,⟨⟨(R u15 Z739 15),(R Z4899 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1967,(R Z5863 u120 120),Z1967,Z1967⟩,⟨(R u113 Z2958 113),(R Z7262 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3767⟩,⟨⟨Z1259,Z5047,Z1259,Z1259⟩,⟨Z2251,(R (R Z6575 u40 40) u104 104),Z2251,Z2251⟩,⟨(R u63 Z3140 63),Z7695,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4057 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4120,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1299 28),(R (R Z5326 u86 86) u87 87),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2347,(R (R Z6652 u40 40) u104 104),Z2347,Z2347⟩,⟨Z3201,(R (R Z7750 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z227 65),Z4422,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1530 96),(R Z5475 u87 87),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2544 49),Z6961,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3372⟩,⟨⟨Z562,(R (R Z4789 u72 72) u86 86),Z562,Z562⟩,⟨Z1860,Z5757,Z1860,Z1860⟩,⟨Z2767,(R Z7142 u74 74),Z2767,Z2767⟩,Z3656⟩,⟨⟨(R Z886 u20 20),(R Z4960 u87 87),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z2028 u104 104),(R Z6108 u74 74),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3011 106),(R Z7383 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4277 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u92 92),(R Z5351 u86 86),(R (R (R Z1340 u74 74) u82 82) u92 92),(R (R (R Z1340 u74 74) u82 82) u92 92)⟩,⟨(R u106 Z2385 106),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3228,(R Z7789 u108 108),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z305 15),Z4576,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5523,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z7010,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3465⟩,⟨⟨(R u15 Z631 15),(R Z4814 u72 72),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1900,Z5785,Z1900,Z1900⟩,⟨(R u63 Z2811 63),(R Z7198 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3699⟩,⟨⟨Z1025,Z4997,Z1025,Z1025⟩,⟨Z2135,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z7458,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4310 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z1398 28),(R (R Z5405 u86 86) u120 120),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2454,Z6846,Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R (R Z7830 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4688,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1774,Z5560,Z1774,Z1774⟩,⟨Z2668,(R (R Z7043 u74 74) u82 82),Z2668,Z2668⟩,Z3525⟩,⟨⟨(R (R u78 (R Z720 u74 74) 78) u80 80),(R (R Z4846 u72 72) u120 120),(R (R u78 (R Z720 u74 74) 78) u80 80),(R (R u78 (R Z720 u74 74) 78) u80 80)⟩,⟨Z1934,Z5824,Z1934,Z1934⟩,⟨(R u49 Z2927 49),(R Z7245 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3746⟩,⟨⟨Z1093,Z5028,Z1093,Z1093⟩,⟨Z2214,Z6416,Z2214,Z2214⟩,⟨Z3108,Z7599,Z3108,Z3108⟩,(R (R Z3988 u72 72) u86 86)⟩⟩,⟨⟨⟨Z176,(R Z4366 u87 87),Z176,Z176⟩,⟨Z1491,(R Z5429 u87 87),Z1491,Z1491⟩,⟨(R u113 Z2526 113),(R Z6898 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3317⟩,⟨⟨Z512,(R (R Z4736 u72 72) u87 87),Z512,Z512⟩,⟨Z1818,(R Z5584 u120 120),Z1818,Z1818⟩,⟨(R u49 Z2719 49),(R Z7080 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3595⟩,⟨⟨(R u79 Z750 79),(R (R Z4937 u86 86) u87 87),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1971 u104 104),(R Z5872 u120 120),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2986 u42 42),(R (R (R Z7275 u40 40) u82 82) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3774⟩,⟨⟨Z1267,(R Z5051 u120 120),Z1267,Z1267⟩,⟨Z2261,Z6588,Z2261,Z2261⟩,⟨(R u127 Z3163 127),(R (R Z7714 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4061 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4256 u86 86) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z1303 28),(R Z5331 u86 86),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2356,(R Z6688 u108 108),Z2356,Z2356⟩,⟨Z3210,(R Z7754 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z239 65),Z4448,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5479 u87 87),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u49 Z2548 49),(R (R Z6985 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3392⟩,⟨⟨Z580,(R (R Z4795 u72 72) u86 86),Z580,Z580⟩,⟨(R (R Z1869 u104 104) u108 108),Z5762,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2776,(R (R (R Z7157 u40 40) u74 74) u104 104),Z2776,Z2776⟩,Z3665⟩,⟨⟨Z917,(R Z4964 u87 87),Z917,Z917⟩,⟨Z2099,(R Z6136 u74 74),Z2099,Z2099⟩,⟨(R u63 Z3024 63),Z7422,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4282 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1356,(R Z5376 u86 86),Z1356,Z1356⟩,⟨(R u78 Z2390 78),Z6782,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u63 Z3237 63),(R (R Z7800 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4600,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1733 u42 42),(R Z5529 u120 120),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2621 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3491⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4820 u72 72),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1913,Z5802,Z1913,Z1913⟩,⟨(R u127 Z2846 127),(R Z7216 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3706⟩,⟨⟨Z1048,Z5001,Z1048,Z1048⟩,⟨(R u106 Z2179 106),(R Z6232 u82 82),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3071,(R (R Z7472 u40 40) u104 104),Z3071,Z3071⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4332 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),(R Z5413 u86 86),(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨(R Z2478 u40 40),(R (R Z6866 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3265 63),(R Z7846 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4700 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1789,Z5565,Z1789,Z1789⟩,⟨(R Z2673 u20 20),(R (R (R Z7048 u74 74) u82 82) u108 108),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3540⟩,⟨⟨(R u15 Z727 15),(R (R Z4865 u72 72) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1944,(R Z5854 u120 120),Z1944,Z1944⟩,⟨(R u113 Z2940 113),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3758⟩,⟨⟨(R Z1098 u24 24),(R Z5033 u120 120),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z2237 u108 108),(R (R Z6507 u40 40) u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R Z7616 u40 40) u104 104),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4402,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1497 u95 95),(R Z5442 u87 87),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2530 113),(R Z6906 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3324⟩,⟨⟨(R u15 Z519 15),(R Z4741 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1826,Z5616,Z1826,Z1826⟩,⟨(R u113 Z2733 113),(R Z7101 u74 74),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3620⟩,⟨⟨(R u15 Z763 15),(R Z4942 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1975,Z5992,Z1975,Z1975⟩,⟨(R Z2991 u42 42),(R (R Z7284 u82 82) u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3799⟩,⟨⟨Z1285,(R Z5055 u120 120),Z1285,Z1285⟩,⟨(R Z2266 u42 42),(R (R Z6631 u40 40) u104 104),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3175,(R Z7725 u108 108),Z3175,Z3175⟩,Z4068⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21993 ok21993)
