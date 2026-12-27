import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s33750 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457357) (lf 7748380189865518874644) (lf 90117)) (node (lf 1319055) (lf 9150666003643397701648) (lf 120960776290386) (lf 1319055)) (node (lf 1053955576194228362) (lf 864793389479493690) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16443662547) (lf 1044940128856637490) (lf 16443662547) (lf 16443662547))) (node (node (lf 79174032212100) (lf 3219847) (lf 1044926379994693668) (lf 79174032212100)) (node (lf 57728185999397) (lf 1080949679992406044) (lf 57728185999397) (lf 57728185999397)) (node (lf 1540295950055694358) (lf 131948912312404) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 141303956283609) (lf 14967079128) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5570453523) (lf 1135002774548742190) (lf 990893084231794726) (lf 5570453523)) (node (lf 65424633258023) (lf 963870381587218472) (lf 65424633258023) (lf 65424633258023)) (node (lf 942187) (lf 111063492804620) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 990883186613731336) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 119307280507017) (lf 8855121781696298680336) (lf 120960776028210) (lf 119307280507017)) (node (lf 2072769) (lf 7896134300734210031662) (lf 2072769) (lf 2072769)) (node (lf 136355549880548) (lf 115461539381284) (lf 136355549880548) (lf 136355549880548)) (node (lf 3178789) (lf 14495809548) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3473751) (lf 7453286327881157722132) (lf 1204363)) (node (lf 4362346525) (lf 83569326489624) (lf 1099005860212736104) (lf 4362346525)) (node (lf 12322920488879339945998) (lf 8855365002464456196160) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727329300533) (lf 1044957721445335096) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 42332338626571) (lf 89619861667856) (lf 97863783039012) (lf 42332338626571)) (node (lf 11142328850567594852366) (lf 7084369465202851627036) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1794139) (lf 105012487356424) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 134155385667700) (lf 8389615707) (lf 8389615707))) (node (node (lf 29139004497941) (lf 138549404860468) (lf 120957420011558) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 981890277923356712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258149) (lf 134153237331980) (lf 7047258149) (lf 7047258149)) (node (lf 17248952513) (lf 7453313342881852227592) (lf 17248952513) (lf 17248952513))) (node (node (lf 7969822190145161576584) (lf 79171279978512) (lf 909828287046959160) (lf 7969822190145161576584)) (node (lf 1441222253865320480) (lf 100062001020980) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13429734148749317144652) (lf 134153237332004) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3260715) (lf 1044932977064558604) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221568645) (lf 3228003) (lf 7748515297854340235284) (lf 13221568645)) (node (lf 319523) (lf 819738700702728216) (lf 319523) (lf 319523)) (node (lf 16107815056) (lf 9298140903429819285568) (lf 16107815056) (lf 16107815056)) (node (lf 2023543) (lf 1044957722250641476) (lf 2023543) (lf 2023543))) (node (node (lf 3154239495) (lf 89620666974236) (lf 1098986069003108388) (lf 3154239495)) (node (lf 30240126951443) (lf 981870486714220572) (lf 30240126951443) (lf 30240126951443)) (node (lf 8191345281055680184474) (lf 1004413776705437704) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1711436586065756268) (lf 118756382703624) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 85772108734610) (lf 963875884313002048) (lf 118760409694250) (lf 85772108734610)) (node (lf 31339638497305) (lf 136347495596072) (lf 31339638497305) (lf 31339638497305)) (node (lf 7986798631) (lf 909832138022010900) (lf 7986798631) (lf 7986798631)) (node (lf 3178765) (lf 9002920909869565952008) (lf 3178765) (lf 3178765))) (node (node (lf 14698111115) (lf 981863889644191760) (lf 972888583340376132) (lf 14698111115)) (node (lf 15302434948) (lf 112155823800372) (lf 15302434948) (lf 15302434948)) (node (lf 16040943823) (lf 1044940128051331110) (lf 16040943823) (lf 16040943823)) (node (lf 3424567) (lf 1044946171204288524) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3506545) (lf 1044953870738718740) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 83569326850072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 133605361344659) (lf 981896875395989580) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528440393833) (lf 111063493083210) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1224988445433233416) (lf 105564055535656) (lf 127550597431332) (lf 1224988445433233416)) (node (lf 31339638579221) (lf 1135002771930857512) (lf 31339638579221) (lf 31339638579221)) (node (lf 778331) (lf 105013292728332) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 666607518889443336) (lf 1007711) (lf 1007711))) (node (node (lf 14429905047) (lf 117653516222531) (lf 7231952437086679138354) (lf 14429905047)) (node (lf 1531963) (lf 1116988373152989230) (lf 1531963) (lf 1531963)) (node (lf 62129454227497) (lf 122605479493652) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408153) (lf 801722100888010764) (lf 3408153) (lf 3408153))) (node (node (lf 14832345237) (lf 8855301925681393827856) (lf 1044942872938086468) (lf 14832345237)) (node (lf 58829979623499) (lf 8043645207327418089526) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194345) (lf 14764728362) (lf 16175194345) (lf 16175194345)) (node (lf 3522881) (lf 747678904554389524) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155655) (lf 3490127) (lf 747678909252026388) (lf 155655)) (node (lf 1269903) (lf 7084252369413516525592) (lf 1044950569519480914) (lf 1269903)) (node (lf 59928551710789) (lf 927843784262795322) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315731) (lf 882810542673657912) (lf 16846315731) (lf 16846315731))) (node (node (lf 1006739467) (lf 3441021) (lf 101158828195876) (lf 1006739467)) (node (lf 10920940896786378440740) (lf 6862972507520915324956) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 16577667287) (lf 1080981565830070358) (lf 16577667287) (lf 16577667287)) (node (lf 136905641107641) (lf 14496399455) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161191059) (lf 105557411659811) (lf 7748515307749944885286) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 1135007169977434152) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 14497079308) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 828737101985300488) (lf 8658067553) (lf 8658067553))) (node (node (lf 119307817394325) (lf 7084252365015470014480) (lf 1098999267303784498) (lf 119307817394325)) (node (lf 1564735) (lf 1080959575597416494) (lf 1564735) (lf 1564735)) (node (lf 7315742795) (lf 14496292900) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 134148203511820) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3473755) (lf 8560090972305744085012) (lf 1089541)) (node (lf 6509830169) (lf 7527055291976643887128) (lf 6509830169) (lf 6509830169)) (node (lf 13893197967) (lf 981890277923520576) (lf 13893197967) (lf 13893197967)) (node (lf 112434676557187077582258228) (lf 1098979471933562936) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 9887580933094851559428) (lf 837759150552727568) (lf 945857082320945188) (lf 9887580933094851559428)) (node (lf 16040452239) (lf 837755299040804892) (lf 16040452239) (lf 16040452239)) (node (lf 12765696389844702937114) (lf 1004384089891045384) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980599019) (lf 1099005865245966440) (lf 16980599019) (lf 16980599019))) (node (node (lf 46732801187861) (lf 864791188510081078) (lf 1098969576329019430) (lf 46732801187861)) (node (lf 31339772813353) (lf 1135012667535654952) (lf 31339772813353) (lf 31339772813353)) (node (lf 7852564549) (lf 122605478903828) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 8560117987306438590472) (lf 3195139) (lf 3195139))) (node (node (lf 1946378251) (lf 783705503489703952) (lf 8560235107285029503032) (lf 1946378251)) (node (lf 2105537) (lf 102260219002932) (lf 2105537) (lf 2105537)) (node (lf 1957999) (lf 860285396503117862) (lf 1957999) (lf 1957999)) (node (lf 3440943) (lf 118759604289548) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1543577607) (lf 3211625) (lf 882786898073387028) (lf 1543577607)) (node (lf 1466531) (lf 7896071238244798824472) (lf 1466531) (lf 1466531)) (node (lf 63227757764691) (lf 9150666030031676768320) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986667575) (lf 1098986074036666436) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745239183) (lf 837759151358033948) (lf 1098989367538040868) (lf 11745239183)) (node (lf 63225878437907) (lf 963856088607408156) (lf 63225878437907) (lf 63225878437907)) (node (lf 139103053766861) (lf 122610043125768) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980599005) (lf 1098953083653816328) (lf 16980599005) (lf 16980599005))) (node (node (lf 1237015) (lf 105559559266368) (lf 1098986069003108394) (lf 1237015)) (node (lf 66524816023593) (lf 119853210615848) (lf 66524816023593) (lf 66524816023593)) (node (lf 15638257831) (lf 1004418175557320724) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 120960775684104) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 1134986279256490000) (lf 9002920942854914785348) (lf 15944730714125)) (node (lf 15436792014) (lf 131948912214068) (lf 15436792014) (lf 15436792014)) (node (lf 16040714415) (lf 1098983323579875366) (lf 16040714415) (lf 16040714415)) (node (lf 3359035) (lf 115455969345548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541666164743) (lf 3277173) (lf 120956212051988) (lf 22541666164743)) (node (lf 100617059360903) (lf 8855401009271242670104) (lf 100617059360903) (lf 100617059360903)) (node (lf 133055538421906) (lf 9150666036628746534988) (lf 133055538421906) (lf 133055538421906)) (node (lf 113643749955258445950943288) (lf 1098989367538212938) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731956873) (lf 10939531304) (lf 828753594659717158) (lf 9731956873)) (node (lf 64324987412501) (lf 112155286732840) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827031) (lf 6375637004) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 801715503818375176) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 18143619751945) (lf 1135026963804553306) (lf 828760195219259442) (lf 18143619751945)) (node (lf 11585104751532957843482) (lf 7600896323561772761134) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8121098345) (lf 12818137124) (lf 8121098345) (lf 8121098345)) (node (lf 3522841) (lf 945837291111350284) (lf 3522841) (lf 3522841))) (node (node (lf 270351) (lf 7896125277042280857616) (lf 8560235117180634153034) (lf 270351)) (node (lf 99739700883462732043010058) (lf 918834385179476022) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2105585) (lf 127558314950698) (lf 2105585) (lf 2105585)) (node (lf 3260741) (lf 882786895388770324) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 882786895388819476) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 8855139800492854706200) (lf 14765719660) (lf 1564823)) (node (lf 1495237412451287052) (lf 918839883542921280) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 66528306159701) (lf 1004413779926663224) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5033287691) (lf 3359103) (lf 7248101412) (lf 5033287691)) (node (lf 58827831894059) (lf 783712103512260636) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798002144061571222) (lf 1117024657037197408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136904835801273) (lf 127558114336872) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161240211) (lf 5637570595) (lf 972888581327110182) (lf 14161240211)) (node (lf 101717107859607) (lf 102261024309288) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892515) (lf 14764728332) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 1098953083654062088) (lf 8658034753) (lf 8658034753))) (node (node (lf 101715631349897) (lf 8855139796094808195088) (lf 7748515317645549535288) (lf 101715631349897)) (node (lf 516143) (lf 1116988373153349678) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 14967078948) (lf 16846250187) (lf 16846250187)) (node (lf 3309863) (lf 118758396182540) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 7453313349478921994260) (lf 4630585349)) (node (lf 10805813401) (lf 819738698689445912) (lf 10805813401) (lf 10805813401)) (node (lf 16040714443) (lf 1135012667535818816) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028083) (lf 945863686705791044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887797112474035109892) (lf 927831143100301328) (lf 101162317971492) (lf 9887797112474035109892)) (node (lf 1433745) (lf 7896071240443822080028) (lf 1433745) (lf 1433745)) (node (lf 138003542139083) (lf 1004393985495842824) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 134148204101727) (lf 16846250203) (lf 16846250203))) (node (node (lf 83418980840616371656237074) (lf 1080963977066709046) (lf 1098976173398310954) (lf 83418980840616371656237074)) (node (lf 35737953558553) (lf 1080976068271767592) (lf 35737953558553) (lf 35737953558553)) (node (lf 15638241477) (lf 801722103908155412) (lf 15638241477) (lf 15638241477)) (node (lf 3260675) (lf 7748515291257270468616) (lf 3260675) (lf 3260675))) (node (node (lf 6107127819) (lf 783705506442493968) (lf 118759604715576) (lf 6107127819)) (node (lf 1613893) (lf 927847081589604404) (lf 1613893) (lf 1613893)) (node (lf 7584210991) (lf 882810541465698342) (lf 7584210991) (lf 7584210991)) (node (lf 3195187) (lf 1098979471933243404) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 8560199058696801173524) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 9298023787849274884120) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 63228026216531) (lf 927853679867445324) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 1004418179181199434) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222791) (lf 85768349704220) (lf 1098993765584617508) (lf 11745222791)) (node (lf 92487031319405306755432466) (lf 1134992876326617116) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138553297944780) (lf 1044940126038065160) (lf 138553297944780) (lf 138553297944780)) (node (lf 16980549853) (lf 6567707497755597504520) (lf 16980549853) (lf 16980549853))) (node (node (lf 10268893331) (lf 1116998268757762112) (lf 1044946171204288554) (lf 10268893331)) (node (lf 136902151184567) (lf 1117024657037197352) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577781927) (lf 120959098060820) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 1044956068956667912) (lf 3457297) (lf 3457297))) (node (node (lf 1279038238836817932) (lf 837748701165731856) (lf 9002956971651933814852) (lf 1279038238836817932)) (node (lf 126458200178822) (lf 138546787385396) (lf 126458200178822) (lf 126458200178822)) (node (lf 70926084186217) (lf 105015708942378) (lf 70926084186217) (lf 70926084186217)) (node (lf 3506491) (lf 14496399372) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1677860873) (lf 3375481) (lf 1098959680724369428) (lf 1677860873)) (node (lf 1035927981061849222) (lf 783712100156768284) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327135158293) (lf 981897974907617358) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710125199416) (lf 120960373481554) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1204243) (lf 95661001654307) (lf 1098969576328478758) (lf 1204243)) (node (lf 64324987297813) (lf 119852807651368) (lf 64324987297813) (lf 64324987297813)) (node (lf 1585337444088922144) (lf 12818137100) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105567) (lf 120955406155784) (lf 2105567) (lf 2105567))) (node (node (lf 10330428900450345598996) (lf 5756068777307456864272) (lf 972885283597484082) (lf 10330428900450345598996)) (node (lf 138001260109979) (lf 7896071250339426730030) (lf 138001260109979) (lf 138001260109979)) (node (lf 108807751488355205487820840) (lf 105015708942372) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473693) (lf 81371108376588) (lf 3473693) (lf 3473693))) (node (node (lf 778267) (lf 79171280338960) (lf 118760812675146) (lf 778267)) (node (lf 120410416455883) (lf 963870382258569270) (lf 120410416455883) (lf 120410416455883)) (node (lf 7852679219) (lf 882803389875388466) (lf 7852679219) (lf 7852679219)) (node (lf 3457353) (lf 120956211462164) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 81371108556820) (lf 1335429)) (node (lf 8191210140627507527822) (lf 837753097467265048) (lf 134154915053676) (lf 8191210140627507527822)) (node (lf 121509793849541) (lf 927847081992372288) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727597867061) (lf 122610043519032) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624270987) (lf 10939293736) (lf 909824986230177828) (lf 13624270987)) (node (lf 90068884532267569981440010) (lf 918820090991247388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 136354006220952) (lf 14497079391) (lf 136354006220952) (lf 136354006220952)) (node (lf 9187586568371679461560) (lf 14764834911) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 46730922074131) (lf 131948911951907) (lf 9002956955159259398182) (lf 46730922074131)) (node (lf 135801968418967) (lf 918839882200645672) (lf 135801968418967) (lf 135801968418967)) (node (lf 1876069) (lf 127558314950668) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 972875385174114312) (lf 17249050873) (lf 17249050873))) (node (node (lf 6789122479188201341064) (lf 819734300642836496) (lf 882806689282687032) (lf 6789122479188201341064)) (node (lf 1564847) (lf 9298276001523035996206) (lf 1564847) (lf 1564847)) (node (lf 68726792478797) (lf 7248273444) (lf 68726792478797) (lf 68726792478797)) (node (lf 3506473) (lf 828760191729549324) (lf 3506473) (lf 3506473)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 8560117993903508357140) (lf 2483200005)) (node (lf 12953329817) (lf 83569326587928) (lf 12953329817) (lf 12953329817)) (node (lf 16107815116) (lf 9298122889031309770816) (lf 16107815116) (lf 16107815116)) (node (lf 138555110105330) (lf 120959433957444) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1140973575) (lf 89620398538776) (lf 118760409694244) (lf 1140973575)) (node (lf 1974417) (lf 9298023790048298139676) (lf 1974417) (lf 1974417)) (node (lf 120410684874907) (lf 860288693024784392) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 747672307484426248) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86321931657363) (lf 1080966176089964602) (lf 120958627545130) (lf 86321931657363)) (node (lf 66524279136281) (lf 113256140750888) (lf 66524279136281) (lf 66524279136281)) (node (lf 7449944167) (lf 882810540257738772) (lf 7449944167) (lf 7449944167)) (node (lf 3326211) (lf 9002893888271801679880) (lf 3326211) (lf 3326211))) (node (node (lf 12550643867) (lf 837748699420852240) (lf 1098999267706437688) (lf 12550643867)) (node (lf 125907840311429) (lf 105559559241780) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175194347) (lf 1004418176765280294) (lf 16175194347) (lf 16175194347)) (node (lf 3326259) (lf 1044942872669356044) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208351879) (lf 3375473) (lf 990907376675209236) (lf 11208351879)) (node (lf 56628003282983) (lf 9298077831044803428376) (lf 56628003282983) (lf 56628003282983)) (node (lf 102157552558725185994768402) (lf 1080976068271833164) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 122610312101962) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 4496719912) (lf 134154915053604) (lf 1187857)) (node (lf 1089971177395601554) (lf 864786790262095912) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1135028616763637916) (lf 122604674187272) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056879) (lf 7748299118475156291592) (lf 1056879) (lf 1056879))) (node (node (lf 12282159251) (lf 981896874993221667) (lf 127557845188650) (lf 12282159251)) (node (lf 136352328261814) (lf 837765192095268910) (lf 136352328261814) (lf 136352328261814)) (node (lf 7584161895) (lf 1044957719029415956) (lf 7584161895) (lf 7584161895)) (node (lf 3277077) (lf 9003056017858387312648) (lf 3277077) (lf 3277077))) (node (node (lf 14832345243) (lf 864770298930003984) (lf 1098997069488488516) (lf 14832345243)) (node (lf 22012559368) (lf 7084387493895012302902) (lf 22012559368) (lf 22012559368)) (node (lf 1657395039200723052) (lf 122608700391466) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3408193) (lf 134155183489036) (lf 3408193) (lf 3408193)))) (node (node (node (lf 84122371432583) (lf 3473785) (lf 882796790993436708) (lf 84122371432583)) (node (lf 31338833174537) (lf 918820090991149084) (lf 31338833174537) (lf 31338833174537)) (node (lf 1531287650685304852) (lf 981902372551442516) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 136905775456473) (lf 115461539594322) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5570207763) (lf 864786796906020910) (lf 801732000385220646) (lf 5570207763)) (node (lf 31339772796967) (lf 138546787024936) (lf 31339772796967) (lf 31339772796967)) (node (lf 876645) (lf 122607894986764) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 747672307753074696) (lf 2056383) (lf 2056383))) (node (node (lf 84122774184073) (lf 7084234350616960499728) (lf 7748542335944778924082) (lf 84122774184073)) (node (lf 1532061) (lf 9150449847353957941294) (lf 1532061) (lf 1532061)) (node (lf 1117024664621465828) (lf 122608700391460) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408159) (lf 97859890610188) (lf 3408159) (lf 3408159))) (node (node (lf 778255) (lf 981863890047156240) (lf 1098999268914397258) (lf 778255)) (node (lf 129207314800843) (lf 1135007169977778230) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332403) (lf 122610043469874) (lf 8255332403) (lf 8255332403)) (node (lf 3244363) (lf 747678904822841364) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 972868788909555732) (lf 155653)) (node (lf 1564833) (lf 9298275985030361579536) (lf 1098997070428012626) (lf 1564833)) (node (lf 1053962173263995018) (lf 8855301948771138011194) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16443662515) (lf 1044957721042681906) (lf 16443662515) (lf 16443662515))) (node (node (lf 83572548509830) (lf 3375485) (lf 91266713174052) (lf 83572548509830)) (node (lf 57727112224777) (lf 1116978477548240924) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564384979) (lf 138546787385428) (lf 14564384979) (lf 14564384979)) (node (lf 141303956283577) (lf 127557845901416) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10134659219) (lf 100066497314868) (lf 8560118003799113007142) (lf 10134659219)) (node (lf 65424633159703) (lf 100062001020968) (lf 65424633159703) (lf 65424633159703)) (node (lf 106994141370981130044981282) (lf 111057050353676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 8560036922513145774088) (lf 2105473) (lf 2105473))) (node (node (lf 119309428007063) (lf 702640709391581200) (lf 1044953872751984690) (lf 119309428007063)) (node (lf 16980123805) (lf 8043708253324154880046) (lf 16980123805) (lf 16980123805)) (node (lf 1925227) (lf 115455096930340) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 14764245004) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3490135) (lf 7748434233061047418900) (lf 1335435)) (node (lf 6509830173) (lf 1116976278524985368) (lf 6509830173) (lf 6509830173)) (node (lf 1504262754990153742) (lf 9150512907644345892928) (lf 1504262754990153742) (lf 1504262754990153742)) (node (lf 68727329169461) (lf 105015709368376) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 42333143932939) (lf 783715955024183312) (lf 1098976173398310948) (lf 42333143932939)) (node (lf 11142328850567594819598) (lf 819740900531290140) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 67626072694859) (lf 74773166129160) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615675) (lf 127556167499880) (lf 8389615675) (lf 8389615675))) (node (node (lf 46731190542357) (lf 138546787147828) (lf 1098999266498478118) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 105559559241768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852630117) (lf 134148203995148) (lf 7852630117) (lf 7852630117)) (node (lf 1157563659344281792) (lf 7748461248061741924360) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 7969822190145161560200) (lf 1080943082922639376) (lf 9002920936257845018680) (lf 7969822190145161560200)) (node (lf 1581241) (lf 1080963973643681844) (lf 1581241) (lf 1581241)) (node (lf 13429788193594314408012) (lf 134148203995172) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3309867) (lf 1098976173398310924) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3260771) (lf 972885281584218132) (lf 13221666949)) (node (lf 352291) (lf 9150404799263056248856) (lf 352291) (lf 352291)) (node (lf 16107798672) (lf 1080969471202164800) (lf 16107798672) (lf 16107798672)) (node (lf 8121147479) (lf 107764958199876) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 783715955829489692) (lf 118760812396580) (lf 5301985295)) (node (lf 32439150206995) (lf 85768350105628) (lf 32439150206995) (lf 32439150206995)) (node (lf 9224371956933029675162) (lf 945860934235734024) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1711438235534524524) (lf 120955405959176) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 83572884127876) (lf 981890282822516800) (lf 120959432949802) (lf 83572884127876)) (node (lf 66524279119913) (lf 138546787287080) (lf 66524279119913) (lf 66524279119913)) (node (lf 16040927463) (lf 909808494965243924) (lf 16040927463) (lf 16040927463)) (node (lf 3195149) (lf 972892977360420872) (lf 3195149) (lf 3195149))) (node (node (lf 14698373275) (lf 79171280076816) (lf 990902981849858116) (lf 14698373275)) (node (lf 125358017388676) (lf 112156629106740) (lf 125358017388676) (lf 125358017388676)) (node (lf 16040943791) (lf 1044957720237375526) (lf 16040943791) (lf 16040943791)) (node (lf 3473719) (lf 1098989367538040844) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1122313) (lf 3539313) (lf 118757188796436) (lf 1122313)) (node (lf 88859811120685952419553314) (lf 1080947480969510936) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 133055538446547) (lf 1080976068271931468) (lf 133055538446547) (lf 133055538446547)) (node (lf 70926621122665) (lf 111057922941002) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1224996691971784716) (lf 105557613084712) (lf 1099005860212703268) (lf 1224996691971784716)) (node (lf 64325255864371) (lf 100059182432296) (lf 64325255864371) (lf 64325255864371)) (node (lf 778327) (lf 81370235961356) (lf 778327) (lf 778327)) (node (lf 974959) (lf 9002677715489687502856) (lf 974959) (lf 974959))) (node (node (lf 1253401) (lf 131948912214051) (lf 972878686527619122) (lf 1253401)) (node (lf 32439015923739) (lf 1135002771930906670) (lf 32439015923739) (lf 32439015923739)) (node (lf 8121032805) (lf 1099000914557960212) (lf 8121032805) (lf 8121032805)) (node (lf 3424537) (lf 828743699054886924) (lf 3424537) (lf 3424537))) (node (node (lf 990879889489084564) (lf 9150449830861283524624) (lf 9003056050843736145988) (lf 990879889489084564)) (node (lf 58829979639883) (lf 864791190456238134) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974511) (lf 14967078954) (lf 1974511) (lf 1974511)) (node (lf 3547567) (lf 81366679322644) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3539279) (lf 9002758786880050085908) (lf 548871)) (node (lf 1564827) (lf 7526974227183351070744) (lf 9003056058540317540434) (lf 1564827)) (node (lf 42336231399437) (lf 102261024522298) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315699) (lf 882806688410271800) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 3473789) (lf 107756703268900) (lf 2885787659)) (node (lf 10920940888539839889416) (lf 7084333436405832597532) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14564384919) (lf 1135024762163822678) (lf 14564384919) (lf 14564384919)) (node (lf 141303956185305) (lf 134154915668084) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013723795) (lf 105564055535668) (lf 972885282792177702) (lf 12013723795)) (node (lf 101717107957927) (lf 864793387331960872) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876131) (lf 14496292876) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 909801896485928968) (lf 8658067521) (lf 8658067521))) (node (node (lf 101715094446217) (lf 7526974222785304559632) (lf 9003056040948131495986) (lf 101715094446217)) (node (lf 532543) (lf 1135002771931168814) (lf 532543) (lf 532543)) (node (lf 7315742763) (lf 14967046180) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 801731996492808204) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3490139) (lf 801722104780570644) (lf 872488965)) (node (lf 4362346513) (lf 783709903683698712) (lf 4362346513) (lf 4362346513)) (node (lf 1958095) (lf 105559559405632) (lf 1958095) (lf 1958095)) (node (lf 112434528969722038816768052) (lf 1099000916973879352) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 81000833945388945089052676) (lf 864770297587589136) (lf 118759604289572) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 7527136358968959959068) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733439179) (lf 105012487553032) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 1099005860212703327) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801122309) (lf 100066497560630) (lf 828760191729549354) (lf 46732801122309)) (node (lf 31339772813337) (lf 112155823800360) (lf 31339772813337) (lf 31339772813337)) (node (lf 7852564517) (lf 860278798225293332) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 828737105475076104) (lf 3219847) (lf 3219847))) (node (node (lf 3959660571) (lf 6715398548333900709904) (lf 9002956965054864048184) (lf 3959660571)) (node (lf 565315) (lf 102261024309300) (lf 565315) (lf 565315)) (node (lf 7584211051) (lf 1004400584578973734) (lf 7584211051) (lf 7584211051)) (node (lf 3457327) (lf 120958627545100) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3228009) (lf 9002893894868871446548) (lf 2617319431)) (node (lf 10773132748219717271556) (lf 864774697781821464) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 47834460741651) (lf 9298239982621621616704) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130803) (lf 1098986069003329604) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892722831) (lf 864780749122306076) (lf 118761349333028) (lf 13892722831)) (node (lf 92484965266054652776169490) (lf 981870487116922908) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510733389981) (lf 120959097962504) (lf 121510733389981) (lf 121510733389981)) (node (lf 141304224719069) (lf 666607514057605128) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3691192343) (lf 1080969474624847936) (lf 945866977925742634) (lf 3691192343)) (node (lf 66524816023577) (lf 131948912312360) (lf 66524816023577) (lf 66524816023577)) (node (lf 1958119) (lf 118760074805268) (lf 1958119) (lf 1958119)) (node (lf 3375377) (lf 1044953869933412360) (lf 3375377) (lf 3375377))) (node (node (lf 18143888187405) (lf 7084369458605781860368) (lf 972892981386952772) (lf 18143888187405)) (node (lf 14362984582) (lf 119853210615860) (lf 14362984582) (lf 14362984582)) (node (lf 8855513644349823500462) (lf 1098969576328912934) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391803) (lf 1098993765584617484) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1677795335) (lf 3309941) (lf 1098999265290518548) (lf 1677795335)) (node (lf 819750800901554310) (lf 981868288093667352) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1089990970954113170) (lf 963883575726997582) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 13872528070710259515448) (lf 1099000918181838922) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1187983) (lf 131952334995496) (lf 882796790993469478) (lf 1187983)) (node (lf 31339638464533) (lf 113254932578344) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827023) (lf 14965571596) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 828737101985251336) (lf 2105595) (lf 2105595))) (node (node (lf 31337759285257) (lf 131952334995552) (lf 9002839868166017318962) (lf 31337759285257)) (node (lf 12550824091) (lf 837765193840148526) (lf 12550824091) (lf 12550824091)) (node (lf 66528037642281) (lf 14965620772) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375389) (lf 118757188075532) (lf 3375389) (lf 3375389))) (node (node (lf 778273) (lf 918813495263854608) (lf 9002956974950468698186) (lf 778273)) (node (lf 99740291179273090748661770) (lf 9150503894947532996662) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1990771) (lf 860288695843356722) (lf 1990771) (lf 1990771)) (node (lf 3293509) (lf 909808493555646484) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 909808493555695636) (lf 1106053)) (node (lf 1826967) (lf 783709901133512728) (lf 134155184308340) (lf 1826967)) (node (lf 1495254455082844172) (lf 8855355995265201438784) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 66528306159669) (lf 945860937456959544) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 2885902347) (lf 3383707) (lf 134148203560996) (lf 2885902347)) (node (lf 10994736881380318601250) (lf 9150368772665060474908) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 136903762043033) (lf 1135039055815114848) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445854497302812360920) (lf 127558113624159) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14161436819) (lf 10939433012) (lf 909818391442309158) (lf 14161436819)) (node (lf 135802102669479) (lf 1080966172666970152) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990891) (lf 14967078924) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 6789203534629336137736) (lf 8657969249) (lf 8657969249))) (node (node (lf 119307817394313) (lf 9150287701274697891856) (lf 972885284000137272) (lf 119307817394313)) (node (lf 1581247) (lf 1135002771931267118) (lf 1581247) (lf 1581247)) (node (lf 137454927306954) (lf 127556167467044) (lf 137454927306954) (lf 137454927306954)) (node (lf 3326247) (lf 1044926379994693644) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 7748461254658811691028) (lf 1409392645)) (node (lf 10805813393) (lf 864774695634239512) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717199) (lf 8043744292016778559552) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028069) (lf 945863680263340100) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9887797112474236461060) (lf 981874338628845584) (lf 1098979471933243428) (lf 9887797112474236461060)) (node (lf 1974447) (lf 864776896805077020) (lf 1974447) (lf 1974447)) (node (lf 121510733373595) (lf 105012487602184) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 134155384815724) (lf 16846119099) (lf 16846119099))) (node (node (lf 83418980840614172431630340) (lf 1135007172595253302) (lf 882806686598234154) (lf 83418980840614172431630340)) (node (lf 66524816023607) (lf 1117004865827602472) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443547845) (lf 1004400583371014164) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 972885280778911752) (lf 3285391) (lf 3285391))) (node (node (lf 6107389979) (lf 9150368766067990708240) (lf 1098997068683182136) (lf 6107389979)) (node (lf 5704884293) (lf 105558753935412) (lf 5704884293) (lf 5704884293)) (node (lf 7449960495) (lf 1004410480183771174) (lf 7449960495) (lf 7449960495)) (node (lf 3227955) (lf 945863679390810124) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 909808495837659156) (lf 10134560903)) (node (lf 1368103) (lf 918817893310365720) (lf 1368103) (lf 1368103)) (node (lf 50033618214931) (lf 963882476215369804) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 118760812568650) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 1080953531236483100) (lf 14765719588) (lf 13892706439)) (node (lf 92487031319406406267060242) (lf 95661001654312) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 121510666272924) (lf 1044957718224109576) (lf 121510666272924) (lf 121510666272924)) (node (lf 1153060609606975708) (lf 6789068426640514777096) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10268893319) (lf 1135012670153392192) (lf 111057922768938) (lf 10268893319)) (node (lf 136901614297241) (lf 1135039055815114792) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892519) (lf 120956211945492) (lf 1892519) (lf 1892519)) (node (lf 3490065) (lf 120955406745608) (lf 3490065) (lf 3490065))) (node (node (lf 1279039888305586188) (lf 837748701971038224) (lf 120960776175684) (lf 1279039888305586188)) (node (lf 7046995977) (lf 1117024657037197364) (lf 7046995977) (lf 7046995977)) (node (lf 13577380161132323242088) (lf 122607894986794) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3522875) (lf 134154915053580) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2751602697) (lf 3408249) (lf 91262283989028) (lf 2751602697)) (node (lf 31338833174565) (lf 85765396955164) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327135043605) (lf 1080977167783559246) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554793) (lf 120960372695122) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1543675923) (lf 95668450787374) (lf 6789203551122010554406) (lf 1543675923)) (node (lf 11363716797751741530148) (lf 6442876968) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1585337444088922144) (lf 105015306240012) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105535) (lf 1044909887320260616) (lf 2105535) (lf 2105535))) (node (node (lf 10330428896601853558792) (lf 684626310882066448) (lf 990899682106966066) (lf 10330428896601853558792)) (node (lf 1126004372998078618) (lf 8043645202929371578414) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136905372803303) (lf 122607894986788) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 1098959680723648524) (lf 3490077) (lf 3490077))) (node (node (lf 188431) (lf 1080943082922999824) (lf 1098997069891141706) (lf 188431)) (node (lf 129206509478091) (lf 981884780768084022) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986896979) (lf 1004410480989077554) (lf 7986896979) (lf 7986896979)) (node (lf 3490121) (lf 1044916484390027284) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1098959680723828756) (lf 1138823)) (node (lf 1318945) (lf 864774695634141208) (lf 127558113656936) (lf 1318945)) (node (lf 14832738501) (lf 7896134310629814681664) (lf 14832738501) (lf 14832738501)) (node (lf 66528306045013) (lf 120958627602488) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13624369291) (lf 10939293748) (lf 118759201587236) (lf 13624369291)) (node (lf 1433647) (lf 85768349843484) (lf 1433647) (lf 1433647)) (node (lf 136354006220952) (lf 14967078975) (lf 136354006220952) (lf 136354006220952)) (node (lf 9445854497302006923448) (lf 14967079020) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 29139004465171) (lf 131952334995508) (lf 1044953871946678310) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 927847081589604392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315726437) (lf 12818677772) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 990889783683596296) (lf 17249050865) (lf 17249050865))) (node (node (lf 7969714099905612644488) (lf 837748699420753936) (lf 9002893914660080746552) (lf 7969714099905612644488)) (node (lf 1441187619047669792) (lf 837769590141796404) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 68727060930661) (lf 12818677796) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162411) (lf 882803388063301644) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 828743702544842772) (lf 4630683653)) (node (lf 864779649611399312) (lf 1080947480969248792) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 13826097296) (lf 981890278326222912) (lf 13826097296) (lf 13826097296)) (node (lf 136355885498596) (lf 120959433171012) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3154255887) (lf 89620398637080) (lf 120959432949796) (lf 3154255887)) (node (lf 131954281660560) (lf 918820092333621276) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003407855771) (lf 1004410478170505224) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227619436) (lf 828737101985054728) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 86321931657349) (lf 927847087293972544) (lf 1044936275599491114) (lf 86321931657349)) (node (lf 35737953542185) (lf 117653516222504) (lf 35737953542185) (lf 35737953542185)) (node (lf 7986815079) (lf 882786897200971796) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 972888579313844232) (lf 3350935) (lf 3350935))) (node (node (lf 14698127515) (lf 864770297587728400) (lf 1044936275868319800) (lf 14698127515)) (node (lf 15302492357) (lf 1080969471201902644) (lf 15302492357) (lf 15302492357)) (node (lf 16175194343) (lf 118760074952742) (lf 16175194343) (lf 16175194343)) (node (lf 3424565) (lf 1098986069003108364) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1171591) (lf 3441009) (lf 8560235087493820203028) (lf 1171591)) (node (lf 30239724199943) (lf 7896134288639582126104) (lf 30239724199943) (lf 30239724199943)) (node (lf 102158438002440724053245970) (lf 8043744298613848326220) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 1044946177043005514) (lf 16577650871) (lf 16577650871))) (node (node (lf 9346855575561) (lf 100066497314856) (lf 127558113624100) (lf 9346855575561)) (node (lf 1089973376418857106) (lf 95663149137960) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138553297830044) (lf 1098983321566609416) (lf 138553297830044) (lf 138553297830044)) (node (lf 1056863) (lf 972858892499451912) (lf 1056863) (lf 1056863))) (node (node (lf 14429642899) (lf 112161125564492) (lf 134154915053610) (lf 14429642899)) (node (lf 1116998273120780440) (lf 864786790262145070) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8121032807) (lf 81371108728852) (lf 8121032807) (lf 8121032807)) (node (lf 3293461) (lf 1098953083654602760) (lf 3293461) (lf 3293461))) (node (node (lf 10805813397) (lf 7896071233846752313360) (lf 1044956072983199812) (lf 10805813397)) (node (lf 180326886834184) (lf 837769592691966006) (lf 180326886834184) (lf 180326886834184)) (node (lf 1657395039200723048) (lf 111063492804650) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3440961) (lf 127550597431308) (lf 3440961) (lf 3440961)))) (node (node (node (lf 84122371432581) (lf 3506553) (lf 945847186716147748) (lf 84122371432581)) (node (lf 57728185999399) (lf 927827290380107804) (lf 57728185999399) (lf 57728185999399)) (node (lf 1531287650685190164) (lf 117654187327572) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 136905775456441) (lf 115455969452114) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3422740499) (lf 95668451049518) (lf 9002812839971183280166) (lf 3422740499)) (node (lf 31339772796951) (lf 864791188308672552) (lf 31339772796951) (lf 31339772796951)) (node (lf 942181) (lf 107764957872140) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 6789149491433807593480) (lf 2023663) (lf 2023663))) (node (node (lf 101715094462613) (lf 7526956208386795044880) (lf 972888582132416562) (lf 101715094462613)) (node (lf 2072763) (lf 9298023799943902789678) (lf 2072763) (lf 2072763)) (node (lf 131957033582820) (lf 111063492804644) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440927) (lf 101158828146700) (lf 3440927) (lf 3440927))) (node (node (lf 86441664369572614215221262) (lf 1080943082923098128) (lf 1044946171472969802) (lf 86441664369572614215221262)) (node (lf 129206509461643) (lf 7527136375461634375738) (lf 129206509461643) (lf 129206509461643)) (node (lf 7718199347) (lf 120959098306610) (lf 7718199347) (lf 7718199347)) (node (lf 3260747) (lf 6567788569145960087572) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 286725) (lf 3440975) (lf 990883187419037716) (lf 286725)) (node (lf 1826977) (lf 702645107438092312) (lf 120960372801618) (lf 1826977)) (node (lf 1053962173398212746) (lf 9150449853951027707962) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16577880275) (lf 105015306715186) (lf 16577880275) (lf 16577880275))) (node (node (lf 83572548509828) (lf 3391869) (lf 1098969576328445988) (lf 83572548509828)) (node (lf 57728185999369) (lf 1134992876326158364) (lf 57728185999369) (lf 57728185999369)) (node (lf 135804250415315) (lf 1135039055815114836) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641238745) (lf 127558315868264) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10403094675) (lf 100060054863924) (lf 828753598149492774) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 1080963973643681832) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892581) (lf 115461539381260) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 747672312182259720) (lf 8658067577) (lf 8658067577))) (node (node (lf 88520954912905) (lf 6420169578360718196752) (lf 1098997068280528946) (lf 88520954912905)) (node (lf 2072733) (lf 927837187193028654) (lf 2072733) (lf 2072733)) (node (lf 7449976939) (lf 122609640030244) (lf 7449976939) (lf 7449976939)) (node (lf 3227941) (lf 127550328438796) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3359067) (lf 972875385979420692) (lf 1335443)) (node (lf 2214797329) (lf 1134990677302902808) (lf 2214797329) (lf 2214797329)) (node (lf 1695947) (lf 9298086860234290741312) (lf 1695947) (lf 1695947)) (node (lf 112434676557187077582389332) (lf 122607895412792) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 15944059559941) (lf 89619861766160) (lf 882806686598234148) (lf 15944059559941)) (node (lf 11745419407) (lf 9150404801462079504412) (lf 11745419407) (lf 11745419407)) (node (lf 12765696389844703002698) (lf 122604673400840) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8255135803) (lf 127550597431391) (lf 8255135803) (lf 8255135803))) (node (node (lf 46730922074117) (lf 837769597188259894) (lf 1044926380263669798) (lf 46730922074117)) (node (lf 1515577) (lf 1080969471201902632) (lf 1515577) (lf 1515577)) (node (lf 7315693637) (lf 105013292859412) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 972878683709046792) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 1116971880478474256) (lf 972892980581646392) (lf 1269787)) (node (lf 17248559289) (lf 1116992771199516724) (lf 17248559289) (lf 17248559289)) (node (lf 13429788191944845590604) (lf 134155384815652) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3326251) (lf 882806686598234124) (lf 3326251) (lf 3326251)))) (node (node (node (lf 107762072748165) (lf 3309923) (lf 990899680093700116) (lf 107762072748165)) (node (lf 417827) (lf 7527136356769936703512) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 1116998268757999680) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 107759388057668) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956875) (lf 89620667072540) (lf 120959835652132) (lf 9731956875)) (node (lf 63225878454323) (lf 1080949679992766492) (lf 63225878454323) (lf 63225878454323)) (node (lf 9224371956933029609626) (lf 1004418174752014344) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 1044909887320064008) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85771907383428) (lf 105559559241763) (lf 1044942872669356074) (lf 85771907383428)) (node (lf 66524279119897) (lf 117654187327528) (lf 66524279119897) (lf 66524279119897)) (node (lf 16577798375) (lf 1004413777510744084) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 945830695786921992) (lf 3244301) (lf 3244301))) (node (node (lf 8043618171440365453450) (lf 1080943082922737680) (lf 8560199085085080240196) (lf 8043618171440365453450)) (node (lf 15503909071) (lf 113256140750900) (lf 15503909071) (lf 15503909071)) (node (lf 16040911055) (lf 105014501408806) (lf 16040911055) (lf 16040911055)) (node (lf 3506487) (lf 120960372588556) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541129293831) (lf 3178869) (lf 1098997066267262996) (lf 22541129293831)) (node (lf 88859811084653856798556166) (lf 1134990677303263256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119861130453138) (lf 1117004865827766348) (lf 119861130453138) (lf 119861130453138)) (node (lf 66528306077753) (lf 122609103372362) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224996691971784712) (lf 10939433000) (lf 134148204101668) (lf 1224996691971784712)) (node (lf 29140480991253) (lf 102258474123304) (lf 29140480991253) (lf 29140480991253)) (node (lf 778319) (lf 122605478772748) (lf 778319) (lf 778319)) (node (lf 974943) (lf 747672307484622856) (lf 974943) (lf 974943))) (node (node (lf 13745439023113) (lf 131948912214083) (lf 990893085037101106) (lf 13745439023113)) (node (lf 67623924949035) (lf 7600878309163263246382) (lf 67623924949035) (lf 67623924949035)) (node (lf 66527500738601) (lf 105014500835364) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473689) (lf 882786895388639244) (lf 3473689) (lf 3473689))) (node (node (lf 270363) (lf 9298023783451228373008) (lf 1098986069003436100) (lf 270363)) (node (lf 50033081278475) (lf 8855301946572114755638) (lf 50033081278475) (lf 50033081278475)) (node (lf 17248952553) (lf 127556167467050) (lf 17248952553) (lf 17248952553)) (node (lf 3178821) (lf 801722100888141844) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3162451) (lf 801722100888190996) (lf 155659)) (node (lf 1826971) (lf 702645110390882328) (lf 1098993765584830546) (lf 1826971)) (node (lf 59928551710733) (lf 1080966172667183162) (lf 59928551710733) (lf 59928551710733)) (node (lf 16309182643) (lf 1004410481391730744) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 3506557) (lf 111055640805412) (lf 5033271307)) (node (lf 10920940896786378440712) (lf 7527055294175667142684) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16577650899) (lf 1080983764853325914) (lf 16577650899) (lf 16577650899)) (node (lf 141303956185273) (lf 134154915053663) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161207443) (lf 105557613084724) (lf 8560172046994641551398) (lf 14161207443)) (node (lf 101717107957911) (lf 102260219002920) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925351) (lf 14967046156) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 118756382949384) (lf 8658034801) (lf 8658034801))) (node (node (lf 119307280490633) (lf 702640712344371216) (lf 1098976173398786098) (lf 119307280490633)) (node (lf 516155) (lf 963865984212058158) (lf 516155) (lf 516155)) (node (lf 7181262891) (lf 14765514788) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 828753594659684364) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 9002812830075578630164) (lf 1409359877)) (node (lf 6509830161) (lf 783709904489005080) (lf 6509830161) (lf 6509830161)) (node (lf 1695887) (lf 1080969471202066496) (lf 1695887) (lf 1695887)) (node (lf 112434676543674628493180980) (lf 909834883244310596) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9887797105876965343236) (lf 864780748316999696) (lf 120958627545124) (lf 9887797105876965343236)) (node (lf 1071961176664227982) (lf 7600923335263932383260) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139091) (lf 122604673597448) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 1099005867393450088) (lf 16980598971) (lf 16980598971))) (node (node (lf 83417800140907063963435012) (lf 981884785264377910) (lf 909824986230177834) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 963882476215304232) (lf 66524279136309) (lf 66524279136309)) (node (lf 6778560549) (lf 1004393986301149204) (lf 6778560549) (lf 6778560549)) (node (lf 3227907) (lf 9002839845076273135624) (lf 3227907) (lf 3227907))) (node (node (lf 6107144219) (lf 6862972500923845558288) (lf 120960776077368) (lf 6107144219)) (node (lf 614467) (lf 1080966172666970164) (lf 614467) (lf 614467)) (node (lf 7584211047) (lf 860288695038050342) (lf 7584211047) (lf 7584211047)) (node (lf 3506479) (lf 1044936275599491084) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 972888580119150612) (lf 2617368583)) (node (lf 10773348921001831055364) (lf 8855301930079440338968) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 63228026200147) (lf 9298276011418640646208) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130791) (lf 1099000917779185732) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222795) (lf 927831143905607708) (lf 120960372588580) (lf 11745222795)) (node (lf 92487031319406406334308386) (lf 1080949679992864796) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 139103053766813) (lf 120955406639112) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050869) (lf 6124985639985762959368) (lf 17249050869) (lf 17249050869))) (node (node (lf 5838675991) (lf 1116998268757737507) (lf 118760812396586) (lf 5838675991)) (node (lf 66524279021593) (lf 136347495694376) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040911015) (lf 118757188689940) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 118756383490056) (lf 3408145) (lf 3408145))) (node (node (lf 1279039888305635348) (lf 819734303461523472) (lf 990907379896434756) (lf 1279039888305635348)) (node (lf 15436726406) (lf 131948912312372) (lf 15436726406) (lf 15436726406)) (node (lf 1974385) (lf 1099000915765919782) (lf 1974385) (lf 1974385)) (node (lf 3440955) (lf 14765719564) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1140924421) (lf 3342709) (lf 1044916484659019796) (lf 1140924421)) (node (lf 1035927981531652258) (lf 1080947480969609240) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 64327135158341) (lf 113256140800078) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872496543863466164280) (lf 118761350226002) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1187977) (lf 136350381572136) (lf 909818389160345638) (lf 1187977)) (node (lf 64325255864357) (lf 5637570600) (lf 64325255864357) (lf 64325255864357)) (node (lf 193522637217886) (lf 105014500835340) (lf 193522637217886) (lf 193522637217886)) (node (lf 2105591) (lf 882780298319003656) (lf 2105591) (lf 2105591))) (node (node (lf 84626873552489231146975240) (lf 136350381572192) (lf 7453367409167124955186) (lf 84626873552489231146975240)) (node (lf 16845856947) (lf 7527136368864564609070) (lf 16845856947) (lf 16845856947)) (node (lf 7584161833) (lf 105015306240036) (lf 7584161833) (lf 7584161833)) (node (lf 3391773) (lf 120956211331084) (lf 3391773) (lf 3391773))) (node (node (lf 221207) (lf 7896134284241535614992) (lf 120960776224842) (lf 221207)) (node (lf 99740291233316286277107722) (lf 927841585239539766) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7986913395) (lf 1004403883919212594) (lf 7986913395) (lf 7986913395)) (node (lf 3342661) (lf 945837291111481364) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 118757188255764) (lf 1138821)) (node (lf 1564815) (lf 83566373699608) (lf 127557845221480) (lf 1564815)) (node (lf 13758980293) (lf 9150503900445091135552) (lf 13758980293) (lf 13758980293)) (node (lf 68727329415253) (lf 1004418177973239864) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5033385995) (lf 3506559) (lf 828760191729549348) (lf 5033385995)) (node (lf 10994736874783047434250) (lf 9297942725255005323292) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16644776150) (lf 9298276037806919712880) (lf 16644776150) (lf 16644776150)) (node (lf 9445854497302812360888) (lf 127558315901032) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7748434236364146507923) (lf 117658683621428) (lf 9002920926362240368678) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1116994970222805032) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990819) (lf 127556167467020) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 7453286321284087955464) (lf 8657969217) (lf 8657969217))) (node (node (lf 119309428072601) (lf 783705503087001616) (lf 990899682509619256) (lf 119309428072601)) (node (lf 1564859) (lf 9150666020136072118318) (lf 1564859) (lf 1564859)) (node (lf 68727060930667) (lf 127550328922148) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424553) (lf 1098969576328445964) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 972878684514353172) (lf 2483134469)) (node (lf 12953329821) (lf 918817891967991832) (lf 12953329821) (lf 12953329821)) (node (lf 16174932173) (lf 963875879816708160) (lf 16174932173) (lf 16174932173)) (node (lf 1135043461982863588) (lf 118760409915460) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1171471) (lf 89619862126608) (lf 909834881834975268) (lf 1171471)) (node (lf 1581201) (lf 8855301932278463594524) (lf 1581201) (lf 1581201)) (node (lf 138003542139035) (lf 74773166374920) (lf 138003542139035) (lf 138003542139035)) (node (lf 9298289549712696230074) (lf 666607512983797768) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 83418980840616371454885892) (lf 864793393975787578) (lf 909828284765110314) (lf 83418980840616371454885892)) (node (lf 31339772715033) (lf 1135019264605519912) (lf 31339772715033) (lf 31339772715033)) (node (lf 134155989721284) (lf 860288693830090772) (lf 134155989721284) (lf 134155989721284)) (node (lf 3293443) (lf 8560172030501967134728) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 9297942718657935556624) (lf 1044956072177893432) (lf 10537361555)) (node (lf 6778691653) (lf 963875879145439284) (lf 6778691653) (lf 6778691653)) (node (lf 7449927727) (lf 1004413778718703654) (lf 7449927727) (lf 7449927727)) (node (lf 3277107) (lf 118760409694220) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208302727) (lf 3342701) (lf 9002920916466635718676) (lf 11208302727)) (node (lf 30239724216359) (lf 8855355973274968883224) (lf 30239724216359) (lf 30239724216359)) (node (lf 63228026183699) (lf 981896874993287244) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880247) (lf 120959836610634) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 3489988643) (lf 127557845188644) (lf 13892968591)) (node (lf 837769598262853778) (lf 819750793317302312) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138553297944732) (lf 105012488142856) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056891) (lf 7231790284410349322248) (lf 1056891) (lf 1056891))) (node (node (lf 12282175639) (lf 112155823800355) (lf 1098989367538040874) (lf 12282175639)) (node (lf 136902151184537) (lf 1135043453861691432) (lf 136902151184537) (lf 136902151184537)) (node (lf 1908841) (lf 122610311659540) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 1098999264485212168) (lf 3522833) (lf 3522833))) (node (node (lf 10537361557) (lf 7527136352371890192400) (lf 1044953873959944260) (lf 10537361557)) (node (lf 22012559428) (lf 1135039055815114804) (lf 22012559428) (lf 22012559428)) (node (lf 13577380161132323242088) (lf 107764957872170) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3350935) (lf 127558113624076) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751668233) (lf 3424633) (lf 801731996492808228) (lf 2751668233)) (node (lf 22542605918217) (lf 819740897712603164) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531287650685304900) (lf 1117005965339394126) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 136905775554777) (lf 122610312167506) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1812111379) (lf 95662008336430) (lf 990889785696862246) (lf 1812111379)) (node (lf 11363716797751741530132) (lf 131948911951912) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1585337444088922144) (lf 105015708942348) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056439) (lf 74774038741000) (lf 2056439) (lf 2056439))) (node (node (lf 10330428900450345598984) (lf 6420151563962208682000) (lf 882803390747803698) (lf 10330428900450345598984)) (node (lf 1581243) (lf 864786792409727022) (lf 1581243) (lf 1581243)) (node (lf 136905372803301) (lf 107764957872164) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522845) (lf 91262015537164) (lf 3522845) (lf 3522845))) (node (node (lf 778263) (lf 1134986279256752144) (lf 1044956073385853002) (lf 778263)) (node (lf 120410282221707) (lf 1080963973644025910) (lf 120410282221707) (lf 120410282221707)) (node (lf 7986896947) (lf 909824987639660594) (lf 7986896947) (lf 7986896947)) (node (lf 3539273) (lf 81371108507668) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 6789203541226405904404) (lf 1204359)) (node (lf 2214830105) (lf 918817891967893528) (lf 1099005867192123496) (lf 2214830105)) (node (lf 120960038027460) (lf 8043708263219759530048) (lf 120960038027460) (lf 120960038027460)) (node (lf 66528306044981) (lf 120959098355768) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 111061010333835) (lf 113260637044803) (lf 120958224842788) (lf 111061010333835)) (node (lf 25841409253391) (lf 1080949679992504348) (lf 25841409253391) (lf 25841409253391)) (node (lf 136354006220952) (lf 127558314950719) (lf 136354006220952) (lf 136354006220952)) (node (lf 9445854496202495295672) (lf 134155184103540) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 46731190509587) (lf 131948912074804) (lf 1098997067475222566) (lf 46731190509587)) (node (lf 9076653869361651925158) (lf 105558753935400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852597349) (lf 7248535564) (lf 7852597349) (lf 7852597349)) (node (lf 17249018097) (lf 9002812823478508863496) (lf 17249018097) (lf 17249018097))) (node (node (lf 7969822190145161576596) (lf 864770297587630096) (lf 972888582535069752) (lf 7969822190145161576596)) (node (lf 1441222253865320504) (lf 864791188308672564) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 68727060930637) (lf 7248535588) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195179) (lf 118759201587212) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 9002839851673342902292) (lf 4630814725)) (node (lf 1335331) (lf 1116976278525083672) (lf 1335331) (lf 1335331)) (node (lf 131955221430416) (lf 8855419045659984740416) (lf 131955221430416) (lf 131955221430416)) (node (lf 138554908754148) (lf 122610312052804) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301739535) (lf 864780748853870616) (lf 1044942872669356068) (lf 5301739535)) (node (lf 1466419) (lf 8855355975473992138780) (lf 1466419) (lf 1466419)) (node (lf 138003407790235) (lf 909832137216704520) (lf 138003407790235) (lf 138003407790235)) (node (lf 1711438235534573684) (lf 882780298318807048) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 702645114753925252) (lf 105558753935395) (lf 1098979471933243434) (lf 702645114753925252)) (node (lf 35737953542169) (lf 6443139112) (lf 35737953542169) (lf 35737953542169)) (node (lf 7047274535) (lf 1004410478975811604) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 8560199052099731406856) (lf 3211529) (lf 3211529))) (node (node (lf 12550627475) (lf 79170474770448) (lf 9003056044246666379320) (lf 12550627475)) (node (lf 13691822212) (lf 1116998268757737524) (lf 13691822212) (lf 13691822212)) (node (lf 16175194319) (lf 122610043371558) (lf 16175194319) (lf 16175194319)) (node (lf 3359031) (lf 118760812396556) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 945837292856688660) (lf 11208417415)) (node (lf 56628540203047) (lf 927825092565123096) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438020455122562727954) (lf 963882476886474828) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 1044946171204460618) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 18143082815497) (lf 102265520603176) (lf 14764834852) (lf 18143082815497)) (node (lf 8929061901273685835922) (lf 963865983540641832) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1826911) (lf 1098953083654496264) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 990873291008933896) (lf 1007735) (lf 1007735))) (node (node (lf 12282159239) (lf 113260637192270) (lf 1099005860212703274) (lf 12282159239)) (node (lf 1116998273120780440) (lf 95663149187118) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66527500754985) (lf 105013293449236) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326229) (lf 81366276538380) (lf 3326229) (lf 3326229))) (node (node (lf 121506840682645) (lf 8043645186436697161744) (lf 120959433277508) (lf 121506840682645)) (node (lf 1663051) (lf 7527136373262611120182) (lf 1663051) (lf 1663051)) (node (lf 1657395039200706664) (lf 122609103093802) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3473729) (lf 1099005860212703244) (lf 3473729) (lf 3473729)))) (node (node (node (lf 684626317392527492) (lf 3539321) (lf 118758396182564) (lf 684626317392527492)) (node (lf 57727112241161) (lf 85767544438812) (lf 57727112241161) (lf 57727112241161)) (node (lf 1761367) (lf 1080981565829988436) (lf 1761367) (lf 1761367)) (node (lf 136905775325369) (lf 14765719743) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5570224147) (lf 95668451147822) (lf 7231952430489609371686) (lf 5570224147)) (node (lf 65424767508531) (lf 918834384642424872) (lf 65424767508531) (lf 65424767508531)) (node (lf 876647) (lf 107758515421196) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 7231871349203642138632) (lf 2023647) (lf 2023647))) (node (node (lf 119307280507029) (lf 684626313834856464) (lf 9002920932959310135346) (lf 119307280507029)) (node (lf 16980074653) (lf 918829987938271278) (lf 16980074653) (lf 16980074653)) (node (lf 136355080093924) (lf 111057050353700) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490079) (lf 107756703219724) (lf 3490079) (lf 3490079))) (node (node (lf 1319067) (lf 1116971880478933008) (lf 9003056054142271029322) (lf 1319067)) (node (lf 1053962173398221003) (lf 864793388674187322) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16577896691) (lf 120958225211442) (lf 16577896691) (lf 16577896691)) (node (lf 3293515) (lf 6789149498030877360148) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 8560036929110215540756) (lf 90119)) (node (lf 1269911) (lf 6420169582758764707864) (lf 1098999269451268178) (lf 1269911)) (node (lf 1679437) (lf 918836584202731578) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 1099000916571226162) (lf 16577880243) (lf 16577880243))) (node (node (lf 1138699) (lf 3416479) (lf 97859890659364) (lf 1138699)) (node (lf 10920724715757726105608) (lf 783712100559470620) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 119311441748119) (lf 981902372954128470) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641238713) (lf 14497079404) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013707411) (lf 102265520603188) (lf 9002839861568947552294) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1116992771199516712) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 115455096930316) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 9002758780282980319240) (lf 8658067569) (lf 8658067569))) (node (node (lf 101715631349909) (lf 702640710196887568) (lf 120958225317938) (lf 101715631349909)) (node (lf 138551351525532) (lf 95663954755630) (lf 138551351525532) (lf 138551351525532)) (node (lf 8255283307) (lf 14497079332) (lf 8255283307) (lf 8255283307)) (node (lf 3260709) (lf 7248052236) (lf 3260709) (lf 3260709)))) (node (node (node (lf 729663413244969092) (lf 3391835) (lf 990889784488902676) (lf 729663413244969092)) (node (lf 4362346521) (lf 6862972505321892069400) (lf 4362346521) (lf 4362346521)) (node (lf 16040714443) (lf 963875879145603136) (lf 16040714443) (lf 16040714443)) (node (lf 112434676557187077582389300) (lf 1098983324787834936) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 42333143965709) (lf 819744752043212816) (lf 909828284765110308) (lf 42333143965709)) (node (lf 16040452263) (lf 7084387479601361141788) (lf 16040452263) (lf 16040452263)) (node (lf 12765696389844703002650) (lf 860268901815189512) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980599027) (lf 127558314983528) (lf 16980599027) (lf 16980599027))) (node (node (lf 46732801155093) (lf 864791194952532022) (lf 9003056034351061729318) (lf 46732801155093)) (node (lf 35737953558581) (lf 1116998268757737512) (lf 35737953558581) (lf 35737953558581)) (node (lf 7315693605) (lf 81370236092436) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 990893082218528776) (lf 3187075) (lf 3187075))) (node (node (lf 1946378259) (lf 1134986279256391696) (lf 990907379091128376) (lf 1946378259)) (node (lf 1581217) (lf 864793387331960884) (lf 1581217) (lf 1581217)) (node (lf 13429788193594314358860) (lf 105014500868134) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3359023) (lf 909828284765110284) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3342691) (lf 8560172037099036901396) (lf 1105927)) (node (lf 1368227) (lf 864774696976515096) (lf 1368227) (lf 1368227)) (node (lf 50033618231379) (lf 1135012667535917120) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986798647) (lf 122608700719172) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956871) (lf 819744752848519196) (lf 111057922768932) (lf 9731956871)) (node (lf 32439284424723) (lf 1134992876326518812) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956382669815962) (lf 118760074706952) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599029) (lf 74774038544392) (lf 16980599029) (lf 16980599029))) (node (node (lf 85772108734596) (lf 105564055797824) (lf 107759387836458) (lf 85772108734596)) (node (lf 35737953443865) (lf 1135024762163740712) (lf 35737953443865) (lf 35737953443865)) (node (lf 1908967) (lf 945837291984273428) (lf 1908967) (lf 1908967)) (node (lf 3293453) (lf 9002956938666584981512) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 1116971880478572560) (lf 909834884116725828) (lf 1286173)) (node (lf 14430101639) (lf 6443139124) (lf 14430101639) (lf 14430101639)) (node (lf 16040911023) (lf 122606687453222) (lf 16040911023) (lf 16040911023)) (node (lf 3522871) (lf 1044950569250865164) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1140924423) (lf 3228021) (lf 1044956069761974292) (lf 1140924423)) (node (lf 88859811120682653817520134) (lf 963853889584152600) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133055269986450) (lf 1135019264605683788) (lf 133055269986450) (lf 133055269986450)) (node (lf 13872528070710259515496) (lf 1098989372571549770) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1224996691971768328) (lf 119857706909736) (lf 801731996492840998) (lf 1224996691971768328)) (node (lf 64324987412517) (lf 105557411659816) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827035) (lf 12818087948) (lf 1827035) (lf 1827035)) (node (lf 909407) (lf 74769609555976) (lf 909407) (lf 909407))) (node (node (lf 31337759301641) (lf 138549404860500) (lf 8560118010396182773810) (lf 31337759301641)) (node (lf 11585104751532957909018) (lf 9297978763947629002798) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7047258153) (lf 122606686879780) (lf 7047258153) (lf 7047258153)) (node (lf 3490073) (lf 909808493555515404) (lf 3490073) (lf 3490073))) (node (node (lf 270359) (lf 918813494458548240) (lf 990907380299087946) (lf 270359)) (node (lf 99740291233317385855918146) (lf 9150449851752004452406) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1974505) (lf 127550328922154) (lf 1974505) (lf 1974505)) (node (lf 3227973) (lf 828743699055018004) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3227987) (lf 828743699055067156) (lf 548883)) (node (lf 1237135) (lf 702645111196188696) (lf 127558114541672) (lf 1237135)) (node (lf 59928551661581) (lf 918839882737614912) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 909832140437930040) (lf 2007157) (lf 2007157))) (node (node (lf 2885804043) (lf 3539325) (lf 127550328487972) (lf 2885804043)) (node (lf 32438747488267) (lf 783712102706954268) (lf 32438747488267) (lf 32438747488267)) (node (lf 14430134423) (lf 1117012562409160794) (lf 14430134423) (lf 14430134423)) (node (lf 141303956054201) (lf 134155385634932) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013756563) (lf 113260637044788) (lf 9002893904764476096550) (lf 12013756563)) (node (lf 135802102669491) (lf 981886979388424232) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990887) (lf 14765514764) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 1044909887320309768) (lf 8658034785) (lf 8658034785))) (node (node (lf 119309428007061) (lf 702640713149677584) (lf 7453367412465659838520) (lf 119309428007061)) (node (lf 516151) (lf 1080959575597514798) (lf 516151) (lf 516151)) (node (lf 16040943819) (lf 14764728356) (lf 16040943819) (lf 16040943819)) (node (lf 3211559) (lf 909818389160312844) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 7231952420594004721684) (lf 2483101701)) (node (lf 6510092321) (lf 9297942723055982067736) (lf 6510092321) (lf 6510092321)) (node (lf 16040714383) (lf 1116998268757901376) (lf 16040714383) (lf 16040714383)) (node (lf 112434676557187076642734132) (lf 1004413780731969604) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9887797112474236461066) (lf 864770297789153296) (lf 1044936275599491108) (lf 9887797112474236461066)) (node (lf 1581231) (lf 864776895999770652) (lf 1581231) (lf 1581231)) (node (lf 121510733439131) (lf 860278797419986952) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 134153237332076) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980732527781374738436) (lf 100066497658934) (lf 1044932977064558634) (lf 83418980732527781374738436)) (node (lf 35737953558569) (lf 112156629106728) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443580645) (lf 860285395295158292) (lf 16443580645) (lf 16443580645)) (node (lf 3252619) (lf 7453367386077380771848) (lf 3252619) (lf 3252619))) (node (node (lf 3959644179) (lf 7084333429808762830864) (lf 1044953873154637880) (lf 3959644179)) (node (lf 680003) (lf 918839882200645684) (lf 680003) (lf 680003)) (node (lf 7584211023) (lf 1004403883113906214) (lf 7584211023) (lf 7584211023)) (node (lf 3162419) (lf 101162317971468) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617434119) (lf 3178861) (lf 990902978628632596) (lf 2617434119)) (node (lf 88255274414891845003001860) (lf 9150449835259330035736) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 50033483997203) (lf 927853679062138956) (lf 50033483997203) (lf 50033483997203)) (node (lf 16712130775) (lf 945866978798223434) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 89620667334684) (lf 115455969345572) (lf 13892706443)) (node (lf 92487031301390908245950482) (lf 1116978477548699676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 139103053652125) (lf 122610311561224) (lf 139103053652125) (lf 139103053652125)) (node (lf 17249050845) (lf 666607514460258312) (lf 17249050845) (lf 17249050845))) (node (node (lf 5838921751) (lf 1116998271643877440) (lf 120959835652138) (lf 5838921751)) (node (lf 106115288719513) (lf 138546787385384) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023655) (lf 122610043224084) (lf 2023655) (lf 2023655)) (node (lf 3440913) (lf 1098997065461956616) (lf 3440913) (lf 3440913))) (node (node (lf 1279039888305635340) (lf 7084387473004291375120) (lf 8560235113882099269700) (lf 1279039888305635340)) (node (lf 15436791942) (lf 136347495694388) (lf 15436791942) (lf 15436791942)) (node (lf 62129856946281) (lf 105015306240042) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473723) (lf 127557845188620) (lf 3473723) (lf 3473723)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 9003056024455457079316) (lf 22541666230281)) (node (lf 1035923583015338118) (lf 1116976278525444120) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734814781461) (lf 963883576398102606) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259417144) (lf 118761349439570) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1319057) (lf 138549404860456) (lf 1044926379994726438) (lf 1319057)) (node (lf 64325255864341) (lf 117653515960360) (lf 64325255864341) (lf 64325255864341)) (node (lf 193520556818464) (lf 122606686879756) (lf 193520556818464) (lf 193520556818464)) (node (lf 2105583) (lf 118756382900232) (lf 2105583) (lf 2105583))) (node (node (lf 10330320810210796666888) (lf 1135039058432458864) (lf 7748515314347014651954) (lf 10330320810210796666888)) (node (lf 16845856923) (lf 864786791604420654) (lf 16845856923) (lf 16845856923)) (node (lf 8121032745) (lf 122607492284452) (lf 8121032745) (lf 8121032745)) (node (lf 3440925) (lf 1044916484389896204) (lf 3440925) (lf 3440925))) (node (node (lf 221199) (lf 927820694518611984) (lf 1044953874362597450) (lf 221199)) (node (lf 99740291233317385788735498) (lf 1116992771199762486) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 882810542271004722) (lf 7852679251) (lf 7852679251)) (node (lf 3424585) (lf 118757188206612) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1044916484390076436) (lf 1204357)) (node (lf 1826959) (lf 819738698689347608) (lf 1099005866923688040) (lf 1826959)) (node (lf 14832738507) (lf 9298077853035035983936) (lf 14832738507) (lf 14832738507)) (node (lf 68727597867093) (lf 118760075100216) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5033517067) (lf 3539327) (lf 882803388063301668) (lf 5033517067)) (node (lf 10994736881380117200906) (lf 864776894657495068) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14564376728) (lf 12818571276) (lf 14564376728) (lf 14564376728)) (node (lf 9445854497302812229816) (lf 14765514860) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1220629) (lf 10939531316) (lf 972892979373686822) (lf 1220629)) (node (lf 135801968418983) (lf 1135009369000722472) (lf 135801968418983) (lf 135801968418983)) (node (lf 1089999768121016482) (lf 127550328922124) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 8657838145) (lf 7748434226463977652232) (lf 8657838145) (lf 8657838145))) (node (node (lf 119309428007049) (lf 79168327188496) (lf 8560172056890246201400) (lf 119309428007049)) (node (lf 1564855) (lf 9298239972726016966702) (lf 1564855) (lf 1564855)) (node (lf 62129722712141) (lf 127558314950692) (lf 62129722712141) (lf 62129722712141)) (node (lf 3457321) (lf 111055640805388) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 990893083023835156) (lf 4630618117)) (node (lf 10805780625) (lf 83568521281560) (lf 10805780625) (lf 10805780625)) (node (lf 13893214353) (lf 8855401031261475225664) (lf 13893214353) (lf 13893214353)) (node (lf 1135043461982863588) (lf 122610043617348) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140973579) (lf 1134996725959720976) (lf 945863679390810148) (lf 1140973579)) (node (lf 1974465) (lf 9150449837458353291292) (lf 1974465) (lf 1974465)) (node (lf 138003407855819) (lf 860285394489851912) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 74769206706184) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840616371656237060) (lf 102265520816186) (lf 118759604289578) (lf 83418980840616371656237060)) (node (lf 66524279136297) (lf 113255335444520) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892455) (lf 1004403881905946644) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 882780301003620360) (lf 3318163) (lf 3318163))) (node (node (lf 10537361547) (lf 819734300642934800) (lf 120958627971128) (lf 10537361547)) (node (lf 97926681115943859833552900) (lf 981890277923356724) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449731119) (lf 945860936248999974) (lf 7449731119) (lf 7449731119)) (node (lf 3309875) (lf 120959432949772) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122439) (lf 3285391) (lf 972892978165727252) (lf 1122439)) (node (lf 25841275035655) (lf 9150503878454858579992) (lf 25841275035655) (lf 25841275035655)) (node (lf 102158438020456222141603906) (lf 112156629172300) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 120959835824202) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 10939170856) (lf 14496399396) (lf 7600842263877932630150)) (node (lf 1089973376620322978) (lf 837765192095219752) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1135028616763637916) (lf 74774039224328) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056887) (lf 7453151213295266594824) (lf 1056887) (lf 1056887))) (node (node (lf 14429659287) (lf 963882476215304227) (lf 115455969345578) (lf 14429659287)) (node (lf 105565532897432) (lf 819750793317351470) (lf 105565532897432) (lf 105565532897432)) (node (lf 66528037642343) (lf 1044940126843371540) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178773) (lf 1044909887589253128) (lf 3178773) (lf 3178773))) (node (node (lf 121506572230805) (lf 7600923328666862616592) (lf 118760410021956) (lf 121506572230805)) (node (lf 22012264456) (lf 1135043453861691444) (lf 22012264456) (lf 22012264456)) (node (lf 1657386792662171752) (lf 107758515421226) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3375425) (lf 14764834828) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 828753594659684388) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 864776894657396764) (lf 57727112241189) (lf 57727112241189)) (node (lf 1531270608053633044) (lf 1135020364117311566) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905775554745) (lf 1044957723190165586) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3422724115) (lf 837765199141748782) (lf 8560090982201348735014) (lf 3422724115)) (node (lf 1499191) (lf 136347495333928) (lf 1499191) (lf 1499191)) (node (lf 843877) (lf 101161445556236) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 1098953083654012936) (lf 2056431) (lf 2056431))) (node (node (lf 10330428900450345582600) (lf 684626311687372816) (lf 9002893911361545863218) (lf 10330428900450345582600)) (node (lf 12953542813) (lf 8855301942174068244526) (lf 12953542813) (lf 12953542813)) (node (lf 1117024664621465828) (lf 107758515421220) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359007) (lf 2818867212) (lf 3359007) (lf 3359007))) (node (node (lf 516111) (lf 963849491537641488) (lf 120959835930698) (lf 516111)) (node (lf 129206375243915) (lf 1116992771199860790) (lf 129206375243915) (lf 129206375243915)) (node (lf 8255332435) (lf 118760075051058) (lf 8255332435) (lf 8255332435)) (node (lf 3162443) (lf 1098959680723779604) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 7231925398996240449556) (lf 1335431)) (node (lf 2214830097) (lf 83568521183256) (lf 134155183489132) (lf 2214830097)) (node (lf 1695823) (lf 927847082797678656) (lf 1695823) (lf 1695823)) (node (lf 66528305913909) (lf 1044940129259290680) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15944059559947) (lf 734172510832263184) (lf 1044932977064558628) (lf 15944059559947)) (node (lf 11142112669538808283150) (lf 1116978477548339228) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16644776088) (lf 127556167467103) (lf 16644776088) (lf 16644776088)) (node (lf 2056315) (lf 134155183489119) (lf 2056315) (lf 2056315))) (node (node (lf 46732801122323) (lf 138546787024931) (lf 1044956070969933862) (lf 46732801122323)) (node (lf 9076653869361651925142) (lf 963875879145439272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047258181) (lf 134148203733004) (lf 7047258181) (lf 7047258181)) (node (lf 17249018049) (lf 7231952413996934955016) (lf 17249018049) (lf 17249018049))) (node (node (lf 7969822186296669536392) (lf 918813493921382416) (lf 990902981044551736) (lf 7969822186296669536392)) (node (lf 11806492703664705568800) (lf 100061195714612) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429788193594314408036) (lf 14966161444) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244331) (lf 120958224842764) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 7453367392674450538516) (lf 10000343173)) (node (lf 303139) (lf 7084369463003828371480) (lf 303139) (lf 303139)) (node (lf 131955221430416) (lf 9150566950839874437184) (lf 131955221430416) (lf 131955221430416)) (node (lf 138555110105316) (lf 1044942878508122180) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 3154239499) (lf 89620398997528) (lf 107759387836452) (lf 3154239499)) (node (lf 32439284441139) (lf 927827291588378652) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029675210) (lf 909801897895477256) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1711438235534573676) (lf 909801896485683208) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 702645114753925252) (lf 105564055699520) (lf 909834881834975274) (lf 702645114753925252)) (node (lf 66524816023605) (lf 131948912214056) (lf 66524816023605) (lf 66524816023605)) (node (lf 7449927719) (lf 909808493555867668) (lf 7449927719) (lf 7449927719)) (node (lf 3293449) (lf 909801898767892488) (lf 3293449) (lf 3293449))) (node (node (lf 14698111123) (lf 963849490866274320) (lf 1098979471933669432) (lf 14698111123)) (node (lf 125358017388676) (lf 1135012667535654964) (lf 125358017388676) (lf 125358017388676)) (node (lf 16175194287) (lf 122610311807014) (lf 16175194287) (lf 16175194287)) (node (lf 3408183) (lf 120959835652108) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3482023) (lf 120960775782420) (lf 1237127)) (node (lf 56628003266567) (lf 963853888913047576) (lf 56628003266567) (lf 56628003266567)) (node (lf 102158438020456222074355730) (lf 8855401037858544992332) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 1044957722653294666) (lf 2039929) (lf 2039929))) (node (node (lf 10035172900632860393480) (lf 105557411561507) (lf 134155183489060) (lf 10035172900632860393480)) (node (lf 31339638579237) (lf 95663954444328) (lf 31339638579237) (lf 31339638579237)) (node (lf 794719) (lf 1099000913752653832) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 8559955857719852957704) (lf 1007727) (lf 1007727))) (node (node (lf 14429642887) (lf 1135020366734786638) (lf 134148204101674) (lf 14429642887)) (node (lf 136352328261784) (lf 95663954493486) (lf 136352328261784) (lf 136352328261784)) (node (lf 66528037642341) (lf 81371108990996) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375385) (lf 747678904554258444) (lf 3375385) (lf 3375385))) (node (node (lf 14832378013) (lf 864770299735310352) (lf 1098999268511744068) (lf 14832378013)) (node (lf 50033081294923) (lf 864791189650931766) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194345) (lf 14497079338) (lf 16175194345) (lf 16175194345)) (node (lf 3506497) (lf 134148204101644) (lf 3506497) (lf 3506497)))) (node (node (node (lf 684626317392527492) (lf 3187075) (lf 120957419438116) (lf 684626317392527492)) (node (lf 31338833158153) (lf 85768349745180) (lf 31338833158153) (lf 31338833158153)) (node (lf 12618104422856248672278) (lf 119853210615892) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956283625) (lf 14765719647) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3422773267) (lf 1080959579020197934) (lf 972878685722312742) (lf 3422773267)) (node (lf 65424767508503) (lf 100061195714600) (lf 65424767508503) (lf 65424767508503)) (node (lf 942183) (lf 122608700391436) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 972868788104249352) (lf 2023615) (lf 2023615))) (node (node (lf 101715094462601) (lf 684626314640162832) (lf 9002956961756329164850) (lf 101715094462601)) (node (lf 1581213) (lf 927837186387722286) (lf 1581213) (lf 1581213)) (node (lf 136355549880550) (lf 122609103093796) (lf 136355549880550) (lf 136355549880550)) (node (lf 3522847) (lf 111055640756236) (lf 3522847) (lf 3522847))) (node (node (lf 1319063) (lf 1134986279256850448) (lf 1098989367538319434) (lf 1319063)) (node (lf 981897982156300426) (lf 8043645209526441345082) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16846332147) (lf 122610311905330) (lf 16846332147) (lf 16846332147)) (node (lf 3342667) (lf 7231871355800711905300) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p33750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc14b9283076d1fae41787eaa5b707f410381a0a5b303e401c82f108e249cc3ac81328eb720bc3ad52d78bca178438052d58492054c08582710a1e0b62969c6d10c714b463f6875d8faa1d72967c50d0a1e1ad2917c553245d4b3609481cca59716c41c880bb05410e86384838b045e0e82964c70b073d4b1e26f871309e54b16293858b0486022c95182952587495c3c052c189d613a41e852bf8cf61a3438052bd812e0a523d7c87f0f5d4aee95d827f04f241e295dd0fd04ea42920d1c1a30a56149c8f241a3a17e148c860419f833e07fc0d152b9822611aa183c38f060d488e1c5922284df091c03082a704dd4ade185922ea56b1f5c959c8930f4d4ac641992af910e1db2956c2390d53055c0d046a78d521a9c28b52ab8b1e172a954c24704dd48be123922ea54f07bc07152a5835a12a2950c5b10bb54a3e2d88255054549fe26f822f244613cc440c7df107320ec41c485182aa08e41a781a08fef1a940d983668e7b139c1ca86b30e010efe02183be8e6f183408982d884a3140c12885a48e5f148412747278f061a76440873c849b09348d78531232614bc8d8928f1f5109361268f2521560a0c93f8737233a14648d8858924521e1439788510d3a16942068fa88d3b093479290ab050649fc28c869d236248a43c2872f0e8a1e0439387f70e6e46747d491ad0d6e16241d6808d081a0fb405884a1038e4a8234ec24d10223c9234cc69d0dda1a6293fc02f21551cde39b850724fe464c20a929d884a1002949d2970f0949fe12683d31e4920461e991928f370a0c91447378036141494047338a0a0f32126c24d2526155493f853484a3213c43f883e849b4a4c8d985190a16141c02b90ab047e1cdc8c980412362009c952903500724a9c12890ff0a7a09343c087870e4e1ccc41f91ad10220eb42c4850284a34a4c8d980570a1642ac94e873723264a9481a8039236208fc28c85070a0a09bc89b829b0b1609443c087870e4e1ccc3cd8295012e46b4408d19d08322042953c5ef0be2469408991629023204420152a5a26e42ac11f92932366015c285929d0e6e464c0208027020e458c2f880f10a3246c495287810e4e1ebc16782f70212469441f83af0a0a162c281853d04e243fa952cfa9254708fc01a8250a543106c26c529f8b12168294ec50b05e20b9c81a9163007e041c01347378e6e015c28283cd084a3ea4205919c8e6f42ac01e83ab047e4a4c8d9929d007e40d493b87eb0e6e1e24939529da15600f402b9293236614642858027253a1fac39b8789007a08fc128927305ce40d40839162a53b0eac93b83b7206a11b408491a4a537162c2d052998fce4a5e4378850849b090428c90ab04ee0932941d2830f354a4e8558533232600f41d591b10a3214141e98f2500ae0f3420f8425233a10242c49293226e162404b83eb24521fdc2b68727109e168294ac40f1f514a4e3c087270fee14cc8c983ab0a5e46bc2829293233a10241e98f2500ae0f3420f83eb011a3ea2949c533232614bc8d7850507a63c94948c42524db015c1e64811902211c48d684ab23492046408926d23594a3e8558035236608fc28c850b0a120eac1d8840f0a6a4a44947927304a2458c81a810705b60d8489b808b0b160a5c3cd87270fca213c1db86230b494a4620783ab0a3214243c087890e4e1cdc3fb87eb076e49dc2369035235a46940848469094212ac8ce808d0b120fb2947c2450a3214bc85591b305ce0942946c65b02c20c7a945c0ed01014a2611f8250a50f12ac23452858fee4a0e43f87e4a50310941e6527f802a0ef493ec41b235949ee00d8015010149e60c28179043149de294803b08e60eda93ac47101f204d2939c52b05e20942938c65b02c21242937c22303f613c43bb8893106149b625084ab234a0ebc2f780f908b949ae35e926981ca2214443874c8eb31e1c42b8758a4cf1fdc43f8740a4cb19cc33f8700a4c7053432181750cde051e3b3883b10f5050635584c2810b051c00b8140810702140098082a4c315dc92fc6790d161c022d3c5490622017413845a38b4e13e42d1522da45a061c09e522d820608640bd813c8207041408182188f270924916473b8e761e4a92ec89310b1496e43f87f69003217c40052598b161624846525790fe1e6a929c58b24a5001600280010b160a5292ac1570431212639988108e571cac42447b58e661ed23d8c7f910de203a3c7c78f11021ec2929c84f0b4949461f5924f8ffa1e8a926c5a524971fdc43f884ea49316942d087070bb5491e440878ea48b14cc1e152438bce15ea920c10702891ff639b87fc8f3b1e3c440879ca47f3df42988f848f1b21fc3c647b38f661e7e437879ea47b04240a2523b81ce48e641b875190be1d420adc15b02be009a91bc15d02b2009a91ac15302a2009a919c6ab0376130a918c0bb01c948be030827083ef07dc0f786a306d21afc3e4889311052f9e1c583a08c7f041c16c46398c7e142431c4b0797ce0cfc193833b160d2f9e9178be706522c9a917c32d06862bea521ca43245e0d141968a3ea45f290c5f3832b149d290e19f8327067a290a916c1070c060b62915c23102aa06828d0d22b2342103c8c7522b881a102c8cc5229847e0932913d227245200ac0178f5ca453489c76580351d69489e016803300723ada912d211081e3f32911c22f073d) (ReplayFast.packedGroup 6 0x271a9b4c4f517a720e44304b6180e60abc15b8b6117a602ec383856d25424b24072536790061d2a9b2cedb26c703b404153618ada4a829afc5b705454d762a49300a6b3087c9ac535b81ca4b242ed5359814e4d5e0e780e726ab1d443b8535390921fa29a8c6a1094d4d3e41a881f08fd4d3610781a0a69713d435f932d908e20ca983d34725e348e407252e58f4a1df2971c05100a6086296ec7350ef54b660f980e4a54f4a9c0e7523ba4764d1a96ac1fb10854b263aa8862a57b006c03e482f8d4220ba952c0bd01c949fe38484f4a4e73b2c2388ef6a4df1f4c41e52518226183416d5231802600740a248978d7a148c35f42ab87320aaa44ac4df24dd0c0612083009127091c98344f18e1e13c21c5c38b24fd2246270932c910f10349724885881e4b8a43fc09724a121de1c892f090df055496a486987164b2242fc23f25b121761d592dc9077163495e482f89c24a92415c03924e51cbe11f872e85970914165424b847e092a150c39105410a4e1218292852f090c14b429984860a6214ac24305290fbe1d683ee8fc708ac9184309871e0c22133c24104cd098e120826284cb0904132426184820982151c39105450a7e1c8829e87d70eb41f54305871e0c12127c23f049d0b4e12282d285a3091416842cd848a0b321cfc38b073d0e761c5839c87370e2c1cd43b787560eda22dc3af08b5115e1d7845688bf0ebc22f4459875e1162254c4e1095110862728420894b138425247778fc61dda3f0c7e30fc11f4e3f187d28f8f1f8c3e347698fc61da23aac7e30ea907ee41d81fa8ee720ec3b94809907620223f9c83b10551d4e41d87528fab20ec3f9476790761d9a008c7d500211e2e3ea878a8e931f543a447b98faa1ee239ac82f0e691d1e4178746902720bc409485790be2172403c85f100d1fc642f87f08f57217c3d5479790be1e5a40cc87710311eee43b87ba903f21dc40f47ef90ee1fba423c8871109209e4438826902f221c40b47cb910e1f2a420c89310811ce64498738904b224c412481b9126206a401c89310051f2644987c88f7b224c3de484590ae21a23fcc86f0ff11d1643787448eff21fc3bf472590fe1c92406c87f10191ba644b86e890872254374484191221ba2281c8430a0520fe42085028eff20fc281477d908e140a3bdc8450a0507ee3be81fa8eef1dfc0fd476d8ef607ea39cc77703f5004639c80108e6b1cd400847318e620042396c72d00211ca639480108e4b1c9400844f38446137c2798833110e1db40d581cd110a1a8c35e883111261f241748367871a0d9a1b4c38d06d1129e27084a688ff138c23f448189c61202211c4e508450fa61d683e887db0eb41f643e7875a0f9a22ec3af08b913b626f84ec89df137c277510b845e442a0a0c4e702814c061239300a5bf13a496f53498a6242fa95bc553256d4d1e11692c6a68b1c5c91152b98c1a4ae293bc3ab24ed4a8e29392a28fef0e343fb53438a620f02919c4cd24654d0602183bc855b0e6415644bf89ce12fa31fc2490c7d0c761cb831c86430e5c1904323872e0c8a1b9c39506e509c6123827084db091c13642d584920b5216cc24905b109ae123826a892313a4248431b872e0c6a18fc397063d0b7612482dc85af092416b42db84920b6a263c4e7098d130e27384c28983139c26044c589ce13128e5c353239549c627492708e6f092439b528d872e4a322d3c2470b4d4cfe41a876390ee1d8a99ed0a508e642ca137c55304dd1de63bc81faa213442488e531383aa0862411c50f0c6d1e5643b87948f8b1f1441d88228f8321dc3e05001a0024c4a99dc5510a921a52155c70105560862068c0610aa60f42066c0d1019a009a8e5c3970ca2055418f510b89be1c5c27850578e2e048c98f92b12671410e82b847108da410a82bd05708e6472a884d10b08e6400a800d33b200211cc884533b88e211b47ff533984424cde0d581cca66b11c48e651cf88e611c48e75333a63e088c998c83d039a1dd63f18774a65f08bc987532d83661a9422384a6a65708dc0cc44f589be13d2994c04107814c9e2748494a64b16ec2dc8516a6470e5c0aa831aa64320d443ac87710e94c7e26f822309e14c7698e931f14360ccc50b531f86960ce457d531d869a0cdc1a48a3ea63730b461b844718794c662a48578a62f00fc03e52078812103c7e151dfa0d6477c2379206a62b1bb437a86d2a62318349885313a0164464237910ea623044c233530f89be1c5c278888117cd4c360fe820703311e963ea87a4a61708141098198a61304242345307a5fa4c02982c01d00f94c0e2748498a603015413852ff89ce13a423152fd8aa2153438042cf848a0b3a97dc23103314be608484668e7f20bc39f52f7846e068297ac54707994bce123854904d9497605d838f0b621c4c94785db0f4f49743d352f181760a8a180c5410bea0c04977c50304ce1cec42352ed8e0a186435e45c794863f5a2e1c5c70b86145a7ebc24301160a5a7dfcfbf1f6e10247eb52eb811610349284ba5884e1012521d2570e8128f65218a3d25d62e741a58ba4a5d70cc419c8bbc947b290c51e8a31066628ca974c6f50dd61a6a973c7070d794b7e0ab8490a4a30eb42c6925125bd4b9620591dca5c700dc96e52e183fa081c0cd52df8486025c14b52dd8a4a0eda941c40f0a4a162c1d582430116)) (q (ReplayFast.packedGroup 6 0x3594a458ced1b8a369c01a92a305220a3c3c487850e8e4a5ca4e8407081e0eec6d8549d872a0e4c2d280b10d6e071c1c3549b86ae36b2a4cd48906b1522e6b285271b8901ee03d8dbaa90f14cc994534f8be218aa3e2c62b10da12063c5928880f70e5c1c9807b06ae0c946b2948b290e1a440cb84931b8232bc1418aef0c92053ca2f87c5090101eea45948704221bcc10186ff072636b4a46807b0d2a4d3c6d88531292f0f04a49804303314d3e1c994871b5a5234a4586f30dfe01ec34b9495092637246b28395072e11cc2368d2b286e06346d48caf05f60bf413f8ae715de4d3c579549595da0cbc5d954938a624ca203dcdad1aca01ec140827f1b8232bca48c399072603b4a01c5e7057501ee6d68397072a01eca1b8da905fa0beca438393291a500c6dd548f8c024c22a01c393290e2b9ca45849315de2bcc11787172806120203dd487072636b4a468d65291608441018d2b0332067434284931b820a045738aef15da2bcc324814f00f6523c9f08db0a91f11bc9a7d34f221501ee1c98ae70e2e0e64569806300f6265c3f1923928c15236a46832f066a28caa46ca1506622b9aa45d487072e0e4c4e383591b5a0ccc19b8ae6a9131bcc1cb86ff07261a54349818f06ad521e6b29485a90636a41cb839305be0b9c6d68dc906b21a246dd5483872a0e5c16b94370c0634ac6e482f11ac952061cb839928ff0154135547d8b621762a3dc38d0d462102a3cc7bd0fad4ec638a822b276151de9e59228a8eb143c1e653ef8c164fbaa39c6a30d7d50ce0ab819a904307bc072481b8d421c241119432884308b405e842109e9201e05e88211036201c41884230db25182a38c727049d51be11481710ec620d427a546d83861acc261546b8e1250caa34cbcf073d519e0d594658d460d9aa31c6590645518611684f4a8bf19240a78308a8bb1f043e6534b8f161df2996d32d0d8547de42b8770a3e31a849a551c3845205d27dfc6430cd5221e7df88872386103c8fb41118222043410c4fd1a3e23f4420591d6a8b715b41ec5225a44a474aa2cc70f279f08a49e75457872a06e410c542d829e50b2a2ac3690f961f625dec22f17794ea635293a8a7a713249e94581835a4b322bfc57f0a0a16029f8c22d27e14a9e10f87530ee64a9aa28c0a728a1514e10f871327e1514610f927f289f48e4071544d845a4f1e9e380e4a7f3087c090807127f205daa25c04b04cd51260388174a88f048410e81cca88b088c93f54438d421afaa20d42903991086210943f900e20daa1ec31b0caa0b6aa1dc2bf0fed50e615f8366a85f053ca175437820e0b52a1ad2e7265a4d1aa19c4f528634cb435e542f89c60e3432482bf060e1f1e3e386e8a6971c249a5542d8c920c1aa15c01d02794f5e311812920d520169eb8804a6cf4d9c072535581ca4d540e654298ee61f429d6c1ab0d464eb40e75427831e0212a12c04b0a7a4b729f5d3eb07d949263a087470efe214c2d692490a762102a11c0ad28431d243f6541f852e012c9dbc7350f45046e08d93b6a83b1fe4396541b807e4b8c0135419a65a13d2a0bc041077950563b187db073d4e4e3559392a82705540ce5411831a0212a07c5070a2618eaa06c52f0c75502e4138832a81301bc072540797ce073ca02c7730fbd500e40d883109e950063da8730a7ff06d40db8026a7fb180497c53fb80de05349fd535b8ada01cc9ad53fb82ea4fe69e680e4a7ef14cc31d53f58b4a4fce3a48854a7e34f949a346538ca61c029f7c6070e014fb63958782a7d71ff43bd53e9806e02c29f3c7250f024a229f2c83710ae1d4441892b3017616c4950887704fa03929f1c1ab0d460da29f0c533078149562749254a7bf1c2c9eecbe70d7e4f6e42387d88fe31fc441b53d9827604e401353d7903e12029eac07101c94f4e35581bb27254da69b485d8a7a308b403893cf89ea4cfc0ba53cd8ec61d3a9e5c78b0fd94f2603880e7278f48e427a53c5a5661d2a9e1c20f03314f0635283df09514efe91b8320a77b030c21153bb84424c3a9dcc6b3098d4ede0d381cc912f19240a784808c8f1a8c0d5838d0e12088c26f883110661f24957884706d20d9c0e681cf0d7e1af444b808b0b1617c407b80a70b42213c92b87af0efe0a5416786470b6a21029dac155063d4ece05e8422a7632f9c5e780e2a75f4db42ec476b904a1daa3bcd2af0ef14eb635f87758eea223a9d5c1cf26aa038a9d4c1b309514e9e100820f03354e960aa8320a747015495453a187e213029cfc54925514e763858be681bf4d5406f47618ec205ba9cdc1bb09894e6603980e4a72f154c1e753958fe622329c9c3f109894e46293938fa5464e3694985a4a71721842ed538987e24e1e0e186b30989177609181cc8baf177436c85d6a70b088454fc71517cd271e4e38385153d4e0e05e8be701ca2f3e3a987de977b1c5c5f34a9f953e2f3c11189c7261e0e045de53818ada1c4c9b492a0a6ff067c9bec15506b14dee3a880e4a6f314bc2be537790ae176a9bac1ab039d4dce0e792b109e94dc635584c4a6df16bc211536d8fc2218a3b0d2af0ec11d9e3b387de938f271c5de932f179d271e1bf89c697af4b8c04049c7953e2f5c4e38bbd0e1608845f387df107213d45e7536b835a1a845b0c447094d2bde2b685af0bb5271e54f8bd715ee2f3c11182b516c2) (q (ReplayFast.packedGroup 6 0x1d6c099806b298e2caa8fec5090a0e14640148017075e54fc07c920f2442438c90b8fdd1eb248fc95194c523f948fe11f8029002e0b94175953b231646f4185912704ea012c8ae94c3245147f607c8029002a4a8c3c4875b0266058c24b847d08b2128420191fd081a2f02907c0f90a3200a42f7923f21aa3d2c11f82f12a9620ac22e87890f0e12843ad884524ea18b40e386b709b2483a91fc0f90a3214140148017002648fc8708f5705e255242f780f90026553291fc5ef01f2142428c85052a8e48fc762954b2a9b551422d554b85e2552640a875d0f1604cc03a824eaa8f03e41d795431de6551c17482ef213e42bc16c82db06160d84840908f0482012c2c5808b276e3f5aaa3d5430bde03e4aa2845b102a20343ae886524ea18b40e386b709b6436aaa2c47d079d550e2f780f9047e0bc442f882b02c61e043c3880d108a116c315847d0cbe126aa9fd06d20de3fcc76f8f6f0bde54f49518787108a18aca9f865f08fa1254830553d85ce0bb4a9e902920720b6c1858361200e405c13a95418b1648a49618fd6aa7f17bc95187810f0e203442284570c5a128435b84d120cd54f617382d9205154ee17282d9231554e6a62882aaa6f141c2828425079a54d600d8400aa6700f4944524d811a1624206924d07d554c601a802f1d7954be03d8397072609dc13a835706b2062c3438cd0aa5b14b401e9228aa57549c6875529a48e1e0aa93c39507260784a8f55238c0212ac9844ba9975233eaa8bc52b0be2093ca67c2cf0f5e1e023c7d4cf0f02093c27d84f7059e1e3c13154cf8f1a1ebca8b4ba999ce325c6798ce119e203dc172952317511ce639c87d6975301ec1ca839707322e7c5d494cf16b9548e07b82e50a5a00f423784731a0a343c6848d210c02548c67a95258d124b4aa91c07b05f209cc12787810f1a1ebc92d82cf0596140427f826304ce0a3c02384830796118c20f84a109560fbc68054078442501aa90c68706b1533e147852d007a0eac120825504b6533aa8dc1012a35547e3688386aa3b1b4426d551b8bf61172a8cc6890c7121f63f0887c811f1c441cf404d8482023c0268010aa2f098c27f82ce992f325c6735515884a10eaa83c78d04c9325e15e8c970a5a14aca72531d8a1e14242be5263876e4a642d04c97aa1e338464b8cfb2a0e01ec01e827305d6093c3c48787108a1d6ca4f83970726345468280f908de04cc0b18d0924c634842f7931d0c55498e0b1839707261a1451e4c9799f6543ca838ce100f600f4a4f8241192e3414a898d2105e2498c4155513872a0e5c6e452638bde11c407c83af00f609041c487810f121e1c406875b108a116c22e9275026618ac3168643029a1a840d6821d0e0a19bc931887b00961fcc0fd8725012212a2a88c04b02d601daa87c395072e50daa86c2b90af5542e2368e12aa0f0e541cb943719c233ec01e83ab00f614f413b949f2a0e1cbc3c087890fd6542c239927707a6203403d82411a0a328407c85ef00ae1dfc22d845d08fa0f841e584251a01542e01e807b04ee1cbc3c4875b293e0e541cb8d051a4203e4237860307a604cc16e8ca102c6542600b801d2965541e1ca839705e20b5c3018d20aa0b0e641c982baa5274a4c2d05503802614141e05501811a0faaa7fc58b1bc9214e429874729bd53f600983c0a9f71e8c3a38dc0a9f300e4a698ca6a9ef180423354f58d0a15daa79c0f701f235b4a4f8d80a983022c6ea4e3f9c7e148428f8d749c7f38fc2968d9280f7530403d54f18e5615c2a77c1010e4953b601f818d00fd051e0a3817097df0cbc5f754eb838e136aa46d48d15c553a633289c686b7197c51e835b1c1118de2898636a987022ca6154e7802600740a15499872e0e4ca4c53eda7da15c2a72c395072e39246e48deea9c70514a70c3850c79537e04580aca9bb531422d54db805e0b9c39754d98b161dfaa6bc013078553561cb83931479534e017802d1a49534600b83c2a99f1c943c0824ea99b143420047278e4e48a26d8c0f705ca36c2a65c41f01b2173421e54c98a563aa2a63c7810f121c943ad80a3026953164098788a9871cd43c454c1872e0e642a9826ca97f385c74586651d0552f601c82eb02d636c2a5dd405039952e632f849ea96f0234a5ac7890e8e02c2a59c0ed00fd52c624194af80ae0f3a04bc0970b1a0fb2a56c533294d52ae04680b0a953120c24b54a788360eeaa52c52f0d0a18d4287857ca94714c41dd54a182c60d72a4fc395072e5276089860d05b9526e298949780820f0aa45c043268552166dd80aca9070e641c994029b93180c16b4dc5a7e602c26e0c08b016136ee3a287849b6f0e5c1c9818f0d120d6a6d8c1330eb21cba6d6c4fd0ae136a601c8da782661d641274d658a62084410194969a57120c97c4ced890632be2a383ce973704240a1407b872a0e5c1c9807b1aca2e6c6d482d70e6e50dca4186031b6e34ac5ce8ae31b92217c0b1834729352e6e6b2807b0de60e5c37f8393173637241738b9d15c633b46d6827f06920d1c1408caf138e28c46e08697031a524c5cf8d2b08e636c2676c39700f60e4c6b28b9b1b920b9c571835706b233b43488dba99db1bcc37f8dc10d260a0c0cb8cae97373594a428d6500f60e5c1c98ae3173614bc6e08281050636b46578357032e36ea5cdc39700f60e645ab83951736) (ReplayFast.packedGroup 6 0x1e04829880d0a06100a312c2830bde0404a6e94da8b330234141823f0bde0ebc91487810f0e496c40688450b32115c1f084a10efe41a429e90090c4a0bb416c830b20751896398862c8b330fa425086bf20d1136628485070a3214141d784d90b323fdc2f783cd079e54dc20f847d1fd61624206855d12aa1fec3fe884510921dec22b855b094218947f887318d6e13422ccc5990e621e4694e90548e630a0c9148785252e1e243a3878124b608fc1d7808d0b121034a61879108aa0fb22ccc28324521e1494b8781047e0ebc2f785990e621e462c4840d0efe1cee2ac85a08e6317bc14192290f0220341e7847d08ae128482786bf89a2134c1be82da8b3317bc14192290f02203420184a12a8a115a26cc5070a32141426c87810f363fdc7f285ef0202166494e8fea8b3302342c4840d079a0f3c20f847d07d61ec422d44d98a0a203426c8ff71fca17bc080954c89b320342838519075e08fc14192290f121d1c26c902d0202546ca6184a10806415226cc51924b6141c26c82e70a0a0f34a9b841f2042157604685892a7513662f7828324521e1c42287890e8e08fc406862d0c561adc32f84d9204a409c24a84d108fa140e250845689b320341d781012a36116ca6184a108fa100c24a904c88b314242838519075e3b847658ee31d6a17bc06092a30f021e243c39257101a1d1c422862d0d6e3b7422c8ed12a36128420184d91dae071c046840d0161116616d836101463b3a060c23f0a12146417382ed1da23b4c16c82db06160d847668ecf0a7a162c97280a2809b142428c85050052005c00a801301f211642f7804d01823bd475b954d102a20343ae87a510ca140c1748ee905b60d840518ee68a0717bc93a862d038e1adc26d8ef0818317bc07c954d00d708fca9c404d8bde03e428485070a3214141d7855d00d6013411f82f10506093c3c087890f0e20343ad8747108a116c22e9275026618b4315847d0942071c0b186b70cbe126c20184d92422530c8f6404d8bde03e428c8505009a140c17489110181140e28385052a9a203c3fc8503081a4a7484c45038a0a0f34a9b841f213202340fbc58907d503060608757101a3e72060c86b0bde18ac3308665009a18b435c86b701f20ebc93a8133038e07240b2954d1092030426d909c81831edc12282cf05a215bc1c787050f22030429e804b04ca140c39880bf0b32225462b40c18f460c243df87c30f961eac1b4858b0116140c14a87310a720304151404d8bde03e41d78d9d1b324284174873b059e0b443dc886b0c5a18ac38286a30cc23e7440a875d24ea04cc0e581c902ca1afc444888d0f8207ec0fb804d0cca0c223dcc5ef01f21d6c409813308b6435c0b195408e771edc4098f9c80d7146428287b900d60a1413e873b216252e4841473b8bde03e42848505241e1cec16d520f8a120b6239dc27d050a1cec3d189119026553239dc36101462444185908880d7141428c87b90bde03e4284806b05de0b6416d924706c20bdc3d2873b1eee244418590b101464222488c361210641cc051c58b1fad01ae28280f9075e3e7440a875d24ea04cc0358bc11222028c0084f9d8bde03e4aa647b981f20ebc11f82f10506483a2aec5ef01f20ebc2ae87b91f3a0a0c12787810f121e1c406875b108a116c22e9275026618b4315847d0942071c0b186b70cbe136424d8fcc9f3b4bbc7ce828504fa3dec7ba94b9861609c2977c5ef01f2491e40a954c9f3b0ebc2f787b901f21d7439d813302d63dec16c82f706163dd47bbc53d28951ee617882ef05b23e1c7bd82f706163dd47bb82410a7a09f4025858b25dd15762ae82e905e23de22aec5ef01f20ebc7ce827d05063dd47bc8f8704e2091417b82cf1eee1ebc3dc858b10ca1df42ae862a9f3b17bc07c8f9d026655243ab4f9d8bde03e49238f811f3a552c127951b0f121e1c250875b108a49d431681c70d6e13647e6524782c617bc07c9547101a2194a5c862a88b303e428485190a0a00a400b801308b23e247648283248e3e8c2fd82e5049e1e04aa4c80d2a99491e07c8f89050652f46d8cdb11f61457e07782189b630a0c16c82f706163e5429e87298096099ca94922888b303e428485190052005c1d7845921ca3d6c11f8283297a46fc6d8918d05b20bdc185912922be14f4025808b04ce491c394520fa41e093a6d8c28301f200a42fd82e51b62093c0b1878124322034aa3c45b2a8311f424b445981f2142428385190052005c00a84591dee54fc95187810f121e14406875b252e04d40e38f552a823c74a8d84a1080613647a086b70b1210342d2554181f23bdc95187890eb604d47aa81c705b60dec26d553f85ca3c74a9f82db1e0e0d8413b95411e2154fe17582d906163cb2a61c08d081a1c9403380ac88b3142428385190a0a005c009845929861034a63d5372191530e07c83cd079e109420f847d219202342c483eb0ff6212422d85fb2146107c16d836121264bac21290c888b303e40148017002a004c1d7823f050648a4a5e878124b6203490782e52986001c02583cd079e107c23e845b08b214042508403298e54ee20683eaa98f468c8be9115298b0c2c16c54c3901a1e340148017002a004c1d78725011a530c16c82f7079e11f422d845909fe12841338403222a0c2c8d154c3802a004c8be84030942551422c520f8f12)))) (q (q (ReplayFast.packedGroup 6 0x13a43e58c8890b30c9427484eb0746299c38988591836488c3ef87dd1072215c9a389ed056229242ed48598e260e8c19284e90b5e176c43187e1268a216448889da90b30c942d787130bb6218c3f0934510b24acc1d184e9056203b458f8b7119a6030c15182751b2d299e1d1832509d213ac6378c3514ce27dc1588b45171a13ac2748c6f01861c542d78c9d0bb62164959928f17e23a141a9932694cf1c542d7822b14b71f0c1cf4a4989d213ac2d885af170124463899347112b2f4c2ed486b8e8a1cb2407c71507391f1e2748a67064a1f1c53482b714921f2e38b838a8f8f13a4533871309d6296c2d783250bb6218c3f09345074629223e1d3770fb91ee606c84408f6f4f6c35e47b389d2139c3c847b18c024bfa3c8c10908c91cc6178824e8d7f0344677466380ae0f2a330c70b0d424f72316c5890bf3149493142d18bf21a8c16845f780c24e5a2ccc4df0c2e13c4990866a8b2f1c7434d453985a21ecc05145038a060b9c1748eca8a073b441788ee888b7010422d80fd08363d5222dc503008200a429c8ef50a560bc423885ef01f201243c087890f0e20343ad884508b604cc315847d02c6197c24d8f4c8a73140c23880fd0082148c29c954308363d2229cc0fd0082106c778450381fa106c02180411db903f600483ba81431aac25f40958f0248a2024c23f1055002602080430052005c00a80130762146428385090a660ee4298804d009211c405080071eb649cc764953f25461e1494b87890e8e1e0492d84d9253a3d02003c013002a005c014804908e2028407c85190a0a00247ef8f891fa63f6414192290f0220341e683cf083e11f4003845f09420246268838509a5001e23885191fb20a0c91487810f121cfc3c1872b0f0a4a5c3ad925b1a3e348c07c85090a0213fc2f9844d0bee17ec7d195371f860fbc0038091012a03f429c816302ca05a424f81fb0cbe140c2b84539825a01dc0e380d909b6110c35b85cd0b3d03f61758db08013004c00a801700520124238800921ca437c28c94c70b12103407e87410e92496c42a855d0b42107c2e6843881fb103404680c1016203640e3843b09b6107c35b924c8013004c00a80170052012423880a10a0e146428280fd00124a748ff4009811a11c490f9219050608fc07c802900260ebc91487810f12496c40687250e7e1d1c1e683cf08fa122420f808d1d5e3acc03380a90856071c26984db0942002428083ee81fb004c00a80170052012423880a10a321414a9b8283005248a43c292970f121d1c3c0925b002613647358e6723e647e41e683cf085a122c29c81d901f914e6009853889b31624206855d09b2030229cce6b1cce47cc8fc83cd079e10ac26984db09121b3c35587008a0717442e7884288b3107c2ae40a181f2142428c8505075e48848718fdd1eb248fc05040c1811a103405640a1a5461e0411f80f900520ebc050912700961c94045915c8143004c954829b258a4572024c5090a320124836906f1fe63b7c7b7953d25461e043c487471ede496c050953720a10286046840d0aba166405640498a0a0ebc0248ee11d963b8c75a85ef01824a8c3c087850f06496c94b872b08b202842e68439083e157428140a18a3202842068503aa6e3b5a22cc2771d9a4aa414d92c51d9d036e0ca8183043102862d185a10c2e36b2024c5090a0e146428284590092140c3c885070a32141405095371fd5028611f828324521e043c487850f061cfc3a392970e564a74827904d1a82351440685ef075e0f341e7842b085a11f424584890142036c2e6844301de08642c3800909a6071c05985970ab21dfa004c4a10d56117c380800d001214e22c3c4d10376136a06dd04f1a823514222862d0e021c0c06d859f0d6e161626884db0376131a06dcd411a8a350c69f85ef09fa16142c385710cbe199406d462da09e35046a28d431a7e17bc34f862d0b3e13f42c285710cbe199433180db8cc2127c818884302c606543f98077043200240d284a908bd02868278d411a8a036406d80dd088617342f487010d3e18b42cf84fd0ae2019c050462d9a82351435b84d109b612d407ec1df043102868268d411a8a350c69f85ef075e197c33286630cc2156c30b849f20621dfc2d181950b0a028410c88430e4a069407e81fa8b33107c06c843a8a77127c32784968a7302a403b81c702c6136c38c849e8a074a7482940498a0641c47fa80490b1a4062024c79b0f0e21143c0925b0f5e41a411f85ef1abe356c04683af0efe14ec29c853d079a107c1f784a1089e128c392804909a21adc2cc86bf2055166617382cf0c4e199433187c70611140e2818ff10b321ffc92d8749109e10342c4808d0b4a02c4312c6b729d516662ae841f0799140e2068589011a0a0c91487810f121e1492d8747252e157405684d9a996168222cc5090a3214147b88f5d1ee6140c7b587810f0e1e147b68845252e0f341e7847d091611642128f6688b3107c406925b0bde08fc1d785890efe116425083ef001a117a22ccce5085a134426986b70b3e17342ab84430c4e08cc173945705b63d82026c5090a0a00a400b8015002647f4026845909b23d747b985ef0a061e0440683cf08fa189422b8f6109421afc7b645038506146491444d98a12141c28c850509b241c47fa82830bde0f341e7841f08fa189481592290b32) (ReplayFast.packedGroup 6 0x390625182f105d6113c7688dae9c5f0c2c1ac4e1189d2139c07880f908d636e26eec4e909ce17bc2f88db92572255a6d5c4710c55255e27484eb1b551126672895708913736141824e9b5703446d54db989d213ac0688db88d7f025435f4dc789d213ac1e44daf89d213ac0688dae8d7f13a427586be92af1a244ab4ce5812a33926dec5890efd36c6116923a9a93090c28d94d89a330cf462dd41502e1306e15c843a812b306c04a4c4f87460aea4aac5cd08811ece083813c88ab0edca1080b087c7087c9aa409587c6115404a87b3081a16240468d490156146c6278c5b24520a0413b89551a3135fe92d855c92ab03b472089550316386268cc79b196313a427580d11961316e1f1845509ce316c6568d191ace35e262dce411b15313e27387890f0a1d1c6d84955807e4c140a147b39a9202546bf87c70156139c0f087b3189e316a3d9c7b31ca239ac2f7823f075e02ac4aa851b1b7a384414092291bba53643c04dbd83c236d60c580849b634a5c05885a5038e334a6b3c3d30155358629e804b04fa09926a4c035005600dc6bc8cad1a5b106ca0b4095812a00d46cf479b8a421e6a04acd4919b239940558d9f0506148404a8d2d011a0eb411f85210e4a48a407887890e8e358402183d31c8d35862758145038e02a405880d9080e10ea6acc5212451352601f8d45003a07840a24d45807e4a2a696c4e909d6012c0688dc69a3307846274c9b831601f262fc0d11acd316e6ac8e2e93d31c5c1cf8881221511566a283e3015627a422a8d6092b313a427594d70795115627584e901a234b47018ca9009609f401587f91a92090404683ad12b2146c2c484550f0248a469444558e4a11543bf49e998b634f44f480aa98b713ac27480d11a5a090404683ad0156256427387f90836352426886d11ac2358c28d8589081a17bc9f54c4f8836134a1f1c3e31aa927a670183d31951256627484eb0a7a03446964957831e4c0a4aac4e909d614f40688db48e7706349b144dd817a5132251c4e909d603446de444f89d213ac0688dcc87c70f8c227445181da1102227ce8108931bc437e8db118f910fe0688dbe87c735547598e591c7a107420580370156147c3d88e75011a0eb427484e709d610fc6298c55189e25541db845108a60f8c3f287250efe011c68c443f881600dc055851f0f6239d404683ad09d23a0474d85890892128c223844d089e31744ab843f18be16844278e4105721c946678b2d00ca27a221fc58919360eb426e84eb0b9a1c4c276843f106220dc06c885724920302224c5890a3e0eb427484e712b2316c1f6844924b61ff4427873b0ef53906274818d092d35661e98cc09a3314dc9604c9d820e0b6a63cc52d2a6529a66e0942110b927b627386d108361342198cb1d06622bfa39cc739073d1fe627484e708ca4bfc00e850f25810f9639687f90ab902ae0558163193904be990866e81573a540558e4109ce29a426a812f13da07846ac412f89ce29a426a81c70156390468c803707ca397c753840909d221743f6875d03c23564524812f1cee03c42324a698156390468c803707ca397c75385250812162435b86d11d5a29a442e87e7252e1692534c47308da31e46ac40ab87ca397c75380ab09ce3b7473b8e9514d2111c68c840d083613442698c5707064cbc6074a699d2a3b7473b8ed71d5a327437886fd14d211c46ac8db11d0929a6273841b14d2315276ec4e909ce119497f80170a120f0276bc533193a3a149948eb326163b4634493269d6714cc710c0430781380e27484eb0cc537a620583b69b63063c34a93269b5b143c16c4d99876e4f2ca9943e589d2139c1f28e7709d63664202802108c936661f28e770a264bfa1f2c3e51a31365e1b0838687cb0f946cb4cef882e134a1f2ccef1ab2139c1f2840707be3a521f2ccef1ab20f940f08e9487cb33bc6ac8ea70a4e37a42c583e50e821d243a3925710aa1e2405185a525460d846cc43e5806a33bc6ac8ea709d6537c06c83e51c82105421d43e5875e139c6d6846d07ca3a526d6c58b0a4e221494187ed0fce0d843c59297254616946ccc6b7070e0e8c71082ed05be3ab47018d5b820e34fe30182da99df3a9c6778a491a3e39021fec41907f9347e20a83fc949300cc07c83af08de292444243e587ca3ab2677ce95038e139c26984171d29334e35b84d4993b3a1463ec4e9092d31e63d98e7687fb139c27583ff07fa005428383c298d713a427392b8983713a427384eb07920f2c2868a678036101252fc03d28ee0eda4b0c10702852166301863c81573a54048841b1c8202ac4f68d590f6639dc2368ead0f8f139c0f083e58da21352048c4e701210f7e0f084d281571f1c2748a5f1d2a02ac72083df282e4d0498543df88363a52055c0ab1cbe105c2748a6718a502ae27384e918f231ec2758c6b12c20f7c1f2885918fa16bc7538d19110a00dc3f6874912221c4c0558bf184462dc644a84f490b3173427484eb18d6139c63c83df1d4e346401b862c8f8f13a43e388591d2a106c7208b7107462e36613932f18f52dc65b889ed1ab12dc60c78e8494934b44097485990b20ae45244a6994d2397c753840d1a3129a627384eb07fa0ffc5338507002a0f0c7204a679a32103c7534a4989d610ea4f6c47308de3ab43d88e7690b31f1c2748859064a27b41d18c3693db)) (q (ReplayFast.packedGroup 6 0x4be3878643025d56be43a86190cd956b60898468ab57191419993dcaaf3187cabc55a98356073aad3c705188d556601a9558ab4b46ec7d6840f232d568e38a839e8fe31fc41ec55a1821204faacfc40b209142867fa82e9214156765da8ba7176e22445d9559b8c060b62accc70f0e22310a815c2e720554f7638893dc941308bc11182291411565e2a583c8ab231414ac85595824630b2ac9ca4b043a2aca62dc14d18b5564628385caab1f163c200558d8026005406b558b821e0dac16a558980b60f32ac3c2bf2859561650781291471560e1e98ec0926b09244a19421126916661168598ab0347fc336557f82462bb2abdd57b09e955f62a1857aaa8f048c112807109de55ac41981ed2a8d55eea1f93bcaaf321d43365577867e1f2aabac50f0a26172a0b8c21d073e1f6c3ef87630ee605c20a3c14b0c8a051aa6bc33d138d057618f831d02ba4aa23b6d4d70ed955ce3e88366aae306ac96654d9848e092418e4171a9b205c2ab7d47b0d46220c35e5441a8ce06aca2045c58a8615da2e0c5c50b8155b638286170cd555ae09184ef267f4cfc0b75295a3624a548c94c5b844e316aab4c4d50839316e0908c5aaacf12440af83ccaacb0ccc0575563a4e20d5aab0c3b3232d557e0aa835325ed426e174909aaabb017c191555b8d4a06cc25355598a4e48a2338c6010c7519b633886d70cd9555e0dd81e2aaab185c35e554d8c321c3caa6555384462622aa8c4c9098911e6311812908f1553e30f8619168555362768835106621d4423866b0dba4bb20e7c1cf09dd4cc61119330aa97119c2635549824e29f2aa3d2af1bb92016061814f1009551635081ad0eeb1af43ba81cca8e7188c4e35419a83251ca4f4c34b13d120163248804aa871f04183539b899a4e6a435c86b016121ce439866a828f051c3355331a66213baaa0c835103211e2a9fc021003a035aa98c16106454fae0a7847e97932f249f58a9c979304840918bc8a7d7049c5624f6185ce3d8284fc229044a26827eccfd92a62427c87141cfa562073a0e8c1d127d5427e17482f1213d20164028422aa7b08cc76e553b87663ed2a9cc14b279d12fe26284bf037e119a209c3b3082521ce4238872aa671c4c27655319fb23fcaa38d47100ed468601e83b69f5f043c10c4fa78e264f3a420d1a11f5e3e942048fa68d731ae4420551b9eae3cf42068ec4aa2f102442e5511838606f4234550782c20c82a7ec03d049d53aea838780800b213c42a92570f1600149144fdba3f63f6c20591e0a9bb3fec173900aa793043c9e454db904e1f626ddc11108d1140e01a81e529bd079e01a800103cb36ec91441d38d2215fa0b6c12102d907462818ee305ca3c720bbc1d103ca074a0b9c17703ce05caa6cc1ed0399534617894d0a9af1f0492354d188e63662279c70909e52c1659283331609532e02e8270a98f429477583d3215d530e89d8f0907a644caa5ed1bb1e560f4c8cc549586aa020aa40c2e91fc551de92883229f0f42fc7c3840b218d51d6387812ea89f1324369542183860dcaa0ac06125514fae2818ef6a7bb0e7c43e866ea7b72eec3e58bcc8b3319142cc53cb80be122c1e753c986d60b6a9e0c7050c3219aa9d9c70f273b08a427a53979fc24e4e17490748f3b4a6442e42658f3a099295ec01525791fc63f884f493d3089c4f453778cca4862097c12f09e902ce344849e815f1914337400181660004057535580ae4bd28ffc87510b53dfe7bf90b5081a3df27bfc40f08123dfa7efd1e523fe102c7ef532d82160b62981c0f71b651c9e0178726a5ff08949e44ba58b1e2e92813c22b204d4bbe13c9510a5cb0b9ca8b45998e0a1662316c4090c59224ea4088929f3b043c7ce4e85845a3a126ccc52d1b3137362908dcca5a300d49144b9f80722e7a6f4c0371bd14b0e0d993c0a58308b498744f189be13c23cdc02f0f353dde13e8f76a56b00f4a98529d84424e72947c4c9272522161d588849077090c41d523389ce48ca6e1c0d11b8549d68428fe108e641e2939c08b0b160a52931c4ab0805492608181448a8b150c2a28700a48f1914183523f89ea50fc211523b8e2616749969444a44706ec261520f85d60bbc77b51fd80be0f2a0ffc20703fe078a8fcc01d28e942662c78404a0cf152c1e6504f80b60862813c39b256a21da80cc47320cd3f667ec918b05e240a27ecc2e705ca41ba7e1c07b04ee09cc70f472784ea1c9c03b4f9d841a082c7aad3ef05b53b7627580cb04313b5e11381709da33b4476b8bb30242291a76bc129024628ca768ca09152e049c5574ead972202ec4fe4ea7857e0bd274ac5af0fbe20249d945c18b82145a742c0bb289e4d1a740c0bd26dd39de30186349cd7105c732c09b0966100a6ccc03d1b31397e37786f70da5394638c86929c8316bc4884e11835a073a6eec2230399073e11181ce9b731424a684db38be20b3a6d3c2f105d235ba658d32f1699317e1a7819c973f0bac1274957a92a2e7a415c23f10564b0c41d47f987460d6235fc2f704e1128e20d83bc889f008420240d181a213a42758c5e81a3155435f84e909d6128c3fc8db908e211bc22780d11b6614cc315d4fd0795128e4ab84a31c8218aa4abc0f901ee38446dc860d12ad18ae7018cb1050600bc290824f0f0e211427494bd1b4e36bc0b1849d0cbe1a242278ddd0c55) (q (ReplayFast.packedGroup 6 0x59fe2de957ca80b50141cf567d8ae61c029dcc1c327711ac635786b10a2d59ee3c59558acf3139426f8c6cacef0ac45ee56758e3a193c3495673808251dab38d24d0c464a8ab37c58b271937361788dcc87d3139427083e8859b17c417382ccacdb138427185ef08ad4d4e00e8466a5ef1384271846d0bde21749a9845687cf1394270858907cd2e7e1408b9e87d302341f441af8212009a049d25701260a5c0d787248edb17ec167407980f24bda1f6c58907d903d63c6944a81e703d407980f70ed959ae31886330b8159a61cb86510e01599e38a9642acc70184b3150978c9e1a5280fd09705e20b9c80f5665932e01c450a56638aa60f32b30c07500e625da84bcfe905d2425ab2fd3ef05ad1f1629587c4a8e7185ca3946058c121814380565d8a9209c2a14c2bf285117f62ff85fd0e0150c634392d2a73314c4a53535f84564e6270cc7090c461a8ca1884ec8187030c9af4e179c32385c10c565ba55e1f641cd438b8e2a0e2ab2cc64d0c96145ab2bc39f03e61f6c3b19448a8d308aca34565586a64e92b29c0c124ce1572a34d46901c9512611294488ecf1d9cad156518e321b4a333c70d28c220d441b887510ae199cb27c6e30bb552067ae82e91ef1421ea409086ac9b149c9fa564b8c623942b24c07b1b0e09dc7415647891e017c1e7564588c2131a534c40f14d1590e2d880bb26b5590628285092ace11a400e83ccac7f0f24acb963d8a9e1c02b1dd2e103c5033609d81390732033410c81b727b158e62b48af4ac6f091c15655c984564db2ac0c5692b025722b1ac05b079558ce1158be69d2b08ac38a8e9517cd572638695c8a9eb15a4a7a563182aa0662b17c5f705591d663ac812cab6f08acadb44239006108ab16c50f0aed583eb0791e2ab6716bc9b654f5ab66176a8ffd1ff0bb551de02b8080912b1c3444a46a782c249c45ee94768ae715d42b986a6a75f05541af477981a202aa39cc715275e0e7209bc52d08de03e46d44131826e000c09841718a8e15ea0b3c21d02ce05ac0b2873882cf08740b881cd02ce1de25f8c71317e145be07c80f722dd150e2a194f4ac571c4c3848c4aabcb15b42eb55b3a3fe199a977c02d25dd569e29695e4ab331c3cad35507844a56caa0ac70d2b314ef62db93bc9b9b00bc6e6539b8d564e6a5f5c65b2a0d2f762a9941495fb2bf45f58bdd18292fae197834917d52f7619b8bdcac53058424b462d807618b2b13d1af215609dc87f56258856419ab11d623050209ec83e5623a1aa09cc88d55ef8a96145a52bd5ef2c46295c60a562386920d34522533f84524cfab10c27b050241fab0fd10704ee42cab0ed101236a09dc8564a57868e295ab0dc5430a6215eab0cc28d0f2a1f6ab0bc2772c1d585638b8b26ac2705d4b08c7670735578e02a95e29f6711c47d9560fa41611bc8374fed88da11cc7f6827720b55806b008277239e478aaefcfed2bbe3fda7f6c46d08e63fb2b06d1e304ee443ab00cfe91ffe09dc8234a6f869229baaf9c33315fd2c3e0d681ab161d2fdeb00832f06922fda780cf012be60a0c13a911eac1715341364afd96662c641998afc9e0b3c14858960b1de93c16b06960b04e63c12b06cf2b04ea4412b05c27f04f2420ab04cf4b1dfe09dc777560796321f2c59755edabda449487082751ead57b6af68ef504ee3c12af6c2832bd94db69b68a9eac0b3aec1e98fa4ac074db41cd5601988a0cdc5f155ff96462c0c1998b4cabfb08bc1118a76a6db4db42ec4f019e023bc413b8f50abf73e1413a8f92abf309fc13a9106abef09e48424eb99d7209dc76255f59f0a09f47ba55f3a1b609f483f55f1a19a3fc423890deabbb400413a95dca193432441d9092abdf2874599834b163157b6841827d21c157ae817903d08da40ca781c52124413b96af48efb1de63b9413d8eea9df73bec14082731e053bee77d8f28abd357a4142827904fe4202af4d5e720ee09f485755e7850609d488155e58a4a147c87051e18a42149c29691e0abc715349544efb84ee3beaaf0d5e108e611bc8d555e1a33611c48c84f31a60643c276ccf311daa3b642368ee29e633cc4239846f1e8d3cc679c84711e61577e23790d09df33c3c13b8ef8abbb400413e90e3239e3fca85bd0b71fd211c486041cf8446073aaedc04b0e4d576679290ab04ea43fa582cb0516a12dc63898b70abaf4cbc5924c698ade15b463455d5abaa09f41419072abab423c13a90eeaba7149c28d90d4a55710c495546278bde189aad6c60d2b59574601c8ed4ab9f08dc19c55cd8a5a140a9fac58b01164fd405655bf8a4a068a504d5bf141156a611195a88f871c543e19384ab2706aca0343398332067c0ab8494828f0ce40a34a099412564aadbc7112b6e0e7aae5c11108c922569638569112957262b485daab2b08bc11388bea0b341642369044a6634cc45269595156937760d68ddca6632ad461e8c43035a4cc2ae3c5210a05176638a85d8ab8b54ccae1cbd30bad4da638993688bab1c542ea95c1a6da2a7aadfca09044e088450755bd8d4206b4253526fa88a49bc9f155bb843e55c461554298fee50a42c055b9840e083c04e9234a48f491c0f68366a6e708b49b951f39fa610348f95373814e4dcaadbc87d0cd9550e3729542ab4f1c44ad355b5817a02ec5c255b3844e08744c455b18d422ffa35dc8470d75) (ReplayFast.packedGroup 6 0x1c026c3c00f1be61094b1f85e90871352e33a84949a1339ac10c4cc78b2212c42014c99884a598a5e7c0ed0885177e302846887ff026421483fe8aef143c2848576896712cc0eb84d28b4b179c2bf453f881e45c4003c007081a101c026934120410136a9b84250786004c00a94cd079900262f38442800f101c00380170779001e29f800900c6101c08b840d081e001ca5185a507765a241de804d0bbe45e2393c5330c79001e29f840d0b4a00242038117081a528c00383bb0bbf101ca9b400780c645e41dd9689000e0ef22d2c467090645ec94391808a7f101c28483ba8013101c2068008859b101ca0b40098776505c1de85071e363c5400a800924c63c5a14ec6512ca9097e5e780e084b3088c963940b094d085638c85df2cf9059e28385130c79002e684825f1d0e377c0458d87001600d412c87890e8e39f405480d90f061cac3c292970a4e059c03d8211072a0854101820b072e0e641c982bb0b9a179c2cf8e830d6e14f42b883870cbe07841ac8e17033a28f212fcddf0116361c005803504b21e243a380a901b20e641c994032c9109666c38e8700f6084410a820304160e5c1c982592ab23a2c13996492a42385a005ce7d07260e540e383870d6e1b447438e8b0a46342400581670b3e21543c58d8704b3096495141678b16377a005c393072a071c1c386d11d163a1c2918d8704b234246ef858b0d6e4e3c053825f1a9600d4944878124ae3f5c0d5807b258a0a74005800f0836326410883890406505c663819b00963b44393871502cd097e005800f04bb106c9a04259872a0e5c70440ff81b20aea005ce87072a0e5c0058e8b01fe37246fb40ff9bbe162c29283ab00f6342420780370116361c07f81c71b821d043a392570f12028c939825d251103fe6ef8d091b0e022c01b840f0b1614941d5807b072a0e4c12c9257014649cc12e80ff271d097612082c505861dfc12f872484b30e541c9884f0e5a03fe35b83868017377c6c3803d1c6211b4736949f1bee38e42f88525075601ec1208c990712162c94487810f121e1492b87af0efe1d1c94b853f04ba36cc166800d01fe0d9414a82591a12103c6e0800b0b49097603d825d24e6342271cc2e71b0d38c6718840f1a1138c66c38395072e3664704c2f105ce352ca1b8df68ca713a432942dda7de0b720f4c2a5255106be0818143028a05f498940e7807e06ba070c0e103d2039a6ffc70d0fb61f7443a88572c9e19ba40bc4f508f6205c4194def8e1606b4a034de3817a4d9c7404dbf89ea502c2544dbba70a06aca2a4a659b76287c6df82b512fa0dfc506821f070229946eac7072c8536fe1578a2a9b770adc5314d918a0a143c31e4d75ab864d1a6aac0d50c0a36ea69cc349268933ee1a886510d35325e2d8891098d312b42314b31abc257aa482c56b05191db6080876c8f8b0404972477d8df6578c19045eba03e45dc172904a8afb14b429091968a83149428f852924410d6e6348b330ad22cc218fd193234a11bc81a42c98a22142c2bc42c797ba2faa12dc39702b23ebc07dc651063d013e29885470af9002e01a824b0f02495c939829d0b16149c3c292970f5e1e343c582410a064a6c10f870701f6099c005804f1aaa1df207dc4ff0a820b3c42180fb03f5003e007835b1aea375467d8e430146495c3c092a32ab20b9417382df1a723924a978e08801f0d6c6ba8395072633ec01a800f05ca0b9c69c8e4904b60e1c3688e3884b7078471c400f801e01ec6ba82411baa33ec72194c125464b143c082c704b6095446c8724858f35d467d8e4325461e046ea92c5298201ec1208397120a1c9412b8ae2801f0e641cb807b1aea0d6c120800f058e0b245ab8dd519f6390c148852725461e043bf825915c50d6e6ba8395072e0e4c6f794e5293a325ca1b82d71c6200d469c85eb10be11c4178816306b61f126aac5f525a9347e29392932ab1344e3429378999f040c01f92490286075c93c4c6b844e08ac4bf480582aa0e5c380832306e23e723a2c5b710091cb62c585a489f34fcc6e0443f8486022c39240d181a236421dfc4e909d65a0a068c0d11c06333a068c0d11cb2347c27c40d18e5a3a842958d13077e034413a8dbf0a9210fc27ccc6b1c7910fe2989242877f02341d6843f006a08fc275922918d61e043c48e3d0e4a1d1c27c8d55012a14c41df80d920450efe0568407077d1cb6396843f89d213ac025843e8e5b344c39687451cb2103474d47459d36103c68f8e3c8e5b344c6f1808b18d638f429987b11cea0ebc39680f109f204046aa8dff0086356c301814506fa18f2396c035047e13ac39a872d0f121d143cd80ad01b202ac811c5e7088131ae27484eb07a65a0c05544f981f203dc27c40d1815609dc06844f99bfe31ac73a445d81f211c42f7845c89ef13dc816846d204513de239846f22fd0996045924709f213dc1328294a48f48a4923878109fa495c14a5247a9d648a2438c32d057e1914351924710e24f02923c7bd0f92491ab4ccbdd01aa598a440d3471102568a413c07102dd1dae2c0876b11212076413881cad07151c1e441c183825a0ab4bc1572d2b08c40cd569382422f1ab48c387277251b41f884daad1f223c3f08be6ad1b39ec2378e44ad17151ca5756898a660eeab43c1d7027d5a161aa82baad0706fc01356819c6a11b473784ab1cfd))))) (q (q (q (ReplayFast.packedGroup 6 0x1f41d188a304aa249c4818325114e08ac1cd87df0fb21dcc423857906f20e1449289330d461c2c495892d8c461af22bcc927114e08ac48188c7125616044969649124a579c497407d9146095403e89030af2229caf4833b124e0dfc15b83750702231c49889251266087c38381ab0d464de449555e980fa228c12a8579048e4c3caf495d5114609544638903004a00640a2892b02525b1e81c82771fcd575645188a701760dfc1c289272a5e24ca987c5e71df3142c77c457980fa228c12a82b5124e240c19d8247240e0ad449382b912621c541ce87dd10ae228c2d8930e80fb0924123831d00fa0b2615c82c9240d01f612482472646006400f807d1dca142c18e85789df314442bd4ee7abaa3be47735613844e584ab62c3a306ad423e13d908e85a717ec16956c380f6364c13d8d70ad8343a413b913aaccf3e3413b8faca9cb082ca724e6d8492091c736541984465062af3c2232ae154862d89520a70308a49c04881845e22029afc22b2ccd3bee05e935e8a8714bc2a14c69abce3bea62dc71118b518263048c68aaa31aacaa84d09869e34225cfc521173d01e60a9807898d708bc6355645837e5912b25c64b2c9558ae38b962aa8331c24a0c556b843a55aa62dc34b18b5177610e85dc800b149c00255e784fe579aab2c2210b0145d638895649f370ecc8ba80071f355afe2d8936cad7b088c96356bb8fbe0e6ab5cd379127d24d634f86a10d4624d2181c30303f5230e49996b91186231ab5cc92529f65924496429186ce0a441b45595ab2a251c11488bcad6f142c288950cad6b00dc6e043018492091c18056b383564de2180c35106390a46148830091ef0c941cd48a391460ac447b5627ac46589a83ec27920f922e645c932311b515e62888578ac6f15ac2ed530f8aaa176a47bc8f70566228a47bc8a311ee110287fc1ab26e5437e05e94689d7344148dd82772161240687f8277235d23fe113834714b523f611595a291f7437c75c8eb691f33e347bd82751d7523de06a85c92c6d207640e8890914723f447b88a3261e23e247bc8a311f208bc47e48f3824201bc0b948c3911e1f8494e48a391e60dd447b8381056e0dfc15a890111fe230c45186a30e0e06ac10f937911f515e62f38578ac93070cb2456b18a16145431e46c38e2251a2360c6c30daa1b02b57c83924fd2a660918127153102be38780aead5b120c2fb56ab8b5e296ab54c27d050641f2b53c6750d021c028d3c46f234d5a96178804900721d62b51c6fb0dde1a4ab50c2010412078ab4fc04101011ede38587b707395a7638b9468ad373c04b03567d95e61f2c57356558d660e1ab27c2230442087c4ef564984921acc1b955fb8442087c45655f586aa0e1aaeec4c709821aac26d55c3967a1f2c58e4a5b8e2a296a3b3c2270ece3b5aab6d5dd1db1481e0768ee4a3931924ae146458fc64f1443b447f8ca20c82223c645065a55b20f6c44708fe07b49a84fdf9fbe481c8e4840d1f7557ae11395a2ab87111c9f555a78ea61f8a806cfe3201a0b9c80d558f86820d344e3557b8b622252aabc5b72af51aee35d8832aa6f081c0ce5531a7ca5112a97c70b28d1548638a85daa9fb06b499954bba97658caa7dc6a10e161af2a75c21f288153961068700a7cf14b4a7e431d8ca20c7222fc4e309c2117a06fc177043e037a008c0110ffe0fba9a5c23f006a02349f34fd1847e149c2c4934b2511297e2968a5e9f7b3f447de91c1081a3ed2a65d16305ce46caa60c5cd083e11027dec4091f7952760178527252648a27dec40f1f7951762c484090b41516e368863ca8ab1bd43758696a87f218c3f0880ea407410c8ec906508de480aa11c5af1129504e15c8438a81702ec11680e2a80f10d4268536b84461c249b5940b09e94f061898270a1bf57d414195faa13b437c84e82e321594e3e2d793688c8f51142798646a6f304a43118774a6ef02f4983c22d260d201e4038896a6df34fc928810f02814d9e328831d267605729a2c60908c54c4e1a99412a5cb16749b44f878462515a7bfcf7f1f0d491e1189556a3c3005c00a81d90389469638084b70bbd45fe81c919708de46a28bdcea3081e34528bcc40f081639828b8c719092e1a6a8b6c54f0c9e52ba026c4150099457e1d983d6a03f2b649de8b1a8bd7407c2f550cb867a0cac57d50bf868a2b9a811c6010c7928ee8328fef05ce4092508cbc9142204a451d50218e321a6a31bc5070c6d3ebe6fb811324e13e7685c90cb08de3fba78bc60108d13c5637d86ef0d353a868f095a7217e146c85e4e9b8c6218cc28b4e8ba6ee485267dc71f19f53a1e11880cd03393a0e8318473243139f64428037284539d628684049cdb19441914a65811a02b2523ca65148d39ae928928c81fb03f41de4e5982ae193c249849084b306b412c4e49817a4dbc721d43f268d38f619b8b9c9c734b1c41a87ef28b52f4e5e992a09c6308b42784e0982aa532a6fbc65b2a6117ae2f590c09be712acad64ddfa9f6028a684c2392c6114fe15f943b28ba50b2243c1110956572c94384870a263422003c40f000e14fc8b84d87884a47f229fc40f000e10348b6853f0036361c21283ca9b0f103c003840d22da14fc04c809b001e37cc20384250916457c21d453f881e001c0078df322e610348b68407198e14fc6c38cc7084a1224ac784390bd2) (ReplayFast.packedGroup 6 0x1e8c39a8e81113922ceb24837b12d1206eb2488b3035a0dd41bd88ad116e229438b87cb10360bbc99948d391a60adc48b801f11d1245e997891291a7245c469891b06fe252a48dd32f12d5245e4b5891712de0e04997894a922f4cbc4a58375123613cc49c490b803e2282462c8a3118a2484485929d122b1f7c40493bc9227007c47049078b62296a481c4cb0376230a467c52f0c79232e02f904e9193029c95348c7a836078a461c23303c5009e0698026917f1a8cb5948bd835a088c6df48bb86de0e1a40ec5272bb51e9e5ad8bb1173a1d145da46d7983e2dd45f18745186917c65458aa1155a1d14558446bacc62faa184c6fb0dde1a52182c04317350b262a4857a8187152cb1e407d903a4722034d4811f11007e03e82c90746007c17b806906b2030cb588515004a142c12380190da2538c80240c381860c14b58837b120e04a449b4305ad620dec1c288c88187091c3438dc30d0619dc192807b1146092406183052d621adc1c286c7118a233c38082bf025616a47c590f920ea001c87390272c990c1679888ca81870d8403d81c7070e1b1c38085a90186242c094893e8187228c110839b0fb61f7c3eb87c110724acc15181f3060a0c2415f86d7263e245a034c01f05ee0b241d18359003e0bdc16483a3064a01f42858247003201a4061811712da5b144858913118a08841cd87db0f82517c48a849307824422061c06905920e8c192807d018600941238019028a242c46290091fc23d7c7fc822125460e6c3c087df24ae1dcc99c80a28187009400c8145129d01a600f82c900fa0e14061896d00d1030e17b96c504620e8c192807b11461454012890b12421c2c1ce87db0fae1f04959945f018624544878e5908d206ec169c42d24a901a603e894f03c209241238bd300fa091c891401f85920e8c192807d004a006400f806906a6249c48182d312da253c495814506f20e1449289330d46188c3db42d3803e0b240348353120601f412382d308d63f8449596b102520e14463446b803e0b24343806906a6240c03e8249048e17c417290f7050611ac1c288c7025224aa2f8c2d3003e0b24343807d048e401c141846b0da24012235c01f0592183c1d1806906a60c9423595d5057215b4498446b924e0e1c1b088c285a71454012850b0032538a034c01f059201f412482472d8a39b40a48069210643e444d900905ca22ec3d388bc80d3091c03e8025003201a416981431ebd0b4e03e824704923e2c7ba801f05925b147368149022e0b942f887a7117501a6164807d2d8a091c1248df7074601a476b889b05a61454285863d048e092436890f505ca4012169c249048e41d47f080f71e620b4c45f838685a7091c124907520e6145401283612c92028c23587a120f61ed41694f318a2a142ca704ed780fa009400c896d0286253a5e9d0f505ce41fa4b6c249048e25b484282e521f525b6124824705e24e4a4a7c249048e53747f0489b804a00640a14069803e0b24b628e6d0292009400c88bb0f4e050c03447a780fa0b241d1890b064a091c34386892c265aa488d406980fa0b2400f88a30746242c19288bb044e0e6c3eb92b301861f6c3ca8763048e0924b628df7113639b40a4806925461e043d7925b0aba1e9c3b6894f26063b5a4a7c515004a091c88c911508d612ac89147a7a5461e243a3803511460924123800721ce1e9ca6f85b1204d01a6164832500fa092411e824720e641d47f09085050e022c01980f700d250046d948bf8da241fa00fc2c90746007c1ac45f18492091c7ba8f8b1ebe17c47ca48bd8492091c84190f9201244a42f8c0f70be201223d3c249048e149c95187810f0a1ebc94b929b21ce3cc47fc45f18be2533a00fc247049237dc00f8511079d0b2612388bd05921e9a45ec249048e0c7445e88bf129e091c124807d20ea1454012850b0032240c17082e31fc2538c842494f80fa145412480250a16091c00c890305da0bac16f90fb29c63fea45fc8bd048e092418e88bf120525062e6929a917f01f4123824921e641dc28a80250a16006417282e71ffa538c88348bd80fa09242858247003222fc4a0907721e643a47c69105006a253c3a0874724ae1e2445e494fa9be101c20783c321f9250645f8329114a091cb5b9206917f03643d3c01f003202043d348bd81460afc95147a7848e4c3c77245798f4e4a8203ec247049215e46fb807d07460c9445188bf1282251c4b682b912961c4c4a788bd2b2a05349e784f504fa2f4a4a7c07d074622fc4a3896d0572252c38988a30b62091c1248579064a055414e8323129e19042b591ff0cdd25b603e83a3117e251c12382490af237dc4a08325114622b405d822d12da0a744a7870f025e13d413e92f092db251c456822d114602ec4a0832527f622f2497c1a5039922fe03e83a3114624bc1238579064a22fc14e96c92bd202ecb4e86c312d95b262bc8247049201f41d1892f117e05541918641053a0c9413e95e904564cbc9ee896c917f0c94aca839b0fbe1d4cb64932f117d5b2645195e900de1f8aaf4d32f116924be2bc807d07460c9445182b9125e0d7caca8e6d073605243ee8857265e22fc4b5961304fa5482497c2b9048e15e403e8325053a4cbc4b5896d101e229e2b58dfe8af301f41d18325114609544938579057224c440787dd10ae228c2b695208af3)) (q (ReplayFast.packedGroup 6 0x106c20380d109ce334c1e892a30f0a4a5c293872d1bb1024604880d08157085c10683d101a2329401a83bf1976216405583fd0a42330466c92a30f021e243c2925b0e8e4a5c20d84d8877f126465283d1077e13ac3f6878b18f112666528217041a32a404a818f093113ae4428cd8877f11cc2378cdf0f62331210bccc901a213a427583bf01560f4c71b841b079214144ac420d842e084c102820d0ef2045c0cc8c7d1c2d1de61df8778908717bc6a447c78a1e18ea1e8c3d101a21f1c42188b783c2509a459c41b01f9226617b87f890b313a43488494908722641df8e030156210c31583d310b118ae27484eb0c55226627484eb077e380c0558cad07a635e4315cdc70a0a18aa421c84319be0bc46544859908639341788d3c8f8f1f1c0688df910b2353c0f08107028a343400988b3012921664218e8f05e2362a421c3d101a2549442180ab1c06216471b83d31991216606886d107a254943e385330c7a180c6fc484381a250c41e847cf93da03421e8c8b707a238ac6b982f11a6e1bf43e38ded0426210c19087cf286d210e45b82531b5d1f3e1b088b71ba61f1c6f683d11c5635cc1788d370f9e139c27492b91c2a522c7068e25117233e23e7c8b707a238ac6b982f10ef3025467c43d1916e1f1c6f680d1042613a437e84eb0c061f3c3bc825306420b6400e86d110b214141e847cf916e1f1c6f6852f0c06516c06847c78f8e0b9445b8d730f8e045c15e80d10f9e549442147c7857a22dc06887c71a6e3394a1887ce8f8f03443e381e111312336009942a8f8f0b9c06887c703c222dc71594271d1d226645b8899010922e62369282916f034445b88b90da2233417582df19ca34cc2978858919b0c9445b88cd01a222e43688d2905c235bc30186f10dfa18e4467869a919b034445c86d10f62139c969868509aa33940e382eb05c233ac6c28d6f0066180c31e85331b3e35e46b5846f14d122e645c8da505de34a245cc2eb05da358a45bc3250dfa1bc445c88b7118b0efc34a48b7a64e22e445b48c1807e051245cc7c701a122de74782ed1b1522d617c876c916713a4275854707a122c61b98386915b1a440c7835c9153062c041449989d21262452c2ad057522861a48bee913f1a1499344998d22126244ec2b316f922666c58d29031e35ca434c14d28dd210e6fc82e51b151f3e3e78d631a520b9c69947cf9b4e381c1728da48f572d3c30c8b4c8e670b6c1914661877a0eec00987328c93172427583991aa91886140827f2a350d167e196c286071c249e841ed911a1fcc444881f03d908f632493ea803f4284178902a8033007c00c413d8b624b9200cc01911ad024e9d78322803300640498325003e0adc4898327067a04f2049c01f0032024c15b8913070a0de445088ef11ba08ac43487d9108e1a8c385892d11c9024e00f80190b9a024c20f82b712262284460822b07361f7c3ec87f3108e08f446e964906f6239c4778def29f620bc33080a70c421574925929e847b1dcc115801f118206ac96688e48033228c14d801f12160d1400c88db057608f4475837506fe23bc2d888dd11821c1c35182bf0356087c181430785e24072181c8a301760e441b387cd0fa21f3c3e987c10f5621dc18181f50dca0c1a181c3030dd11c5e355944e86031d046e040198032007c451829b11da0c0415d43458032007c1248247064a0d1418e88ec868b0d14451829b0576242c00f838106fe23ac47788b10e0e087c45f88e4868b007c1a2832711c20dd446e461d8c9e1a5a1a2c01f11b5006600f8019064a0cb41a2813d8492091c45c401991460a6c627801f0e2e092442180190c32187409e8f7b0032187430c90b10126107c9268425214d04f617391691f320096003966f2ab1006638b88a3053609248b590b305ca40f415d801f04920094123801906fe04f4991837511b60afc46e4843849244ac84482e722791cd60d694468e2f1cd415b801f0a2a142c31d80930e6a228447088430e2e23a2421c71d11c216f430784eb2c661f6c3dd884311de1b1c1c2837b2cd2230446e88e511b604a41938ea690871adcb58481b8e26176a405c0bb260d1cd6b58823d91460a6c44e409391a61cd411e8e43265e234c049823d1d02257c1c0893a847b024c45b88b3070222b2071c09724b6494a049c73501264cbc456837f113e206c45284f31151024e39a88d3116608b445180930b624da2049c22d0e26228c049944527ca08f4071893a847b228c05d85b1045a1c4c91f40e386ea235c27988dc8127228c2d88713116a23149c588a3017616c411692e5118a1eb415192cb0b2a166c38984df1d02202c3aa80e501c609f402588990fa2228c1c8823d005609f46ef8dc10d461d0442180930521231611696ae916b23341bf893a91674cbc39ac8d3116a1cd44ae8e95128d1cd639a837f1163007c4604735916a228c46985cd05361cd444ec38105751cd64698735043e007c46e88d711de06ac351870726f2239239ac1c711a61cd4458837506f6227445989530e2a58cc3ef87732aca259a458c37b116d1cd639a86b7038e22761ba88c5121d1cd6469870711460dd4afd8735116222b448a8be68e6b1c1cb2483610e6a250c49a81ad2d711cd645180bb0e0e16c411e95c9276258cc2ca809f014a1f7c3eb87730ea62024959811b0fc64b2c151804b1fae) (q (ReplayFast.packedGroup 6 0x3caa88ac2212b564f743218b00a20b2c0c5a78af3169a21c458850f99f02103486150f58e0a18643344f3f82b612426f6d3251bd902ae20680aa9d8f08a45224ebf9e7e3afc2048ec69e7f103c2058f3ea1d72c7c58d8afb0e8a2b62477d1df0cae4cd447750e78222177a35dc7090d7613d2853c64f2041428624f800a8ca7194c1e8509b8ae6139a08ac6010229425e1b682d6a12b0db4454507b895a134283cc3250f9541de0758920a0eb0cec1a489c6a0b35824b54911b04ea4352429c8532535414e388839ca09f24849e49322a05701ec815827904e632aa815c07b197209d46b85027a5763c7a811d0ab235e0a0c792501d84fe09cc77f500584a609b4275c07b09d53f468fe8fd09ff72f742a3955d079d08561cb8651042a3944b2586c70c664c946b34fd38186362a7e8cbdd28c60f227e1c3ad1fa112c625884d09f1b2f746fb4959841625627c4c207013a48da7c3d52b17513dc679391b5050642b2397d3ed0e5d3da6081813e981f303c9978c569ecf1a540cb8e509eab00f47bd4f3180763d7274dd58f1d360cec1a18a4e9d373a6c4e34f0da1fa429413b91969daf09ec14090789d4f09cc8934e9b869a0d245194e8facce3dea230c46102813a1e875827722893a0e1ca821891972c1c4654e6d8926565a53ac02f28e10cce5418a75066629da735d4870d29208e28288229c9b2f0c3e58bae94df29bc5254e4795de2b8c569874515d538f65a7932f165125de0488977043138de4f69097113d38ae5d7932f17853896b3183c923fa518a70bd6631bed385650a8a1b067e288a706d0d5050a3bba703cb2f265e2c62465c8cb138e0d2471e49e9943a2cbc59989e91631380e62b87cb181d195632a93b48b33166457c4df98b4e066a6f7c48d07a137b62c985169bb3080c10881989ba72c443518b4e8cdf1c343374dc78e1e1c146494dc38a5214b4adf90e49b5f1bec37786969b4f59643494da592da4af21b7c36f096a47821b9c6b3284106f60de821902160dca5e4d28d0bed298e302846694232f245088a629b3f39ac9384d8b81220f3a6c2c02101ad35e6489826a99d71b246754d73897e118a174d0b3212a0ba47f34d6f8a1e119a6b5cf4d23ae0f4c90a4d678e322162360c8470d81358e27582709477088c10f89a08caf23bc23991de8ca7194c32b8516925728ec495909b21b135562398fd29a9f127c84b84969a7b08a44bc4d379d360c22699d06d20920f4c7704d29892e1c6484b4d0d88de11cc7e54cff8222119a67ccf651ee611b47b44ceb8d9e0f42672d59f20a5337e7b28f7108123d9a66cc1df0475334e8ca84732371333e23991d29993030c1e646558cb2195428b45918b220f42662d33f2739330674191d6997719dc34183d0995b3bbc86a83d3217132a62f581d107a63f62652c7010c7d326e33e868f07a131f624483d097df0f4c7864bd7acb21a520bec17d031208625e9cfcf2b063ed25dad6051f592e6e2a893c094cb577426949ed8dea1bac34a497d846249524bbc48b079525be0c8817f043125b60c08193043125ae9ff821892d32b64aab8b1a92cf14cc811495f92be259c4bb812912e1259e0918127130d257e4be89bd024226322e3c5c729bd257617582ef21b1092ea5a824a92b31be4262495386d60712398c52b00721cc20f2c03503ca253e01a8a6492971bfc3798696928f193cab34943a9be10fc3a0493f8e020b6249dc4bd1273164420244bb8976539249bd619073d24d65778aeb15c62bcc403899692671ac426240ab811a02aa0e0c1c107ea0272498c3550e3e1a5a495ca3b05e20b948c2492785ca0bac8b1459995e62bb42cc8ae2924b08049e14921872e055410c491ba8864e549a8491787a20244b1249158a5a468245ac2e31169244e02e80590431243e01081429217193c249869691df416483548ed817a16bc9ad4635ac5a18d2465cb0715c6271c1998ae68123024446540c38122030a463c091118d0856048821491d70244b5348e98122597a473c0912349177e04885de91cb02447c348dd81223a1a0d7c091035d234e048925e81b7024406d42dd81220b72243c091090d20160488804918b0244667425b8122096a45cc0912b9522a60488f54819b02440664605812218122fec0910bf9227e048963e912702445eb4859812259a23e7c09124911ec604892788a8b02442a2477981224b5a380c09127dd1bf604894568223024408846f18122506a315c09125c50aae04882aa89d7024497e44e98122224a273c091257d126604892648893024493043fd812248b2081c09102050f4604887008433024410c43bf8e0a555210bc2212cb65592109c3490f95083601f8c9a840b024446583cc8007003400180ac81a303b445440aba54600d4a4240958a1e14242bd40919c060344048832509d2081410b80ab092a4c2c3428117012a3292102c0d1040a3322068c21701a2081604883250de213a437e88c50929034610b80d10f9e045c44f8d67012a33fa068c091064a084c1028199015713a424b821681230244055862b1af102ae0488cad042e08340689327042d024610b820d0156024499380d18d22359a048c217041a024442c8448812302ac0688091077e106c67f43bf81a20efc20d8e46877f101c01783d125461e243ad8747077e071c00080b1001a01c409643bf81a2) (ReplayFast.packedGroup 6 0x1734a5e8407176a3b94a638d1f0b16530a9a5c41709b5344e9a58d12aaab0fe42695535912e2c7a3cec79d0b4547e65f58494a03f041c45441c5a3f208141e6801b038920461e483cb0a1a54d229cc1010a7116ee24288e682b316ec80f85e710221c740ac541b803a035c085432b96062bcc1958a20a6a319349a84159863a11fc32881590d2a34fc1b685e310b14c162148218a233119c5984d378d8e23aa2ddc5e71dca0ae42dd82b722b24c145da8071223116ee2f38ee50572173415b930522b252f40388bb51e12506c77545b9857200642dc85bb1a6d54ae9c384daa5e301c411692f1273950863269420aa37120cacb54e380e2286aa70c58b2525537621288868bf3103c2fc54d99db611cc7a74d559aaa3daa669ccd3206d535e88c8eba8bf300dc2fc4a3d8b1617e2408c2b7102228f45f5849d1dfd20462f3849f1021437e03890de9f13083c7c454cf969e53363e58b28a97746547d5840f236d25c6116822312e13bfe9158efea67f465c78f8283214948ae1598bdca2b326743e589a09dff3bfc8ac85e70e3a1a6c327819f25b6193499f83cf1b16004c00e823102894566a5d8eff0e3a179c78a92e910b2407e15b8a169dff0adc2f382b929763bfc80f843b1c0e10947de501f856e52eca6685e71dfe48ac21a9023056e0accaff95fd09de20c4401932f203d2fbe8ac8bef22815336a5d82b7147a408c21a84251f7a295aa5dc5e7102152d618e8a16a91b0acc95452938a4e4a4c94454859e5a0bc476954818c0a118a774d48105da0b8c77454819e3a0b7c77b547186e6135a50bc335142e5232a37cb4d16460cfc579522ba456232aa2fc4d314c65772874d08921d209d4784545ba682067a83fc01d20fd408eb319022a8af010c3e7544f96062d341968af2a88f2bfc58e832715d9510e2e4962ea8572bcc5a28b3d14fe2c445a48a3b0ed5509e10182110341508637a864b1141506e2c58d1ea69b08049a6511b8a8e362a7bdcebb1f5a0a0c7bd501da03a576248bc71f074e245c3278d8aa0472fac1e491fd0a9e0c8277fd11b20463bfa985c5c926154d4632783cea23709ec13c8f4aa0470a1413c911a90233c9440891ae9c1b10d41e64a31a04638341408a30a6170354156465d87a2030c32e507f80360714489507d82ba4bca317c27f04f241fa314c51f0a4a46ea27dc62f09f618a2672d27f260e20c40f7882526a128c613f8f4a942f339450b4335a6160cd4519832f14610cd61a383351739407680e907ca80316a448853ff8b622fc29fdcf2d27df57e485953eb824653f29efc64f0b2d0e863f083a0a7bb01d42b68f28a7a314c40b853cf95e64cbc573507da0fa3bba9e1c10b05b5421ea0a8c90a01b403484382e505e244c28c0d18120be0b9486953b18d0617f49d853c18ea64a929dfc38706e61352911d46d2445430e04b90c29fdb42dc8008fed277d42deaef90b6a77f58048004fed9fda585a9d8c6b519754ebe42392e6a72b0c341b58218a7271c4c3838c82a7173d94944538783be076410c534b8d8e151209ec229027944f616d95751151042e085913c8207040c0a1533f8dfe1bcc34d53398ca21a4a982d305143540fe81f8a20942f285c1938a1aa66b1bfc3798694a6073dfc1758cdea12704849995087a10e424a953c36b03b20e1a81fd03f140948fe91f92a6a19740e485782e522cd40fe50a8a1909e62892672c3412195337e66f8ce5081a103c81f4a35a60628d2931d2630a264a1a873c4bb21cd2ebe9c39250946b28d41a38bae9d07566c301810f821e042c74182d6a64f271c2b79638a61f163c2015223a4460e1a985c34106760ca451f53058f9628828edc7190d29406680c91da946f2ecc51b834715d94c0e1a0833b1489164631e95750bf9163e2c78590a13324e484c8858a5fb04840b950bf895611922e3c58b0b8d385674d8e15217e0d2ca6b50bfa17e2c9a972cd6706ad4b8e36388daa5af21646b152bf90b20d5a95dc33b0682291a95cccf5081e388a7b2c03d1ec948fe2b7923f18914a9e91f8b24a033406490e52798dbe4f7a932c425299a49b2930c6592745497e28685070af547568ea906108e6485a798c0371e613d9601a80391ec9236e37a86eb0d250cc619888db17be0cd452352538a42079a924c9d90f9627c291fc56d0ad22c9a916c017260944be89782e5202d025e41d924f012d1cce0aa8732819b08c406652078a4e1cb257bc71515ed29a601b8a68a12f182c84b4dc78e1a371a8ffc6af2c89106625584190a0e100c010850908d113ae12984eaa3e715441e84011875a00428efc21f2975456e1d6934a9a3303b482c438f844e3462079c38f01e51a9e32d86a6a02b08c4b1d4deda02a11cc8ad48a1857200646f6433791422f7c19b8c2ea3af005c4494c5b933a2bec58f8807163504563018114965b287458c8b33165a29e462d8ae8a39346945258bb906822c8a8d2d1a5067a0cec51051a594720d1c579434d869a4692537ca6f23920cfc83a8b32a3932c641a18c1494df2ba483a8bae869b29bc1a3834d188946965918b4d069628828d0c60d2a2249428b4d1f32431458ea6c93bea28b2d04af98b1ca27b043c10c43318662287a520c0c127e64a7a470ce97081e343a46dc347065e290246bc8d711b60c9c470512b8e3a1a52891cab7066e2a8288ccf1f081e)))) (q (q (ReplayFast.packedGroup 6 0x15044778b372bbf23ecaf693f51dcd445615882b5092a3e341ac4c37a22a30daaecc5690cd9508e598900104e642da59bcb3d166e2d0453e8b3f0446508aaeac71909b5370e36586c529c9007e00f918d21ca0b9483841a39b86068aac8d5d71695542ea858e26aafb5644abe51a7a32a469c81b4f718136100225ecdff033110ee21d8f70880712f420155cba37a11b48d4552797d60a7424a532391de4c8a3e3c5050f8d53a6359946d2696131a6ffc0452b7130de6ff8c36a647221c607504f97764cbc5e6460782a6361c1e785112b710d3e1a79323274a181c82753ffaa4e20d25bbcb77265e29dc56c93ff1649471617794e8a21b09cc886450d8a1a10348e254fd80c2154c21b83cca8e351c4a7e5597a0b243aaa7ec8872d3550fe28793c8a23f17dc156930b2b2d436e085836b1a7d02be46580ae9a7b447cb0e4b8f971e438429190e2971f148428e851b21c92e167ea90db243602ac8fa4b7794fe2b7c5918d3d169517c687586d70f962ddc2f8871329fa30745b98be10e8a30ca36bc6d7171e50fc5c255c985720c9488a82b10afe57247ec8e2f1e015726ac187cb16b62a5c9ff8bbaab072d7c5dc8bcd1a7a2a6a6ffc7cb247d30de5a68b231696414c610c5691bfd2dde6108b7717ca1d1461b4b8f98e62e3c5fa874519112e1638a92a115ee2e12875d1870f9643aa8c3cadf168a2c0c3a28b38a22b15bc2b69582815f02bc88a94152c2902be88a95fd0f9648fc0578b26a22b2d3453f8b23169615a488a4f599eb23b7c1788ef2a23f436c139911e9a7b16c43e14b01a1ba41a417291868d73173c35c412f98d634f2057c4f5025e20d45808875015d552e635954b044a277aadfcb4b165e16745a7497192e2427c510554b98d634f45254fd193aa1f2c4f54f2f9e6e3cbc2068ebc9a7b08b469e493f9fa224fa7f5c4d10b0e1614241954a85333f8c7ae8feb0116163414c55ab86e60c3c39e5471a8e20e1a78ccf4f1e320b9c7774c6f89be138c2728c6eaaeb0dfc1af51f3aaea2ee27a8c26d2c164b3c8f9443b88763d441408ef0a6c30414b4346f78dd61bda230c71326c106fe0df8460a757179c0e9493b813624ea148c6dd0521425610f93aa804b149c0124e37a66a38da37bc6f721292fde5fb95fe9ecf1c647b346578762195aacfc5ab0b5a1dfaacac84509f5563e598914504f6400204ec207041e0272521c08b1b82290c14a424b806a092a9a2c5c901aa4d12ac1cc910f963122abac22d1375554e1169552aacb3cb478f846d1e45555608582d4aa4f1f04a164971a13e25c288ec8c90fbd3b2675b8eb505e23b2288bc0552d3d400e801911d10be445a900d05f242611c490051d7ab16475c16a54c586d60e1a8fdd4c50a1e52e2860c1db03aa18aa2a0d1fb0a82430428e90bc81bf029c06f507f861e0db41e84fd1872a0b525c1c0572c492da61c3839516d10e961d28722970341fc9544b69843222ec1e84b659bee3f4203ecb6516d22e0c03e8b80aa2b0d542bf4f439e9e11b47a153698dbe4da2335c70f0cd5361691887cf1b0a05126f7c6051bdd531e018803b1d95530e0eb88cca857120c98853fd967a2c749dd8a7ca46f243c0a19237020e0c8a9f6c30d061e4d169a294e504314e3e7ac8275224d4c1614182771e0d371e13b8ecc819f371c38487131929009e06780269ccb0ad41af40f58a7a03d2049c09306b11ce682c967c8ca7399498244918b621ce20eec6530921075e0ee81d70431243e00a890e9bdf4c242568def23f1027604e815aa68b08641b893c2a3f71504295852123c547e630292f8a3bb16e415d51cd9cb249c41ac49d393a627344fc807d13ed45ce2b585d6a28715ac9504eff963608a49c74dd983761302686cbb30f962f1a62dd0c11e7209d48874bd78c7e0b640a8819a94cf3bdc871827d210923f605380e08cab03b415d425f91fa029c12f46538dea1bec37f8652821f043c16c45b9a45e4c2a29cceb7050a3e12286c40b081e47ea066c26902aa033497d44c38a0a14342878c9d0ca910ee13f828521b505668fc85e709861c740ac82b900323bfc24985390d2a4c5432683850a6a2f5ca1093ed2aaa10ea29cc15923f2179c77f8493056e130c2dc8539053a0ae469b83850da2082c0078dd9205623849fe8e07028210d462d942a8987178c2f38159056e14e48fc871d1dfe124c1c382311f66130c99a89ed1fa5130e0ac82b70bce3bfc8fc871d1dca343414e94470a720e1c7d982310926059c8a186f9001e3764a9383b327fa130c7038435083a299c1e551438bfa18f47dbc5051b153ece0ea930c8a730dec1bc85e302b247e42f38eff09260adc686871d053a3b9429c86950a6a3ecca104539a88e1c741ca83610cea17f4475873d0c7a425c9a284d50a0a4fb470383b323ba42ec8e68fb7228645cc16f85fb0a714fb621a83c8a39f14f49f65145ac1e473c82d846d208d3ece99a84251c6d316e9978c5a8d631ac42634d0d8bce0ae42e68ee51d4252f4a638bb52ab21e1494b94c32536101ca8a4cf984620ce2552ccf91a1a3ecc7dd4333954a0cca19bc33722895456a8a8840a24729dc053899c954b448c1a4832f154955764d28999065a265a8fcd55d1dfe0adc8fc88caaabb557415b82b92aca10ecb0384251081557615b955d086a559e81188caaacb179c772555d8bce) (ReplayFast.packedGroup 6 0x8dca1992e12235031605780c5018e4f649d344bd857206bc2bf80af046e1a442498fb3223506be07680af097a04ec11b81af11ae0684354860691af02bc4b484bc8daf05ec36b41af815e12f409d823701d606ba25ec237097a02bc80a92e12866235c7db94a691af08dc25e892e8e67581cab68e02897b1ccc15a80af05620de42498237070a2ddc492930d033258c4aaa88c31af2054477293cf17ae10dc20d841721d6235c25e4bd797ae36446c54bd793da32a402693cb0a1e3faa5bbc0af070a1ccc15a82b106f2124c11b832506a619f4347868916ee491c0f18f51041206dc45c8bd7086e3c048754bd7a61e540c9914b8fa8260ef2399c2370e66066c0cf83a326f91cce11b873306712dde057818301d64e1a399c183015e08dc15c837905620dfc1c283590e4603ac10c9387036a1ccc21b913d092a53f46fb4733815e06ec0da81b706f20ac41c282b906fe1c8c31c84950cb64c3c5bb83bb077a1414284801325521cca5bbc88706b64064607496982f608dc07586d783aa086218dc31b24c24ed2317c5351b4d0716293938d2ab102be05781c5001502be07680ae81971a64810863c815f071406582370562068403c80af02aa597415a82b90aaa40745bb40af8196071411b81a102aa1aa40cf82b905620ad405784370c5d02be11b81c50196067c9a68079034205440aa82b104d63b9415a94570d524b6c15c8439015e25a470340cb838a0ae40658b8f0aaa524c29880951c420eec1e0857f2a2a10dc00b955f0d0e0b6411b82b1038a50cc15c892b0dad2e3e07682b50196071411b8b8f0412515c9704b8f81960c940e28237056203ac92a82191242054c1358b8f17ae14246ff83ba971f08dc10c8153124209ac065945724aa0c940e28b8f2d1237fe21b9596971f07144958b8e97ef07447ec828304fa4e5c5334b8f838a34649e74b85886e47f25bfc0c3079d032e07682b916fe15fc11b8bf724620ac4346867b02f62e140658edd085632bc8738e58970b0ae42bf817b087255f4273823701d61f3c10c893b06de10725bfc23717ee03ac3e7802902f6086415a92310562071406c8dff086e2e3c5c283cf17ba2dfa5c7d231064a0d64135958b1cda193c2128b8e9cdb48c421283cf0a9e2e3a6ffc0eb046e2fdc0bd8219056a48c41588325038a37fcaaf826b2b2e39643279625079a439c28787192a220e1a6ffd23106b22e141e54d65925634325fbc1c5046e24be0cd9433125d2e3e75094710d6e394436888872bbe581a5c2d27123423e325bfc50f2792518a2bbc57728192cde0bd8dfe960f3afc7974b058a4e2e3a367c6cf07492bf6990866e92af524c7354333aa9e185c57c41c58666124c0e285f7053917c6140827f1e6915062138402838b15040e280ed05620ccc24985f10bee3b949188cae8be340ac2498237261a35e488d8ee48807026c20194e48a830ae415a85410666381c4ab81c5087217c424984251082221c26984db0d561c649189447079e0ecc00780c292d3361c21588872baa517a4abc0ed038a4cac2a083330be2124c497c0450c0d17c624995028667071419982b117ba549a199c2b90afe03b40e28333066f48bc77243338a8217c49a0811701d60ad40e282b912ae0cdc57e8bf706662c141d995fd2d7a003c419817d255e24ba4abc57f186e581cab095c28be303b40e295ce8a8303ac11b85f1124203b40e28541053a472cb1882b1246250fc95445f18a82124c21b96830be11e9e4ab833b06522f7a2f8c5f10a82124c15882b501da10dc0e282b90c5f48c41358ee512d117c62a080ed038a10dc24991fd265501f603e8b7e8a8310dc0e29023057208dc0e280ed05620ad421b8541067215fc91888cb04d63b9424a857f166e30dc24183cd232e1f1cae5454181d603b40e282370a8217c4b18825b008605122f8c5410926105420d82b1056a03b421b80eb038a08dc15c8b070aaa0254a45868525e6359467f930d098225a408785f10c5e1b5e3d3932f2b0518be3178ee88be31b5c2f887cb0f4e074485682f127dd2c1e076854105620ad411b81c5160e10dc24982b912d3461cafe9591265e1c4c4b44b079dca40ac6bc826d261a14147104541882a106c15a80ed01d6071411b8339008615041cb87ce8a83071415c857f01b215045fb8b07170a4cbc91f4541857215fc61b91b4896b12d426941c5832e03ac0e283550d121a3c33e86910926060c0c78325046e0ae486d8541087210ac2128b691cda086437c800f2ca2134caee9311195234341d98e4c9cdb082c8738ceb11de221c7014541838a1a4434490db0a82065c0c7922701d60ac41aa83530d1e19f42498183064a10dc8758437080e08dc06c94fd1cda23ec77395ed16d21adc9fa50db838a124c86d9503877a0eeca09c0130a0a0f3a86dc1c5092610dc83bc3cb2a060f220e2c2b5038a08dc83b8358838b0ad415881c5046e125410483591f1a082c86d5115811a0fb240ec9392ad107160e282b5057215fc0cb832502c603640758c3701b601ec6688ea3103a364a0e2d413222a0ad40e28209046e082c085818f032e0c9415c836b0856109416d88a90a121c8c1dd86cf2b92221cb035413a82607161048197046e0ac415a911506d6063c9138437080e082c08582b90afe03648d082db1c5e44f42878723038a1adc26480a1082a)) (q (ReplayFast.packedGroup 6 0x199419983832cf9019e32f8ae915da0ecc03c8997045a13bc41a8819046211d422280fd001e019c57881bb246618e48ec849505a610e2033cae900f2265c11684ef106a206457683b308ea1c3c40b80f90fde08c40e388d911aa11348af81170ac6156c32f822d09de20c4412883510ea058c031806700da0ce409683250eae19ac3bf87250dba0f840d884a8a0272ba457683b300f2265c579822d09de20d43f783d49f2f1bb4187893e9b5717bc6d54b9f8e1e01cc9e34941a5d23c5496b47e98402083c0ce47c5a4ee0bbcaca87e882d7423481690ed02d603b4785802f128245348bb855300c25ab48aa94b904e2452c89682f70f8925060b5828321f505ae0b5913122a105ae89a914f202600e47cb913f205a43b406c8281173e1e2439f916b1e1605ac4a080772296011c2a983cd086e03f28b5c05522a70104945514f9f2e44fc81690ed00c2154c02183cd086e0ef2898cf97227e40b487682b921b543ee8a791509f2f45ac81690ed1f2e01e415c83d3229a4544b5681d3229644d413f90fb14be11b424f868522a943ee2079152a05b03b412980d91e1643ec89a902d22aa44c489f82b9229a0f4c0639150a26344c43c4873f25de3acc809513184ea44c287dd17721f544c67cb955922a543ee15c90fb2262454287dd1551e160f4c89f90fb202637343c0878d1eee0bdc03c96c4a2ef01e4059914c8d0f1a1c2bf516b81da3c2a8a7c2b92263074c8a650fb84ba453a816c07901b244d47d187890e7e1e043c690ed25de404c81691511eee0f4c17c913f225a428e0218960a05b44d406c8fa30f121cfc876914d25de404c2a393cb00f2376c07580ef0432453c9b081d7093e004c29d868b25ea5894a72843709693e8e295802f05da09fc1274f1d8906119a4a0d6ad22991ee607694768d5f40b487d90a30d5e09cc13b916b2556462a357d0a326561e043c4925b0e8e46349bd9177007a44c48be89411e3a0f4c8c585e70f723e8a224c547021234ac24184650a121abcb41842b08912506898917d26561e243f590a326f645dc4a08407122a46343c0925b01da461402b94ed09ee120c331841f0aba3e8a898c941082e46224a0d0a3231a149c4a080d91f46001c281913092834cac3c0925b1f46428c9bd9177007a1e243a38785252e463429384d922fa001c2129131128210f29bdcfa326f6106c8c4537ba1464cac3c0925b006a1e243a38785252e463429384d9009a45f2995d0a31f4655648c65261807e0634ad0502da31a40b478e8fa32656462c0039260a657428c8168f1d17ba44c414d879b0f02495c41d917d07a601348bb502da31a2f7402a913105364cac8b5928b214600fc7d1902d05d64b12995c96923094b8632891daa5574eac8c252618a924984136939f2556017407d85a4a4c3428c8c6802f24c244c43d1925701161d1c3c080ad00e65562955d2ab0746500a955c0791cca1a448c25261853649cc8984da5aab2347c3c184fd29e1026e04d8da4a42f3d3c8ec83d3242d49569288df68e431bb43908092a4734d8c0ac51c396161f2c58851a39fce429423790a89f7f3efc61a432996460ca45f147a78f4e511a873d66302b1436e29882c8a043389c1db4c7da616172463e85f6a03b10549a05019a7e65ad27dbc9ed0da53ece01a94b725a13d2e6e093f30e5934f6b0e96211a793cc699c83569e5f01e41ab4ef9a6161102087d3ed021d210e1d788429dbb01e42214b61835a2d8275fc2b901050c0e3848ebf06053b1e41b81f326f53afe0f9944c869708940388711069639b6b2b9468946b28d458c8a1d067a2ba214bc58b052d36bea5a8e148b8b36bc2e24e279eca3cc2701c341238537fe9c08b5a9bd75704a904db79b6e30441138a529b6f08bc7634da78816468a657c00f19ea35c4ae68dd09837464c52f90aa8c6b14bc31a4bd7845a51aa5c7d23901c12dde0728751106e13ba5b2c3d1061e23a221ccc1b08711ee62ae80c1083e1ee24b4c19726c5020600b801d0101252e02880d6928754d457d492f893e3d2a470cb0705063dfa46bc56d192922b65ee8b6481e303c451c822717711cce03c80848c0f16c4ac045778dc651d225eca6b042e2982133c079092d06be2a592aa81e308a41178a32818b193c72840af8a7a099a03cc0ed035e01e415c84bd284e031c03c81af018a12f47598f87001e40ac05783970726071c06c8e3f01e2511c1d981e71b260f4c65544bd80f206bc0628db7001601e20d7c079072a0e5c062943707260ae40d7818b031a252c2bf88cb297e37ac71389c705ce35c20d7c079097a509c15c81af0afe124c062948b001e02bc815839303c2238470384372d0512f603c8393018a0e5c0d78237915a002a0d7c0c500f20e5c1c994992912232c70f8e270a3a03c603c807b1972058c06c95db1ae1031e3428576818b031403c8211046e03b40cd40c581da01e4057820b1186084497d95250572074c192807b04a60e5c1cc8393038e03641ac8493244e031420384371206106c875800f17523b9caf683ab0002022c534858b0e8255b492b8465052a03c412b8942818b0e5c1c9835909260c940628b8f294d031603d82530726003c5d480c52bda103c7268733293e2fda062d5c30766581a03cc0ed035e08dc25e80c500f21aa465740c5846e02bc15c81af1df212f406286d7035e) (q (ReplayFast.packedGroup 6 0x2214063840f0e8e045c2aa80dd004a1d0ca858dd119da5ad40e39230804b14b401e92290f12103c3a3878124ae373c01280a328825ad23a1c07b05f20b7c3a1469d801e14b403d839707263e1c6908ca119e633d417395db05f22e7411587428cab0e641c9865487df0e5cb6280792a090d76007819b046e179c296803d06ba48a43c0925b0f5e1e34a87807b1c0a335471182f905be002ca25876d09fa13fc73c82cf0212120c232800d2d06128420f842507de39821aec07b04ea54140768cd4846f066c1cb839329220d7411b902a86bb066c0078ce70d3a21f41ae4743872e0e641c98b57173a37ac5d1469d881e366a1aec07b1956012c01b8d6906ba537c29487430e921a743f68077076e002c0b1846d092e120c6c0435d806e01ec1ca8cab1ad23684025808b29be356c3a08d6d17d2360400586011a55066ea48800f1c4e2ea41cb83990726066c815887d1332173415d807906b9266603d899904ea35a44298d9a933332cc4298cd4833732bc0cd887d81b2520a0cdc5550422080c1cb8393064a370c03c819b133a266434889a520a621f48ba4dc3872e0e4c1aec35d0d22002a657c3930732179c15d807901b20e5c50b8a65801e4ae46574685ad1207a421c842b085a29946a58495092e17dc6e186850d123b740ac818d12da003c1c98345175245e47034a65887210b421581e90906122c2448dc314ca4e1c37c86d10b09370e6e18586a0fb152483e50718a8a1a6a837c48329ed3af6b638ffc8113537c0568089054136f61d68dbc805b00cc016803b1d79333e6679212a0d7105c832c0ed24f64992188c3111af14156389904d8356424a151c5b105453f5638696369f8f4a0c53494eb29bd3f0698a8e509f73007400b928a9cb7013428644198832529a1e1c4190786005400b92628903149c24088148a1b1434204840d1f72396c2038fcf294e0ef407e8509002e3c747e34e5b8a1a10347ea450d9cb63f04286904d23d252a48f7504d880e03f272dc0791f8247d42868e5b080e47bca5383bd01fa10e42218509002e47a42de846708d2121425685e907a1412e2f184428383136c29d8cea80d701ac22e402380460702652d50f19492fa61d78be8a07b1494a2e501b81aa510a0dec39503790d3e11c834e9f2f1bec7cb41e9882e0fb202cc05903d1389e1d88e26825f04bcaa546f78df21bda689c22f141201e4aa949178726245a44dc89b246d16ee2dd8a628ca7105c32948f38d9a344a0e0c01b038114461a088f28987144426144a58d421292809c227067a5014966500b83de4dca7fbc22924fd3ece76394589ee7010c91e43fd87fa08c436b4eff81ca4b2440d49bfa21a42f24dbc9bf112e26da771d1310ab93b5e24a819c8caf0bc48f14451a5d23c542c942cda0ca3bfc8259071059a103c7b943ed884a10e2166cff71ee60fb406c84511dc60b3477f904b20e21494281901a859b0b3413f8283207a074c83743ed8cae415477f904b08a23b8c1e9906f1ee641c42c484511dc63bfc8258525011a4eac81e827f25a207147d9906b0f021adc0e3925b09aa12841f6465788a23b8c77f904b059a3b5c837854719321094805843d079209d420b84830cae297a228cf7320d60b342289055082e2f3a228d0711fee3bfc825803d209a41bc16691310aba107c2284ed79dfe3b5a7e2c4930bed3bfe77f94a31ee6404c7718fc520aa1054a0b4fc59fee41c489a95590f0a4a5c3c487470f02496c01a906f0a423f1289ad0131dc603b48098ee31fee41bc13b9117201544c629087ff24b61e2c4278d590ada4a7a809d07120de3dcc7fb851b00561e6c3c087890f0a496c3a39297202544b620383bc90a7103c2928852859b44b482582cd1dc6179c1e9906ea25b406c7b990710b1644b47fb9071059a3b8c2e6949d081a44c2896d12d059a3b8c1418ff6859b0b347b991350b9a41c47fb8d1f0b16406a89ad04d20de3fdc140903d12d24192166c2cd20963dcc2079070a263013482a512d8bce41ba732c0791cc9447e02a928aa1f759ec3ff504da0ca179c2bf902d81da020c249968aa027013482a8fc589b23bfe20d906a9daf0f4c8254dc585be1aba62acfc509063f32629c40d2099301e2fb930b2c6a447a5f4c24529dd2b8e38e8696926353fc75146358d0a18d240bcbbf070a2a5a22ac03708a91d5e25095ac8dbb31546038be90a7e314a335c0792d09158e6c8930088fb27c499789d888f74a7c0468dc487c3364499d43d59dae3c321c1c1b90462078a19cc2bd23950cce1f893b885a701e41af412d80f20ae40968a1a847b3cb41738f12821f1c0408741b18362552453941b1824255fa096cb251dfe2c8a036cd911a7e0572033caf315d201e44cb822d09de20d440c881f0fde08c457683b300ce271c09684451cb22bbc036860f112e457c23d8ae300c6045c1a99630825b019c4e38ae915da0ecc03c8997045a13bc41a8819103e08c423a84770c1e045c09681b115de193c0ab8493033a24c4192967c836311f411e931123962b8a096cae915da0ecc03c8997045a13bc41a881908ee045c23a860f00ce271c40f87ef1cb22bbc11e8ae302aa0d4c32892fb00c60f6c2aa912b088501b603389c715d22bb41d98079132e08b42778835103e1fbc2228e5915de225c1ea8ae30aaa0d4c328912b1db9019e8098aed00ce) (ReplayFast.packedGroup 6 0x428203bc07b0016000c10882031c3a022403b80bf290e031a03bc07b1aa2363400582cf00060e5437983970dfe39ac99a8ccb00ee18c416b408980f635446c682cf0016000c37986ff011239ac99a8ccb2a2601da044cd8d000602fc2998e77290e022466540bf80f635441678e91001638748e28e9c80f7000c00582cf1d664cd41cb839311963872005c0030016544c05f8d6d290e366c67380031d6632aca698d2529e60b3c6c9853300f6090437c820b0a3652b402683c11af6131400b83ad011a162478b94250bf6360205fc0bf0016544c0018eb3059e521cb44834519a253e46538cb71942101c29082e5049e1e243a38cb3072a0e4c6e081c72a3e332a05fc00b2a26000ca56808980063acc6a8807780ee37ec68780f705ca1484001968900f6012c8ad824a80ef0b3c74894ad0005002e168800b00ee08dc66d40779d5e348403b82cf1d521e6c3c292970f121d1c3c0925b005e0b2c00184d908363a7203bc003009a399a005c1310016000c1de82cf0006106c748400b846e04c400580030946332a005c2d1059604c40018395072e00bc079800b00ee0b9c0448d2f05ae354428494a68113000ca87825d1bf501de03d82770a7a093c3c087870f062114395857100ee000c37c820b07820ef4284841b082a13146a893091ce101de001807b04820ebc2f786270efe16541de841b1d2d002e005802f00f6012c13b853d05960c941788dcd0f021e243c387830f1a1cfc3a388450e563ddc6b08dab0ae203fc03b816302ca05a40cd85b105e201ec13b8389026a02b49298089035202fc09187a90f5a07ec9a79542833752a46824135a25a000a07fc5cd07320e4c07f40f385a200bc03d804b04ee0b2c098832505f20d7408b82f11b9a29d43c0878d24b63ddc6b080bb026a03cc178807b04ee14f40018241033601346d48d010c2236f2079c02f05e201ec02582cb01ba0f9420f84e5087203cc8ad83c287cb045c00181350aba0ef41e1c0030836092e1258e5486bb197c005813106ba063c24f435d8006128c6a842f98cbe0e5c1c994a085a304c46c684a3000504c60988d9b0262000c0218041005204d2165c2cf0a42532209ac345000601ec1208d1b19aa3574757804b0e621e040268e61075a023439280f701f23814a4f8e7882630fbc168800300860104014807b048210e420f813119ce32ac69294f3009603440268d7a82630fbc16885cd0006010c02080290a4e0d1417c922907ca1e243c186b70eb61cac26d81c7026a04c41ae4135859e01ec6908d1519c2066c178853d0ae2185c09a4131800601041a280290a4e48a43c2929725361e243a3878124b60f9402184d9011602a409882cb078632f2098c52724521e0c39587890eb6149c167800300f6013472d8d411cce14f42b882f100e2185c098435d868a149c9148785252e1e243a3878124b6000c67884d906b90f961a28527000648a43c292970b3e16242c5835d809a376a17cc3ef05a2000c00b82f9009a25621a2c2cf00f609dc13a8cd085f3000c1dd850901fa11a473842d18b9a000c02180410052101c20d84151b1a0b442c4858b1bb50b46167807b04a60b4465088fb29390b46167807b1a3e4a4c13b82751eb10b3e2a380030a625434a4142cb8006116c661424b882a000a0cdc0f701f233cca4f8d0481a30eb404683e4818f0664a6a40b18a4a406494d400f8a5a00dc9148789081e1e1494b87470f02495c281824b2d69000e00180c71a2a000c05880c719a238fc6c9800f006e066c6ab950f01a238041a28e1f05be4f9c3c087890f0a495c3a3929722f63a8c6f28503049637020cdc00f006e031c0018d93193e01ec8bd8ea31262534475495131c020b9407b8c7925264e443c0800b1d221c1c3d7952505a20d1470f92e705f2220c3c782cf059616c42fa947a818f031c0cd823792d2002a0cdc2370336031c058800f1956329c66a840f29a2002c66d9525199508de05880c701a2002c45b8cca8337031c0588ba901a23282063c0c719ea031c6b880b11972000c1a2800f2572388caac8a5f0f02002c92d80ed00ae53b469a846f1c26387424181e90cc6116470740c780060d140638079001e147ca8285cd03362134425878b252e54b46738d9b1ad2103c94d419b8b9a01ec29e800f0a3e0e5c1c985710cbe232a063c3970726285a058c00f000602c41e98d148163003c0018e3f07a601ec02580310756364c13a80c701ba4b446f2917b1d461e043c487850116297c92b843f0e8e4a5c058811d0d39031e03d827522f6140c6f2402580f2500a001c00f046e14b401e819b0bce0fbc32a902b24521e1494b87890e8e1e043d7925706ba543c08b8555018e1d0c2078025000632ccb5a94df0497087c34e4003801e14b401e92290f12103c3c292970e8e1e043d7878d24ae000c6e88a6501ba1a72012c40f0a5a00f491487890e8e373c01296b5043e537a001c07b00960e5c1c982df05f2512c13084fd09fe16d468f82cf001a000c12580710f8628fa3a1d50f00f63e1c6908cf319ea22d40058d051a1e33b40f088cc818f543c063469d881e4a6c93980a32d6a1cb4383933723ee4a82063d42702c640ac007852d0aaa01ec34e840f018e576c2818cb2818f103c296803d24521e243a38555018e32cc65c8cb72d6a087c3a140c78a5a00f491487890fd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16160f4858496d710342078e2c8b0b1adc2c38439085a161431d93628b0b10e421686b709b6161c4598b6b0b0a151c9e5872496d710e421696ad0906125c06d81591db9161621c842d0d6e136c2c3858516d6122c3924b6b892e125406d89ec916714a400488b30d6e188c5b2841b294e0ef407e8509002e01345b5878125463c746c14b6b89ca496c2ae8e4f20f63faa5b2c4e51b1e4a8c3c0925b0aba2daa459c0090a52148c27288b316ca49345b5c04d1cad2d9620d94a7077a142400b8f1c916714a4004852316ca13944598471249a013472748b39aa622cc6a34b6589ca097480e924d1cad2d5e9268e4e8a5314a47228e891d32106ca5383bd01fa142400b8f1d1cf514a674480090a522d9473d848316d6398c5ab8d5f25f23a643c8850f092e12bc0c4865496d7120c2128c6e96cb0024294846d15b6398c0f48e9896bb35f46c784191b051ec627084df0956105c630449989321ec49848485095a0c025abc47315b7102c1f492851bd110269288df087cf11cc6a9400980123ac2106c55d249640f2004cda31a46002401784e5041a39a42ae96530ffe01ccb3d420d83d23a7a04dc40907cd002666e80ed19ba348c01a85270dc213940f881eb0db60024203809b1d56524c7258e9f082e39a42ae924d0ffe496c3a4878b0fca52ac63c93791bd1026e2038d23006a139474f84171dc639a2004c09b00123aaa04dccdd1a462b6c725840f0136556463c82770502372c7148055041a0b3417292b70d5d026e3c0925b07d239a474692650132026a56dcadb009a39a256dd49b1d56348c272855d0ffe1e2c88b955904ee372a547c07104964f340b74a7589be304219ac6a32b6105ae19a816b00110cd619a832511ce29d415b8385151e29d419a816b2c4629bc38e829d064a063424980810f4e2b6c8958ae39b2252ba56dc6fb0cea1d0c7f64a8f82d6020a53ac16b14cb0dfc15d4335ace605ae076807902d60ad419a416b856a59dc532408d811602340b54a65864a08cc03c82b91b5e3a6c23f820f06f21cfc04a8ee494c738bc153835c92370b546dc82d6836706cc48d4a3f947e0f241f281b9259d249e9bf96948eb300e43ac9288818f059c063431f863e3e7416f8927204905e603c8019027605e41014a3f81220f2a473c8e707a928ae1f08e0882eb01c41128835106e1d8c3a88175142b07cc12549bf970e26fc9978b6e937f0dfc1c08375151e2e2c5ae8b6b09e62e1a4ccc0950c962b8a339c673119e14bc33f85ff2cfe0c02337c56b1faa1b8c33749778b521f0a4a0c2b900f225044bb82b114562e241a395eb0fbe20e48858b8692fb2984b498ac292ef0ac456d496f9072442a4b6c22f044e298236ec6dd178125ae38393ac8c4f177c31349598c3246f24a0c2b505622dba343c5e70d0d24c63638300860f149c9c6922885d30ba418382cd05ca1aba183c2e7060d244e0d5836691e70c2c84b48e991d23a3a1eacf0d07aa26fa475c8f304e60a0489248e991d609cc1408f9291cf23a447388eb081e23ce870827b210523ae7c2827b1ee923a675c840f1d1d239e13982811f26103c89243119ebe3d7413b8f6e8007000c18841c18006070246ec00320e1234e001896e918f000ca9e41038006040a462c0031ed10ff600183fc8893000c22448b98006430204dc003013522d600189409153000c63e489f80062d9244ac00316fd043e001810e9127000c9ca46d780061b5a43ec00328ad213600195549097000c83f484580064d12408c0031ea11f3e0018b808f67000c8eb47b1800647e23d7c00329851eb60018dee8f53000ca9541d78006075a3c7c0031b0916ee00185ba8ca7000c32947878006407a3c1c0031a6d1de600194808edb000c479465d800619723adc00327611d0e0018a628e7f000c9e147318006446a395c003261d042e001810a8e4b000c9c34701800633fa37fc0032279163e001858e8df3000c96b46f38006426a378c0031fa51ac600189768d3b000c67546558006362a0bec00302f918ee001896c8c57000c66446278006358a302c003197517f60018c9a8beb000c6bc45ef800625f22efc0031225081600182048123000c04840c38006030a2cfc003118d164600188ea8aef000c47445718006239a2a2c0030bbd13fe00188d281b7000c06d42dd80060b72243c003090d13f600188c489cf000c45c44c5800622a224cc0030c090fbe00185fc87cb000c44f43d18006224a1e1c0030f9d0eb600187b08733000c2a2439780061de21cac0030e01044600181108727000c3784389800618aa1aec00309cd0d1600184988603000c1e842198006086217cc2a72bc50b46111944525624dd2167c2df05d640a20dfc021281e18ec0df840485970bb4166424f800644f4010941a849708949ea4241807e490211bc00329ce035c0814185948a01bc58c413f800600fc3788185027d0846114821d1575082e44a85690aed080e001823112d506a60aa88dc833710fc1804169800616420b2c425102104d602087b88263000c03c8193112503fe2398ede81e7082421486b0818f000c9d88638817f35fc3c04089884e10e203dc0430f6501de50281291429002e24181e90d0a27b48ed85848007000c167800b00ee022400580c7042202fc101807a818f000c6968076817f01dc12e8002811352b499a407b8332) (ReplayFast.packedGroup 6 0x132408b80090c1e1b9c37084e503e207ac0fc86db09be07343b9888d0d7a31dc21b843513fe324c9ad8b4e828f138426f814714d631fc2728c71022e077c0f581f503f20ecc6308437151e27e20a3c4e109be31fc2728c7109c6321c004948f03be183c37386e50db6396464783b318c210d4a7a8c8c828311746c440c383d20df408b800909ca138426f83f5084a31c41008bed018629740a3864f29ce02141e69067037636440a08719021215c2061c42500f2110427084df09ca31c463681e906fa0fd40ef83b100121b840f881eb0db62f140618c770c7236449bc8493128e562455f84b90bdd030e64c871b0d56030c31595892522004c00e923102b206ec1fe414789be139463a80090c1e07ac36d8146840307a41be83f5084a080470b43f589c2138c26f8c6f18ba0fc4643437d83be00ec2078e988403080400481df1ab6180c3c9824906fa004c01f83f50ca2102431e86ad0e32359c2c795ee881300242978ea507a6335a1fac7c725010df66ad83792481080600484091ab60804a36842509ca138426f8c70840300240ef803b081e0fb46ad83610c06041c1248037291e468425b83f107ea12cc10083930a52071c6ef837d196a233c1e98de68a53080400487930c064be40b08085246234ac0d083cd0c561a0c3e344b380121e4c30192f902c2468410c84b3010a061c81144b3801246843c9860325f2058422fc1db043110263c984172a461a14938816483bf00ec0ef8409080e105422f44819a86357c0b78d2688bf0024a568e571b1e05bc74c445d9ca605bc744440980125a240efc1df1c750f9e44a848906010f7e363860483bf391401d81e91c5a2dac6bb816f89ca157492d884f0ffe1e2c3a486e703d607e436d85272ab2253c9ad929e82031b44004406b87d2499ca55403b801200ec671806b1d6633f205fc5fb0202117a035cd0b00d602fc651406b9a16002403594a507a6345a05fc03b0e76338a035c0090da2344201dcd11001200eca568cfc807700ec004846f1a0e342c0358d170da25292035c00907a6328c5c184830c12164424a403b80d633f401d81e91a06026c68e406ba95a00262708009017e01ac0b78ce31a22106c9cc941719d2345c6518dcd0f0220341de83bb002614141e7845d1a0e120c685416f817e01ac0b7841b1a2105be9a0806b80d602fc688406b83be02fc67e816f19c602fc68e803b001211cc04d8d0309c21024683806b19d1026e04d92852a2d05be05f8d1d19d20f9c6838d0b07be340c04d87ff0f1605ba1efc4ab07bd0f9e01e80bf1a3a0024236966d09020bb467b88b71a15077e05f8009080e105c68e8cfd1a06026c3ff925b0f161f9493b8ce303be245467441df817e00242368d071a1633a40b7c0bf001222dc0f08cf724c23e8c65140bf801214a4291816f017e00dc20792f715b60f9c7278e73082e077a1f3c16f017e00242948523081e2b6c27184df07ce1ec4729848318f50f9e01b8523081e0edc3f6878b0fca495c6c792a305ce37f49288361014637820efc4df18ad02fe0ef83e7017e106c20a8e56817f12cc1f38529001202fc9a08d53001214a40ef83e7096602fc2228b5d05e22d9205fc3bb077a142400b8467090602fa259c3e703be05bc00484b31c9e59b440a878b1cae106c9a08d43009235f2259c04d07cd102627084df095631fa1f3c0091aee14a40b781df1c5a0f9c7198e3b1bae12cc3c0925701460d8420484ab09c2137c5e5440985ce1022259d2a305ce37cc6f843e79c7600d4270966d00d6120469d82ed1c1622dc71a41df82de002429485230dce13940f581f90db61624206855d0ffe496c3a4878b109e077c1f38d7688e310d421b8c8113e24d6c59e41df881a13942ae87fb109259b426f81df0836315a1f3c94f2ab24d6c2d041df9ce6363c272855d0ffe1e2c3a4840d006a0124a558d53038e3dca0b7c16f1cfe05bc294800907ce077a224c55d0ffe1e2c291967087cf0f9c05fc4e51c6a106c9a084191b12353472980bf00910f9e37384e503d607e436d803707ce105c729855d2ca608343ff935b0f1654b46c443e7881e00dc1d8852309ca138426f8c612d02394c2ae87ff0e92493431294aa83bf077c71a80371cde103c97b41df883603f4737416f801214a429184e5116605bc1f384490b0a077c71984711a7627dc3b0844909c2137c20b8429084e12cc6338c6102fa48cc0e049f78a5211242038b6b0852109c259817d03c207020efc9f7080e2dac255842909a6077c24349f789ca1ec43b0d24d1c5916160b783e7001214a42918037081e4bdc2c284e503d2120c5ab458589c2138c26f8c5d19161324643444989ca138426f843918ee132463843e7916600241f3852882df22cc004852902de0f9e71d83e7006e103c97b8e730b0a1124666458581da1612224c3d31d26179c2244585803249840c692bd1172039a0b7c00909ca13840f881eb03ea137c2c289f70ec2297463884cb157e048c0e6876f0ec605bc03a8b388ec300242c289f70dce13840f581f90db6137c21b84350ec2132c5bfc9f916df32349ad8b488ec3188c0f881eb03ea137c51c89c31536177403881230ec127de4fb86170dce13940f581f90db6137c03c849313fa31d421a8c9126b62d324fbc6e703d607e436d84e309be125c6378079086a27dc644935b1689)) (q (ReplayFast.packedGroup 6 0x29b4b0d8b4b068e210225cc439084e4eac15a82b901da586c2408b2489672dc49978c1289370ae4158957c89032c1c7bf827f10810fee1fd843888e32e3c718445d8d2a27b422bc651200910f68e0883b228110be2f18300881748ac0ac44098dea193c44a43ffa90e1a621fecbdd1dc90fd67f7847321b10e66855949d23610e3e87c90d686330afc35742cb805e5742154c42d2b1109c6214894a849f0bac1654249881e297a0dfc997056a4f3a085d299240d026e1cc809b0d9a1b1c1bd860305b6007444a409b813649c41bd92508137026c1cc860327920f3407780eb1a7e08644498319028e058403c82b90a8645c424e409b8c060dec16d81bf0da24dbc1c0838f070a0e6436686c7049209c411d810b07fe221c916824f10b2051c44f85930cb60c5c32c809b1dca2cb2127c5e3085e0aa412742718c060dec16d8017037e00741c0838f27921b34363813104e20aec454843c84e3178c159889f04e205621f4c17d0c7601121e6c0ef01d6042a1dac4890cb906fe0df839986f637220dfc38f0da21074212838f0da210741bd86d10d9a180c16d936f037d0e3e301837b05b6005c9f0437d8a5e0e642bd427189d64aa20dfc021080a426428381be846b10ac1e442018572006499241fb8536228c2e1400980121ae20fcc00925a907c6004956e83d70024a3d41df801207ea0b7c0090eed059600486e8828f1b34498414180824912084c13b040504069ae8df88187177c13840bfa37242b417391648143333c82f409b8a5e0fbc28b406b8912059201dc76d2949002601d800909c2137c0ef83b318c21394638843713f207ac0fc86e70db610d45b7403b89c2137c63f80098dce13940f581f90db6137c080800908e231b2004c0bf0202105c20380a10076120400480bf0202105c20381df076200ecb46846f1c9e05bc6c14009817e040420b84070186138c26f8445001201ac5644009801202fc08084c9082e101c01d81df006e183c37386e103d607e436d84df021259e46418437086a27c4640935b14be1af444588571afa026c56d851f0ba5042605f8101082e101c050803b0902002405f81010992183c37084e50db6137c091810918ee297435e8079111e11043f082b7253a307a084c1df02520ed405f81010992105c2038435021212b425780a103be0ec401d8009271611743c0863524b60fa472e83d3197e10b421584830c76164424d41098076077c01b80090c1e1b8427281eb03f21b6c6be8d891b3a594c31a924d1b2a1af41e99268820302fc061951d001102fe06184df020202fc0a0810906fa2aea0a0c2b909be0df44f54109807602fc26f80a718ae04240948bc28213137c01d80a7017e030c08082b9021205042718c5d0b7a0284004860f0dc207c40f586db0eea319c2f48d4d0d56121418041418076029c05084df18ae354c0a081de8213139426f8abf18a2029c4f740bf820217340ef803b09c2138c74c8109017e22142fc87e50a02203422b8e72817f042427284df0186040421a8abf1d32101c2e680a103be002430786e103e207ac36d80bf18ee1dd40a0c46f1ce502fea3684e509be002435b85a3178a4dbc42781291a62203405f8d4682130404272843509be030c55f80a12cf2042463b837b178a494460481291a620acc15f88ad17d9042627284df01862afc37081f103d61b6c08441018186077c26f814102022aec1d98ac28203040403c814109be0df40a38a5283eb01d459741478142077c6a98121024636646c74141820201e406184e503ea1b6c26f8437157e297415a8c1f2cf2048c1c78bc482134de45e24101888604041f884408203077c1d8841c8187040420381c703be138427184df0186105c2658c8718fe0424237806b828200ec0ef803700d6120c72741418076077c01b806b1ca50426050803b03be00dc0358d428187030c0808437086a077c1d886e709c207ac0fc86db09be10741f88b7e8203030c05084e103d607e436d84df020207fc1be8c610376491c46381e314a627ac11a8a7517ce1f7c3a9824a8203030c01d800902021a1421281408203077c01d840b081e109473140c38872028406184171aa6137c2728c6d09c231c4050924714ba049c5e240c389c2137c2728c7103be0ec41e684388143077c01d80c30142102c2078e628143051c061811703be0ec4004860f0dc207c40f586db09be02840808109040210dc1e6841d25a610ac3d6871f07ea1af4446888f0ee61f840e68be715650fd60f886db09be2b444ff91df188d0f36265841c8403040406181df0762107426f84e5028e132c1008abe821304040a380c303be0ec4264841c82030024050860125f2051c061810102124dc49cd83cd010a01e482543cd8012123436684ba8213137c08b80090c1e1b840f881eb0db6319c1fa80090142180497c810909ca137c628895b028e06ec1e681010186077c1d8803b1a56123c1e283c7118e24cc98b852f08ba32b2080c10103c2136a1e6c5ef0276009a050c1170186051c1e680a10076002434281408143137c004860f0dc207c40f586db0142376463383f58eea2aea1e6c0c303be0ec420e81470076077c01b84e509be132426582011586234455f8ad1086a2b3403581df076a00240a380c32772356c1d58e4f1cc637d405f85fb0b2a394c409877b294a156472e4201828e) (q (ReplayFast.packedGroup 6 0xbbc14c4519ab860a343cc879710721f7427a839b18550a5625d87e90bde5a2a0bdd05f2426434ca6891d282671464346867f0d161c7c38180ed0106058ca4985e70cbe0aec14d8133198205ea099c295075a04cc21ed0c31bd904ce0999020875b422c04b90b4852b4a243c09257052a10f46f692c51aa90a566cc843c836749cc927855c826749643f287ed24ae1d740d9800d02663d749398fe28367496c92b829507d642320bdc17b21623fd484890e52692431c04b87c5036621fa0bdcd992092471c8f2882b228d04062f380ed088204041be86c70ce504062f380ed088240b4041817902f618940c8810126165a120bdd02d22da1a5a0bcc03f0f7105160a28039020a00c40bc802f04ba3e0a0bcc14500720414018825d1d8505160158105006a00e4018825d1de1050e0bd8187043100c601892b51dda00ac7be41059f7203b400c80390052009c0a183ad03aa051203fc07f075a05e408281448d9b1414287864d019508ce03c80850466040a01cd2271c4e1b2c69686cd007200d47b646cd9f0600cc7f846cb9eca3df40198fe8849b267c5978bd7166902fe12680be8d8b08ac354449d893a01322dfc5bf0b7a54fa35cc17528c1056e0ad82188d531c2cb4794fa8cc31c1443986bc8cbb06aca1c4659882a10e231ac5271b4918ae1f7872680a3063401f80512965189e9a186988c4b0d4c9b146018a8e4f2a2fdc155265917b611c80530fd23a0a2efc18f214517562eb92c911f911fe23f8a168ba7127c02645a7810a3b4400745599a26593c559451d810a003a183c63928e60b32126c3250a364272026c24d009a46bc2f38170809b013479280ed226e42ac2aa8521060e3ea40268f25049a46c428e8407292e4a5228ec58b21564a6c68f884f1202495c939840b85362f72183cfa9226e1734221856d2362162c20390ab006a01346ac95c70f021e2492b87471b82087c93e8307014649cc8c98c1b0d4602ec1d5855901ca35243a68615275d0e6604088c086b748c46a2404d80c6169c8d885d306b617348d791b30a3a102c792804d233a3ea4015840d0b12290403983988ba7102ca5691ac86b746c48d7869908163ea4026919d081a49f41ad45a7881649f4a51440b9e4a464c205824d07a605c48d7405d8a924f2c02e85a70499017602e939f05660b2211ec23d1dd5117e0ea845e8b8700f4a6345a183fe4bea2c2c7110e163252294d6612cc9122615c93d081c70bc412780e2874b224c39f436d966628741a58b1883831a3c1d240fd8a1a486a054c30106da1312024c585077a004c1dd86610a0a4f2c1e78489009216f42168542809314a4b4480490b0a03f490694a32412505c7a2934120ba433c6e687890e8e3f241de80290026455c045844301b201e405481c72c4a07022cacbdd1e011616294804901fa4812294c4832a050126a0b80fd0cc20eec28283bd00260f3c241848927960124216842b0a864332024d68901fa528c330841f077614141de8013079e120c294848927964d04913804d085a10ac2a18c550092479a2a1c69d0f5101262ae840d0ffe1e2c898804920b514a6868920b1f963d1c3cd804d0f0235fc8f540cf819e13d228fd2e506bd146e1768dc489f308b477f44678926119a055c4f9253500266968fab01da445ca498063290e038c696851b282e101c20a91b7001e00cc02487890e8e0024a55919e8013003c0248785252e1e0492d82f10a5600cc0e591b51c36440469e919f0a7a16240558fc30aba4a7c0e285ed254a1744004874a8a3734b48564507ab3612ca272c41b236d038e8dc841b23660ef4a5380fd002e142478e91aa801f40ec7f380e31ec640e428d9037001e40bc20d9417006a3b4c3cd87810f121e1492d8747252e1364818841901fa40ca071d037001e4e64817400fa0763d8c007903907a63b4c81b80e320d640c2071ced301da003c81c840f0b123f9c071855d083e598c75e89551a3d038e20780372261003e2f380e31da60ec400740e38afe4d8cb4584932069003e7f3903b001e40bc81a84e50a0e3664071900e89cb151c5988483046a1392283c40f1ec5003e2f3852f205e15547b1900f2076003c13a82c91ff9038e7f382cd0a560ba42838b3119a6038c6f990308a0f3f9c817803d05d20af448a87ed0fce1d2494b92071f8e3d8a071c62316621d5c0714501a12e562c3134031806e00c401e8eb689d713ac127948489d73bac9078eca89cb33b4241801d0e861a2c24a44df8d8a1b2c1804211957613ac505821109be29e42728abd0e264b1c15a82af13164f9454644eb80f2110c272c2b709bd138e9e292a489bf137c55544e1845a082a26fd32f157512ee0fe95368973587c8de44b3a1e609dc8b3449ba6222fac39b448184f64212213c0551a89014e11c815518bd01460c6805100a61eba1b4c831106e1f243a8882106d1039e03c801902ae1aa496f819d00ae49ec073408d81b202340564347868e0ad415c85a90aaa126cb0d8427086e3ef42404347893610dc21393ab0572150c15a85a90aaa01e4b0d8481068e3dfc7ef884105da03c2240c079057236dc70384b31822318c47f8a528113105c0444347880e10e42e4842727560ad42d48555068e2dc425c82b901da586c2408b22897315542ea8deb0f861674548838517250d1e21c8427275612e499780790572) (ReplayFast.packedGroup 6 0x6ec92384cb099a311c3118020822b1fdca1d82bd23962f8a079cc45018620944418bb9070a311c29f92ec8187030c1c28c4681872ee40498c2b004e08c435b86230186076408a83791802054461d84cb004300846c8814101e6055c249819c81e71adc6c88c1106f230ac5dc8623012608c461a80f318022ee45f18dc9057e561c7cc87bf000e1b020a0c1d917720ca411880f3853a0164490402189960de45dc80931856009c118807900320b340a0824f05c21abc92880212c62505c85b4021a4a20b5442682d70042143c289850923fe03cc20041519122556c61a84451cb1050601382cd06f230045dc8093185605045f182bf0d5e1cdc48d8b3082830de4013823102aa58c407d941724a2578208ac0c318562ee431186b70126009c1188c450c720b3408a84cb18220de4600887117c658c4a0b81412bc23ec48cd84ab1b4d05065dc83431645045662280c303b22ee46158c3b0d424bb44448875022a30d432181ec822b31146158bb90126009c11881570bde06742238be32d32549a061cc2b1772188c35b8093004e08c40f19247034a06e461d83351646129c6008891088a30d472c8c450c720d0c8dc40939856009c1188bb9070a311c311809303c6491c0da81b918760cd460080c3059a04541a98c45077e223444187f30f92556c3fb844505ca57c208ac3191771030e192863906a607845f14093870a2ee419280270462076404986391b225494a18837906a630045f18dc916460afc061828f022a5a54af68151000e07842658c10822b0e14049863906a62f8c1bc8c0103b22ee4192802702fe0a1c0a08727099604540f0428f9f163e8413b8f78850f024ca929431070a18e41bc83531b922c8c5f18bb918020afc11881d91b22030c82c8325185601e404081e109963e6c60841e198763c5c0f04093977230ac1c28c470c46009c166812b023e07641928079046211fc265843306a6248462280b505e61abc172809304a60de460086a3058a0efc44488830f2a4acc1528b2313be25144a48b7510ee16d42d9828705120a7c0328565051e4b72049cc451772188c19280930c82198429fc6a30dad0bce1bc847f099610cc18582bd070a0d4c6229599164630ac5dc8c470c460c9460092510d460efc44487bb10ea0bcc29f91cd1f7d14fe1928197260a19b2219cc2b17720e146238623004e08c45f1835906f2300415f86af05aa213439b82d7212e246c010851323fe480c20084330bf911fe6158bb9070a311c3118325187611fc5f1835906f2300415f853f0d5e30d4ad68e5888ff0e146238c3b0d4230ac1a98c45077e220c3e4847f057a1fdc36bc379180111fe1c28c47185630ec3508353188a0efc44687f30462076449083791802224461a96991bed0c665f1958b0631078672c853f186907561c38f0521d20d842e3413b88fe385209ccf431e65042637e884c804f0dfc084813b0ff601e411881d507a2078401385e71e01009e0138325070a0de471e95c3238659f435186231c321edc591402780f2006409c813b0ff61b5c013823103aa0f440ac83c10a0a562236bc079046204ec0ea83d10032117c36b95b9203a05623fdc0791df20aea3f6cee711f602acaf64101820215fa3e3d43d27491f16117822d13c51ec6212841c821317dc0ab8139027601e400c80612cc6009c08446cb9d1601322c2c22d173d09c628d94ca81d303a413840b1881e02c2098c13126c5000e1038002891f193446e4403806e214a011c58f0805005600a8022821b0434247454b9c4e1b2a165c7150b0908d62a58234807b00f416546718a6619c23d7c2b5292916fe15c85be8f5b05fc59b47a9838653a23bdc22d19c91dde4758eb88eeb0c946d745418e323eda18dc58f0a81091e0aa831a819b091c06646d7830e1b5a3b6c4b904f611cc1ea470d927e0c5c05442e385c60bbc7f244b989721c34240c281090109ee007876d050209ec7f0476d9fe609cc8034761859a1abc17082e88ebb44745f3475789260f2a247c48f1ade591a3a4d4af0e3717dc0ac470d9d4e438a37ac59d0ddf49e49b646e9969a1ba437a8b5515061bbc58a84f3138d1bbe1ba86ee8deb0dec3748a8304462d0458a86f516a21c344d2934710664abcab889c68e1b2d0458a86e9150601e415a8a2320ae2c9a382c37b1b3d1bd615b86ef99622c9a374c37f265e2c9a36dc075130119ce36d86728dcf02e406846db856a0dfc4bd8211043e1b6a372c25326151b6e36d8a550dca296438382af143a590c51446e5870219ca370c70d22851b6e15b8673948a28d43e58a5286db010c462404f887a013c15c82b7245659cc0248ee5133e516c1b64519833e524c34c443d8092528c204d6890d310c762048692853316744b5429585de0bb47fa41a197ce2a7c843417b8e3a02520b8cbc9063904fe00c808124f604fa099c0852462041c120886f23f60682080c1010bce524c345867f02f204cc0768443080e05ea099c0ed01060404345868d0bce110c2208179052a12ec082841f080e19fc38f87190dd61bb4a49934b09aa1284263968b0a8e05c4073844504360a6415d829b02660eb6026824f087a0eb214cc6eb01da020c345868d0976131c22284a1292619fc0d187e90e3e1c6437787030bce018c2aa838706c2229412993a3053604cc28c824f075a40843f292572192)))) (q (q (ReplayFast.packedGroup 6 0x14b41588b7c82bf3cac78f85391d75027665681e717a501de86e8f83081e42ea017c07908121054017807700863884285849701d603bc1b6809d08bd03d61a3830880ef0ac403b802f1cca1a3c2048079056a0d5c21b88ad01e303bc07582b9079a224c37f407781ea03c401782b905320f3403b83470afe1a2c33c80a880ef03d4078829901de03ac15a802f0812106c21b8079092e408cac588c30432057c03b40f5856a00bc204843700f20ae429980b327c200ec009849f0d0205a41c2902300ef03b403c826b142e3b9400780772b8503c615a82b100f20ae407893cf01ea2f345dc8b5f0ada37aa07ac07905724cbc5dd8dff14650326590932f169100be24481d3056a01e41ab802f081203241dc81d3086e0ae407a86390d060ac40b440f5805e102421b809b1c2e41da017c1d3056a3cbc06480430a3e24ac017830b01e9032639481e508120f040e993e10836105421b88db0a12141415a80791e5e194439c8d732402539c44d823301924aa239cd2711c2e2ebcb2041e5881210dcb3181e48e5339940e941e583a603b415a832520b2570a096c3472d4503d603c840903a60ad41ab82f7025a574c20d8415080e03b406c90591e92434caac81e50f0247bc07a9110805f04b4ae9840903a60ad421b80ed00f23b047c08fcf050600bcb318f910a7a0d5c17b87288a3f10240e982b5064a10dc07696630e71139651c87cb1465074e02681d3056a01e450b41d3881210dc811412d83a6102421b82b500f20ae4134812d265e288459c82272b65074e0e9832501da0ae427290db1e0913960e980ed09ca3d5c13f90e089cb03b40e98281050a3bd20e9c1d308120ad415c8269086e01e428f84e5025a580cad185af0fbe25bc59c451f94420e2c50d44e5844e04b20e9c0ed0812074c21b96632bd9074e27282b903a603b47a682b90812436c20d90dd04ea4482272c4e508135a242048079056a528c02487bf11b65a8c28f832505721fec134967d0fe61d8486b921905e24d0483147fba9460124076967720b11fce597838b16311f3e3b096068f7f3994204476184d21674a6695be88130124a518409009a01e415a8e148eb315a42b686e88dfb068c1be8ea08ddf0df434d46db91c21b5e2868fda8bb301c42ec44b7896e258236ac0272be91b2e11386ee8d83022c9db92728cff538c4ce43fb881e39f21fbc3f707f519b631195411fed0b161628f7a8cc328dc95d8a1f067a2c7232ad5f727dd190e36d82688c83139c900437d8b4a179c1be44f98b6202ec27c457b9426325c4b9452fab0a048c0938a9a83ab075447c437d8cfe14bc2bd837d0d8e36422bac8c92d7508861158221132100b60168fe88a7329a4784453180760132012c53906260e04012835f0aea0aec1a38539070200941af8313070a4bcc1bd8575057615246b386ab01de1f3a012c31307020092189c5390a6248bc18982b105660a9c34e8641088515ce00e9231223114e62f385a50ae60ac429884430a72190664c841c8c5b4cbc5d945738a121c649cf92f326ce00741bd82da893b385424e4345857200642b983448b7f0e842dd8c2b0e2a27c41158b3d26be15b44768073137e31b49858253126e0cec5e345bb874216ec1c082af06fe29f44df8ac7131a1c1c9f88ac28b770e842dd8381055e27d44df821f16864e4cb2145bb87421c1c1ba82af137e16ec60589d1161a08b4a9845bb8b762cf42798aec8b770abc4df83a10b76087c6ea45bb93e213cc4de43a187420e042dd43a18b760e8456285bf13e6258c4b28c851902191c1ba8c0c8c1b125c02643a187420dfc61643a1870a320464285bf13e608b493f83a110791766116939d1d8e33122dfc2b50b7730b49978c808b6b009c97d45b38daa1b7c2ed457784a60ab22b2d0c51fe218b486e453f9096329225bc02724810c1618280271ee5015e02b8894889f16ec25b844e89232c8c2488ade860f1adc18345398d921104215930b1ace48ba266c4cd181d14b62b6890689e31b9449b44cd96560ad415b82af13ce31644df80730ada02ec2d884f918ad11fe0139014888f52bc96d8654801b14b495187590f1200343a38446872f12b41cb4447881e4fa2219c60d0865100605e85af09f10dde200857684d3111c540838516a6564459f844715022d2c13489a3045a0ddc5898af50d46188ca35444795ea09a44d1821f167e2d2c2778833255e55c458983752bad09a613482b5164909a69978b4a8037004c00d826922c510862d78713084110ce241935319d9100616a85bf10990e66336932109e10d2e0139694866b012ca9482608653009c03c83988633091ca3f42f3807e52cc45c88cc83f306ac35181f8826f439402b9153243247949b18163031a065c0c982cd237e093c1798137241a52c4241850f0cc610b438042f3a4324d8c0cb91bf05024884174c5e702010b8e36586990dd10b862938f02845f3b2c2398ef6836301e45098a1b0b6217644308839144208bc9634077836201da16bc45f11990b1629c828104fe3b1214fc30b212e298a14cc2e90ec20bb41714287a71e299a0f6d47f0e1a091a0f0c21f014e0a620dac027248d05461a58a2082834a74a6d882e822b21dca0f82a081e71c248059450818755ac0f99306812707ccab54021804e08c461580931772030c41687d301e60de460081151876) (ReplayFast.packedGroup 6 0x1d47958ebb1e3e00dcb298f21004608640a48fa7182214b45be4087802a0ad407680790572021c339830927ba1fca043c02f02d2017e0f494ba80630ad403c8e150b4a399400a802f01da0ae461b95a51e5219cc03a89e8802b0054075873308be017c2458002802b017c21b8003056201a415a8079057259dc00a81c106ae03c46fb4015802a00c40469677056a01a41c381c7005e1bf402f840701de03ac076807901b22fac50b884d010d023600180690572169404a925f068e1ad427f40879dca4f3c5da90cb03ce3bac1e990a4806359dc1bc808706d60ad403c8a09002a03b4017803100be101c03480d90eea37dc1ab81d5279e38f406482990d42183c354946b1645021e21b800301de03ac358401581da00bc022805f01de03ac03482b5120600541c381c32c92056a02fc267000703bc07582b500f2021c02f81bb043202341ab830d02c2000c21b8e24800704441be82b101de03ac043805f03760864046800301da416415a8e07057209a404683250222183c03482b500f21f3c1b687cb01210236088860f00d20ad403c82b9011a04b4134809d239228d4997809194362ca42ce8090813b04b4017808d02220df403482b501da0ae43e794bc811b04441be80ed1462027202fc2b500f2031c158805f17ba2fac50b813b011a02762038087038e04441be802f01da036437e809c8277031c096c2b102220df407683fc80bf031cb3b811100d20ad403c8d91079e017c09d804c818f04b421b808702220ac403482b906f236440b385cb018d04b6192811106fa0ac403480ed011a13442ca409184524da435d408d856201a415a8079057209a43e7960706da1f2c50d8ad9027a2ca2043c147040e0ad4034838706c203b4017803102220df4077807901b22f4c6569677012258940438ee718d257b41af83570d06171cad5812c810f00bc076811106fa32b45e98147040e00c437e82b500d20e1c07780eb25a21e243a380870d660dcc0de959b02c2361c0f2808c810f03bc034802f01b204b404680ad084a021c73a8204828f00bc37e82b500d20e1c088837d01de03ac076807901b208641b581c32cee051c5e98cad025a140c5f741479dca0d7c1ab8677064504b6203843909ae5372088c079056a05741ab811101da0b4c3289677063605840d7812d26721c0c0a3811705620ae4af68269092206c44348229163e5afc56e41af877201e415a815d06ae04b41698651028e044415880ef01d606bc18d8b8500d20ad415c87ce863703bc0758069056a0c6a1dcc12d1a310c6e10c845f298a0c8a0d7cf8d02c21a9c1b5821882bb01e415a812d02b9051e19286991c2904b615882b500f20ae42bf812d028e0c9450b87750ca241f20a3c12d05620ad40a38f8d1e5e01320a3c12d057215fc15882b500f201341ab867b1ff504b615c8095022203bc075863f0e7e0dac10c81610e6104460a382b101de03ac15a807905720444026815d142e0b1c04a8700822300bc09680a10222051a0aec6991c2a0132088c0ed005e011407580ef02220ac403482b500f20d5c0ae83870d4e1c9438090bf0a2a3e220aec079056a0d5c07780eb00d20de444993be825b0ad403c82b90742250433085b102ba25b40968a5a828f00bc901814705720e844a085b100f20ad433080692726176c43187e1101e05764a082b907420ad403c8c2b148e4e0458e4147805e480c096c079056a198415c83a10ada570a034c12d1cca0ac403c8069070a02140968689005e1b440a38887083a13343398a9920bd051e034812d0cee051c15c81ae825b0ad403c812d1c2a0e140ae4169805e21020aec2b500f2147c1e6412d80d218c4319812d03f601e41c282b502d2026c50b86fb02ba15343ba412d80d218c438c8079070a0ad407580ef06fa04b418086ad0e7e05a450b928d22e105a61dc87cb079904b63288675142e0132034c07900d20ad470a812d0d9201e40348325056a03d46b38a16825b1c640348325056a01e415c93150d2e125c50b80898a822fac01282c880d30ad4017807900d204b421b8385010a0dec28f8f2f05a6194404487cb02d23b448349045081e3db2044c37b00f2021421b82b50d3a1f2c0b480891da20c6a096c439070a101c03482b500f202143e58ed1025a2c742448a46825b0ad40348439070a03b403c851f05a61c6438b87cb05724cc43898f2f0ca202141bd802f089e1a7409683472cc6546cab68b0b15ce29dc8268a1a889f1c6472f841d2ca223bc050858f089d147e3e585a68a17480c348914482d30ad403c82b90ce608443e58e2b182641545fd406980f20e141e682b505a61c641c2807902d21c5c0348a0f149612f451c4069856a0e14169837b00f205a41e080850e321c5c03482b9091209a45918af3167a29fc58787152025122616680ed0d6e00bc06c80751d6a3b8476a80370a464fd4767416980d20ad403c838514120ae46088c6302d22cba18dc02f19bd01a61c282b500f20f3416987190782021415a82d31e5e19441668407005e03ac0778cdf0b1e0c6c10c8149061a122400f85eb081e3d840344489856a01e415c8bb914721d9c5e64409ac52086218dc31b1ee10f36042800f078314bc4be43b9870a169a1b6c2b500f20ae45918a21169e1b2c134430998c61f2c60942338cca1ba20f2c02f1f79074eae085d682d3)) (q (ReplayFast.packedGroup 6 0x322084cebf03020ae40408231004e18e414c902305b204242879588820b02c403e804d0572020493d8ebf004e002421a8ebf0462009c15c801906f20e142cf81b5083a24ec5d284050a260b6c14c85910c6d01f675f802700fa04140048cd301b1041675f804d01b2132c03e8027070a0adc15c8081001210d4598846508d2124c235850f263a271c980876d0b32456203ecebf004e018c026838506f20adc0c082b90102183ca4380d91a7e18e424980fb056610d40808e47099601f206ccbc70f960adc5d940b18572020475f84390b7a49ec05f8231004e0de415b80190162167c9698e4d053217a426240b1809e071c0ec85cd232a3eac8db80b1227101f606c81050f9601f44e589db13ae1d144d74105804204144e99248820b56d411580e528d254bc3a586d9084631da06cc0d900420cbc5fc89cd0d8a2fca06cc07d01b24cbc4e589db0e8a275a06cc9ab065e26ba03ec22d09de20dc3a892a501ca02ec03e40c99d7e45b421a85970926198a05fc5e7282e10e475f8111021a06040c980bf09a603241fc865281930ae438e904b021a044405f84d309b61aac2c880c9060102fe75f810d02221c7421c83850b0e18ec21480bf0d2a032629a9420817f10e415c8ebf021a04441c28587020a18ec06a8429031a0de405f84cd0926412c2c8869f0c12183c15c80811a7e0c641268ea1038e17340b58777234645fc06c82770191044608680bf1d7e1334249818d0e3a0ae482580810e8623bca5787831b2102fe05f810da2da165a05fcebf0872063424983ed0cbe173436b8841020a3dfc9818281017e14dc3a4410199a653dc8d340ff933a4cbc4d040f5938e4f6c1058c2103422ee2078c6a3077d0376487823681a7009c2d040bf8a421cba048c079030e062406e407981220d5406991cb00f24774220409181a6027403c8443082a02440138eb301ba124c710948b031a14244f68541097e10ec05f80f081bb3acc02186268123024406e84930bee01e404e84410856034c221841503324c340ff8601021a3b9426080f50d021644363862a81eb0a642a080f195e229cc5798aef15da4dac57c40d381a6009c021924081d7425c36940d3857a027403c80d301d64c4c0788519064a0d54426873706f2396490083a10b7e4cbc68992c7171a4ffc5ef40f1a6263a0a075c079088203ac1aa835323b903ae06e849301d60662071c0e3001d03ae0a983cf0a1e17ea06ec49326521414a5740d380f2110406980d5041e19ac8a98198813b027406e841b01d6060c33e854301df10b421c40eb81ba4e6404e8079003203bc075841b0e3a0ef4009831c81df19dc341853309be0fbc0b38d910a2d03b629582e081d7106c76e40dd80f2106c82540d98b1211ec949831105ca0a3a064cf8f222602ac876409d883610f2048c19f29260ffa046cab51776300c5f294291879021e24a804c80db000c2ae94c1253d008e90190b7049e2cc41d1808700da0234048900100460274063c003057502760d1854b216e48a43c0878d24060a6c4b48ed900963584130850b113102461d1830b1c5e0d5c84b958b0d1e19f40ca8183055619aa046c4f70bd501b6173806c810f42dc1278b31010748ac80083250b9a008c85b81a30a96020c914865f239e142a041c3a3064a59f437483a306b20bdc1af861f059a04a4095806d0d5e0c2c8008163240625a476c8325216e068c55292292bb61e0406e878d1eee56dc1cc802114ed01b616682e5216d01860178023221201b4034828323aa179c03680690506475405080610d1a1b3a030c26f00c22e6c91792b717ba01b4034828323aa480c05083010c1212b4041969706a613540129318810724ac158852880d35364799402f804625a417491d522124adc917892b0c4a15bc4e3402384a6020c13a8069004600bc799808705d25832043c275005e3ccc13b91d52d1603b4660920301424d5424680811f6a107c224808d238100be13b827512d24eac79a402380d2094c598804d19a61db4011802f204e17842f28081010d023621892870ae205ec98e4069810609dc13a825300d202348ea896901fe0a1a046d3ab0bce0404a6c4083811a01b44b4808304fa02449d590bc812301b44b4808304fa094c04893ab050d02460368969010609f423993ab1fe5023699e800e810f1d0c2a28485072d01b61fa90b880d3008c3b694230b4a056415c871d2472020448585e10e85008e3b6802300da0404034808304e63bf42398ecc810708bc776406980da01a462d406d84fe09e493a4069845e00c61398f0680471db4a118031012a003c026802f0046020c0408466806315fc3b6402f801e03b4011d02708e64fea00ac2c7092d000e03c82b500460d5c03480030572070415880ef01d6005424b8f8d0856043a00ac0150871008e01882b500f2008c50b80ef01d6096c1588091005e03d49b38859010e0dc4262402f805e01e415a8015004628d404688870062285c32880ef01d6096c158806909b60de40364091805e01e415a8015004628d404688870062285c32880030d16002c24b408d802a0fb2043c00300f20ad40118a1701de03ac2044023806200540018069005e021c3458679068e0c040118169096252ea011c0150006021c21c841f068e00c433c868b056203bc07582b5005e03b403c82b901b236dc33983090fe6) (q (ReplayFast.packedGroup 6 0x3be0108073045624dc12980c726160e5a06bc2cb073a1f7442b8c9105721d649af8af700e608ac5c884f118e902860408007064a58ac05084d701ae235c64a8c4d045e4d7c52d807328d22e6406cc5a9126e02d42bb40d789ae1f2c91f8c490382590c03988ed16f2308c9858253051a5abc3cc40a18102001c192856f0f96028462584e1036102863e5962b0142518411688352b5e03d2050d54d062102061c2832506f2533cb3e91c30d46570c3118e190f6e0082003c02f0072001c0ec82310ff203bc49040458ade56da017c435005e009c022834b2d2e47f2022c0070072133c26585e90bc6076406d84950ff2196c1808379259e5622017c231000e07641c491530882234c0cb8039004e0e8c1928385008a035405084cb0c7203a40408fbd005e1332050c007008a0e14a0340819f7a581a022c231000e07641c4844111a60acc06b4039800e0764118803911a60f44159842d07e900e6003809d0072132c21c842d0e4a0fb424640398bce001c1c2802706f2027401c86890696178c022848d0eb60fdc1cc4039800e07641188353070a009c1d18379056617d438e8377013a0c94268843500724e9c25f849321d611940418bf71a1900e6003838509a210d40ec87250bde47f2003c2b3004e08c4b508039000e0e94187860b00d717a42174007800e22b401c40078072001c2f385bd06a6009c1d189690462078c2e681c717ba1c84402843500d6012444392271c0e3a843f64039804e0e8c003823103c606dc0da96a10ff21c7433e86890926139c01c84350e56165a01cc231036a1c741c28a3e800f11fc09a83830bce009c11881e301b21c74159847f036a0d4c1c2881108f60e8c19281c70bc6043c01c80070eb60062003c00702ce028201cd2251c99001e2c180390e3a001c327858f110e3a842e6852101022c04b0385f901563a1a003c0070db9043e1928435083a24ec30280a11ac903662f481b5004e5a8411883a306b20e0c15986a7070a0c9431c864101b224ac2f1810e8b2f01249914383804e0e0a2c3c027033d00f6214803c8a27151c65644c38a26288201ecd13007a130a2bdc3a9015115c61d4854c8acb4c4485b455983120e9c0ed823a8a9b0a9c386410b8216465a2a2c23b0431150e4ae824f1fdd14e638f86ee89bf04bc1c592c709be05d452345358bfe27b2297c3c1265e3b42296c7ab15e506560ca8078872309a41c882e714fe29ec53b962b27050e461c882e116364ddc5914391a70a4eec3ef8b39278209f20b7c391017605ba295d6c1211114a6a43841c80ef0d0c2b58fd50dc643d2003cb010a4201dc003840f05ca4112290cf9f1eda0b947c1451f854e031a01ec22b03cd00b62e1803d005903fe28692148007000c07f4519800624d206ec00301b9088600182208a2f000c33f45158006190a289c0030af5142e00185ba89ff000c2df44f78006313a26fc0032491135e00187c4827f000c09f4019803218ba03fc00300fd134e00194028987000c2ac44bf800654fa258c0030a5112be0018a648407006410141a9803206a223ec00308f912b600189b68923000c7e8448d80321eb2097c003025d122600191f2890b000c4b8447b80061eca0eec01903b911a6001878e88cf000caae445d8006448a22bc00322b1113e00c86f28887006479f4441800649ea10ac019042910ee0018a3a886f000c66c44318006257a214c0032c9d108e0018c6a88130064b2c4405803259aa1e8c00307a10ffe001950687eb000cac643bf803217021dec003213d0ee60018eac872700641c94399803248d206bc00301ad0e5e00184408477000c11d4371800626021b6c00313590dae00188ae868f000c4554323800626e218dc00313910c4600189ba861b000c4e1430980062652173c00313050b86001899c85b7000c4e742d98006266a16ac00313090b4e00189a88593000c4da42bb800626c215cc00313f90ad600189d88563000c4fd42ab80062782147c00313d509fe00189c484fb000c4d04279800625ca133c00312e9098600189b284b7000c4c3424d800625fa11bc003134d08be0018a028453000c4c442058006264a0f3c003131d07960018a0083ab000c4bc41d38006277a0e0c00313c506f600189d48373000c4ff41b1800627920d7c0031381068600189dc8033000c00c4183a1660a0c8de417ba14a0bc48cd416ba5e61172012c2c906fa0092018cee506fa05ac79680311ded05aeafc865482d3106c095400b8c9e002a0aec71d0b2e4ba4159845680fb01f438d415b858e12520a9d23109864aa20a3c33b067e1ba209ecab31772307c05e93f882773ecc9d9412d82aa019c2da40e78472124c32780e68257000c221411189aa3c02086cd29093d042e52f90ae80db14943ff885500d9042611581d2820b120c3c88497095e05f2064c10b10b902062e68565217501f606480be80cf3afc11882b900fa101c082806703720e24b4f83ed1081019e084807d080e10e42de80bf057202040828ebf004e00242f485e7098a52ec473806725a60a62084c07d080e10e415c9117020a2104214927b2976331c75f85e909d20554392407d80fa041675f8231004e02c408282b7119605549468ed6820b0de415c80811d7e0b5416d81550f8e143c02a948c8163043405f407d8162013403e8105099e10d4084810d8bce) (ReplayFast.packedGroup 6 0x1a4433e8493032e0d4c0c7816b00d2012421a907680d31c6403486c90d3a16f41f2406981961c640758ca8804b032c0348089092600942a0809d00fa02240658069004a150404e87190d2a192c97080bd002205ac249838502ee073c193857326a1073e0b58173017a00440bb8129265e2fd438a91df03560dec5ed40258bce00920bbd32f09fd00961cb8025027b4c2c063408980d2032c38c80890bce353a09cc0730a2d04360658540811301a405e80cb02e6004424b853b021a1554044869d0b5204e43e18a6c827302f4997801081130e1404280cb011214bc50b800e80d301a409c80cb0e321a5c32586510d325154369861d070a021409e81758bce04aa09cc06301961c6434b838502e901a6065871900d21a5c34c85e7070a04e45e78175833e48c49a8413981961c64a2a86d300d2027434b864b0ca21a6430e871708c60e1401e85e702720e8427f92c7258220c46148bb317be1f241bd943b17f904e6065920302f204e2034c0cb0e321a5c32586510d32179ca2a86d30c3a02f41c2808500d204f638b84630c1a0cc420d920280d302143398bcf294601a45068a470662097c1d040bd817a04f4038838502c60f040429364829b05340f140bd827a01c41c283ff02e605ac05e833d2c224bf20a2c5e701961c647988698827b01c41c2816301961adc997813d02ea551c0a281210bb21c4c9b18f4d1db63b0405380a50f3a3ccc03d8f18828b05d4aa3932f027a01c40b180cb0cbe1adc9b18f4d1e9e148c27d886d10ce1e2c94b8177072e05149448eee82ef1adc2e68ec1014e168a0bad32f0d6e205c997813d02c60e1453b83410d7201343898357042a2ad209ec0bd0022058c0b98385007a05ac0658719039e179c09e83251a9d04f60ba84ee817b0044038816302e60e140b58b23239214449fc813d0eca02ec3cb8b752616094c146856d0566310a008c16b02e605dc5258c2b0252124c61a8945070a00f4065871906f630040d5876b18761c5c608821d0766029c3b78771212a20644008439017202f405b8477082610440a2844b0b1200420bbc173070a00f40b5817706f6291c5fe84ef2b5220c405387c9036630a4352830282ef05cc1c2803d02d613bc41992af2ae20dec0bb41cfaa8e04842ec8713074105de065871917fa04a42c0817717fe029c38b8bfa8367032c38c8717099905ce1c2803d0d6e0dec0b981b304522a9c0e78ab5268e29dc41b88570ea220d43f780730ada579407083db0b66149420780371e960da20e7c173070a06cc114803d05662a2c05d8a7700e62dda0d9d32f02e70e1401e816b1566079c0b9838502d606cc3de87d7039e0e6a0d9c38502d606cc0e7c33b14fd06ce1c2849315920dec554816b01961c641cd95870fae2a8c3e4865123960d4c15e91db0fee179c5658717025505ce5078071067a0e6c3ed8763078205ca0b5c385039e2a6c1bd8bab03562bcc1c0830d00e6032c38c816b17961c5c9ac8e2a82d7073c579837b17560e045dc830d070a2a6c01e80cb0d4a07ec9d4816b0d9206cc74a8efb179a1d442f387dd11ee15020d9cbb9061a2f14100904f26be15b438a81091b7606ccac942018196179c2a08435064a15d471541fb861a01cc414882d0ea21f843f1938516be0acc5e6416b839e2bcc1c0830d17720e1454d816b0fa21f243a988c90fae3bec7159385178a10d45e6416b86f6073c5d5955b088a032cb288385153606ac579838117720c3401e87190fee0af40fd8bc51d2a3bec9618bcd0e9a1d4471585e7255e1f7420d82b3039a0e6c2978bc7022e0c948e5816b2b1d07ee5798bb9061a22a45af80bb26be42545e680a7086a38aa0e7c381070a00f41bd80cb0e321adc0fd932f06222e9c27781ab2b5220c441980a7104a4abc71581cd0e2e14bc249959c835f00f434f86ab035e06b49e7932f121a0c444848ba700e613bc0e78369106220cc41b80a7013e02943e48825255e1d4448984a9039a039495280f70b1a0fac05c941c83f7205c960825a835f06bc9608bb682bb01cc28a40cb86fa032c1cb84050f06101406586330e321b1c3028301081211441f9812a819718c4319820102ba07ec1a2871925c6032c302848f082a22820aec6330776032e0fd86310c6608041a280cb25c618140ae815883f718c431982010f05032e06587830c6618c41df8201072d032e0658399019618c4319820103f619ac9b14101832201e2065c37d07be1b441c186310c660e1406590a70d9a194404d9301074a0adca43835b1f7253dc080831f2c464f3a1d2c6330c62032c20486d1072e04ac1f9852887330df478a4389a81209a2103c1fd040e08240ce84fd25b50e0e363871907060ce442c87a70d8e0e0c302859100990e0e19c86310c6608041d083bf09fe4cbc23e8e431d0230621bbcbc70c5a0ce615b850a86072ff461483030fee0ce45ef43038cba50ec56042cb8e4a107211ec1550f8d049e093866c845f14fc3c340e786aa039a074c6870a61026604c80e8826f04dc7ad421dab76074a0f1c225151d07661da830080ff00fc03f416d843a05b20dccee9047906de4cc931c830b06140de410f80e20c0a07ac5c9072d03be013892681430e14050800701af0d4c1cb922f261619aa050c081000e0c94050802105960e743ed87dd10ea215c06b856f01de0c3415880770371))))) (q (q (q (ReplayFast.packedGroup 6 0x2602e800902bf1cec02640e985e2003a02ecf2b1dd603a402e8f1f295a3c9a074cebb02be03a4275817300ba3c7c9cc8f2681d3017478f80431d76057ca4580e902e731a4784840b2589057e75d81731e4e017478f95590f0a4a5c3c487470f02496c0c280350a4e06b422d815f1e4506b602e94ad1e3d061602e8f1f08363c9a0b9c05d1e3e128c793415f883213647904153881a4452074c4b70371017679583b100b901b620f839680bb3c7c0a98f2d00ba01b4237804d1e463c9c24180870c1208d42c8406d80ba3c7c75d8f090b16054c79680e91e52022c29294d7110a17e4941815f07f61f943f385d10396495c94b92730e5a02ec351926a80bb3c7c75d8f090b1600dc29294d700ba49cc52187a324ae1d1c3fe884f29be4a6c10f8de31e4e15740f48f2080bb3c7c75d8f09006e1494a6b81730e82213ca6f929b00ba3c9c3d281e900da3c820b9c1531e5a03a47948ebb1e123c7c29294d702e6100c2b685031dd505ce7848ebb0116495c14b800f02a63cb41b08d5b1e260d8c78f80370a4a535c05d805d07c602aa02ec0bb001e054c7968f091d76022c14b83611ab63c4c1b183650536162c07494d70b9a3bac02e8c69038a12bca1a83e314fd054e75d8f091e3e535c3078f2702a6003c0b99565009a3bac02e81ad02b20a6c06383a906fe1264918962482e7054c7848f1f1d76022c442928302be0fec3f281ab24ae49cc05d83e282a7535c78f94d11dd5017678f94d71d76054c2e6818506fa01742a48f2d00b253440078f09035a0a6c06392f3273e15fc0b982d6835b49cc96287a324ae1fac42789150c46481a0c2cf290ada43ec0c241a7993a06e20c2cc992cc611647904153a9ae3aec78f8eeb1e1200dc292808b253602ac51e94e1109e071c0949257001e49cc14b808524620a6c1b0815304d505de15b812a82eb4a340b0865b02ea182c2358845058d05d632d826f060105ce013829d06ea0abc0a941458a46184c128413b83de0732096cf3b1d8210347a640eb81961a6206fc4470a8e153c34d404f809e056201cc12b037a04ec0088c17182208b401c8211288a20dc3a88b1900e603ac07240398276037c01c843d025a019c9178158827730440de8c151632161409580eb81760acc5b640df8ce606f4608822d030a037c60a8a570275037e33981bd1822004460b8a35021d035e05d81ab034e045205ec911258e1b8c57e408d8eaa1da412581f3289101a6188806900e62b9a034c069177212245dd8e3915cd01a60348435011a2ec2034c069017a04aa034cbb900d212249e38310817b0c4405d82b316b502365dc806909ba0c42034c3110e1e1c244e38011177d00960b7883c802301a41c28019010a00440128325017a032c38c8717011a035c07580df240503ae53092c1148d037e2f3838504761c641cb864909a5035e0658719018a5a8c3bc920314c21f2c523408d819600440468e5108364c52046c0190022009405e9343002e0e14042832501961c64272892b27321bdc3694069825600640088144803300941a98011070a01a40468ab314ee2a84039801901ae2ad42b6925d08022a2c2dc8aac81af0e1406585e7086a0314556880715610066012801100d202341c28a7700e6035c1a980df013a05d400c40df95422a5c0658719262a1b4c07586930d5a05cc15f8aa681af0e1406587190d561c5c5579651042202741d98fbd23b23ccc2558db52085023638c8069070a00f4065808d0d561c5cb28809d01ae2ee45918c2b182201cc09480a701be07bc9ab40d78196009438c8717070a00f4008832501ae01cc27780cb0e321c5c4198837255e1d4447e80e5036638ac0f792cc81af2c74b0380a72a7502360348385007a00941a98011064a032c06b808d15f62b9c5908177163e031472c85550bce11141348bf10dbe09620bbc4ef106a1f041bd95871615023606b8069070a00f401283530022032c039808d17c205dc36481ad018a30cc2778835103e225a0d6c5550bce0d74a008c3c82ef2edc19280cb0e324c543698e5f0d261a7c356844f0aaa2ffc61e865d09f210043e68b73183a1e54044408d80e6035c38c8069070a00f401283530022032c04693150da6397c07586930d3e1ab4227855502e606bc12281ad26ae02940bb8bd912522f941618d7510165af4983836901721b020bbc245014a0afc1608c031aea390438993070dce22f20b9c2e91e3502360128385007a01a406b83530d9205dc1bd81730bce0d742d48911011905ce008817282ef00442aa8173813a0062046c08d0741006606596a30d920e1438c801919de164a06bc71900d20e1401e802506a6004419280cb18762c8c5f181ad00e6035c2aa8e5111b65a8c98a809d26ae029c60884170b26006206bcbb9007a0dec600943b0f9a1f443ca8753051a4a941298255183e4c2c5ba40898dca0a32034c385007a0094192839b0fb61f041a980110196035c2f380c5265e01a40448a9b15922a8cac3837b15510226997839b0fbe1d4c3b985750112581c1598435230d022699780731df603940f792cd178a10d45e14069a65e0e6c3ef8753167a2b0c77d857518da10d42664011804a01a406b8069025602f40088025064a1f2c0b5817301961c6438b84bc80d302f40088385004a01a4504832505661f2c1cd8a21145a1f7c03995a680d3) (ReplayFast.packedGroup 6 0x2cc3a18207098d02ce06584d4814f032c02f86251f72566c9df405f8882016c02785e70bc600fc38e800b083a017c05380b32caa24e2059c8590c0a13a469e40a7a6c6016c2f38fb9009e1c74041c6990d260c940c58f9700c2359202fc0cb1f81016e09a800b0bce106c02782b30b29013e2f385e30e3a00fc02d865900be013c34c92e907de14cc24788a0809f013c01f80a7010638f48e4932f0e122c6c28b84dd05c102c60338172814f016c01f849320ed017e027805b00be178c38e862a80bf0c942f3803f0e3a017c99c9675056643aa02fc325009e002c02d841b007e59f471e8083005e063c02f95c327ae29da027c00b0bce016c20d804f064a0432041c0ef299d01f607580cb1ece063433a829880b71c742f1803f2cc6016c9b1815906ae02fc192801d1bee1bdc11781131f5e02cc04195c2803b0f2c712801d0ded016e01f9663014e179c38e85e3053a02c4331807d0a320f2c8fe83c902be0c9400e805b0c9a013c49f80fd030e2da207ec65f0016101c2e68ca90d122f4c65686351a3e162c89740b18bce178c38e800b0c9e124c72c967506024f7c39b802f0162032ca4786b30da902c6249967501964f3c1c3837309aa4602053c0a7016200fc05390e70016029c2f385e30836043401f871d0c5638da053c325009e00fca6780a701df03bc3e5870b1672288486f827c81df2c8c50d810f05c1029e192804f0bc6533cb3e803f0e3a002c0178353007a115c02f8b23163629dc57d91f1100e13cc5908b1f2386193c39e405f864a013ca67803f0f961c2c1ce8b390fbe202415993bd15bd013e00884568093299c9828286807f10d4005c3ed007e013c0058fbd12d2179c19286db00bd00fe024804f0bce0fb407f800b071e00fc0968283025e0e8c07e80ef030245a496980a683030fb4027800b071e179c07f812f074603f409680ef050606140c082f1279d0616027800b07460974053412f80160e8c1af80fd801603f433e804f07da10e4035812f000e10b406d8049096a221a097c12f009e03f400586890962012400583ed110e3dfc7ef88b705e2337a097c3ed01fa00fc0f1804e81fb002c1d1804f0bce0fb407f800b1f7a0e3c01f812d05060c9422b807101fa001c04e80a7814e3f3207eca210f96145a027c00b009e03f41a983a300720c940c2812f165e10e4917801900e6319ca97930b01762df20c2c00b074600e419287cb051d04be00583a3039503f600583a3064a0712027c04f0ce6002c1928039030a00e4097867300160c940e7404f8746002e01f800b2456013a005c3ed00162104024804d00170fb407e800b0bce1b5a005c3ed01fa221c01f815903b615541428fbd0d0a17dc7ef800b046503f60ed83ed2946012407e828503ce52b48f68fcd081a48420f3d1690d3208ca07ec049294600fc1f680fd0a1a438431082e283b7076c1f6803f03c7012458341db87da00fc09640a788ba000c99780a714fd073e1cd87df0ea61f2cb0992d9051d071601c87cb165e0a3c03981c4827304e40dec2e100ea07520bbc551274502fe95f835e80bf0fb402f8fbd110e1a147ef8f7f110e0adc45b8cdf05e259f202fc05f108100fe22087b9008206f401f80bf24ca210205fc2b7007e06f405f80670f7201040bb81db16460acc2f381ce83b7018c15985e7039e117417084710dd1073e5ee88e682ef4cbc0de80bf028e019c01f89c7008b00f41a4871100061d7453f403f837a1ee401f8177001e018c01a80bf099a11cc15b803909221f2c6328045165d05de0de80bf02ee29ba0dec4390b7a4d8c1d1896900ce1ee400981bd0e3a10b42f3831d22da0c0446980cb117506f61d181bd064a018c0e781c580720a3c0e280bb1139073e1d181bd039741e401c41c598ca1b0c14741bd8f72010483289691f7906e605c80e480cf4d8c00380668367495493841af9c2e38920d6d07500d106163e581f483033dac629906282e7001c069402194960084559415f800e16d20a9c03d036a04ba07ed4ad01f903760ed80dc81f703ec6ad869882634d8c02e40c185360abc6cb829280a3018c02840ad80ba05e40289663006a01747dc8099215a34f452f409987620134669906f234d01b601b8f5480a30ba402e403580ba0ba400bc00900ba4664852857d00a23e9401a806d001e072c00b916105ca4a8c3c087890f0a496c3a392970132463c42080c10aba378c94f4099a0d6465200bc009214a46647d28017232201b400791330b1602647eb836124a102668c891950f46495c3fe878125460b948b095ad1be612840a9401780120174852919900a2071c7d2806d001e44cc8ca81cb006a02642038417231e057c12980ad254605ec17286d122c2005c1b092eb083e598a00bc60327920e1c69f80172a1204c42f640ad81161e043c4925724b61d1c939855d015a16dc271887682bf0ebc2c590a50afa465c11f90fd07aa14f496881c51a3e1e042e885cf24ae210c3bf8fd70be607c204cd363214a071c007919502c6217ca8e919a80db057c02e405180123e94004805d232a01b4028804c80db42942be800f009a429401a913300da10e4095841f00ce3afc15981732a3a058c0c081931f72110404c919b2d4a194c10c848722de0fe44a9406da332101c20b80ab02e617340364173a332463c420855d24ce37020a9c153231d)) (q (ReplayFast.packedGroup 6 0x4a743ed87df0f2a1d4c14580e125464b143c0925b0aba05045e583f11e160ba48a8401b861a02fc02880f700d241d41978ba1053a094c08a8b5f0b5e2f1406a86df0ca20c9400d91cb057a055410181a911ca033402083e9175606941b34127861a02fc034822b0fae2a7a08ac7150b62191443b82850af103de07b80bf061a2bcc1c08bd10e0e0abcb218b5e81ef0c3410f837f1535036635181ab071a036417f82fd03be55ca06cc6a3071a059407b87d305f6519a028c0bf15e615b4186811500a201a40198715045651a406c8a5a80a30e8c0284115824e0c32028c30d03762f1c02881eb00990146028800f03c20bca028c063006a0ec405f811708e6013408a8af31f7215b402891bd29ee45fa0f5c063006a02fc4e385d30ad2063400784732bb221ec3ea83d8822b124c51c83cd06fe04520f0c027009a0c34a0881bb80ba049e0398af2822b01a40b1830d15e64694037813081ef087c0fc40f5855e0b4a02cc20f00b20c8204bd30b005d011e2b780f4805707044a8894d018e128462284d70e2608046268127156e511441888330f924abc4238c2f00560a6c08a8c0509e649bca0c86a303c20b4448993370b16025c939859b0d7a029407b84210f421e7c30a86c118461ed441f8047261636cc29b86be822b00ac6178201189a031c6228127156e511441b88571066211c41a87bb02221c4c1b980690c7251cc15e892d02520c1c17a81070a9a16cc24086e88057080462681c1018e31140938ab7288a20dc42b8833255e20c4959871309ae25444a68b790b6202ec4058e85054251f4015809f0b1606ec1b08115023601a20ddc0c716f216c41008c4d038231140938ab7288a20c4959880b129a2544742802b013e20dc42b871328fa02ec150858b01ae166c151804b28a61f24602829103d5049e01481bb040231340e080c7188a132c617820708420f742608445036a293c09389c6840f31140e080c7185e4d1c41a8819099606ec61183f1274211140da841d093e0ec47e6921121a647b42248474840331140e080c70402084455b93d3040e4e6a108c0c7188a1c4c0348211034a30bc10ac1292665084610080c7188a0704aa8928f040f0f742108c228403311401c8385156e0dec0638713038243fc60241fb8c7251cc90f41f59fe60bbc87140538136372469f83152a120674029838683e315ac4ac41e9a0e6423c29541e7a2060bac80341e58cae411a0f1c2a7054a4c043268b6883b70a6c01941d9844e39b20cec231004e06720e7c2ad0065072e57393bb14e503d63ac8184800f001c07a413d800e04f20aec00702b9065600381948203001c08041c5800e0e220dec0070a3d06ce003839082d3001c0b44091800e024203cc00700f106b60038220831f001c1d04187800e13fa0c2c00704d106060038a10819f001c0674173800e19aa0b5c007095d057e00393d082b3001c2e24151800e48fa09ac007264d02560038094825f001cb15412d800e5052095c0072635044e00383968223001c391410f800e0dc2085c007153903fe0038bac81fb001c63940ef800e0ac2075c00705550376003827e81b7001c55a40c7800e312205fc007179902ce0038c428163001c61e40ad800e2e52054c00703c9029e0038bd480fb001c648406b800e2462033c0071239016e0038a4c809f001c625403f800e2e5a019c007018d00be00384f68053001c095401d80fa1ba428b87cb02a209f2005c24f052a4392003d22b005200cc24f8033000e549c2f485e3005e001c0ac85e71dca0adc9e78033003a002c21a82b3083602c401f8299072a00a484b81d8807f062402184688067001c026800b086a00a415b9566805f179c014802f0dd2019c15b803d00c6002c159803328de1c3c21a803f2aee0b8426e8b1a8067001c02680070066018c01a862900da0ec403382b7005200bc374800b080e5044969967d0532126c598810b076e297c2ad87e5216242cc8448843215100ce031800b080e10d4056402f9f72019c03180070052002c20385cd0bce23a43bb9627282209ec019802f006a14ac1d88a3d0eda4b4c04c402f8bce001c0339627282209ec9b182b7005206b446582ef17d64e946a584b8803b00a400593f727c2143c0098e0c800f00a400e80072ae9007601487f9003a0adc017401d856600a43fc800b086a22b418783a302aa178c2f4806b100a02a400e84bf014e3eba01fcad315d6555c579402f86be2fac24e4029856e016c03381c7009e179c38e85e3007e002c20385cd05660de401780b3017e0d5c91588fb2bda3b9c06d868900522c1405540db83660072014c02901ba489a059c05b00ce013c2f3803f2cc63b92017c05b00ce0e1402785e70e3a002c01785b514563b9202dc03f2cc6016a053c0db0a89020e1f0826c80fb01cc03a81bd0f96093202dc05b009e179c2f1807d1dca17f404186c91e01020e2f385e3009e020c03e805b1dca17f4088871d00161c5cb2a407d8106016c02785e70bc61c749b18fb912d2124c14e874313da01f405387a905ba4efc911407d82d624fc03e40a789aa34f2041c05b009e178c2f3803f0e3a002c06586890b2219d47728957088220742c880cb2ca9016e02785e700b648ac82c405f9cb2558a02dc05b009e179c38e93631f72020c00585e70bc6017c20b8fb926c61c7405393df25d2) (q (ReplayFast.packedGroup 6 0x1fc71c80da80ff00e4010812f045a13d441b875101ca07cc41a876301e200a4265807f036a016c701801880ff00e4010822d1c7203c201cc077004204bc0d88229004203c4075856d00fe00e42ce95c480ff132c0a987f080ef008409780f1085201dc075856d0fe101de2148021025e13d441b875101ca07bc03b8021025e03c42b68021031e085400c4077804204bc21487f0804300ac0c380f1004210a40e980b30022311c38388ed183e590c5ba80d50ada01cc0798039038e006445f862302523004aa2930b18764e241f8837303864ee420d901b256e0f1cb56807706fa023403f906d202e41449758f6e811b2f4c6b58f0f25d63cf203bc3ad027e3d0443f8f10804302cc0e9802101e2058c8e4856d00de02343fa83d8805700ac9b181510b4a04e4497402b82a203c40b180f5003200ac0968343017202cc4a28949004210a4039964311da2dd460f930b04a624143cc87970f2a1d4c43c885b11fa01dc2eb40b9805603d400c80f102a208b41a1820b1c6220d4abc818e80ef0d0c2ed80770dc616ac2d681450cd100ae0a880f500323114078822d018e1c4c47680732c862de4611802b014208c41c28111261648bc0ba901a805700ac61f80c70e2608b44a68ab7263e4c1c6d88bf11aea20cc05c80a50dbe4abc45e811b01a103d60e081d301d616940788019068603d40e08019068603ac0508385036218e40f840f5807a082a079c59d0ba903c6078865f05c206140a88b230cce0064078861f163903c658e818501ee2ca407a8b190b3a03c428b9363076603ca07acb1d164603d40e38407030a03dc594870705c203c450d822511be238c7fb88370ea2145c2ec92f125fe06e40928119016e21aa07ac2e101e2286c07a8b0b14ee06ac58e81230bba1dbc3b887630ea2089450a882681ef03d458580f114361ba417081850e322c8c1c2871314ee06ac9b9803900a22c849f58b1c81eb03d41bd8b2881eb06143838b2305c203c450d85d9003204841bc8a7681e73cdc0b48f5281e31ba4170801116522c8c0788b1f01ea29dc0c2871328c220d440c8e4916362c749b58b2100320b8407984f308f200e45858445066503d6170801116520de400c8b0b1c322c72078c2e1030a03dc59186e91cb21114249815705c203d4008806316520d2c53b80f1163903de40c8835268e2c8a07ac2e10dd20044594822d01ee49fc41a87ef01ea0f5a07bc2e10dd206143899461106a207c2fb829d128503d61d882e100222ca40c2822d1cb211146f1877b16362c8458e83b324fe00e441a83f1103210742658a7701e311e400c40e9849e07d2023c65f008d038608987b1005103766c893ca819b02f4492884c8017002c85880e9237d02fe9858112817b0a6400c40a789e6006204fc407005101ae03588611072043ca99824c80d701ac126810f055e09e4230826680d7093499781d4803300641bb4069a5d20df4a2a40678b3a166c9a38833108e4abc41888251006377470886a12b7a20bc04f92e71b56219492d8e8103ed0066034801900d60dfc1578a8680330a6c019806b00320dfc12d401980ce0064389822d268e4f941bf8a7280d701a41c080a70032019c066880b00d6088c96385b1106e215c40d83d3017e271c034880b00c6088c96388370ea2502c05288570e2651f441892b32596162c045824327ca16c441a8819107a071c05e8117024607240b78149207e035e11c83550331033605f801900d6271c034822300ce4b1c41992af10621f2441a881f038e0c6c19181ab28ca4cdc15e84312396039c25640bf86ea01a205ed33308ee0ebc06b406980324cbc03440a7814e02f415780690032088c03392c7107a1f849608069253a0c6a05ec3810032088c03392c7107a1f8405e40a78032088c03392c7107a1f840538381017b2ef403440a785a62d8c569807300ce006411192c7106e1d441698833255e4eec0348ad300ca23d447888310f92038407280a503de0dd45ac81cd27c6506408e86c080cb01940dc406b8032088c03392c7106e215c03581bf04261b8407a806880d7006403380a700d602f42af861b0ccd029e2ab85ad17e101ae00c822300ce4b1c0538407019a20cc42381c701e201ac0e540bd8032088c03392c7014e101c05e80cd11b2235432f80bf0c2219946ba8bf10b560942066c019107a1f8441b885700ce34e42b591731faa01a433385ad0b56185c308861b019a09441c0891e819b0e0449140bd8032088c03392c7106e215c41a8875017a19bc0df40bd80ce006411180bd0cbe04d2053c019014e01a43e580a70cbe01a483a93ce814f0e0406680dd014e01a206ec7cb003103360538e2b0cbe01a483a801900ce2be430b923a814f071c00c84db0446019c963883710ae0abc0538af90dc22d8a053c65f0c72019c30b81fb0b4a167490e856b15d101ae1ba8ae480cf006406680690702029c035806701ba0dd41bf80ff0c8e042a066d32f003102fe09a866680a3032c38b404582ae067200dc07301c1006607b830d00d200645e18051003600444e383850089006e034830d045602fc00c8bc30dea2f4200cc05101ee472405f8af30ada03dc034830d045602fc38a8be70fba215c2ed80f7061a02fc034810900a203dc0348af320ea0c3405f832f17420a741298115024e16bc5e287c900362a6c039801917a2) (ReplayFast.packedGroup 6 0x484027406f80da00641c08001067a0e140c2806f02422204173406f87020e14036801900020cf428e406d80da28841c08a2500de28140538375143101be1bf806d80024cbc510403780020cec00c4015802a0abc03b806f00da0e9c9b180791d42239c1ea9627006e0eac15780770eee00fc00c837f282209ec19c811f0252066c05582570ada079c8404077a8fe01949b14015855e0cdc67d8065002901be1d188e880cf0dd416c404784fa06141bf8a7f017616c41ba8019160606145a7870704fa087c5888dd3220a0364a1780e7168900fe01f8046809f0134008800e807f019c019800d070201bc5c9803f0e2628bc027807702620d44a9c8b6680ef00cc1c0806f00fe28ba037c06f006628b41bf8a07014e0dd4513406f806601dc037807d00ff0d0400c407d874604c203bc03305760e04164837f06ea0b54053836c80d73fcc80382751dbd019e01983a300ce0df4019823900ca01ac00880bd00ee24941ba884c80ef0dd423d406b80ce0ba40198239255a4b6c006871f00d21bc2033c06700d6003401980470e3e4ba4802962680db14ac0f4828104e643ba035c01900660e041bf80470022003438f8375137e01ac094808304f501ae54a8a891c322a42033c03300cb05540328d09048e1df47dc806702ee15ea033c375047901960088851048e0dfc120404f859201bc517404795be00cc4df8309030a08b4389837f14e213d441992af0032579c1ba8ad6804f150c026402582d257c200ecb47169e2a145848237162e01dc98f8223029e06ac01240118022007404284970916075c2168112803b007401392310552011c2168756808f12541e28112803b00a4089802724625894008810502fa009c0c483c324620dbc00e84d52d220ea41f3401181c2010c089842d00221564081402b81da48a200ec37b0992478200bc0bf00650046013818910f900362d2802b008e013c9b1892f0022013c006802b008e005c02d82af090a130c038827d2af60c22008c04f0056011c032834d003a0042027c02b00ce000402783490f9600ac033800d007a00cc02780010692023c03588a701dd01ae000803d0692023c3ef8753025a011c0398efb0d8624dc05a825326160ab407e8977157d013e0338001001a00f4015804f067e0062027c04f011d019e006802b00ce01ac03e8381030a0064036852c80fb01ac0c28067001a00ac03e82af0c0e2b7a03ec185008e082c333843b05cd01b6105861908762a12035c06b00ce00ac02383a300c600d403685a50052101c85791bb0702006489d8639237a187c30c80c880d716941d182af07f9019e015806b00cd01de1578ae080cf0064015804700ce01dc196807d064a0abc0ad407d830a513c23382af192e2b5203bc325047216949a6885106ea4354426801905be460a033c17900cd01ae1a1801880cf00ac02385a50702006431c80e8801b0dfc006405b80e601d4035401782ba0612008c5a526c624ba006c02b0b4a011c008800d26c60074497400d838e058c01380a123760de47d68cf9001e018c00b90af149200348d49251219500ae374802b0066016c3ac806700ee1ba402d875900fa2fc411185b100fe098203ec6e900b61d641dc82b900e6087c072874f0fde0f6203bc2051526325c5674067805605aa02dc07d015a02a405d8073045a03943a888370702033a015c02b00fa0abc032402b80b600ac15786e920ea0002032d32f0001016e157800109ae08ac15c402b8eb21ba402d82af0055016e38a839f0f965aac3ed82b918ea1e540398088809f061461086e8807304dc77082f11de9008612780e2803717c499f40118002051c00c400180020e1401e8021002203ac11492c706f620cc00c82db255e579c15a4011800200440154001811a00840978001007a00e427a88370ea220c4401802b01e2006c0278ab900ee3104618809314a2016c61c8e592b5a472c740922f2616309202dc83710ae20c44128b610ada16ca00dc00100720084097803d09ea20dc07888571066211c00d80b1185215b42d9806480370234010812f000203c402d803d09ea036c41b87510052101c05c801a80b71a84010812f000200f427a8833108e016c032c92d0031016e000803d004204bc078803909ea023441888252b7a00ac222805b1cb204ac417883710ae1d44613845300e624f403292a51b62029406895e480b700840978001007a13d40468833255e00ac32f805b031e291c39a806723e1016e010812f000200f427a808d106e1d44078809300b604e471c409380de030c04981c4800300a401c802101e2000405881a1045a01fe0398e3880030084000822d00fd0006010812f09da20dc3a88407038e03c4000801b00ff01fc0d84001804204bc27688370ea220c441288350fde03c400080eb009e01cc35092a501ca07bc05b8dbf094e0f641eb8567041a115423686ba8003008409784ed106e215c418882501e215b4af28b710b5e02e41b5834703620004059874124b6567c2ae84a5089a0ad205cc56d16e216ac2d784ed106e215c2d988350fde01cc98383db03de02dc6df93e924ce5402059c5610b36175a01cc0f1007201cc046c021025e03c407581b10ada01fc01e84f516e220cc36f8847003224b415a407f86f20b6c00c8e19056901de097804f03624fc45bd4039804200e4116807701e2)))) (q (q (ReplayFast.packedGroup 6 0xdfc157837500f60194a1b4007800e005e301800300171c9c06593f6800f005c003800b00020c94001873706b20d5c048809d2402020a003c0330536000c0af801701da006400485df0082489c01d82f700363d6400382f1050e3f74893915d00960992003c0070071006e004922702be009c178804900a2061401581950f021ba492b878d0aae00d400d82630059009e004922702be001c0288185005606543c086e924ae1e342ab802704c640249398ff880770d640ca835680733dbc803833525a100d600480391ac244a2016d27321e1009e0048ec91eee3d7a00dc0091d923ddc7ca40178032000c0108043096d001e0048006801f063c26f8186800f01ac1418dc68007001c00183a30066003cac596c500ee050a007c00300170e8c019830b017d000e0038011020e002400183a906ea0abc1bf8d5b193a50dc26280650a1e14240ac8051119a4aa46344003800e000c3c9863f0022045c0db800a800700cc0008007002200640838117057a003c15282a70a9a0c5438186eb08be04cc10d8be70fb61f643ee87bb108e215c00b801b1ace1554001833b009d000e000818527fa16cc00192c1125a2d3a00dc0090022000495a8019022e3a8434c80fb0c1e0d8417a833b24521e0492b801a802f000400c814702221c14043400f80664c2c811400b8032002490b82ed009d001e00b83a3000e38bc04b8112800f005c1d180330016003c84b80070c09003e00b800b0d0e003c004830b06a64164028401b9ad62f4c0518bee802f002c1be8009001e067c5188050801f002c04d95190036002c01d86032792006404d860f0012005c018800f074e0ea42808315062e086402c80151045003e00482c5005a0004019833b05360174007809f050646ec89d858b1486022c039812907f5006e005803b0036005e00586032792005c3018009001a01442fd811301ae04f200bc5f70aa64f2c1548219074e03849698493086d002e00583a3004e006419280350b4a4eac019801705360184029827500b601d41a990970e6e298c8014053801200e476488850fca495c9398ecf05e23c4201ac009256e00d46b58bd3242e103ca68805307a64182029c009242e534476d4035801200d41e9809f00a6297c03582f10091014ea159144806b002404f8f59006a297c024827729a23b3201ad42b1db1009e0058027006901061d18052804f0e8c00c8027050609d401981e5053e010201ac00b006a005e1d183250b4a014400083530142019ca3c801680a706f471788f30bf9010688782f11ffd00d6005801903ca002401681a324521e043c68027256e00d41788fbb221e012c05782f70e6e47441d780f9087e452201ac019256e0794004802d034648a43c080271a660b347ff878d009614f405782f70e6e41044219010804f002476a82f11e71002e004801909d6093c007800b05e205ec7d88027006a4fbc0c185a51f8a016a01ac24907a62cc421991bc8037002400d40238ce2032c4b3401780a2006415e87371cb2008c57f942d1675002600b804100e2006403180351d66062c00484b70a3500d600b807100da005c00c80630012521c127401780e20ca4006805300e2005c3d780350d06032c04087af00e205cc312801702fe064403181e3012e01f201ac053006a006400b892b0f5e189419280190e6e008cae14053801a005c01a82e9011a1a6400c804d05d6022402a88b50e0600f400c82eb05be409201ec00100c6014c1bc803d17ce1f7c3b9875300064cbc072813b14fd023634c916d0a71022603880350fd20ba478a81ce806b003404f82e9006a3f1403840358a96005c75092290f121fac0388197006a124c0658ae280ff0b3c86540358032018c05e824f0016126c01a8b3110b901f601e81b280e3014400bc2e9002e01f4026807d1f72005c0389363031a003c00c82f105ca01fc25c84b32b36026c14e863880ff06347dc803300c6015417c82a5223e18ec03f803500020264041c18f0716061a03fc36f001a1be42c88719254e02f203ec071006d005e00b807126c6003401986252b16234c03bc0d50225005e00b93630322065c0c593130019005e00c801726c6065c0c5892a802f01c41ac80cb0ac6005c038c3a31f7200649b180710aaa09dc1408329001e0bc4172807d00ee141c8834077a6c601f47dc80771b5a4c0203ec2af00c901de9b182af063101c67dc844100324d8c11c80770726109c104834f2b1601f4139807080fb045c0274077803201dc00782f105ca01f48b3837d0d5d01f67dc82e9237a0dd469f40779f7200649b1827305be0bac127837d0752401c81482f90ae207b2038c2df0a360df487b406d82020032033c39b101e06b2028c00d00a206140338b4f0e2601da033c06d00ce01c403f807d00a20614383807714fe020c192835100322c0c0a5837502da374c588875f0f921972041c1850e0e01dc033807d055e01b403f8a7f003204840388131065600fc16380bb029a2d1203bc06700fa01b403b92f080cf01f403f8051046e09f417380a700cd01fe1bf807d830a0004036871500fa115c03881d880fb01b4000833d00310146028802880ef02ec037c2af007d01461c0838500da0064000833d030a1c541de95a30fbe20e4037835f273a1c64028800114fe2d2410b818680df0e04036801900020cf41c2806f14fe) (q (ReplayFast.packedGroup 4 0x120c0124007800e00240028019000632b400981690015004e48794e71c42010c18293510a0a110c1e7400b800632b41c296a103fe002c341853327c236440b38023002607741e7400bad4624ac95b81ce801300141af4007800a0214002800300a2007c7798ecb0ada0602002c00d06a600840b9400380520064002800300120034003801b002e0044138860f006205c49174007801600640028051005615541be80170022001a015c00d0032000c004802b070208e41d480e701be004414c80dd01ad00ae0068033180e124c022802d01c1002e002800a80370024140828300b9002e0af8019001200340058051003e005402e833b0001002e0af80190006002404e80790122043406981fd074e0a6445885350015001600285a527561a1c01783a3000600644958547180e0aa402f964708be00ac0424005805e301c00d83a3080e000c006800500565b140d78161085a109407082cb005b00340138003277d00ae00191cb0041001601596c524e20c14002402b81223964002c0230009009e06580c4804348bc05f401f80b6014200dc02f080e004400286890019001600c829b0746000c00481d11fb203b4806801f05061e6c002872d0b16014404087810d6e495c060401780060a641be807e800f09c4001c017000e006400183a30042) (ReplayFast.packedGroup 3 0x340028069001e05e4003400f81ce1c7c02b400785d2076c00080050fd212ec00680191e2a1a640268013067601540c288b50e2a1bb400d922f276a17bc01e93fd265e04a453f4005800a001c1d1805103b600042aa832508460e6c3ed8795001e094c05f803e80430a6c03240038006144a00fc313007d006e603803e802f000c6564013855a00fa007c0030511002e00190d88013000c2b280bc800f0064003800d0c4a25a49b1922f0f5e05cc0c5813d180e49b472c80270a0a143c39b863d1255001e1d18003000a0c94004800700221a240058497001e120c85b400b800600240038689002200141928497001e))) (q (ReplayFast.packedGroup 2 0x35c11c80dd01990006003800d0032001403492db269a161c0cf8091002e000c026837d2486044c2158917039e00040ed932f003e0cec5a793fd0c46002a003c063001a006400280070022124c0c98079001e0e041bf837500de0ce4010800906fa005402381850e26202c00e8e1905b1003e0ed801a800f) (q (ReplayFast.packedGroup 1 0xc0028019000201449b1801506ea0df404a805b034e13aa001c00100a2001402d803702610006003800d000a000400884930036076c010838106ea) (ReplayFast.packedGroup 0 0x1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33750 : (runProg 6 (evenMask 217) (s33750,get4 s33750 0) p33750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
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
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h46 h84 h86 h88 h90 h94 h99 h100 h104 h106 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u35 := (R u99 Z1765 99)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s33750 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,Z7062,(R u1 Z4 1)⟩,⟨(R u79 Z744 79),Z4901,(R (R Z7833 u44 44) u46 46),(R u79 Z744 79)⟩,⟨(R Z1920 u97 97),(R Z5659 u112 112),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2946 113),Z6438,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3868,(R Z7185 u82 82),(R (R Z190 u84 84) u100 100)⟩,⟨Z985,(R Z5070 u84 84),Z985,Z985⟩,⟨(R (R Z2214 u35 35) u44 44),(R (R Z5847 u106 106) u112 112),(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨Z3109,(R (R Z6676 u44 44) u46 46),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z426 1),Z4366,(R Z7339 u46 46),(R u1 Z426 1)⟩,⟨Z1356,(R Z5241 u84 84),Z1356,Z1356⟩,⟨(R u49 Z2518 49),(R Z6070 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R Z6775 u46 46),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z600,Z4748,(R (R Z7623 u44 44) u46 46),Z600⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5482,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6210 u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3488,(R (R (R Z6912 u44 44) u70 70) u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3721,Z7099,(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R (R Z4933 u84 84) u112 112),(R Z7852 u118 118),(R u15 Z761 15)⟩,⟨(R Z2001 u40 40),Z5729,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2983,Z6484,Z2983,Z2983⟩⟩,⟨⟨Z251,(R Z3982 u84 84),(R (R Z7225 u82 82) u118 118),Z251⟩,⟨(R Z1153 u24 24),Z5116,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2295,(R Z5954 u70 70),Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R Z6700 u46 46),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z471,(R Z4418 u90 90),(R (R Z7393 u46 46) u118 118),Z471⟩,⟨Z1392,(R Z5263 u84 84),Z1392,Z1392⟩,⟨(R u49 Z2545 49),(R Z6098 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3299 127),Z6821,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z616,(R (R Z4780 u84 84) u112 112),(R Z7665 u118 118),Z616⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5517 u90 90) u112 112),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2776 u22 22),(R Z6230 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3522,(R Z6968 u70 70),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,Z7131,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4984 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z5746,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨Z3018,Z6560,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z317 15),(R Z4122 u84 84),(R Z7256 u82 82),(R u15 Z317 15)⟩,⟨Z1238,(R Z5173 u106 106),Z1238,Z1238⟩,⟨Z2343,Z6000,Z2343,Z2343⟩,⟨(R (R Z3202 u30 30) u46 46),(R (R Z6726 u44 44) u70 70),(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4530,(R (R Z7448 u44 44) u85 85),(R (R Z508 u90 90) u106 106)⟩,⟨Z1408,(R (R Z5296 u84 84) u106 106),Z1408,Z1408⟩,⟨(R u49 Z2609 49),Z6138,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3372,Z6862,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z659 79),(R Z4821 u90 90),(R Z7743 u44 44),(R u79 Z659 79)⟩,⟨(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R Z5552 u90 90) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106)⟩,⟨(R u127 Z2846 127),Z6282,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3575,(R Z7013 u70 70),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3831,(R Z7164 u44 44),(R u99 (R u65 Z130 65) 99)⟩,⟨Z938,(R (R Z5038 u106 106) u112 112),Z938,Z938⟩,⟨Z2128,(R Z5807 u112 112),Z2128,Z2128⟩,⟨Z3073,(R Z6622 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4210 u84 84),(R (R Z7290 u82 82) u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨Z1291,(R Z5221 u84 84),Z1291,Z1291⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6030 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),(R Z6746 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4651 u106 106),Z7568,(R u79 Z557 79)⟩,⟨Z1447,(R Z5429 u90 90),Z1447,Z1447⟩,⟨Z2660,(R Z6164 u118 118),Z2660,Z2660⟩,⟨Z3433,(R Z6888 u70 70),Z3433,Z3433⟩⟩,⟨⟨(R u94 Z716 94),Z4856,(R Z7766 u118 118),(R u94 Z716 94)⟩,⟨Z1879,Z5603,Z1879,Z1879⟩,⟨(R u88 Z2892 88),(R (R Z6335 u46 46) u85 85),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3619,(R Z7037 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3686,(R Z7066 u118 118),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),Z4910,(R Z7840 u118 118),(R u79 Z748 79)⟩,⟨Z1930,(R Z5683 u112 112),Z1930,Z1930⟩,⟨(R u113 Z2955 113),Z6454,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R (R Z7190 u82 82) u85 85),(R u1 Z195 1)⟩,⟨(R Z992 u24 24),Z5090,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u99 Z2223 99),(R Z5857 u112 112),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3113,(R (R Z6683 u44 44) u118 118),Z3113,Z3113⟩⟩,⟨⟨(R u65 Z441 65),(R Z4377 u90 90),Z7356,(R u65 Z441 65)⟩,⟨Z1366,(R Z5246 u84 84),Z1366,Z1366⟩,⟨(R u113 Z2527 113),(R (R Z6082 u44 44) u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R Z6781 u85 85),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z604,Z4757,(R Z7629 u46 46),Z604⟩,⟨Z1553,(R Z5491 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2706 49),(R (R Z6215 u44 44) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,(R (R Z6916 u70 70) u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3738,Z7104,Z35⟩,⟨(R u15 Z765 15),Z4957,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2007 104),(R Z5733 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2988,Z6491,Z2988,Z2988⟩⟩,⟨⟨(R Z268 u22 22),Z4002,(R Z7232 u82 82),(R Z268 u22 22)⟩,⟨(R u88 Z1165 88),(R Z5134 u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2319 u46 46),Z5960,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3152 127),Z6706,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z478,Z4427,(R Z7397 u118 118),Z478⟩,⟨Z1396,(R Z5267 u84 84),Z1396,Z1396⟩,⟨(R u49 Z2549 49),(R Z6104 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3319,Z6826,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z620 15),(R Z4799 u90 90),Z7675,(R u15 Z620 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5525 u90 90) u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2806,Z6242,Z2806,Z2806⟩,⟨Z3539,(R (R Z6977 u44 44) u70 70),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,(R Z7135 u118 118),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5006,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2086,Z5750,Z2086,Z2086⟩,⟨(R u63 Z3037 63),Z6566,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4142,(R Z7271 u82 82),(R u79 Z334 79)⟩,⟨Z1254,(R Z5179 u112 112),Z1254,Z1254⟩,⟨Z2382,(R Z6012 u44 44),Z2382,Z2382⟩,⟨(R u94 Z3213 94),(R Z6730 u70 70),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z512,(R Z4539 u112 112),(R Z7452 u85 85),Z512⟩,⟨Z1412,(R (R Z5303 u84 84) u112 112),Z1412,Z1412⟩,⟨(R u113 Z2624 113),Z6148,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3380,(R (R Z6874 u44 44) u46 46),Z3380,Z3380⟩⟩,⟨⟨Z676,(R Z4825 u90 90),Z7747,Z676⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u100 100),(R (R Z5569 u90 90) u106 106),(R (R u99 (R Z1812 u97 97) 99) u100 100),(R (R u99 (R Z1812 u97 97) 99) u100 100)⟩,⟨(R u127 Z2852 127),Z6290,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3589,(R (R Z7025 u70 70) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z149,Z3847,(R (R Z7168 u46 46) u118 118),Z149⟩,⟨Z960,Z5044,Z960,Z960⟩,⟨(R (R Z2134 u97 97) u106 106),Z5814,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3093,Z6627,Z3093,Z3093⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4238 u84 84) u112 112),(R Z7295 u85 85),(R u104 Z386 104)⟩,⟨Z1298,(R (R Z5226 u84 84) u90 90),Z1298,Z1298⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6035 u70 70) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),(R Z6751 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z576,Z4706,(R Z7576 u118 118),Z576⟩,⟨(R Z1471 u30 30),Z5446,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u36 Z2664 36),(R (R Z6174 u82 82) u85 85),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3439,(R Z6895 u70 70),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z728 15),Z4870,Z7805,(R u15 Z728 15)⟩,⟨Z1893,(R Z5618 u106 106),Z1893,Z1893⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6340 u85 85),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3637,(R Z7043 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,(R Z7072 u85 85),(R u1 Z18 1)⟩,⟨(R u79 Z752 79),Z4918,(R (R (R Z7844 u44 44) u46 46) u118 118),(R u79 Z752 79)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5721 u112 112),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z2968,Z6464,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z207 1),Z3880,(R (R (R Z7200 u82 82) u85 85) u118 118),(R u1 Z207 1)⟩,⟨Z1038,(R Z5098 u112 112),Z1038,Z1038⟩,⟨Z2238,(R Z5869 u112 112),Z2238,Z2238⟩,⟨Z3117,(R Z6690 u46 46),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4393 u90 90) u106 106),(R Z7372 u44 44),(R u65 Z450 65)⟩,⟨Z1375,(R (R Z5254 u84 84) u112 112),Z1375,Z1375⟩,⟨(R u113 Z2533 113),(R (R Z6087 u46 46) u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),(R Z6792 u85 85),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z608,Z4765,Z7646,Z608⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5504 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),(R (R Z6220 u46 46) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3505,(R (R Z6927 u44 44) u70 70),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,Z7110,(R u1 Z39 1)⟩,⟨(R u79 Z785 79),(R Z4966 u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u99 Z2015 99),(R Z5737 u106 106),(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2992,Z6546,Z2992,Z2992⟩⟩,⟨⟨(R Z272 u22 22),Z4018,(R (R Z7236 u82 82) u118 118),(R Z272 u22 22)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5142,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2329,Z5968,Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R Z6711 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z482,Z4458,(R Z7422 u85 85),Z482⟩,⟨Z1400,(R Z5282 u84 84),Z1400,Z1400⟩,⟨(R u113 Z2570 113),Z6119,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3323,Z6842,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z633 15),(R Z4809 u112 112),(R (R Z7680 u44 44) u118 118),(R u15 Z633 15)⟩,⟨Z1712,(R Z5534 u90 90),Z1712,Z1712⟩,⟨(R u63 Z2815 63),Z6254,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3555,(R Z6981 u70 70),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,Z7149,(R u65 Z115 65)⟩,⟨(R Z889 u22 22),Z5011,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2095,(R Z5792 u112 112),Z2095,Z2095⟩,⟨(R u127 Z3051 127),Z6608,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4173 u112 112),(R Z7282 u82 82),(R u79 Z343 79)⟩,⟨Z1260,(R Z5189 u112 112),Z1260,Z1260⟩,⟨(R (R Z2395 u106 106) u112 112),Z6018,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u94 Z3222 94),Z6735,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z539 79),Z4547,(R Z7465 u85 85),(R u79 Z539 79)⟩,⟨Z1427,(R Z5310 u84 84),Z1427,Z1427⟩,⟨(R u113 Z2635 113),(R Z6154 u46 46),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,(R Z6878 u46 46),Z3395,Z3395⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z4842 u106 106),Z7758,(R (R Z696 u30 30) u46 46)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R (R Z5583 u90 90) u112 112),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2870,(R Z6302 u85 85),Z2870,Z2870⟩,⟨Z3595,(R (R (R Z7029 u44 44) u70 70) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3858,(R Z7172 u118 118),(R u36 Z159 36)⟩,⟨(R Z967 u84 84),(R Z5058 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2146,(R Z5828 u112 112),Z2146,Z2146⟩,⟨(R Z3097 u44 44),(R Z6658 u46 46),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z406,(R Z4313 u90 90),(R Z7306 u85 85),Z406⟩,⟨Z1308,(R (R Z5230 u84 84) u90 90),Z1308,Z1308⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R Z6042 u70 70) u85 85),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3251 127),(R (R Z6760 u46 46) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4733,(R Z7592 u44 44),(R Z588 u44 44)⟩,⟨Z1492,Z5458,Z1492,Z1492⟩,⟨Z2669,(R Z6186 u82 82),Z2669,Z2669⟩,⟨Z3455,(R (R Z6899 u70 70) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4885 u106 106) u112 112),(R (R Z7810 u44 44) u118 118),(R u15 Z734 15)⟩,⟨Z1899,(R Z5639 u112 112),Z1899,Z1899⟩,⟨(R u49 Z2921 49),Z6411,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3656,(R (R Z7049 u46 46) u82 82),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R (R Z7080 u85 85) u118 118),(R u65 Z22 65)⟩,⟨(R u79 Z757 79),(R Z4925 u84 84),(R (R Z7848 u44 44) u118 118),(R u79 Z757 79)⟩,⟨Z1955,(R Z5725 u106 106),Z1955,Z1955⟩,⟨Z2978,(R Z6476 u44 44),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z233 65),(R Z3907 u84 84),(R Z7219 u82 82),(R u65 Z233 65)⟩,⟨Z1049,(R Z5106 u90 90),Z1049,Z1049⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z5935 u44 44),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3121,(R (R Z6695 u46 46) u118 118),Z3121,Z3121⟩⟩,⟨⟨Z463,(R Z4409 u90 90),Z7387,Z463⟩,⟨Z1383,(R Z5259 u84 84),Z1383,Z1383⟩,⟨Z2541,(R Z6092 u70 70),Z2541,Z2541⟩,⟨(R u127 Z3291 127),(R Z6813 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z612,(R Z4771 u84 84),(R Z7650 u118 118),Z612⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5508,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2761,(R (R Z6225 u82 82) u118 118),Z2761,Z2761⟩,⟨Z3514,(R Z6959 u70 70),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,Z7115,(R u1 Z43 1)⟩,⟨(R u79 Z790 79),(R (R Z4975 u90 90) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),Z5742,(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6554 u46 46),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4054 u84 84),(R (R Z7252 u44 44) u82 82),(R u15 Z305 15)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5147,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2339,Z5982,Z2339,Z2339⟩,⟨Z3182,(R Z6715 u70 70),Z3182,Z3182⟩⟩,⟨⟨Z486,Z4502,(R (R Z7430 u46 46) u85 85),Z486⟩,⟨Z1404,(R (R Z5288 u84 84) u112 112),Z1404,Z1404⟩,⟨(R u49 Z2595 49),Z6130,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3327,Z6847,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z647 79),(R Z4814 u90 90),(R Z7684 u46 46),(R u79 Z647 79)⟩,⟨Z1757,(R (R Z5538 u90 90) u112 112),Z1757,Z1757⟩,⟨(R u127 Z2834 127),Z6272,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3561,(R Z6998 u70 70),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R Z7159 u46 46),(R u65 Z126 65)⟩,⟨Z924,Z5028,Z924,Z924⟩,⟨Z2105,(R Z5799 u106 106),Z2105,Z2105⟩,⟨(R u127 Z3062 127),(R Z6616 u46 46),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,(R (R Z4199 u84 84) u90 90),(R (R Z7286 u44 44) u82 82),Z353⟩,⟨(R Z1285 u90 90),(R Z5211 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2399 u106 106),(R Z6024 u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3234 63),Z6742,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4601,(R (R Z7480 u44 44) u85 85),(R u79 Z550 79)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5419 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u36 Z2653 36),Z6160,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3417,Z6882,Z3417,Z3417⟩⟩,⟨⟨(R u94 Z707 94),(R Z4852 u106 106),(R Z7762 u44 44),(R u94 Z707 94)⟩,⟨(R (R (R u36 (R Z1843 u35 35) 36) u40 40) u44 44),Z5587,(R (R (R u36 (R Z1843 u35 35) 36) u40 40) u44 44),(R (R (R u36 (R Z1843 u35 35) 36) u40 40) u44 44)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6312 u85 85),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3615,(R (R Z7033 u46 46) u70 70),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z172,Z3862,(R Z7178 u82 82),Z172⟩,⟨Z978,(R Z5064 u84 84),Z978,Z978⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5838 u106 106),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3105,(R Z6666 u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z415 1),Z4326,(R Z7330 u118 118),(R u1 Z415 1)⟩,⟨Z1343,(R (R Z5234 u84 84) u90 90),Z1343,Z1343⟩,⟨(R u49 Z2510 49),(R Z6056 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R Z6764 u85 85),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z593,Z4740,Z7606,Z593⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5462,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R Z2695 u84 84),(R Z6196 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3462,(R (R Z6904 u70 70) u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z739 15),(R Z4894 u112 112),(R Z7814 u46 46),(R u15 Z739 15)⟩,⟨Z1911,(R Z5649 u112 112),Z1911,Z1911⟩,⟨(R u49 Z2930 49),(R Z6432 u44 44),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3665,(R Z7053 u85 85),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R Z7063 u44 44),(R u1 Z5 1)⟩,⟨(R u79 Z745 79),Z4903,(R Z7836 u44 44),(R u79 Z745 79)⟩,⟨(R Z1922 u97 97),Z5660,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2947 113),Z6440,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3873,(R (R Z7186 u82 82) u118 118),(R (R Z192 u84 84) u100 100)⟩,⟨Z986,(R Z5071 u84 84),Z986,Z986⟩,⟨(R u99 Z2217 99),(R (R Z5849 u106 106) u112 112),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3110,(R Z6678 u44 44),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z434 65),(R Z4370 u90 90),Z7340,(R u65 Z434 65)⟩,⟨Z1361,(R (R Z5243 u84 84) u112 112),Z1361,Z1361⟩,⟨(R u49 Z2524 49),(R Z6071 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,Z6776,Z3264,Z3264⟩⟩,⟨⟨Z601,(R Z4751 u84 84),(R Z7624 u44 44),Z601⟩,⟨(R u94 Z1542 94),Z5483,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2700,(R Z6211 u82 82),Z2700,Z2700⟩,⟨Z3489,(R (R (R Z6913 u46 46) u70 70) u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,Z7101,(R u65 Z29 65)⟩,⟨(R u15 Z762 15),(R Z4935 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2002 u35 35) u40 40),Z5730,(R (R Z2002 u35 35) u40 40),(R (R Z2002 u35 35) u40 40)⟩,⟨Z2984,(R Z6486 u118 118),Z2984,Z2984⟩⟩,⟨⟨Z256,Z3990,(R Z7226 u82 82),Z256⟩,⟨(R Z1154 u24 24),(R Z5123 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2312,(R Z5955 u70 70),Z2312,Z2312⟩,⟨(R u63 Z3128 63),(R Z6702 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z472,(R Z4419 u90 90),(R Z7394 u46 46),Z472⟩,⟨Z1393,(R (R Z5264 u84 84) u112 112),Z1393,Z1393⟩,⟨(R u49 Z2546 49),(R Z6099 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R Z3316 u112 112),Z6823,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z617,(R Z4781 u84 84),Z7666,Z617⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5518 u90 90),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2777 u22 22),(R Z6231 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3524,(R Z6970 u70 70),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3771,(R Z7132 u44 44),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4989,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),(R Z5747 u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨(R u63 Z3024 63),(R Z6562 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4130,(R (R Z7267 u44 44) u82 82),(R u15 Z320 15)⟩,⟨Z1241,(R (R Z5174 u106 106) u112 112),Z1241,Z1241⟩,⟨Z2344,Z6006,Z2344,Z2344⟩,⟨(R (R Z3203 u30 30) u46 46),(R (R Z6727 u46 46) u70 70),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4534,(R (R Z7449 u46 46) u85 85),(R (R Z509 u90 90) u106 106)⟩,⟨Z1409,(R (R Z5297 u84 84) u106 106),Z1409,Z1409⟩,⟨(R u113 Z2621 113),Z6139,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3373,(R Z6869 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4822 u90 90) u112 112),(R Z7744 u46 46),(R u79 Z660 79)⟩,⟨(R (R Z1763 u97 97) u106 106),(R (R Z5555 u90 90) u112 112),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u127 Z2847 127),Z6284,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3577,(R Z7015 u70 70),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z141,Z3832,(R (R Z7165 u44 44) u118 118),Z141⟩,⟨Z939,(R Z5039 u106 106),Z939,Z939⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z5811 u112 112),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z3082,(R Z6623 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4211 u84 84),(R Z7291 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨Z1292,(R (R Z5222 u84 84) u90 90),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6031 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z6747,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z565,(R Z4661 u106 106),(R Z7573 u44 44),Z565⟩,⟨Z1464,(R Z5430 u90 90),Z1464,Z1464⟩,⟨(R u36 Z2661 36),Z6168,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3434,(R Z6889 u70 70),Z3434,Z3434⟩⟩,⟨⟨(R Z719 u70 70),Z4857,Z7767,(R Z719 u70 70)⟩,⟨Z1885,(R Z5604 u112 112),Z1885,Z1885⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6336 u46 46) u85 85),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3620,(R (R Z7038 u82 82) u85 85),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3688,Z7067,(R u1 Z11 1)⟩,⟨(R u79 Z749 79),Z4912,Z7841,(R u79 Z749 79)⟩,⟨Z1931,(R (R Z5689 u106 106) u112 112),Z1931,Z1931⟩,⟨(R u113 Z2956 113),Z6455,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3877,(R (R Z7192 u82 82) u85 85),(R u1 Z200 1)⟩,⟨(R Z993 u24 24),Z5091,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u99 Z2224 99),(R Z5859 u112 112),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3114,(R Z6686 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z446 65),(R Z4378 u90 90),(R Z7357 u44 44),(R u65 Z446 65)⟩,⟨Z1369,(R Z5247 u84 84),Z1369,Z1369⟩,⟨(R u113 Z2529 113),(R (R Z6083 u44 44) u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R Z6785 u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z605,Z4759,Z7631,Z605⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5493 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2707 49),(R (R Z6216 u44 44) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,(R Z6919 u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R Z7105 u118 118),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),(R Z4959 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u99 Z2009 99) 104),(R (R Z5734 u106 106) u112 112),(R u104 (R u99 Z2009 99) 104),(R u104 (R u99 Z2009 99) 104)⟩,⟨Z2989,Z6492,Z2989,Z2989⟩⟩,⟨⟨Z269,Z4005,(R (R Z7233 u44 44) u82 82),Z269⟩,⟨Z1174,Z5139,Z1174,Z1174⟩,⟨Z2326,(R Z5962 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z6707,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z479,(R Z4442 u106 106),(R Z7411 u85 85),Z479⟩,⟨Z1397,(R (R Z5278 u84 84) u106 106),Z1397,Z1397⟩,⟨(R u49 Z2550 49),Z6106,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,(R Z6827 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z621 15),Z4800,Z7677,(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5528 u90 90) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2808 63),Z6244,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3540,(R (R Z6978 u46 46) u70 70),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,Z7136,(R u1 Z91 1)⟩,⟨(R Z885 u22 22),(R Z5008 u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2087,Z5751,Z2087,Z2087⟩,⟨(R u127 Z3045 127),Z6567,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4146,(R (R Z7278 u44 44) u82 82),(R u79 Z335 79)⟩,⟨Z1256,(R Z5183 u112 112),Z1256,Z1256⟩,⟨Z2383,(R Z6014 u46 46),Z2383,Z2383⟩,⟨Z3215,(R Z6731 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z518 15),Z4542,(R Z7462 u85 85),(R u15 Z518 15)⟩,⟨Z1413,(R (R Z5307 u84 84) u112 112),Z1413,Z1413⟩,⟨(R u113 (R u99 Z2632 99) 113),(R Z6150 u44 44),(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,⟨Z3392,(R Z6875 u44 44),Z3392,Z3392⟩⟩,⟨⟨Z682,Z4827,(R Z7754 u44 44),Z682⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u100 100),(R (R Z5577 u90 90) u112 112),(R (R u99 (R Z1813 u97 97) 99) u100 100),(R (R u99 (R Z1813 u97 97) 99) u100 100)⟩,⟨Z2855,Z6291,Z2855,Z2855⟩,⟨Z3591,(R Z7026 u70 70),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3848,(R Z7169 u46 46),(R u36 Z150 36)⟩,⟨(R Z964 u84 84),(R Z5047 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2135 u97 97),(R Z5817 u106 106),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3094 u44 44),Z6628,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4242 u84 84),(R Z7297 u85 85),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1302,(R (R Z5227 u84 84) u90 90),Z1302,Z1302⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6036 u70 70) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),(R Z6752 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z579,(R Z4710 u112 112),Z7577,Z579⟩,⟨(R u94 Z1479 94),(R Z5447 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2665,(R (R Z6176 u82 82) u85 85),Z2665,Z2665⟩,⟨Z3451,(R (R Z6896 u44 44) u70 70),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z730 15),(R Z4872 u112 112),Z7807,(R u15 Z730 15)⟩,⟨Z1894,Z5623,Z1894,Z1894⟩,⟨Z2912,Z6402,Z2912,Z2912⟩,⟨Z3639,(R Z7045 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R Z7074 u85 85),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R Z4922 u84 84),(R (R Z7845 u44 44) u46 46),(R u79 Z753 79)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5722,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z2969,Z6470,Z2969,Z2969⟩⟩,⟨⟨(R u1 Z211 1),Z3881,(R (R Z7201 u82 82) u85 85),(R u1 Z211 1)⟩,⟨(R Z1045 u22 22),Z5100,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2278,(R Z5870 u112 112),Z2278,Z2278⟩,⟨Z3118,(R Z6691 u46 46),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4394 u90 90) u106 106),(R Z7375 u118 118),(R u65 Z452 65)⟩,⟨Z1376,(R Z5255 u84 84),Z1376,Z1376⟩,⟨(R u113 Z2534 113),(R (R Z6088 u46 46) u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),Z6806,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z609,Z4766,(R Z7647 u44 44),Z609⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5505 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6222 u82 82),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3506,(R Z6929 u70 70),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,Z7112,(R u1 Z40 1)⟩,⟨(R u79 Z786 79),(R Z4968 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2019,Z5738,Z2019,Z2019⟩,⟨Z3002,Z6547,Z3002,Z3002⟩⟩,⟨⟨(R Z273 u22 22),Z4030,(R Z7237 u82 82),(R Z273 u22 22)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5144 u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2330,(R Z5970 u85 85),Z2330,Z2330⟩,⟨(R u127 Z3166 127),(R Z6712 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z483,Z4466,(R Z7424 u85 85),Z483⟩,⟨Z1401,(R Z5283 u84 84),Z1401,Z1401⟩,⟨(R u113 Z2575 113),Z6120,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3324,(R Z6843 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z634 15),Z4811,(R Z7681 u44 44),(R u15 Z634 15)⟩,⟨(R u36 Z1723 36),(R (R Z5535 u90 90) u106 106),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u63 Z2821 63),Z6256,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3557,(R Z6995 u70 70),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R Z7150 u118 118),(R u65 Z116 65)⟩,⟨Z917,(R Z5025 u112 112),Z917,Z917⟩,⟨Z2096,(R Z5796 u106 106),Z2096,Z2096⟩,⟨(R u127 Z3056 127),(R Z6611 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4178,(R (R (R Z7283 u44 44) u46 46) u82 82),(R u79 Z344 79)⟩,⟨Z1261,(R (R Z5208 u84 84) u90 90),Z1261,Z1261⟩,⟨(R (R Z2396 u106 106) u112 112),Z6020,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R Z3224 u118 118),Z6736,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z543 79),Z4550,(R (R Z7466 u85 85) u118 118),(R u79 Z543 79)⟩,⟨Z1430,(R Z5311 u84 84),Z1430,Z1430⟩,⟨(R u113 (R u99 Z2636 99) 113),(R Z6155 u46 46),(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,⟨Z3397,(R (R Z6879 u46 46) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R Z4845 u112 112),(R (R Z7759 u44 44) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R u36 Z1834 36),(R Z5584 u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2880 u40 40),(R Z6304 u85 85),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3596,(R (R Z7030 u44 44) u70 70),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3859,(R (R Z7173 u82 82) u85 85),(R u36 Z160 36)⟩,⟨Z972,(R (R Z5059 u84 84) u90 90),Z972,Z972⟩,⟨Z2156,(R Z5832 u112 112),Z2156,Z2156⟩,⟨Z3099,(R Z6659 u46 46),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z408 1),(R Z4314 u90 90),Z7320,(R u1 Z408 1)⟩,⟨(R Z1310 u30 30),(R (R (R Z5231 u84 84) u90 90) u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6050 u70 70),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3252 127),(R Z6761 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4734 u84 84),(R Z7593 u46 46),(R Z589 u44 44)⟩,⟨(R Z1499 u85 85),Z5459,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2678,(R Z6188 u82 82),Z2678,Z2678⟩,⟨Z3456,(R Z6900 u70 70),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z735 15),(R Z4886 u106 106),(R Z7811 u44 44),(R u15 Z735 15)⟩,⟨Z1900,(R Z5643 u112 112),Z1900,Z1900⟩,⟨(R u49 Z2926 49),Z6412,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3658,(R Z7050 u82 82),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R Z7081 u85 85),(R u65 Z24 65)⟩,⟨Z758,(R Z4926 u84 84),(R (R Z7849 u46 46) u118 118),Z758⟩,⟨(R u104 Z1961 104),Z5726,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2979,(R Z6477 u46 46),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z238 65),(R Z3919 u90 90),(R (R Z7222 u44 44) u82 82),(R u65 Z238 65)⟩,⟨Z1129,(R (R Z5111 u90 90) u112 112),Z1129,Z1129⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z5938 u46 46),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3122,(R (R Z6696 u46 46) u118 118),Z3122,Z3122⟩⟩,⟨⟨Z465,(R Z4410 u90 90),(R Z7389 u44 44),Z465⟩,⟨Z1388,(R Z5260 u84 84),Z1388,Z1388⟩,⟨(R u49 Z2542 49),(R (R Z6094 u70 70) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R Z6814 u46 46),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z613,(R Z4772 u84 84),Z7651,Z613⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5509 u90 90),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2764,(R (R Z6226 u82 82) u118 118),Z2764,Z2764⟩,⟨Z3517,(R Z6961 u70 70),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R Z7116 u118 118),(R u1 Z44 1)⟩,⟨(R Z810 u112 112),(R Z4976 u90 90),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),(R Z5743 u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6555 u46 46),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4066 u90 90),(R (R Z7253 u46 46) u82 82),(R u15 Z308 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5161 u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2340,Z5992,Z2340,Z2340⟩,⟨(R Z3198 u46 46),(R Z6719 u70 70),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z496,Z4522,(R Z7431 u85 85),Z496⟩,⟨Z1405,(R (R Z5292 u84 84) u106 106),Z1405,Z1405⟩,⟨(R u49 Z2596 49),Z6131,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3328,(R Z6858 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z648 79),(R Z4815 u90 90),(R Z7685 u118 118),(R u79 Z648 79)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u106 106),(R Z5539 u90 90),(R (R (R Z1759 u97 97) u100 100) u106 106),(R (R (R Z1759 u97 97) u100 100) u106 106)⟩,⟨(R u127 Z2837 127),(R Z6274 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3566,(R Z7000 u70 70),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3828,Z7160,(R u99 (R u65 Z127 65) 99)⟩,⟨Z934,Z5030,Z934,Z934⟩,⟨Z2107,Z5802,Z2107,Z2107⟩,⟨(R u127 Z3063 127),Z6618,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z354,(R Z4202 u84 84),(R (R Z7287 u46 46) u82 82),Z354⟩,⟨(R Z1286 u90 90),(R (R Z5215 u84 84) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6026,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3235 63),(R Z6743 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4606 u112 112),(R (R Z7482 u44 44) u85 85),(R u79 Z551 79)⟩,⟨(R Z1443 u90 90),(R Z5420 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u36 Z2655 36),(R Z6161 u118 118),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3418,(R Z6883 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u94 Z709 94),Z4853,(R Z7763 u46 46),(R u94 Z709 94)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z5594 u112 112),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6318 u85 85),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3616,(R (R Z7034 u70 70) u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z178,Z3863,(R Z7182 u82 82),Z178⟩,⟨Z979,(R Z5065 u84 84),Z979,Z979⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5839 u106 106) u112 112),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3106,(R Z6667 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z420 1),(R Z4342 u106 106),Z7331,(R u1 Z420 1)⟩,⟨Z1344,(R Z5236 u84 84),Z1344,Z1344⟩,⟨(R u49 Z2511 49),(R Z6062 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),Z6767,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z594,Z4742,(R Z7607 u44 44),Z594⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5463,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6202 u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3463,(R (R Z6905 u70 70) u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z741 15),(R Z4898 u112 112),(R Z7815 u118 118),(R u15 Z741 15)⟩,⟨Z1913,Z5654,Z1913,Z1913⟩,⟨(R u49 Z2932 49),(R Z6434 u46 46),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3666,Z7055,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3683,(R Z7064 u46 46),(R u1 Z6 1)⟩,⟨(R u79 Z746 79),(R Z4904 u84 84),(R (R Z7838 u46 46) u118 118),(R u79 Z746 79)⟩,⟨(R Z1923 u97 97),Z5661,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2952 113),(R Z6442 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3874,(R Z7187 u82 82),(R (R Z193 u84 84) u100 100)⟩,⟨Z990,(R Z5072 u84 84),Z990,Z990⟩,⟨Z2218,(R Z5851 u106 106),Z2218,Z2218⟩,⟨Z3111,(R Z6680 u44 44),Z3111,Z3111⟩⟩,⟨⟨(R u65 Z437 65),(R Z4371 u90 90),(R Z7341 u118 118),(R u65 Z437 65)⟩,⟨Z1362,(R Z5244 u84 84),Z1362,Z1362⟩,⟨(R u113 Z2525 113),(R Z6078 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R Z6777 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z602,Z4753,(R Z7626 u44 44),Z602⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5484 u112 112),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2701 49),(R Z6212 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3491,(R (R Z6914 u70 70) u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R Z7102 u44 44),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),(R Z4936 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u99 Z2004 99) 104),Z5731,(R u104 (R u99 Z2004 99) 104),(R u104 (R u99 Z2004 99) 104)⟩,⟨Z2986,(R Z6488 u118 118),Z2986,Z2986⟩⟩,⟨⟨Z258,(R Z3994 u90 90),(R Z7228 u82 82),Z258⟩,⟨(R u88 Z1161 88),Z5125,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2316 u46 46),(R Z5956 u70 70),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3140 63),(R Z6703 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z474,Z4422,(R Z7395 u118 118),Z474⟩,⟨Z1394,(R Z5265 u84 84),Z1394,Z1394⟩,⟨(R u49 Z2547 49),(R Z6102 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,(R Z6824 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z618,(R Z4782 u84 84),(R Z7673 u44 44),Z618⟩,⟨(R u94 Z1645 94),(R Z5519 u90 90),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2778 u22 22),(R Z6232 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3525,(R Z6972 u70 70),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3773,(R Z7133 u46 46),(R (R Z87 u70 70) u82 82)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5003,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2083,(R Z5748 u112 112),Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R Z6563 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4134 u90 90),(R (R Z7268 u46 46) u82 82),(R u79 Z328 79)⟩,⟨Z1242,(R Z5175 u106 106),Z1242,Z1242⟩,⟨Z2345,Z6008,Z2345,Z2345⟩,⟨Z3209,(R Z6728 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4537 u112 112),(R Z7450 u85 85),(R (R Z510 u90 90) u106 106)⟩,⟨Z1410,(R (R Z5299 u84 84) u112 112),Z1410,Z1410⟩,⟨(R u113 Z2622 113),Z6140,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,(R Z6872 u118 118),Z3375,Z3375⟩⟩,⟨⟨Z669,(R Z4823 u90 90),Z7745,Z669⟩,⟨(R u99 Z1808 99),(R (R Z5562 u90 90) u112 112),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u127 Z2849 127),(R Z6286 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3578,(R (R Z7023 u46 46) u70 70),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z147,Z3842,(R Z7166 u44 44),Z147⟩,⟨Z940,(R Z5041 u106 106),Z940,Z940⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z5812 u112 112),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z3086,(R Z6624 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4226 u84 84) u106 106),(R (R Z7292 u82 82) u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1296,(R (R Z5223 u84 84) u90 90),Z1296,Z1296⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6032 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),(R Z6748 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z567,(R Z4663 u106 106),(R Z7574 u46 46),Z567⟩,⟨Z1465,Z5435,Z1465,Z1465⟩,⟨Z2662,(R Z6170 u82 82),Z2662,Z2662⟩,⟨Z3436,(R Z6891 u70 70),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z726 15),Z4858,(R Z7768 u118 118),(R u15 Z726 15)⟩,⟨Z1886,Z5605,Z1886,Z1886⟩,⟨(R u88 Z2903 88),(R Z6338 u85 85),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3632,(R Z7040 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3697,(R Z7069 u85 85),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R Z4914 u106 106),(R Z7842 u118 118),(R u79 Z750 79)⟩,⟨Z1934,(R Z5690 u106 106),Z1934,Z1934⟩,⟨(R u113 Z2958 113),Z6456,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3878,(R (R Z7194 u82 82) u85 85),(R u1 Z201 1)⟩,⟨(R Z995 u24 24),Z5093,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u99 Z2229 99),(R Z5863 u112 112),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3115,(R Z6687 u44 44),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z447 65),(R Z4379 u90 90),Z7359,(R u65 Z447 65)⟩,⟨Z1370,(R (R Z5251 u84 84) u106 106),Z1370,Z1370⟩,⟨(R u113 Z2530 113),(R (R Z6084 u44 44) u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R (R Z6788 u44 44) u85 85),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z606,(R Z4761 u106 106),(R Z7632 u118 118),Z606⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5495 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2719 49),(R (R Z6218 u46 46) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,(R Z6920 u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,Z7106,(R u1 Z37 1)⟩,⟨(R u15 Z767 15),(R Z4962 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u99 Z2010 99) 104),(R Z5735 u106 106),(R u104 (R u99 Z2010 99) 104),(R u104 (R u99 Z2010 99) 104)⟩,⟨Z2990,Z6539,Z2990,Z2990⟩⟩,⟨⟨(R Z270 u22 22),Z4006,(R (R Z7234 u46 46) u82 82),(R Z270 u22 22)⟩,⟨(R Z1181 u85 85),Z5140,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2327,(R Z5964 u82 82),Z2327,Z2327⟩,⟨(R u127 Z3154 127),Z6708,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z480,Z4450,(R Z7415 u85 85),Z480⟩,⟨Z1398,(R Z5279 u84 84),Z1398,Z1398⟩,⟨(R u49 Z2551 49),Z6108,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3321,Z6828,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z622 15),Z4801,(R (R Z7678 u44 44) u46 46),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5529 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2811 63),Z6246,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3542,(R Z6979 u70 70),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,(R Z7147 u44 44),(R u1 Z100 1)⟩,⟨(R Z887 u22 22),Z5009,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2089,Z5752,Z2089,Z2089⟩,⟨(R u127 Z3049 127),Z6568,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4158,(R (R Z7279 u46 46) u82 82),(R u79 Z340 79)⟩,⟨Z1257,(R Z5187 u112 112),Z1257,Z1257⟩,⟨Z2384,(R Z6015 u46 46),Z2384,Z2384⟩,⟨(R u94 Z3216 94),Z6732,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z519 15),Z4545,(R (R Z7463 u44 44) u85 85),(R u15 Z519 15)⟩,⟨Z1414,(R (R Z5308 u84 84) u112 112),Z1414,Z1414⟩,⟨(R u113 Z2633 113),(R Z6151 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,(R (R Z6876 u44 44) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z4834 u112 112),(R Z7755 u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R Z5581 u90 90) u112 112),(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R u99 (R Z1814 u97 97) 99) u100 100)⟩,⟨Z2859,Z6292,Z2859,Z2859⟩,⟨Z3593,(R (R (R Z7027 u44 44) u46 46) u70 70),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3849,(R Z7170 u118 118),(R u36 Z154 36)⟩,⟨(R Z965 u84 84),(R Z5051 u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2144,(R (R Z5819 u106 106) u112 112),Z2144,Z2144⟩,⟨(R Z3095 u44 44),(R Z6654 u44 44),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4246 u84 84),(R Z7299 u85 85),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1303,(R (R (R Z5228 u84 84) u90 90) u106 106),Z1303,Z1303⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z6038 u70 70),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3249 127),(R Z6754 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z586,(R Z4714 u112 112),Z7589,Z586⟩,⟨(R u94 Z1480 94),Z5455,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u36 Z2666 36),(R Z6182 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3452,(R (R Z6897 u46 46) u70 70),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z731 15),Z4877,(R (R Z7808 u44 44) u46 46),(R u15 Z731 15)⟩,⟨Z1896,(R Z5628 u112 112),Z1896,Z1896⟩,⟨(R u49 Z2914 49),Z6404,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3641,(R Z7047 u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R (R Z7077 u44 44) u85 85),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R (R Z4923 u84 84) u90 90),(R (R Z7846 u44 44) u118 118),(R u79 Z754 79)⟩,⟨(R u104 Z1951 104),Z5723,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2971,Z6472,Z2971,Z2971⟩⟩,⟨⟨(R u1 Z212 1),Z3885,(R Z7215 u82 82),(R u1 Z212 1)⟩,⟨(R Z1046 u22 22),Z5101,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z5872,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3119,(R Z6692 u46 46),Z3119,Z3119⟩⟩,⟨⟨Z455,(R Z4398 u90 90),Z7376,Z455⟩,⟨Z1381,(R Z5256 u84 84),Z1381,Z1381⟩,⟨(R u113 Z2538 113),(R Z6090 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),Z6810,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z610,(R Z4769 u84 84),(R Z7648 u46 46),Z610⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5506,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2755,(R Z6223 u82 82),Z2755,Z2755⟩,⟨Z3510,(R Z6931 u70 70),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R Z7113 u44 44),(R u1 Z41 1)⟩,⟨(R u79 Z787 79),(R Z4970 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2059 104),(R Z5739 u112 112),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z3012 u106 106),(R Z6551 u44 44),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z300,(R Z4034 u112 112),(R Z7249 u82 82),Z300⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5145,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2331,(R Z5971 u85 85),Z2331,Z2331⟩,⟨Z3175,(R Z6713 u70 70),Z3175,Z3175⟩⟩,⟨⟨Z484,Z4470,(R Z7426 u85 85),Z484⟩,⟨Z1402,(R Z5284 u84 84),Z1402,Z1402⟩,⟨(R (R Z2593 u82 82) u118 118),Z6122,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3325,Z6845,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z645 79),Z4812,(R Z7682 u46 46),(R u79 Z645 79)⟩,⟨(R u36 Z1726 36),(R Z5536 u90 90),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u63 Z2824 63),Z6264,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3559,(R (R Z6996 u44 44) u70 70),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,Z7151,(R u65 Z117 65)⟩,⟨Z922,Z5026,Z922,Z922⟩,⟨Z2102,(R Z5797 u106 106),Z2102,Z2102⟩,⟨(R u127 Z3057 127),(R Z6614 u46 46),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4197 u84 84) u90 90),(R (R Z7284 u44 44) u82 82),(R u79 Z346 79)⟩,⟨(R Z1282 u90 90),(R Z5209 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6022 u118 118),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3232 63),Z6738,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4593 u106 106),(R Z7467 u85 85),(R u79 Z544 79)⟩,⟨Z1439,(R Z5312 u84 84),Z1439,Z1439⟩,⟨Z2647,(R Z6156 u46 46),Z2647,Z2647⟩,⟨Z3399,(R Z6880 u46 46),Z3399,Z3399⟩⟩,⟨⟨(R u94 Z703 94),Z4850,(R Z7760 u44 44),(R u94 Z703 94)⟩,⟨(R (R (R u36 (R Z1839 u35 35) 36) u40 40) u44 44),(R Z5585 u90 90),(R (R (R u36 (R Z1839 u35 35) 36) u40 40) u44 44),(R (R (R u36 (R Z1839 u35 35) 36) u40 40) u44 44)⟩,⟨(R Z2881 u24 24),(R Z6310 u85 85),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3613,(R (R Z7031 u46 46) u70 70),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3860,(R Z7175 u82 82),(R u36 Z161 36)⟩,⟨Z973,(R Z5060 u84 84),Z973,Z973⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5833 u112 112),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3100,(R Z6660 u46 46),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z411 1),(R Z4315 u90 90),(R Z7328 u46 46),(R u1 Z411 1)⟩,⟨(R Z1311 u30 30),(R (R Z5232 u84 84) u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6054 u70 70),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4736,(R Z7595 u118 118),(R Z590 u44 44)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5460 u112 112),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2684,(R Z6194 u82 82),Z2684,Z2684⟩,⟨Z3458,(R (R Z6901 u70 70) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z737 15),(R Z4888 u106 106),(R Z7812 u46 46),(R u15 Z737 15)⟩,⟨Z1906,(R Z5647 u112 112),Z1906,Z1906⟩,⟨(R u49 Z2927 49),Z6419,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3660,(R (R Z7051 u82 82) u118 118),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,Z7095,(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R Z4928 u84 84),(R Z7850 u46 46),(R u15 Z759 15)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5727,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2980,(R Z6478 u46 46),Z2980,Z2980⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3943,(R (R Z7223 u46 46) u82 82),(R (R Z244 u70 70) u85 85)⟩,⟨Z1141,(R Z5112 u90 90),Z1141,Z1141⟩,⟨(R (R Z2293 u100 100) u112 112),Z5942,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3123,(R Z6698 u46 46),Z3123,Z3123⟩⟩,⟨⟨Z466,(R Z4411 u90 90),(R Z7391 u44 44),Z466⟩,⟨Z1389,(R (R Z5261 u84 84) u106 106),Z1389,Z1389⟩,⟨(R u49 Z2543 49),(R (R Z6095 u70 70) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3295 127),Z6817,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z614,(R Z4773 u84 84),(R Z7662 u44 44),Z614⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5510 u90 90),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2767,(R (R Z6227 u82 82) u118 118),Z2767,Z2767⟩,⟨Z3519,(R (R Z6966 u44 44) u70 70),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,Z7117,(R u1 Z45 1)⟩,⟨Z811,(R Z4977 u90 90),Z811,Z811⟩,⟨(R u104 (R Z2079 u100 100) 104),Z5744,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6556 u46 46),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4078,(R Z7254 u82 82),(R u15 Z309 15)⟩,⟨Z1235,Z5162,Z1235,Z1235⟩,⟨Z2341,Z5998,Z2341,Z2341⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z6721 u70 70),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4525 u106 106),(R Z7433 u85 85),(R Z506 u90 90)⟩,⟨Z1406,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1406,Z1406⟩,⟨(R u49 Z2598 49),Z6132,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,Z6860,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4819 u90 90) u106 106),Z7686,(R u79 Z656 79)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u106 106),(R Z5540 u90 90),(R (R (R Z1760 u97 97) u100 100) u106 106),(R (R (R Z1760 u97 97) u100 100) u106 106)⟩,⟨(R u127 Z2840 127),(R Z6276 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3572,(R (R Z7011 u44 44) u70 70),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R Z7161 u118 118),(R u65 Z128 65)⟩,⟨Z935,(R Z5032 u112 112),Z935,Z935⟩,⟨Z2108,(R Z5803 u112 112),Z2108,Z2108⟩,⟨Z3068,Z6619,Z3068,Z3068⟩⟩,⟨⟨Z364,(R Z4206 u84 84),(R (R (R Z7288 u46 46) u82 82) u118 118),Z364⟩,⟨Z1287,(R Z5216 u84 84),Z1287,Z1287⟩,⟨Z2401,Z6027,Z2401,Z2401⟩,⟨(R u63 Z3237 63),(R Z6744 u46 46),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4634 u112 112),(R Z7487 u85 85),(R u79 Z555 79)⟩,⟨(R Z1445 u84 84),(R (R Z5424 u90 90) u106 106),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2656,(R Z6162 u118 118),Z2656,Z2656⟩,⟨Z3420,(R (R Z6884 u70 70) u82 82),Z3420,Z3420⟩⟩,⟨⟨Z710,Z4854,(R (R Z7764 u46 46) u118 118),Z710⟩,⟨Z1871,Z5599,Z1871,Z1871⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6320 u85 85),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3617,(R Z7035 u70 70),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3864,(R (R Z7183 u44 44) u82 82),(R Z188 u84 84)⟩,⟨Z980,(R (R Z5066 u84 84) u106 106),Z980,Z980⟩,⟨Z2189,(R Z5840 u106 106),Z2189,Z2189⟩,⟨Z3107,(R (R Z6674 u44 44) u46 46),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z421 1),(R Z4354 u112 112),Z7333,(R u1 Z421 1)⟩,⟨Z1345,(R Z5238 u84 84),Z1345,Z1345⟩,⟨(R u49 Z2514 49),(R Z6063 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),Z6769,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z595,(R Z4744 u106 106),Z7611,Z595⟩,⟨(R u94 Z1536 94),(R Z5477 u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6203 u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3465,(R (R Z6907 u70 70) u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z742 79),(R Z4899 u112 112),Z7816,(R u79 Z742 79)⟩,⟨(R Z1918 u97 97),(R Z5656 u106 106),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2940 113),(R Z6435 u46 46),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3668,Z7056,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,Z7065,(R u1 Z8 1)⟩,⟨(R u79 Z747 79),Z4906,(R Z7839 u46 46),(R u79 Z747 79)⟩,⟨Z1924,(R Z5673 u106 106),Z1924,Z1924⟩,⟨(R u113 Z2953 113),Z6448,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z194,Z3875,(R (R Z7189 u82 82) u85 85),Z194⟩,⟨(R Z991 u24 24),(R Z5088 u90 90),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2219,(R Z5853 u112 112),Z2219,Z2219⟩,⟨Z3112,(R (R Z6682 u44 44) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z440 65),(R Z4374 u90 90),Z7342,(R u65 Z440 65)⟩,⟨Z1364,(R Z5245 u84 84),Z1364,Z1364⟩,⟨(R u113 Z2526 113),(R Z6079 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z6778,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z603,(R Z4754 u90 90),(R (R Z7628 u46 46) u118 118),Z603⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z5490 u106 106) u112 112),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2705 49),(R (R Z6214 u44 44) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3493,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3735,(R Z7103 u46 46),(R (R u65 Z34 65) u97 97)⟩,⟨(R u15 Z764 15),Z4954,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2006 104),(R Z5732 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2987,Z6490,Z2987,Z2987⟩⟩,⟨⟨Z262,Z3998,(R Z7230 u82 82),Z262⟩,⟨(R u88 Z1162 88),Z5127,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2318 u46 46),Z5958,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3151 127),(R Z6704 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z475,Z4426,Z7396,Z475⟩,⟨Z1395,(R Z5266 u84 84),Z1395,Z1395⟩,⟨(R u49 Z2548 49),(R Z6103 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,(R Z6825 u46 46),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z619 15),(R Z4783 u84 84),(R Z7674 u46 46),(R u15 Z619 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5521 u90 90),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R Z2779 u22 22),(R Z6234 u85 85),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3536,(R Z6974 u70 70),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3774,Z7134,Z88⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5005 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2084,(R Z5749 u112 112),Z2084,Z2084⟩,⟨(R u63 Z3036 63),(R Z6564 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4138,(R (R Z7270 u82 82) u118 118),(R u79 Z331 79)⟩,⟨Z1247,(R Z5177 u106 106),Z1247,Z1247⟩,⟨Z2347,(R Z6010 u44 44),Z2347,Z2347⟩,⟨(R u94 Z3210 94),(R (R Z6729 u70 70) u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4538 u112 112),(R (R Z7451 u85 85) u118 118),(R (R Z511 u90 90) u106 106)⟩,⟨Z1411,(R Z5302 u84 84),Z1411,Z1411⟩,⟨(R u113 (R u99 Z2623 99) 113),Z6147,(R u113 (R u99 Z2623 99) 113),(R u113 (R u99 Z2623 99) 113)⟩,⟨Z3378,Z6873,Z3378,Z3378⟩⟩,⟨⟨Z671,(R Z4824 u90 90),(R Z7746 u118 118),Z671⟩,⟨(R u99 Z1809 99),(R (R (R Z5568 u90 90) u106 106) u112 112),(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨(R u127 Z2850 127),(R Z6288 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3579,(R Z7024 u70 70),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3845,(R Z7167 u46 46),(R u36 Z148 36)⟩,⟨Z941,(R Z5043 u112 112),Z941,Z941⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z5813 u112 112),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R Z3092 u44 44),Z6626,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4234 u84 84),(R Z7294 u85 85),(R (R Z379 u24 24) u40 40)⟩,⟨Z1297,(R (R Z5224 u84 84) u90 90),Z1297,Z1297⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6034 u70 70) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3244 63),(R (R Z6749 u82 82) u85 85),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z573,(R Z4670 u106 106),Z7575,Z573⟩,⟨(R Z1470 u30 30),Z5442,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u36 Z2663 36),(R Z6172 u82 82),(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3437,(R Z6893 u70 70),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z727 15),(R Z4869 u106 106),(R Z7804 u46 46),(R u15 Z727 15)⟩,⟨Z1892,Z5606,Z1892,Z1892⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6339 u85 85),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3635,(R Z7041 u82 82),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3701,(R Z7070 u85 85),(R u1 Z16 1)⟩,⟨(R u79 Z751 79),(R Z4917 u112 112),(R (R Z7843 u44 44) u46 46),(R u79 Z751 79)⟩,⟨Z1943,(R Z5718 u106 106),Z1943,Z1943⟩,⟨Z2965,Z6462,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z206 1),Z3879,(R (R Z7199 u82 82) u85 85),(R u1 Z206 1)⟩,⟨Z1037,(R Z5095 u106 106),Z1037,Z1037⟩,⟨(R u99 Z2230 99),(R Z5864 u112 112),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3116,(R Z6688 u44 44),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z449 65),(R Z4390 u90 90),Z7361,(R u65 Z449 65)⟩,⟨Z1371,(R Z5253 u84 84),Z1371,Z1371⟩,⟨(R u113 Z2531 113),(R (R Z6086 u46 46) u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),(R Z6790 u85 85),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z607,(R Z4764 u112 112),Z7644,Z607⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5503 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2738 113),(R (R Z6219 u46 46) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3500,(R Z6924 u70 70),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,Z7108,(R u1 Z38 1)⟩,⟨(R u15 Z768 15),Z4965,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2013 104),(R Z5736 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2991,Z6540,Z2991,Z2991⟩⟩,⟨⟨(R Z271 u22 22),Z4007,(R Z7235 u82 82),(R Z271 u22 22)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5141 u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2328,Z5966,Z2328,Z2328⟩,⟨(R u127 Z3162 127),(R Z6710 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z481,(R Z4454 u112 112),(R Z7420 u85 85),Z481⟩,⟨Z1399,(R (R Z5281 u84 84) u112 112),Z1399,Z1399⟩,⟨(R u113 Z2569 113),Z6118,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3322,Z6840,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z630 15),Z4802,(R Z7679 u44 44),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5533 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2814 63),Z6248,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3553,(R (R Z6980 u70 70) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3810,(R Z7148 u46 46),(R u1 Z102 1)⟩,⟨Z888,Z5010,Z888,Z888⟩,⟨Z2090,(R Z5789 u106 106),Z2090,Z2090⟩,⟨(R u127 Z3050 127),Z6607,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4162 u106 106),(R (R Z7281 u82 82) u118 118),(R u79 Z341 79)⟩,⟨Z1259,(R Z5188 u112 112),Z1259,Z1259⟩,⟨Z2394,(R Z6016 u46 46),Z2394,Z2394⟩,⟨(R u94 Z3219 94),(R Z6733 u85 85),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z531 15),Z4546,(R (R Z7464 u46 46) u85 85),(R u15 Z531 15)⟩,⟨Z1426,(R (R Z5309 u84 84) u112 112),Z1426,Z1426⟩,⟨(R u113 (R u99 Z2634 99) 113),(R Z6152 u44 44),(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,⟨Z3394,(R Z6877 u44 44),Z3394,Z3394⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4838,Z7756,(R (R Z695 u30 30) u46 46)⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R Z5582 u90 90) u112 112),(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨Z2860,(R Z6298 u85 85),Z2860,Z2860⟩,⟨Z3594,(R (R Z7028 u44 44) u70 70),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z158,Z3854,Z7171,Z158⟩,⟨(R Z966 u84 84),(R Z5052 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2145,(R Z5824 u112 112),Z2145,Z2145⟩,⟨(R Z3096 u44 44),(R Z6655 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4250 u84 84),(R Z7304 u85 85),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1304,(R (R Z5229 u84 84) u90 90),Z1304,Z1304⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z6040 u70 70),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3250 127),(R (R Z6759 u44 44) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4726,Z7591,(R Z587 u44 44)⟩,⟨(R u94 Z1483 94),(R Z5457 u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u36 Z2667 36),(R Z6184 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3454,(R Z6898 u70 70),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z732 15),(R Z4879 u112 112),(R Z7809 u44 44),(R u15 Z732 15)⟩,⟨Z1897,(R Z5636 u106 106),Z1897,Z1897⟩,⟨(R u49 Z2920 49),Z6410,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3654,(R (R Z7048 u44 44) u82 82),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R Z7079 u85 85),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R Z4924 u84 84),(R Z7847 u44 44),(R u79 Z755 79)⟩,⟨(R u104 Z1952 104),Z5724,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2977,(R Z6474 u44 44),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z213 1),Z3886,(R Z7217 u82 82),(R u1 Z213 1)⟩,⟨(R Z1048 u22 22),(R Z5104 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),(R Z5879 u70 70),(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨Z3120,(R (R Z6694 u46 46) u118 118),Z3120,Z3120⟩⟩,⟨⟨Z459,(R (R Z4406 u90 90) u112 112),(R Z7383 u44 44),Z459⟩,⟨Z1382,(R Z5257 u84 84),Z1382,Z1382⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6091 u70 70),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u63 Z3274 63),Z6812,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z611,(R (R Z4770 u84 84) u90 90),Z7649,Z611⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5507,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2756,(R Z6224 u82 82),Z2756,Z2756⟩,⟨Z3512,(R (R Z6938 u70 70) u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R Z7114 u46 46),(R u1 Z42 1)⟩,⟨(R u79 Z789 79),(R (R Z4972 u90 90) u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z2060 104),Z5740,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R Z3013 u90 90),(R Z6552 u44 44),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z302 15),Z4046,(R Z7251 u82 82),(R u15 Z302 15)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5146,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2338,Z5978,Z2338,Z2338⟩,⟨Z3177,(R (R Z6714 u70 70) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z485,(R Z4486 u106 106),(R (R Z7429 u44 44) u85 85),Z485⟩,⟨Z1403,(R (R Z5285 u84 84) u106 106),Z1403,Z1403⟩,⟨Z2594,Z6124,Z2594,Z2594⟩,⟨Z3326,(R Z6846 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z646 79),(R Z4813 u90 90),(R (R Z7683 u46 46) u118 118),(R u79 Z646 79)⟩,⟨Z1737,(R Z5537 u90 90),Z1737,Z1737⟩,⟨(R u63 Z2826 63),Z6270,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3560,(R (R Z6997 u46 46) u70 70),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3823,(R Z7158 u44 44),(R u99 (R u65 Z118 65) 99)⟩,⟨Z923,Z5027,Z923,Z923⟩,⟨Z2104,(R (R Z5798 u106 106) u112 112),Z2104,Z2104⟩,⟨(R u127 Z3061 127),(R Z6615 u46 46),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,(R (R Z4198 u84 84) u90 90),(R (R (R Z7285 u44 44) u82 82) u118 118),Z349⟩,⟨(R Z1283 u90 90),(R Z5210 u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2398 u112 112),(R Z6023 u118 118),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3233 63),Z6740,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4597,(R (R Z7477 u85 85) u118 118),(R u79 Z545 79)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5418 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2652,Z6158,Z2652,Z2652⟩,⟨Z3412,(R Z6881 u118 118),Z3412,Z3412⟩⟩,⟨⟨Z704,Z4851,(R (R Z7761 u44 44) u118 118),Z704⟩,⟨(R (R (R u36 (R Z1840 u35 35) 36) u40 40) u44 44),(R Z5586 u90 90),(R (R (R u36 (R Z1840 u35 35) 36) u40 40) u44 44),(R (R (R u36 (R Z1840 u35 35) 36) u40 40) u44 44)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6311 u85 85),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3614,(R (R (R Z7032 u46 46) u70 70) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z162,Z3861,(R Z7176 u82 82),Z162⟩,⟨Z974,(R Z5062 u84 84),Z974,Z974⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5834 u112 112),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3101,Z6664,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z414 1),Z4322,Z7329,(R u1 Z414 1)⟩,⟨Z1341,(R (R Z5233 u84 84) u90 90),Z1341,Z1341⟩,⟨(R u49 Z2509 49),(R Z6055 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),(R Z6763 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4737 u90 90),Z7596,(R Z591 u44 44)⟩,⟨(R u94 Z1529 94),Z5461,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2694 u100 100),(R Z6195 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3460,(R (R (R Z6902 u70 70) u82 82) u85 85),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z738 15),(R Z4890 u112 112),(R (R Z7813 u46 46) u118 118),(R u15 Z738 15)⟩,⟨Z1907,(R Z5648 u112 112),Z1907,Z1907⟩,⟨(R u49 Z2929 49),(R Z6430 u44 44),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3661,(R Z7052 u82 82),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,Z7097,(R u65 Z26 65)⟩,⟨(R u15 Z760 15),(R (R Z4930 u84 84) u106 106),(R (R Z7851 u46 46) u118 118),(R u15 Z760 15)⟩,⟨Z1977,(R Z5728 u112 112),Z1977,Z1977⟩,⟨Z2981,Z6482,Z2981,Z2981⟩⟩,⟨⟨Z249,Z3978,(R Z7224 u82 82),Z249⟩,⟨(R Z1150 u24 24),(R Z5113 u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),Z5943,(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨Z3124,(R Z6699 u46 46),Z3124,Z3124⟩⟩,⟨⟨Z469,(R Z4417 u90 90),(R Z7392 u46 46),Z469⟩,⟨Z1390,(R Z5262 u84 84),Z1390,Z1390⟩,⟨(R u49 Z2544 49),(R Z6097 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3297 127),Z6819,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z615,(R Z4775 u84 84),(R Z7663 u46 46),Z615⟩,⟨(R Z1629 u30 30),(R (R Z5514 u90 90) u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2775 u22 22),(R (R Z6228 u82 82) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3521,(R (R Z6967 u46 46) u70 70),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,Z7129,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4980,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u104 Z2080 104) u112 112),Z5745,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6558,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4106 u112 112),(R (R Z7255 u82 82) u118 118),(R u15 Z314 15)⟩,⟨Z1236,(R Z5168 u112 112),Z1236,Z1236⟩,⟨Z2342,Z5999,Z2342,Z2342⟩,⟨(R (R Z3201 u30 30) u46 46),(R Z6723 u70 70),(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4526 u106 106),(R Z7445 u85 85),(R Z507 u106 106)⟩,⟨Z1407,(R (R Z5295 u84 84) u106 106),Z1407,Z1407⟩,⟨(R u49 Z2607 49),Z6137,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3357,(R Z6861 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z657 79),(R Z4820 u90 90),(R Z7687 u118 118),(R u79 Z657 79)⟩,⟨(R (R Z1761 u97 97) u100 100),(R Z5541 u90 90),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R u127 Z2841 127),(R Z6280 u46 46),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3574,(R (R Z7012 u46 46) u70 70),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3830,(R (R Z7163 u44 44) u46 46),(R u99 (R u65 Z129 65) 99)⟩,⟨Z936,(R Z5036 u106 106),Z936,Z936⟩,⟨Z2109,Z5804,Z2109,Z2109⟩,⟨Z3071,Z6620,Z3071,Z3071⟩⟩,⟨⟨(R Z374 u24 24),(R Z4209 u84 84),(R (R Z7289 u46 46) u82 82),(R Z374 u24 24)⟩,⟨Z1290,(R (R Z5218 u84 84) u112 112),Z1290,Z1290⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6028,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),Z6745,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4646,(R (R Z7488 u85 85) u118 118),(R u79 Z556 79)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5427 u90 90) u112 112),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2658,(R Z6163 u118 118),Z2658,Z2658⟩,⟨Z3432,(R Z6885 u70 70),Z3432,Z3432⟩⟩,⟨⟨(R u94 Z713 94),(R Z4855 u112 112),(R Z7765 u46 46),(R u94 Z713 94)⟩,⟨Z1873,(R Z5601 u106 106),Z1873,Z1873⟩,⟨(R u104 Z2891 104),(R (R Z6330 u44 44) u85 85),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3618,(R (R Z7036 u70 70) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3866,(R (R Z7184 u46 46) u82 82),(R Z189 u100 100)⟩,⟨Z984,(R (R Z5069 u84 84) u112 112),Z984,Z984⟩,⟨(R Z2212 u44 44),(R (R Z5843 u106 106) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3108,(R (R Z6675 u44 44) u46 46),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z423 1),Z4358,(R Z7338 u44 44),(R u1 Z423 1)⟩,⟨Z1351,(R (R Z5240 u84 84) u106 106),Z1351,Z1351⟩,⟨(R u49 Z2515 49),(R Z6064 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R Z6774 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z599,(R Z4747 u112 112),Z7622,Z599⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5481 u106 106),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6204 u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3467,(R (R Z6909 u70 70) u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z743 79),(R Z4900 u112 112),(R Z7817 u118 118),(R u79 Z743 79)⟩,⟨(R Z1919 u97 97),Z5658,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2943 113),(R Z6436 u46 46),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3670,Z7058,Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33750 ok33750)
