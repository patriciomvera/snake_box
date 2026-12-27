import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s39260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 111063828348996) (lf 57349)) (node (lf 127005875314855) (lf 1117009268907638868) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162635) (lf 1080963973643681844) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803241) (lf 127556167467096) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624270987) (lf 3473755) (lf 909824987169898546) (lf 13624270987)) (node (lf 129753983303820) (lf 1117005965339246608) (lf 129753983303820) (lf 129753983303820)) (node (lf 102157552558725185994768402) (lf 8855392024062220468288) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419347177) (lf 1099005860212703240) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 29139004465171) (lf 116561319460880) (lf 1044950569250865212) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 7896161312436369653788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 1062972117002059788) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077785) (lf 8560036929110215540756) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736280076) (lf 954870335063883822) (lf 1099008059235991640) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 7084333445201925619756) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 891817741525762098) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 120957419880486) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1335435) (lf 3359035) (lf 114362765934666) (lf 1335435)) (node (lf 57728185999399) (lf 774711497837576208) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 116553870311476) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250187) (lf 1098959680723648520) (lf 16846250187) (lf 16846250187))) (node (node (lf 81000834017453136196747268) (lf 3309929) (lf 8560280139982768406578) (lf 81000834017453136196747268)) (node (lf 1466419) (lf 7895963154052764991516) (lf 1466419) (lf 1466419)) (node (lf 51133264076883) (lf 1080981565829988428) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577896691) (lf 9395961868) (lf 16577896691) (lf 16577896691))) (node (node (lf 954848892909928580) (lf 878307490923020316) (lf 8707773037675025088580) (lf 954848892909928580)) (node (lf 12953526455) (lf 8855211866882985787432) (lf 12953526455) (lf 12953526455)) (node (lf 12765696388745191374874) (lf 14966636582) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141303956185273) (lf 134150351650836) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 221199) (lf 131952334995508) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 9150404810258172526636) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 122608834625596) (lf 7315693637) (lf 7315693637)) (node (lf 2105585) (lf 11408998442) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 134154512400466) (lf 13221601413)) (node (lf 10994736874783114616842) (lf 864785690750451728) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 131405666967755) (lf 864791189114060854) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175177957) (lf 720904) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301985295) (lf 3309941) (lf 9002902921859335503928) (lf 5301985295)) (node (lf 4094074931) (lf 783712100559470620) (lf 4094074931) (lf 4094074931)) (node (lf 64327672045637) (lf 122606686879752) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316500) (lf 1098955282677465100) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12416458901) (lf 107213658423336) (lf 8117504250012521594950) (lf 12416458901)) (node (lf 94902964506261946789871642) (lf 1116985074618105896) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398294605) (lf 1062972119015325738) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846315739) (lf 936830091722719252) (lf 16846315739) (lf 16846315739))) (node (node (lf 8191210140627507527822) (lf 954870335869190202) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14430101703) (lf 981879282807177260) (lf 14430101703) (lf 14430101703)) (node (lf 16577798375) (lf 1062972120760156228) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 11945869362) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188959098322862084) (lf 3408207) (lf 882803388063383602) (lf 1188959098322862084)) (node (lf 1417261) (lf 136347495333904) (lf 1417261) (lf 1417261)) (node (lf 44535523155985) (lf 963872580610654266) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040943791) (lf 5906071560) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570207763) (lf 89620666875920) (lf 9003074058645175894072) (lf 5570207763)) (node (lf 65424767508519) (lf 7084387479601361141788) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364932) (lf 122610311200776) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147447) (lf 8560199054298754662412) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 94568939356204) (lf 8560235120479169036368) (lf 14698127515)) (node (lf 35738221977629) (lf 963862685006004264) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585337443753328672) (lf 14094426194) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 137455329968348) (lf 945837291514511380) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1315079681447624708) (lf 113262784528460) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 50033081294923) (lf 1116988373152989230) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196222757368004648) (lf 122609103208522) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326229) (lf 12348751928) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3260715) (lf 120959433146436) (lf 155655)) (node (lf 127005338427527) (lf 1117010368419266646) (lf 127005338427527) (lf 127005338427527)) (node (lf 42336231399437) (lf 954865381221548084) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 1099008066416705644) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 7748569357542543196210) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 1117009263874179088) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605092925651) (lf 9150566950839874437184) (lf 133605092925651) (lf 133605092925651)) (node (lf 9445818464107210014928) (lf 91268860657676) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182836931262867980292) (lf 131954482479120) (lf 134148203937852) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 8043744272225569259548) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553853078) (lf 801722101760671764) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943320) (lf 97866467393556) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 88521223348365) (lf 1080971124630487086) (lf 88521223348365) (lf 88521223348365)) (node (lf 140750441922744) (lf 837764092583641132) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 105015306551346) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 7231952430489609371686) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1089541) (lf 3178813) (lf 129755928952906) (lf 1089541)) (node (lf 7046766601) (lf 837761893560287248) (lf 7046766601) (lf 7046766601)) (node (lf 100344827939109294114947084) (lf 136347495530548) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 936839987327189000) (lf 1941613) (lf 1941613))) (node (node (lf 85771370446980) (lf 3244397) (lf 936849882932019256) (lf 85771370446980)) (node (lf 11289920813158069854226) (lf 6420241642551826022428) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 51132995625029) (lf 1117024657037197388) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880275) (lf 134149814779916) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838659591) (lf 927831143905607708) (lf 8707800059272789360708) (lf 5838659591)) (node (lf 16711622839) (lf 783718699239850024) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139083) (lf 1004411579695415334) (lf 138003542139083) (lf 138003542139083)) (node (lf 1121531563521933496) (lf 7453286327881157722132) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1319063) (lf 864791194952532022) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 8043618180232095678508) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 827461) (lf 14965997628) (lf 827461) (lf 827461)) (node (lf 17248952513) (lf 11409227818) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 16375513176) (lf 1543577607)) (node (lf 129204361732267) (lf 1080958476085461008) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405666967695) (lf 954863182198439990) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994218402152620) (lf 16375513096) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13892706439) (lf 3449251) (lf 8560226100085774745656) (lf 13892706439)) (node (lf 64324987412501) (lf 819740897712701468) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 105015306240008) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724904574675183108148) (lf 7748515293456293724172) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12349259924) (lf 864783491928686632) (lf 8117504252211544850506) (lf 12349259924)) (node (lf 855786745484361882) (lf 7896026211044618059816) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241755165) (lf 14966734898) (lf 6241755165) (lf 6241755165)) (node (lf 16846119099) (lf 1098959680723976212) (lf 16846119099) (lf 16846119099))) (node (node (lf 270365) (lf 105564055633984) (lf 270365) (lf 270365)) (node (lf 14430036103) (lf 7896161321232462676012) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 945864786217418822) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 115460666966066) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188972292932182020) (lf 3162451) (lf 1044932977064640562) (lf 1188972292932182020)) (node (lf 33538124898317) (lf 105558217064464) (lf 33538124898317) (lf 33538124898317)) (node (lf 7583965261) (lf 9150539925943575281722) (lf 7583965261) (lf 7583965261)) (node (lf 8855513644349823500462) (lf 936856480001851400) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82814444134824463330082835) (lf 95668450738192) (lf 107758045659196) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855654) (lf 864776895462899740) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 129757338238984) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130791) (lf 8117504218126684389388) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111115) (lf 1080958479508570156) (lf 8707854109065387671632) (lf 14698111115)) (node (lf 11658617006051033448476) (lf 7822347321140702724136) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 876645) (lf 1826904) (lf 876645) (lf 876645)) (node (lf 1056879) (lf 990873288056700948) (lf 1056879) (lf 1056879))) (node (node (lf 1315106070263595012) (lf 117660831105100) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 99740291179273090748661770) (lf 864786791067549742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145191) (lf 1099000918181838922) (lf 16175145191) (lf 16175145191)) (node (lf 3522845) (lf 134152767569976) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3522863) (lf 111063962566726) (lf 1138821)) (node (lf 8486285992611741450374) (lf 756690501989793808) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132727140421) (lf 105558217064500) (lf 51132727140421) (lf 51132727140421)) (node (lf 8255266891) (lf 909804095508938760) (lf 8255266891) (lf 8255266891))) (node (node (lf 42333143932939) (lf 3539297) (lf 9002947954557074407474) (lf 42333143932939)) (node (lf 131403384971431) (lf 6420223628153316507676) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 981897974504865868) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731804368) (lf 97865930522636) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 83418980840616371454885892) (lf 878296495806578716) (lf 1099005860212703292) (lf 83418980840616371454885892)) (node (lf 66524816023607) (lf 6715389554328785485864) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901719) (lf 1004418175557320724) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 108861583835156) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 720662262378037388) (lf 102265520603188) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 565315) (lf 954857684640104492) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1062954527366152242) (lf 1990819) (lf 1990819)) (node (lf 2105473) (lf 1044926379994873894) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 120960238452816) (lf 4630585349)) (node (lf 127555698237606) (lf 954855485616750608) (lf 127555698237606) (lf 127555698237606)) (node (lf 61028331806791) (lf 963886874261880884) (lf 61028331806791) (lf 61028331806791)) (node (lf 13429734148749317144620) (lf 11945787400) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 94568470126724) (lf 3375473) (lf 1098979471933276216) (lf 94568470126724)) (node (lf 133602945163411) (lf 7084324429206577840156) (lf 133602945163411) (lf 133602945163411)) (node (lf 46734814781461) (lf 9150548944137946316878) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 7453313345080875483148) (lf 16309182643) (lf 16309182643))) (node (node (lf 1499287) (lf 963877533110681628) (lf 990899676335767620) (lf 1499287)) (node (lf 16711622825) (lf 837761893560385576) (lf 16711622825) (lf 16711622825)) (node (lf 8191345281055680184474) (lf 1004423674323501094) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332443) (lf 8117369114535909539860) (lf 8255332443) (lf 8255332443))) (node (node (lf 1269911) (lf 954870335600754742) (lf 1269911) (lf 1269911)) (node (lf 15369543813) (lf 7600923344060025405484) (lf 15369543813) (lf 15369543813)) (node (lf 16443613413) (lf 134153237332028) (lf 16443613413) (lf 16443613413)) (node (lf 3219847) (lf 134151828045866) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 129757942218856) (lf 11208351879)) (node (lf 102816082649227) (lf 100059182432272) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125297862) (lf 8855401025763917086774) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211023) (lf 936846584397053960) (lf 7584211023) (lf 7584211023))) (node (node (lf 18143082815497) (lf 3219847) (lf 8117513249515194957880) (lf 18143082815497)) (node (lf 64325255864341) (lf 927827290380206108) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330785941) (lf 122608700391432) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443662549) (lf 8707745985290935238668) (lf 16443662549) (lf 16443662549))) (node (node (lf 3959660571) (lf 1080971124227833896) (lf 990902974870650954) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 9150422822457658785832) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832803997) (lf 13154902084) (lf 14832803997) (lf 14832803997)) (node (lf 17248985325) (lf 8117450179329202356244) (lf 17248985325) (lf 17248985325))) (node (node (lf 1319069) (lf 954868679756505152) (lf 1319069) (lf 1319069)) (node (lf 15638077639) (lf 9150548925446248644652) (lf 15638077639) (lf 15638077639)) (node (lf 9076870068535266164902) (lf 1004423676470984774) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375377) (lf 129754318340146) (lf 3375377) (lf 3375377)))) (node (node (node (lf 5033271307) (lf 3342675) (lf 7453376416366379712562) (lf 5033271307)) (node (lf 7315365933) (lf 1116998268757737488) (lf 7315365933) (lf 7315365933)) (node (lf 16174948559) (lf 981890277923455040) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132323242088) (lf 1044946171204288520) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161191059) (lf 100066497314832) (lf 1098987168514752572) (lf 14161191059)) (node (lf 101717107957927) (lf 9150449837458353291292) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587159) (lf 12818939916) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880247) (lf 990868890010189836) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537051025421) (lf 819750800632234030) (lf 1098993765584666706) (lf 33537051025421)) (node (lf 516143) (lf 8855392010868080934952) (lf 516143) (lf 516143)) (node (lf 843843) (lf 15571083368) (lf 843843) (lf 843843)) (node (lf 14093889000144529899582) (lf 93469628776486) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 56628540153895) (lf 954876383787122766) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416439435) (lf 7822347324439237607470) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638257833) (lf 122609640079442) (lf 15638257833) (lf 15638257833)) (node (lf 3522847) (lf 13959299132) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 120959567364166) (lf 1138823)) (node (lf 3825541159) (lf 864776894657298448) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140365) (lf 981890277923356724) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726091) (lf 9932275720) (lf 15906726091) (lf 15906726091))) (node (node (lf 42333143965709) (lf 3309923) (lf 9002956961756329164850) (lf 42333143965709)) (node (lf 1071961176664260774) (lf 7084306414808068325404) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929188018558074372242) (lf 981901273039798348) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255348851) (lf 108861046964236) (lf 8255348851) (lf 8255348851))) (node (node (lf 117108525670547) (lf 107212853116956) (lf 7674755369545411149892) (lf 117108525670547)) (node (lf 66524279119913) (lf 7600833269868454576168) (lf 66524279119913) (lf 66524279119913)) (node (lf 67626206978123) (lf 1062972117538930708) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775456441) (lf 9932832788) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 990878240020267148) (lf 113262784528436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1614019) (lf 1116987273641361452) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1098983324787834936) (lf 7852597349) (lf 7852597349)) (node (lf 1056881) (lf 8560226090190170095654) (lf 1056881) (lf 1056881)))) (node (node (node (lf 172037) (lf 3547567) (lf 14093582418) (lf 172037)) (node (lf 15570763945) (lf 1116985074618007568) (lf 15570763945) (lf 15570763945)) (node (lf 12322785372643846045710) (lf 1080981565829988404) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 13429734148748914294828) (lf 13288128520) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 3154255887) (lf 3506545) (lf 882806687940509752) (lf 3154255887)) (node (lf 1089971177395601554) (lf 7895981168451274506268) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133264076821) (lf 9150666042126304673878) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306159669) (lf 882782497342455820) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12282159239) (lf 1116999920441557020) (lf 9003002007648207601732) (lf 12282159239)) (node (lf 33539064422427) (lf 954855485616848936) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810525) (lf 14966669354) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 7748461254658811691028) (lf 2056435) (lf 2056435))) (node (node (lf 1564823) (lf 864793393975787578) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511682) (lf 9150449846254446313516) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274567) (lf 1004418178778546244) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 1044928579018129450) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 7231952437086679138354) (lf 13356032135)) (node (lf 8633913991695816810658) (lf 116553870114832) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092016033906830) (lf 8043645209526441345082) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 1044932977064558600) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389081661512728584) (lf 3383707) (lf 1062950674377670712) (lf 10035389081661512728584)) (node (lf 7852171285) (lf 1080949679992504348) (lf 7852171285) (lf 7852171285)) (node (lf 134705007206597) (lf 122609640030216) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547861) (lf 9002902897670079692812) (lf 16443547861) (lf 16443547861))) (node (node (lf 6107389979) (lf 819749701120606252) (lf 8707908148962381332554) (lf 6107389979)) (node (lf 33539064504365) (lf 8855301938875533361192) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827023) (lf 13557555274) (lf 1827023) (lf 1827023)) (node (lf 1153058959936815324) (lf 7748542319452104507412) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1400995) (lf 1080969474624847936) (lf 1400995) (lf 1400995)) (node (lf 15570878660) (lf 95662612316206) (lf 15570878660) (lf 15570878660)) (node (lf 66528037642341) (lf 1098987173548294214) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391763) (lf 108863999754296) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10403029131) (lf 3424599) (lf 8560181060790966075442) (lf 10403029131)) (node (lf 11611226252) (lf 131948912148496) (lf 11611226252) (lf 11611226252)) (node (lf 63228026216531) (lf 8855365002464456196160) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132188991568) (lf 1044950569250865160) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14161240211) (lf 10939367440) (lf 1044949469739221052) (lf 14161240211)) (node (lf 100617327796375) (lf 981870486714155036) (lf 100617327796375) (lf 100617327796375)) (node (lf 12617969311018801217558) (lf 1004411577950584844) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9150697582724241866934) (lf 9003001976861882023948) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569869) (lf 95668450983982) (lf 1062970465587003480) (lf 51131384569869)) (node (lf 1564847) (lf 9150548923247225389096) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 16376389748) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 108862791794726) (lf 2105567) (lf 2105567))) (node (node (lf 100617059377319) (lf 1117005970372755534) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173196812426) (lf 9150539919346505515054) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712016101) (lf 1098993765584617535) (lf 16712016101) (lf 16712016101)) (node (lf 3260709) (lf 15570108476) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 114362363281476) (lf 90117)) (node (lf 127004935774343) (lf 981902379597906006) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535388921869) (lf 1116992771199516724) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145129) (lf 134153237332056) (lf 16175145129) (lf 16175145129))) (node (node (lf 11476885643) (lf 3318163) (lf 8117477217419641045042) (lf 11476885643)) (node (lf 15839109260) (lf 963886874261880848) (lf 15839109260) (lf 15839109260)) (node (lf 102158438002440724053245970) (lf 9150539929242110165056) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507057856721) (lf 81373255860236) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46731190509587) (lf 117660831105040) (lf 1098993765584617532) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 8043735265026314502172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 1099000914021089292) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 93468420816916) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86322065875085) (lf 963877534318641198) (lf 9003074085033454960744) (lf 86322065875085)) (node (lf 11806492703664705601568) (lf 783720898263105580) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990887) (lf 1004411580500721714) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 127554489745446) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597579) (lf 3391803) (lf 13556711498) (lf 1597579)) (node (lf 57727112241161) (lf 783718697226534928) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625468941) (lf 117653516156980) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846250155) (lf 11140382728) (lf 16846250155) (lf 16846250155))) (node (node (lf 95118293049483) (lf 3342697) (lf 9003001997752602951730) (lf 95118293049483)) (node (lf 32439284441139) (lf 8043537106642709839900) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369477) (lf 1117010363385823308) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846332147) (lf 120955675049996) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 89620667269148) (lf 9002920942854914785348) (lf 1237015)) (node (lf 136902151184567) (lf 9150359772062875484200) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765696388745191309338) (lf 1004400584578973734) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153058410315284712) (lf 6789203541226405904404) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 188431) (lf 136350381572148) (lf 188431) (lf 188431)) (node (lf 11953940565911115702338) (lf 7084387488397454164012) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 893029) (lf 122609103093820) (lf 893029) (lf 893029)) (node (lf 2105537) (lf 111062083518506) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 14764703832) (lf 13221666949)) (node (lf 10994736881380184383498) (lf 94563100622864) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 114912858300559) (lf 7822284278442500816950) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057823917) (lf 14764703752) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222795) (lf 3342709) (lf 7674755362948341383224) (lf 11745222795)) (node (lf 64325524299827) (lf 7084333436405832597532) (lf 64325524299827) (lf 64325524299827)) (node (lf 51132995510293) (lf 105014769303560) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724918087124272316468) (lf 7305793435686459179020) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 101165808402580) (lf 819747502097350696) (lf 9002956972751445442630) (lf 101165808402580)) (node (lf 94905178124558541550665754) (lf 7084369471799921393704) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 1098983323848310826) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 945837291111677972) (lf 16846315707) (lf 16846315707))) (node (node (lf 1318945) (lf 963877535123947578) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 1080958476085723180) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 1098986074036666436) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 107764085456946) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061023700435124228) (lf 3457359) (lf 909824986230259762) (lf 9740061023700435124228)) (node (lf 4094009387) (lf 864791188308672528) (lf 4094009387) (lf 4094009387)) (node (lf 7583965263) (lf 1116994970222952506) (lf 7583965263) (lf 7583965263)) (node (lf 16040911055) (lf 120952453562376) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570224147) (lf 92369915805712) (lf 891820483057057852) (lf 5570224147)) (node (lf 65424767508503) (lf 837755297698627612) (lf 65424767508503) (lf 65424767508503)) (node (lf 990909030104334484) (lf 127550328659976) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986896951) (lf 8707773006888699510796) (lf 7986896951) (lf 7986896951))) (node (node (lf 12550627475) (lf 954857689941966892) (lf 990906273405534288) (lf 12550627475)) (node (lf 35738221912093) (lf 981877083783921704) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585337443753263136) (lf 14966997074) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 140753864851676) (lf 8117513229723985657876) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 1315106070263595048) (lf 116559171977292) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 58829174317131) (lf 7822239238048180518958) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282196226605860044840) (lf 1004423676739420234) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391773) (lf 120958627840056) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 127556503011396) (lf 155659)) (node (lf 127005875298439) (lf 1080983768276009050) (lf 127005875298439) (lf 127005875298439)) (node (lf 59929625469003) (lf 963872580610506804) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255283307) (lf 666609712007053320) (lf 8255283307) (lf 8255283307))) (node (node (lf 1155085) (lf 3473761) (lf 936846584934170674) (lf 1155085)) (node (lf 11142328850567594852390) (lf 1117010363385823248) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 118211795902611) (lf 9150666030031676768320) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731837160) (lf 93467883945996) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182981046450943836164) (lf 136352529055760) (lf 1044956066809086012) (lf 10182981046450943836164)) (node (lf 31339772813353) (lf 9150566931048665137180) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 122605479100436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 101165002326036) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506840682645) (lf 1116988376039227438) (lf 121506840682645) (lf 121506840682645)) (node (lf 140750441922720) (lf 864785690750517292) (lf 140750441922720) (lf 140750441922720)) (node (lf 1925315) (lf 122607492595762) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 8560118003799113007142) (lf 1958111) (lf 1958111)))) (node (node (node (lf 872488965) (lf 3277117) (lf 134153975529546) (lf 872488965)) (node (lf 57728185999369) (lf 864783491727163408) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114897932) (lf 954876376337989684) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722712141) (lf 1044926379994693640) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 94567463469188) (lf 3309933) (lf 101160975827000) (lf 94567463469188)) (node (lf 11289920815357093109778) (lf 774704901304713244) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 64327672045651) (lf 7896161339924160348238) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880243) (lf 801717703512834060) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 927848736091652124) (lf 945863679793578052) (lf 5838921751)) (node (lf 12953526441) (lf 7822203205952626606120) (lf 12953526441) (lf 12953526441)) (node (lf 121510733373595) (lf 1004413778718703654) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315186360) (lf 7674647256766074994708) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1319055) (lf 878307492667850806) (lf 1319055) (lf 1319055)) (node (lf 97926681115943859833552900) (lf 8855274919476792344620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 120959097602108) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 120957688315946) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 127558113624156) (lf 2617319431)) (node (lf 102815948431499) (lf 1116987273641295888) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717255) (lf 1116992771199696950) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 97860561813512) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 3506553) (lf 8707800052675719594040) (lf 13892968591)) (node (lf 4094107701) (lf 837755296490618908) (lf 4094107701) (lf 4094107701)) (node (lf 102762974726248130400518164) (lf 122607492284424) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13724918087123332661300) (lf 882782498684698636) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 12349341846) (lf 954870334661230632) (lf 8560226109981379395658) (lf 12349341846)) (node (lf 1126004372998078634) (lf 8855256902879259574312) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832853205) (lf 12819300408) (lf 14832853205) (lf 14832853205)) (node (lf 16846332141) (lf 7305793440084505690132) (lf 16846332141) (lf 16846332141))) (node (node (lf 4362346513) (lf 105558217089088) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 8855392013067104190508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 1004418178912763974) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 11946098738) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138699) (lf 3195219) (lf 1098976173398392882) (lf 1138699)) (node (lf 59927477723179) (lf 927847081589604368) (lf 59927477723179) (lf 59927477723179)) (node (lf 5436448785) (lf 927847081589702720) (lf 5436448785) (lf 5436448785)) (node (lf 1974385) (lf 1062957271447273480) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 107214061027344) (lf 990899676335603772) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 7822284264148849655836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653250196) (lf 134153237331976) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130775) (lf 8560226075896518934540) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 95668450787374) (lf 9003056057440805912656) (lf 14698373275)) (node (lf 532543) (lf 8855364989270316662824) (lf 532543) (lf 532543)) (node (lf 942181) (lf 14765514844) (lf 942181) (lf 942181)) (node (lf 1007735) (lf 1044916484390453268) (lf 1007735) (lf 1007735))) (node (node (lf 1368103) (lf 131952334995532) (lf 1368103) (lf 1368103)) (node (lf 99740291233316286277107722) (lf 7822284274044454305838) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132506789404841) (lf 1004418179583852624) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359007) (lf 13153894460) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 114362497499206) (lf 1204357)) (node (lf 8486322021408760414342) (lf 774704900767711248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162629) (lf 927847081589604404) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 76971719622664) (lf 7181262891) (lf 7181262891))) (node (node (lf 15944059559941) (lf 3162467) (lf 945853784188928050) (lf 15944059559941)) (node (lf 131403384971407) (lf 756690502795198492) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361344659) (lf 1080977167783411788) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153054011597586640) (lf 101164465455116) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10182981059645553156100) (lf 783715955829489692) (lf 7453376426261984362564) (lf 10182981059645553156100)) (node (lf 66524279136297) (lf 6862963506918730334248) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901717) (lf 122605479329812) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955257345633878072) (lf 111060607123476) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8117288054694580748428) (lf 105564055535668) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 581699) (lf 963864884029063212) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1062972119552196658) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034801) (lf 7674728331454972461094) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 127557308317776) (lf 1409392645)) (node (lf 15570641062) (lf 963862685005709328) (lf 15570641062) (lf 15570641062)) (node (lf 61028197556295) (lf 981901273039798324) (lf 61028197556295) (lf 61028197556295)) (node (lf 110016382146554406048989228) (lf 12348489736) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 3441009) (lf 7453367412465659838520) (lf 1171471)) (node (lf 133603213598867) (lf 774704902915325980) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158293) (lf 9150666037728258162766) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 7674674273965792755724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1761431) (lf 981891931620196380) (lf 1062957271447437380) (lf 1761431)) (node (lf 1116998273120780456) (lf 864783491727261736) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9224371956933029675162) (lf 1062972118746890278) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332411) (lf 8560090972305744085012) (lf 8255332411) (lf 8255332411))) (node (node (lf 1269903) (lf 963877534855512118) (lf 1269903) (lf 1269903)) (node (lf 1026937276495052932) (lf 7822284272944942678060) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 1004411581708681284) (lf 15906676933) (lf 15906676933)) (node (lf 3227907) (lf 801734198066298922) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 134155988795496) (lf 13355835527)) (node (lf 129205167055019) (lf 102258474123280) (lf 129205167055019) (lf 129205167055019)) (node (lf 8191291231262545068174) (lf 9150666024534118629430) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584210991) (lf 945853783786012680) (lf 7584210991) (lf 7584210991))) (node (node (lf 44531361882121) (lf 3309947) (lf 8560235107285029503032) (lf 44531361882121)) (node (lf 4094074901) (lf 954848888547082268) (lf 4094074901) (lf 4094074901)) (node (lf 134704470319301) (lf 108864469516296) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712114405) (lf 9002893890470824935436) (lf 16712114405) (lf 16712114405))) (node (node (lf 6107144219) (lf 1116999921246863400) (lf 1062960569982320714) (lf 6107144219)) (node (lf 35738222026805) (lf 864783492532666408) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510666338460) (lf 14966882372) (lf 121510666338460) (lf 121510666338460)) (node (lf 17248985309) (lf 9002893894868871446548) (lf 17248985309) (lf 17248985309))) (node (node (lf 12953329821) (lf 954870336271843392) (lf 12953329821) (lf 12953329821)) (node (lf 15638077637) (lf 8855419034664868462636) (lf 15638077637) (lf 15638077637)) (node (lf 1908841) (lf 1044943972181000255) (lf 1908841) (lf 1908841)) (node (lf 3457297) (lf 134152364916786) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2885902347) (lf 3391829) (lf 7748524321546269409330) (lf 2885902347)) (node (lf 7315234829) (lf 113254932774928) (lf 7315234829) (lf 7315234829)) (node (lf 16107839694) (lf 1080969471202000960) (lf 16107839694) (lf 16107839694)) (node (lf 13577312605488510992464) (lf 1062960569982205960) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013723795) (lf 102265520603152) (lf 945866977925742652) (lf 12013723795)) (node (lf 135802102669491) (lf 927827290380402716) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106488855) (lf 14966423564) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 1062926485121859596) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 837765199141748782) (lf 9003002015344788996178) (lf 33537050976269)) (node (lf 1581247) (lf 9150539916047970631720) (lf 1581247) (lf 1581247)) (node (lf 942187) (lf 15839256684) (lf 942187) (lf 942187)) (node (lf 2105595) (lf 101166210285606) (lf 2105595) (lf 2105595))) (node (node (lf 30239724199943) (lf 963883583041880142) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053962173398212802) (lf 7896161322331974303790) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136905372803301) (lf 1004423677276291154) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178789) (lf 14093533244) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 127556637229126) (lf 1204359)) (node (lf 2751782921) (lf 85767007469584) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162573) (lf 1080969471201902644) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 801722100888010760) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217707533) (lf 3178857) (lf 990889780731117618) (lf 42334217707533)) (node (lf 1071961176664260750) (lf 756690504405811228) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206032956583854226) (lf 1080980466318344268) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679251) (lf 111060070252556) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537312389) (lf 837759151358033948) (lf 7748542345840383574084) (lf 10537312389)) (node (lf 66524816023593) (lf 7822194198753371848744) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398212635) (lf 1099000914557960212) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956283625) (lf 120956211920916) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 990879889489035404) (lf 116553870237748) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630403) (lf 7084369473998944649260) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 107764957872188) (lf 7047258181) (lf 7047258181)) (node (lf 8657969217) (lf 8560235097389424853030) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 120960372670546) (lf 4630683653)) (node (lf 1400875) (lf 783720896249823248) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758551566) (lf 1117010363385823284) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175177963) (lf 13556596744) (lf 16175177963) (lf 16175177963))) (node (node (lf 5301739535) (lf 3539313) (lf 8117450199120411656248) (lf 5301739535)) (node (lf 1089973376418857106) (lf 8043555121041219354652) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327403610181) (lf 14965792828) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306045013) (lf 891789696731414540) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14429642887) (lf 774711499381112872) (lf 8707908145663846449220) (lf 14429642887)) (node (lf 67624059232299) (lf 963862685005807656) (lf 67624059232299) (lf 67624059232299)) (node (lf 6241869909) (lf 860285396771553322) (lf 6241869909) (lf 6241869909)) (node (lf 2056427) (lf 8560117993903508357140) (lf 2056427) (lf 2056427))) (node (node (lf 1826967) (lf 878307492936286266) (lf 1826967) (lf 1826967)) (node (lf 12027664488512300269574) (lf 927836086473424940) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274535) (lf 122608700555332) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 8560181056392919564330) (lf 3326211) (lf 3326211)))) (node (node (node (lf 891803995751956615) (lf 3457357) (lf 7674674294856513683506) (lf 891803995751956615)) (node (lf 8633859947400709554314) (lf 117653515960336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 8855301948771138011194) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 1098976173398310920) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035389081661512712200) (lf 3408255) (lf 1098979471933505592) (lf 10035389081661512712200)) (node (lf 93091568025198314593337364) (lf 1116978477548339228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 12818513928) (lf 121510330671253) (lf 121510330671253)) (node (lf 1117027414004498644) (lf 7674755338759085572108) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10537361555) (lf 837764099630121004) (lf 9003074068540780544074) (lf 10537361555)) (node (lf 33539064504349) (lf 9150449844055423057960) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241853521) (lf 14966931530) (lf 6241853521) (lf 6241853521)) (node (lf 140754267570412) (lf 8117504222524730900500) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1466531) (lf 1080971125838446656) (lf 1466531) (lf 1466531)) (node (lf 15570960582) (lf 954858784151732270) (lf 15570960582) (lf 15570960582)) (node (lf 62129454227497) (lf 1099000917913403462) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178773) (lf 111063023042616) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11476770955) (lf 3490135) (lf 9002902918560800620594) (lf 11476770955)) (node (lf 15839109290) (lf 136347495530512) (lf 15839109290) (lf 15839109290)) (node (lf 50033618214931) (lf 9150512907644345892928) (lf 50033618214931) (lf 50033618214931)) (node (lf 132507192107241) (lf 127550328864776) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161436819) (lf 13086851088) (lf 1098992666072973372) (lf 14161436819)) (node (lf 135801968418983) (lf 1080949679992700956) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104419557713788950) (lf 1004417075508805644) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2039929) (lf 8707908114877520871436) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 107214061273134) (lf 1098999263142838360) (lf 85835946946058649289785356)) (node (lf 1581121) (lf 9150566937645734903848) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 105015306321970) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 114360350015526) (lf 2105535) (lf 2105535))) (node (node (lf 96218610196615) (lf 963886881576763476) (lf 96218610196615) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 837769590141796404) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835899561) (lf 1098993770618060882) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309861) (lf 15838576700) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 115461874925636) (lf 155653)) (node (lf 100617059360903) (lf 1080981569252753494) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688581) (lf 864793387331960884) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712016041) (lf 1099005865245966440) (lf 16712016041) (lf 16712016041))) (node (node (lf 13624369291) (lf 3375457) (lf 8560199075189475590194) (lf 13624369291)) (node (lf 1433647) (lf 981901273039798288) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 8855401031261475225664) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303419347153) (lf 7305577262904345001996) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 29139004465157) (lf 119857706909712) (lf 120952453791804) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 8855392004271011168284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 12819005460) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528305946681) (lf 6567806583544469602324) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121506572230805) (lf 981880387217866798) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705568800) (lf 7822203208151649861676) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892547) (lf 1004413779524010034) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 129753513033766) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597587) (lf 3440955) (lf 120959835799626) (lf 1597587)) (node (lf 3825541129) (lf 92362466721808) (lf 3825541129) (lf 3825541129)) (node (lf 100344237589254090412032012) (lf 119852807847988) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 828753594659684360) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293049477) (lf 3178861) (lf 9003056040948131495986) (lf 95118293049477)) (node (lf 30240126951443) (lf 8855193845887406506012) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327403610195) (lf 1080983764853276748) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662547) (lf 127552744914956) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691175955) (lf 85767007789084) (lf 936856480538820676) (lf 3691175955)) (node (lf 12416639145) (lf 783718697629237288) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439179) (lf 122606687060006) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360888) (lf 801722101559345172) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10551816850932691550222) (lf 136352529055796) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 11953868503918561476612) (lf 837764093791649836) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852564549) (lf 122609640030268) (lf 7852564549) (lf 7852564549)) (node (lf 17249018097) (lf 114360618450986) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 107762072780933) (lf 3342661) (lf 15570108504) (lf 107762072780933)) (node (lf 102816082665643) (lf 927836086473162768) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405666967751) (lf 8855301946572114755638) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177901) (lf 15570108424) (lf 16175177901) (lf 16175177901))) (node (node (lf 13892706443) (lf 3252619) (lf 8707773031077955321912) (lf 13892706443)) (node (lf 3557187605) (lf 783712102170083356) (lf 3557187605) (lf 3557187605)) (node (lf 64327672045589) (lf 1564680) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724918087124272185396) (lf 7453367388276404027404) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 10738647188) (lf 878301994170105896) (lf 8707908146763358076998) (lf 10738647188)) (node (lf 102816351084699) (lf 819747496258879528) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820749) (lf 1099000916034355242) (lf 6241820749) (lf 6241820749)) (node (lf 16846250203) (lf 81369766526996) (lf 16846250203) (lf 16846250203))) (node (node (lf 2214830097) (lf 1080966176089964602) (lf 2214830097) (lf 2214830097)) (node (lf 13893165191) (lf 1116987273641558060) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 1099000917779185732) (lf 15638257831) (lf 15638257831)) (node (lf 3227913) (lf 108863597101106) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188972292462395396) (lf 3490127) (lf 936846584397135922) (lf 1188972292462395396)) (node (lf 3020251149) (lf 1116992771199516688) (lf 3020251149) (lf 3020251149)) (node (lf 5436465169) (lf 8043735281518988918842) (lf 5436465169) (lf 5436465169)) (node (lf 16040911023) (lf 127550328635400) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570256915) (lf 107213658325008) (lf 909834881834975292) (lf 5570256915)) (node (lf 30239992635415) (lf 7822257242551085383708) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364884) (lf 127556167467016) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986667575) (lf 9002920912068589207564) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 954870334929666092) (lf 1044949469739286608) (lf 14698111123)) (node (lf 33538661785629) (lf 1080956277062467624) (lf 33538661785629) (lf 33538661785629)) (node (lf 1585337443484827680) (lf 720959) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 1056891) (lf 8560235087493820203028) (lf 1056891) (lf 1056891))) (node (node (lf 1315106069726691332) (lf 116553870311491) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 58829979639883) (lf 7084387489496965791790) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860028456) (lf 1062960575552520266) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3440925) (lf 127555697705016) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 9518817189505810874372) (lf 3359023) (lf 129755526299716) (lf 9518817189505810874372)) (node (lf 6715398561535624495238) (lf 1117012567442522202) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132458688525) (lf 1080966172666970164) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742795) (lf 9395339272) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559947) (lf 3490145) (lf 8117504239017405317170) (lf 15944059559947)) (node (lf 11142328850567594852366) (lf 1117024657037197328) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361361107) (lf 954876376337989708) (lf 133605361361107) (lf 133605361361107)) (node (lf 1085498367919587536) (lf 7305676342096147333132) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10182981059645553156114) (lf 756694358065217564) (lf 1062970465587003452) (lf 10182981059645553156114)) (node (lf 66524279136309) (lf 6420241649148895789096) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973401685) (lf 1004410478975811604) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950812216) (lf 9932603412) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506840682637) (lf 1116999921649516590) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027620231119008) (lf 94563100688428) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925283) (lf 990896933328093234) (lf 1925283) (lf 1925283)) (node (lf 1958079) (lf 882796790993616934) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 115462680232016) (lf 1409359877)) (node (lf 128105521160359) (lf 92364077334544) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695823) (lf 1080977167783411764) (lf 1695823) (lf 1695823)) (node (lf 62129722662989) (lf 1098969576328445960) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 94568470126730) (lf 3342701) (lf 990893079265771576) (lf 94568470126730)) (node (lf 102816619585683) (lf 6715389547731715719196) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 8855392031758801862734) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315731) (lf 9002812825677532119052) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237139) (lf 954848888547205148) (lf 8117513256112264724548) (lf 1237139)) (node (lf 136902151184553) (lf 9150368779262130241576) (lf 136902151184553) (lf 136902151184553)) (node (lf 120410684874907) (lf 1004418176765280294) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410180968632) (lf 7748434233061047418900) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1564833) (lf 107214598144054) (lf 1564833) (lf 1564833)) (node (lf 15369674949) (lf 9150422824656682041388) (lf 15369674949) (lf 15369674949)) (node (lf 16443580645) (lf 122610311200828) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 127554758180906) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 129757136912476) (lf 4764803079)) (node (lf 129205167038635) (lf 95661001654288) (lf 129205167038635) (lf 129205167038635)) (node (lf 113813078204559) (lf 8043735279319965663286) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211051) (lf 891810587452260360) (lf 7584211051) (lf 7584211051))) (node (node (lf 927837190347636870) (lf 3539321) (lf 9002947957855609290808) (lf 927837190347636870)) (node (lf 3825639445) (lf 864776894657495068) (lf 3825639445) (lf 3825639445)) (node (lf 121510330785989) (lf 12818284552) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114419) (lf 8117450174931155845132) (lf 16712114419) (lf 16712114419))) (node (node (lf 12349341844) (lf 963877533915988008) (lf 8707800062571324244042) (lf 12349341844)) (node (lf 1126004372998078618) (lf 9150404808059149271080) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 121510733455517) (lf 1564732) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846332125) (lf 7748515297854340235284) (lf 16846332125) (lf 16846332125))) (node (node (lf 270353) (lf 107215269232704) (lf 270353) (lf 270353)) (node (lf 14027382981) (lf 9150539918246993887276) (lf 14027382981) (lf 14027382981)) (node (lf 16577781927) (lf 108864469663814) (lf 16577781927) (lf 16577781927)) (node (lf 3293453) (lf 120958225186866) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1812045835) (lf 3277139) (lf 7305793456577180106802) (lf 1812045835)) (node (lf 59926403964941) (lf 954868679756480528) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843418129) (lf 954868679756578880) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 1098986069003108360) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403094675) (lf 10939170832) (lf 1098986069003108412) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 8043645193033766928412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 134155384815624) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 8707800028486463782924) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618171440365453450) (lf 95662008336430) (lf 990907372917162066) (lf 8043618171440365453450)) (node (lf 516155) (lf 9150512894450206359592) (lf 516155) (lf 516155)) (node (lf 876647) (lf 14967079004) (lf 876647) (lf 876647)) (node (lf 1007727) (lf 9003001981259928535060) (lf 1007727) (lf 1007727))) (node (node (lf 30239724216359) (lf 131954482479180) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 9150449847353957941294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016103) (lf 122609505861712) (lf 16712016103) (lf 16712016103)) (node (lf 3408159) (lf 13288128572) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 115462009143366) (lf 1335429)) (node (lf 8486322024707295297670) (lf 85765396856848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 954868679756480564) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1044912086343319560) (lf 16040960235) (lf 16040960235))) (node (node (lf 42332338626565) (lf 3228003) (lf 8117513246216660074546) (lf 42332338626565)) (node (lf 131403384938639) (lf 6715371533333206204444) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056162730178) (lf 1117005965339246668) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1990771) (lf 9395732492) (lf 1990771) (lf 1990771))) (node (node (lf 10537312403) (lf 878297595318222876) (lf 7748524331441874059332) (lf 10537312403)) (node (lf 35737953542185) (lf 7084324435803647606824) (lf 35737953542185) (lf 35737953542185)) (node (lf 1794139) (lf 1004423673115541524) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 114359142055956) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 990879889489084564) (lf 5100822580) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 614467) (lf 981879282806980652) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1098983324385181746) (lf 1876069) (lf 1876069)) (node (lf 1056889) (lf 9002893904764476096550) (lf 1056889) (lf 1056889)))) (node (node (node (lf 106501) (lf 3506497) (lf 129756331606096) (lf 106501)) (node (lf 127555698237606) (lf 981877083783626768) (lf 127555698237606) (lf 127555698237606)) (node (lf 43435743043599) (lf 1080980466318344244) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429734148749316948012) (lf 491528) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1140973579) (lf 3457393) (lf 7674728341350577111096) (lf 1140973579)) (node (lf 837769598262853778) (lf 7600833263271384809500) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133264076869) (lf 8855401042256591503444) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007157) (lf 8117396131735627300876) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 1080953531236483100) (lf 1098986069003272260) (lf 12282159251)) (node (lf 1531963) (lf 92364077432872) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 1099000915765919782) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 9002812830075578630164) (lf 8255135803) (lf 8255135803))) (node (node (lf 1826971) (lf 1080963977066709046) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 8043645201829859950636) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1004413780731969604) (lf 16443547845) (lf 16443547845)) (node (lf 3260675) (lf 8117369126630537445418) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 134156257230956) (lf 11208417415)) (node (lf 129205167022219) (lf 105557411659792) (lf 129205167022219) (lf 129205167022219)) (node (lf 8781650092566125297806) (lf 864793388137316410) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 97862440861704) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389073414974177288) (lf 3416479) (lf 9002956965054864048184) (lf 10035389073414974177288)) (node (lf 7852236853) (lf 963856087936040988) (lf 7852236853) (lf 7852236853)) (node (lf 117112149942421) (lf 122608834625544) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712114389) (lf 7748524300655548481548) (lf 16712114389) (lf 16712114389))) (node (node (lf 3959644179) (lf 94568939159596) (lf 1098989367538155594) (lf 3959644179)) (node (lf 35738222026797) (lf 7822284270745919422504) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827035) (lf 13289119814) (lf 1827035) (lf 1827035)) (node (lf 17248919773) (lf 7453376399873705295892) (lf 17248919773) (lf 17248919773))) (node (node (lf 1581217) (lf 963877535526600768) (lf 1581217) (lf 1581217)) (node (lf 127557309087940) (lf 9150666019036560490540) (lf 127557309087940) (lf 127557309087940)) (node (lf 66528037642343) (lf 1044943978019749958) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490065) (lf 12348522552) (lf 3490065) (lf 3490065)))) (node (node (node (lf 5033517067) (lf 3424597) (lf 891810588660383794) (lf 5033517067)) (node (lf 59927477723149) (lf 116553870311440) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728595) (lf 1116998268757835840) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242064) (lf 990906273405468680) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14161207443) (lf 105564055535632) (lf 1098989367538040892) (lf 14161207443)) (node (lf 101717107859607) (lf 954848888547278876) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 122604942229516) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 1098955282677694476) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 864786796906020910) (lf 8707908153360427843666) (lf 51129237020685)) (node (lf 1564859) (lf 8043744278822639026216) (lf 1564859) (lf 1564859)) (node (lf 13060808272824844976194) (lf 15839518828) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2105591) (lf 11140562982) (lf 2105591) (lf 2105591))) (node (node (lf 10847144907794660253702) (lf 981897979403911246) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 981897982089117834) (lf 8043735274921919152174) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175145189) (lf 1044950575089516626) (lf 16175145189) (lf 16175145189)) (node (lf 3195173) (lf 720956) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 129755660517446) (lf 1597575)) (node (lf 7046766631) (lf 954848888546885648) (lf 7046766631) (lf 7046766631)) (node (lf 59929625468997) (lf 1116998268757737524) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943819) (lf 936830091722391560) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217805837) (lf 3211625) (lf 1044932977064869938) (lf 42334217805837)) (node (lf 1071961176664227982) (lf 7600815248872875294748) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056095482002) (lf 1117009263874179148) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 114358605185036) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295474325) (lf 878304192388087836) (lf 909834882774548548) (lf 14295474325)) (node (lf 11511308765289750364200) (lf 7895981175048344272936) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12765696388745191374922) (lf 1004396186532397094) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 141303956283577) (lf 127553281785876) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 270351) (lf 116561319460916) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 819749695282135084) (lf 1663171) (lf 1663171)) (node (lf 860261) (lf 122608700391484) (lf 860261) (lf 860261)) (node (lf 1056833) (lf 9003056034351061729318) (lf 1056833) (lf 1056833)))) (node (node (node (lf 565253) (lf 3195205) (lf 127557442535506) (lf 565253)) (node (lf 32438747504683) (lf 94561490010128) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920481182758518798) (lf 1117012562409111604) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507057873069) (lf 13959299080) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3154239499) (lf 3178869) (lf 8707746009480191049784) (lf 3154239499)) (node (lf 8929061901273685835922) (lf 8855211860285916020764) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972254741) (lf 122604941836296) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306044981) (lf 909804095509331980) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14429905047) (lf 783718705078321192) (lf 9003074065242245660740) (lf 14429905047)) (node (lf 32439015923739) (lf 981877083783725096) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869901) (lf 909832139498405930) (lf 6241869901) (lf 6241869901)) (node (lf 2056411) (lf 882786895388966932) (lf 2056411) (lf 2056411))) (node (node (lf 1564815) (lf 102265520750650) (lf 1564815) (lf 1564815)) (node (lf 12027736546106338197510) (lf 954857684640301100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6912794663) (lf 1004423676336767044) (lf 6912794663) (lf 6912794663)) (node (lf 3482023) (lf 8117504234619358806058) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541129293831) (lf 3490125) (lf 8117396152626348228658) (lf 22541129293831)) (node (lf 8633913990596238000266) (lf 119852807651344) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465229) (lf 9150449853951027707962) (lf 5436465229) (lf 5436465229)) (node (lf 16175194287) (lf 936849882931986440) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 3506559) (lf 8707854095871248138296) (lf 1204243)) (node (lf 1499191) (lf 819740899189112860) (lf 1499191) (lf 1499191)) (node (lf 134705007206549) (lf 14965997576) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023543) (lf 909804096448970764) (lf 2023543) (lf 2023543))) (node (node (lf 10537361547) (lf 864785697394393132) (lf 945870276863344720) (lf 10537361547)) (node (lf 33539064438813) (lf 927833887450169384) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585337443753328720) (lf 13960208464) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 140754267570396) (lf 8560226080294565445652) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 3557138473) (lf 1116998268757762112) (lf 3557138473) (lf 3557138473)) (node (lf 15570960580) (lf 963865983540690990) (lf 15570960580) (lf 15570960580)) (node (lf 66528037642281) (lf 1004417079669555274) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277077) (lf 114361557975096) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13624254603) (lf 3359067) (lf 7674755359649806499890) (lf 13624254603)) (node (lf 129753983303820) (lf 954876376337989648) (lf 129753983303820) (lf 129753983303820)) (node (lf 63227757748243) (lf 7896161332227578953792) (lf 63227757748243) (lf 63227757748243)) (node (lf 132507192107217) (lf 129749620555784) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7748434236364146507923) (lf 113260637044752) (lf 115454627168316) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1116978477548535836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419557713690646) (lf 1004418175020449804) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66528440295481) (lf 9003074034455920082956) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85837127537679366701088780) (lf 954858789453594670) (lf 1062977062656868440) (lf 85837127537679366701088780)) (node (lf 11806208975238779568160) (lf 9150666016837537234984) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876163) (lf 122607492366386) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 115459861659686) (lf 2056439) (lf 2056439))) (node (node (lf 127005338443943) (lf 981901280086278228) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388921925) (lf 864791188308672564) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638241449) (lf 1099000918718709842) (lf 15638241449) (lf 15638241449)) (node (lf 3326245) (lf 16375513148) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3244331) (lf 13154058308) (lf 90119)) (node (lf 127005875364007) (lf 1080981571400237142) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710789) (lf 102259682132020) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063144) (lf 1099008064269221996) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624500363) (lf 3408225) (lf 9002920932959310135346) (lf 13624500363)) (node (lf 25841409253391) (lf 1080980466318344208) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953392339) (lf 9150548936441364922432) (lf 120410953392339) (lf 120410953392339)) (node (lf 141303419314385) (lf 7748299120674179547148) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 46732801187861) (lf 131952334995472) (lf 127550328864828) (lf 46732801187861)) (node (lf 1515577) (lf 9150539909450900865052) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 14966489108) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66527500640313) (lf 8560054943508725055508) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121506572230797) (lf 1080959579020197934) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624272032) (lf 819749693805723692) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892515) (lf 945860937054306354) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 134151559610406) (lf 2023647) (lf 2023647)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 127556905664586) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 819747494782369808) (lf 7046897705) (lf 7046897705)) (node (lf 100344827885064449117683724) (lf 131948912148532) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023324234301610) (lf 91263491948552) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 774704907278172292) (lf 3195245) (lf 882806686598266936) (lf 774704907278172292)) (node (lf 63225878437907) (lf 9150341751067296202780) (lf 63225878437907) (lf 63225878437907)) (node (lf 48933972369429) (lf 1117012562409111628) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662515) (lf 129751768203276) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838659603) (lf 107212853313564) (lf 8117504248913009967172) (lf 5838659603)) (node (lf 136901614297257) (lf 7084333443002902364200) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733439131) (lf 1004410480183771174) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284664) (lf 7305712375291212873748) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1319067) (lf 837769597188259894) (lf 1319067) (lf 1319067)) (node (lf 11953940561512599404548) (lf 7822257251347178405932) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 958565) (lf 12818513980) (lf 958565) (lf 958565)) (node (lf 17249018049) (lf 115460130095146) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1105927) (lf 3162439) (lf 15838576728) (lf 1105927)) (node (lf 96218878664843) (lf 954857684640038928) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912858267791) (lf 9150449851752004452406) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676909) (lf 15838576648) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745222791) (lf 3424633) (lf 8117504242315940200504) (lf 11745222791)) (node (lf 7852171315) (lf 7822203199355556839452) (lf 7852171315) (lf 7852171315)) (node (lf 64327135043605) (lf 1826824) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434528969722038816768052) (lf 7674728317161321299980) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 101165808402580) (lf 837761900606865448) (lf 936859779073704010) (lf 101165808402580)) (node (lf 138001260044443) (lf 7822239234749645635624) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241820701) (lf 12819251250) (lf 6241820701) (lf 6241820701)) (node (lf 16846250171) (lf 990873288056471572) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362346525) (lf 1116994973108994106) (lf 4362346525) (lf 4362346525)) (node (lf 15503909063) (lf 8855364991469339918380) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 1004413780866187334) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 114361155321906) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188972292932182022) (lf 3539279) (lf 97862440943666) (lf 1188972292932182022)) (node (lf 7315234859) (lf 954865381221548048) (lf 7315234859) (lf 7315234859)) (node (lf 62127843434513) (lf 8855392020763685584954) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 909834881834975240) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570453523) (lf 94568939094032) (lf 945863679390810172) (lf 5570453523)) (node (lf 65424633258023) (lf 8855274910680699322396) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098995421161226388) (lf 129755190755336) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130803) (lf 936825694213242892) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 963877534184423468) (lf 1062963868517204048) (lf 12550627467)) (node (lf 11658630518499585720364) (lf 1116985074618302504) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 843877) (lf 1564760) (lf 843877) (lf 843877)) (node (lf 1056887) (lf 9002956945263654748180) (lf 1056887) (lf 1056887))) (node (node (lf 1315106070263562244) (lf 116561319460940) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 99739700883462732043010058) (lf 7822257252446690033710) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803303) (lf 1062972121162809418) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 129754720993336) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 134153572876356) (lf 1106053)) (node (lf 8486322024707362447522) (lf 1117024662070427760) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928551710733) (lf 1116994970222805044) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742763) (lf 882782497342062600) (lf 7315742763) (lf 7315742763))) (node (node (lf 42332338626571) (lf 3514795) (lf 8560226096787239862322) (lf 42332338626571)) (node (lf 11142328850567594819598) (lf 6346436651858344083484) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410819158163) (lf 963883575726948428) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731837136) (lf 7748398199865981878284) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10182981059645083369476) (lf 774708756574732316) (lf 1098999263142838332) (lf 10182981059645083369476)) (node (lf 35737953558569) (lf 774711498374479912) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882133) (lf 1004413777510744084) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643491687329514818043960) (lf 107762072190996) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 121506572181645) (lf 100066497314868) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 927836086473228332) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 1044940128856637490) (lf 1990851) (lf 1990851)) (node (lf 9445859000902036996286) (lf 936839987327369254) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 73733) (lf 3375425) (lf 13959364688) (lf 73733)) (node (lf 12349415590) (lf 927833887449874448) (lf 12349415590) (lf 12349415590)) (node (lf 44535523139655) (lf 1117005965339246644) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722466349) (lf 1044928579017981960) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 774704907278172292) (lf 3285391) (lf 1044936275599523896) (lf 774704907278172292)) (node (lf 133603213631667) (lf 6862963500321660567580) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158341) (lf 9150539936938691559502) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315699) (lf 7231952416195958210572) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237127) (lf 954870333855924252) (lf 9002956971651933814852) (lf 1237127)) (node (lf 16711688377) (lf 819747494782468136) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675210) (lf 122606687289382) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 801722103438393364) (lf 2056315) (lf 2056315))) (node (node (lf 1826977) (lf 927841589735833654) (lf 1826977) (lf 1826977)) (node (lf 14295801989) (lf 864785691555921964) (lf 14295801989) (lf 14295801989)) (node (lf 15638241477) (lf 127556167467068) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 129753781469226) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 134155183489116) (lf 4765048839)) (node (lf 129204227498123) (lf 954858784151683088) (lf 129204227498123) (lf 129204227498123)) (node (lf 131405532684431) (lf 8855392018564662329398) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211047) (lf 909824986230177800) (lf 7584211047) (lf 7584211047))) (node (node (lf 9346855575561) (lf 3187075) (lf 945857082723811384) (lf 9346855575561)) (node (lf 7852204085) (lf 85767007666204) (lf 7852204085) (lf 7852204085)) (node (lf 134705007206611) (lf 14965768200) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641320661) (lf 8560172032700990390284) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269787) (lf 1080956280485314600) (lf 9002956974950468698186) (lf 1269787)) (node (lf 1126004372998013082) (lf 7084387486198430908456) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853149) (lf 1826876) (lf 14832853149) (lf 14832853149)) (node (lf 16846266589) (lf 882786896731209748) (lf 16846266589) (lf 16846266589))) (node (node (lf 532513) (lf 927848738507571264) (lf 532513) (lf 532513)) (node (lf 15637995717) (lf 8855401020266358947884) (lf 15637995717) (lf 15637995717)) (node (lf 15503777959) (lf 122608834773062) (lf 15503777959) (lf 15503777959)) (node (lf 3326221) (lf 127555295051826) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2885787659) (lf 3293523) (lf 9002893911361545863218) (lf 2885787659)) (node (lf 4094009357) (lf 1080969471201902608) (lf 4094009357) (lf 4094009357)) (node (lf 7583965201) (lf 963875879145537600) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991999184976) (lf 111056580591624) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013707411) (lf 13086654480) (lf 909835981346619452) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 8855301932278463594524) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106587207) (lf 1004393985764278284) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 9002956940865608237068) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286173) (lf 107214061076526) (lf 1044950569250914386) (lf 1286173)) (node (lf 516151) (lf 7896161319033439420456) (lf 516151) (lf 516151)) (node (lf 942183) (lf 15570821224) (lf 942183) (lf 942183)) (node (lf 974959) (lf 9003056024455457079316) (lf 974959) (lf 974959))) (node (node (lf 30239321546759) (lf 136352529055820) (lf 30239321546759) (lf 30239321546759)) (node (lf 129207314800843) (lf 954858784151928878) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835915945) (lf 1062972121565462608) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490079) (lf 13556596796) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 13288276038) (lf 1597573)) (node (lf 1384489) (lf 837755296490422288) (lf 1384489) (lf 1384489)) (node (lf 59929625501773) (lf 963875879145439284) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846266603) (lf 1062926485121237000) (lf 16846266603) (lf 16846266603))) (node (node (lf 24740957921293) (lf 3260771) (lf 8560235103986494619698) (lf 24740957921293)) (node (lf 855780147877691534) (lf 6862945485923151052828) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8043744303020015894674) (lf 963886874261880908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986913395) (lf 107761535320076) (lf 7986913395) (lf 7986913395))) (node (node (lf 14295408787) (lf 89620667072540) (lf 9002902928456405270596) (lf 14295408787)) (node (lf 66524816023605) (lf 774711499985092648) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398278219) (lf 1044940126843371540) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 115458653700116) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 990879889489084556) (lf 13086851124) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 680003) (lf 1080958476085526572) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 1004413779926663224) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 8117504232420335550502) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 134154378182736) (lf 4630618117)) (node (lf 127555698237606) (lf 1080956277062172688) (lf 127555698237606) (lf 127555698237606)) (node (lf 12322920481182758551622) (lf 1117009263874179124) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13429720636300764741676) (lf 13153894408) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1140973575) (lf 3482023) (lf 7748515317645549535288) (lf 1140973575)) (node (lf 1089973376620322978) (lf 7822194192156302082076) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672078421) (lf 9150666041026793046100) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528306159701) (lf 8707691942095406694412) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14429642899) (lf 1080971123422527516) (lf 8707854102468317904964) (lf 14429642899)) (node (lf 33539064487979) (lf 927833887449972776) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 12819185706) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13946292525157864652858) (lf 7305739396888977145876) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 1237135) (lf 1116999922186387510) (lf 1237135) (lf 1237135)) (node (lf 47834057990151) (lf 8855301941074556616748) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 1004417079266902084) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 936842186350624810) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 3375437) (lf 828760191998033970) (lf 13355901063)) (node (lf 6862972516324592599178) (lf 5100699664) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125265038) (lf 7822284280641524072506) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194347) (lf 990889780730806280) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035389081661512728588) (lf 3359103) (lf 1044936275599753272) (lf 10035389081661512728588)) (node (lf 64325524299797) (lf 981870486713958428) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704470319253) (lf 115461539381256) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641205973) (lf 8560181039900245147660) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 6107127827) (lf 94562496708652) (lf 8707854105766852788298) (lf 6107127827)) (node (lf 35738222026781) (lf 7896071247040891846696) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 14966898758) (lf 1827031) (lf 1827031)) (node (lf 16443613405) (lf 8117459186528457113620) (lf 16443613405) (lf 16443613405))) (node (node (lf 1368227) (lf 981891934036115520) (lf 1368227) (lf 1368227)) (node (lf 13960265924) (lf 864786790262145070) (lf 13960265924) (lf 13960265924)) (node (lf 62129454243881) (lf 1062972120894373958) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522833) (lf 107764488110136) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597722763) (lf 3408215) (lf 8117459203021131530290) (lf 9597722763)) (node (lf 130303739125901) (lf 117653516156944) (lf 130303739125901) (lf 130303739125901)) (node (lf 50033618231379) (lf 7822347334334842257472) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323209296) (lf 1044949469739221000) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013756563) (lf 107215269134352) (lf 990906273405468732) (lf 12013756563)) (node (lf 135802102669479) (lf 963856087936237596) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104419557713788998) (lf 1004410478438940684) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577650871) (lf 8707854071681992327180) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 878307492130979886) (lf 9003056058540317540434) (lf 51131384569877)) (node (lf 1564855) (lf 8855401018067335692328) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 16376127604) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 107763280150566) (lf 2105583) (lf 2105583))) (node (node (lf 10847144912192706764806) (lf 1080977171206242382) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1053955576127045770) (lf 8855392014166615818286) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789388457) (lf 1062972121699680338) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227941) (lf 14764703804) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3178809) (lf 134153707094086) (lf 1204363)) (node (lf 31338833174537) (lf 1116978477548142608) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458639373) (lf 113254932774964) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943787) (lf 1044916484389896200) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000834017446539126980612) (lf 3228009) (lf 1098976173398622258) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 7822176177757792567324) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 981902372551442508) (lf 1744981) (lf 1744981)) (node (lf 7718199347) (lf 115458116829196) (lf 7718199347) (lf 7718199347))) (node (node (lf 14295408773) (lf 864780749122306076) (lf 8117477227315245695044) (lf 14295408773)) (node (lf 106115288719529) (lf 8043555127638289121320) (lf 106115288719529) (lf 106115288719529)) (node (lf 12765561280206010400794) (lf 12819152934) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 136905641238713) (lf 129752305074196) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 221207) (lf 117660831105076) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 8855256905078282829868) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 108864469516348) (lf 7852630117) (lf 7852630117)) (node (lf 2105593) (lf 101166478721066) (lf 2105593) (lf 2105593)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 129756465823826) (lf 10000375941)) (node (lf 32438747488267) (lf 819749693805658128) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912858300615) (lf 1117024657037197364) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906726061) (lf 14093533192) (lf 15906726061) (lf 15906726061))) (node (node (lf 3154239495) (lf 3277173) (lf 9002893914660080746552) (lf 3154239495)) (node (lf 3825639475) (lf 9150359765465805717532) (lf 3825639475) (lf 3825639475)) (node (lf 64327403610133) (lf 122605478772744) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528305913909) (lf 945832893065166860) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12416376981) (lf 92369915904040) (lf 9002920943954426413126) (lf 12416376981)) (node (lf 67623924949035) (lf 1080956277062271016) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869853) (lf 1062954526829281322) (lf 6241869853) (lf 6241869853)) (node (lf 2056379) (lf 891794094777925652) (lf 2056379) (lf 2056379))) (node (node (lf 1826959) (lf 927843788759089210) (lf 1826959) (lf 1826959)) (node (lf 12027736550504384708614) (lf 963864884029259820) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 1044942878508122180) (lf 16040927463) (lf 16040927463)) (node (lf 3383707) (lf 101167015591986) (lf 3383707) (lf 3383707)))) (node (node (node (lf 22541129293829) (lf 3359055) (lf 9002839868166017318962) (lf 22541129293829)) (node (lf 8633913991695749628042) (lf 131948911951888) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843434573) (lf 954865381221695546) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943823) (lf 1044936275599491080) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422724115) (lf 3539327) (lf 8707908139066776682552) (lf 3422724115)) (node (lf 31339772698647) (lf 7822239228152575868956) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 120959097602056) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147479) (lf 8117477196528920117260) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550643867) (lf 878307491996762156) (lf 8117513262709334491216) (lf 12550643867)) (node (lf 35738221977645) (lf 954855485617045544) (lf 35738221977645) (lf 35738221977645)) (node (lf 1585317652275527712) (lf 14966980688) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 140754267504860) (lf 9002947938064399990804) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 3020234757) (lf 1116999922857476160) (lf 3020234757) (lf 3020234757)) (node (lf 1663051) (lf 1080959575597154350) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 1004418179181199434) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293461) (lf 115461069619256) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11476787339) (lf 3391835) (lf 7748542335944778924082) (lf 11476787339)) (node (lf 129753983303820) (lf 1080977167783411728) (lf 129753983303820) (lf 129753983303820)) (node (lf 102158438020456222141603906) (lf 8043735284817523802176) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192074449) (lf 1062977062656868360) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 113262784528400) (lf 990907372917112892) (lf 1220629)) (node (lf 9076653869361651925158) (lf 7822347314543632957468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419007622332438) (lf 122604942458892) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70926621122649) (lf 91269397528596) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 85837127663781805736280084) (lf 954858784151855150) (lf 1099005860212703320) (lf 85837127663781805736280084)) (node (lf 11806492703664705601592) (lf 783720896652492844) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876131) (lf 882810542271004722) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 11140792358) (lf 2056431) (lf 2056431))) (node (node (lf 100616656707719) (lf 1080980471888609364) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132727140427) (lf 954863182198259764) (lf 51132727140427) (lf 51132727140427)) (node (lf 16712081641) (lf 122610311200856) (lf 16712081641) (lf 16712081641)) (node (lf 3162407) (lf 108864805060676) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p39260 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19dc406c85110194aee05c828e869f0dd41a752b986ea1cfc1a752b782be065a95ac625010e097214ec37905394ace2cd85e0a5630a64957c6650cc2164a1d2c39107494ab60378242a5530f741ec844507954a9e95392a91d9a101c77b52a9a54e4aa42028ed0a557166c1d452a988164a9e7718edf083a3b12952c419082a100c88f52a39c66034c74952a18efa1dcc395529f8266141a94ec40d081244da94dc03725294a660d381b102894a5e03a8242a52b16841d548439106210a949c1a70362052a948c0e100720b6425991eb23e5225644187de901721143f0c82d0fc11efe2e787be900f16ac2e292529003144c2b047d38f461d7a371c46f039a1e64329837101720cd4442888b11b222dc3f5880d11ae1f4c45a928f051e035c06c86750cee08ec2dd804b00de00ac30785970486202c4038883118a1ee444a8801001a15d40fb81250dc606943b8814f0e5e0d3a947c65306e202e4146528d8f460e2a945c79908de158a944c0a30ec6014401352878b3e00bc90742418b46183c037920304824a1640287f2a5071a7425f80df021e0aa4940c8130fb549fe929879f0f1d49f61cd85590aae0f2a93dc7190e421e3a93cc075048149de123824907f1204e4678812a4eb169c2d1913c829b086c7bb4149829206a40a6527381f61272175c36f05d549c63e1883ca4670dac919526f80620e9a936c39b00a6032c1e5526b85e21efa934d125083a458a158c027026a0ac4180526780fa0fd2539c46f08c629ca932c36b0f3248d49229263905e498646c880ca4bf086c77f525d8ac605f492dc8870fc723543f1525983aa495e099814aa4ab1e64328843d0cee214442f52538e761ce42c952498a7e2f02058cf7b043638f2056c0ad002202c2108c1d70421453603e83f68f7f075c3df5129a06a101c8104eed9dda44a492491189ddb453420484071dd945368a684211db50e361b9838ca4a316b438f8606a49f068406b524d8e7a153c3af524b82a6148a924c40f080e3b1a923c6530ced491632981ed051d11562ac80cb08a9490e03e83f8a4831d042468532a47f48fc894841f1dd948fe20e84231d8d45a677491690842449a91ec5ab0c32192291dc1cf246648e62b19237906a2236447888ca46b0dbc1879233839e0e12918c36f03da194c14781a305d948be01f80eb004d48b609881d50642052a915c73502b20d0a914c3750e8e489e32b878ea44b17b439152238daa1d72910c6b101f60ae20cdc6a10b261ba436d41998332069c0cd52058aea481431b521f8592131c06f8110a43b16740f3521b8b7a013c1df52198106161c2c2858104be058c0135217843648560f2921380c623463fa87c391a21f0a908c65d0d1d483e16a827103d11cb639f878e8e531cb43ba8728a41b1e843ac520b91521fda904c22903c9481e3d6883aa40b22944678892a40700d413981e88fbb07440a347b790821edc3ee810aa403029c0c18189038147fe41f88a9918a22a28fec2d50d9147ee3db88bf0d9147e637b813d060147de3578749057547d625980e1022147ce2d382d903d147c637b813d0a0d47be08891ed8ff222bc3ee51eb8ff21edc3ee810ea3d31c5438d878ea3cf196c34751e5835606a414e87850605478e32e829ca3c31cf429951df80f6029a8edc39d23b518e62e2822d05ea015410946358c7215a431a51dd82821a4e09f81c08d1b1a343bb8692a3b7189404383f6a3b31d1c1a551d78ada177a075c0ed01d6070222ac66708a90a6e1bc829aa3ab063c3b051918ab2199c22c47638306062405181c101d646423b0c7610ee61d8a8c8c1d70152009c0c18189232146be0ed91aea3a7156422a51d1a36e0702401c803109b220c42651cf8ee219dc46b885191b222c2423c8cf10a11eb63d6884690b722dc42d51c38732470a402c8cf1009214e4248852a39b102c80451cb8eee1dfc3ad51c982660702436c7b710d922762dc83bc8f631ec444e51c78bc215bc36048498f6221228e2c7011d51470e2da84df07650a5e1bc82968fff233c3ff481f8ffe233c40f4815902a231440351c18b7617828dfc0db237b222c8ddc8b70fa546e609b813b004d04d609c8135004d46de097812d004d0e2e1b9838aa36b1cf40b08532a36702e406c47bf80b2084a1c1c36b07051ef632984690f3202e40e68563110a222c3df87bd10fa1f4c45a852301ae103c33a4c5981de0ae25a6c77b0eee091c14d4b4396860c5c184831516992d0e5a18c4706162d6a5a1c30d06322d0a5dace8b04e63eba5d4cbb506be0d4c5d4853b174d2ed68d98c5906b214ec5da4c598a7631628d9cbb323630d6462b4a839512144454151af81de1a9c15c51ad835206c40cb51ab83a246a6098814aa34f05740b083f8a34b469486284212165469620784092179468e3bd8779030a062c0e051a1835606cc0cb519f83ae160c1578214a0bf417c8cf9196a0b7416c16582bf20c93aae75582c71d81467e16782bf20d546763bd877304960d3a82fc2cb20bd46661659198a3370b1c7e05197a32e417e16a82c120bd466616a8fe8a32f415c16390b0a0b7416c16090a8a32b1dec3bc919380a2464602a81c0a31f1de43b9816b0a65463619281310291462e02083b2a31300fc0905187894612d47b14e0b805e00e401a8e0aa30b4614779841f22f14616210841d1de1) (ReplayFast.packedGroup 6 0x4a5605d80d8a513026c61452799d4a41441368faca4ef030c14b526f8cba0a6292ec0fb0d620aea92ac00f00360482371c3750dc548fe1bc933ea477075c9715235807e4a2214ac3790529480601f9200a44f0e7497042b186ee0ac28e3c599238d1ef629e87bca44b075c9a1522386ee4afa90fc3792561485e0e4925ca3fb00bc90b51f383ae4c8a400c795100147962d391fca3670dac91d5169a47e45a246fc46324a92376207929c91b7108494d48d980624aaa46bc73b244d23561b892ba900f075c40348d387224a52120c2730481233e1c8926e9193184c93c48c5873a49da45fc1ad23c922761c9889c916f00e48f948b58f3a48d2447c03b243d220e374922490cb1e7c911438586d60e12146c37105190fb61ca83ec9073072c8d943b987260ee21dfc393077d0bb61b782ec851f0dc414743e9872a0fa2177c36f05dd0ba61b782e885170dc4145438186d60e021bfc36b06fd0df61b5837c874f0e441d343a387220e8a1d5c3910755120e1cb848287770e4c1dd43bd87260ef223fc39708fd12061cb84808fb320e43ec4837907220da408c83910211f5e41c87d6834b223c0d247e7911e1f9a42ec88f10b920b644788648fab223c3ea400d905a00323fec82d0ff91f3e41687ce8f9320b43e447b991061ee23e6c8830f9921be441886e915f22dc45a4863916e218a43ac8c910e92066464881890f3232443c40e991aa03a243fc8d510fd21ce46a887290b3235442c482391aa208a40bc8d5102d1fc646c87f08f7723643dd487d91b221f242fc8d910bd208646c8820913322bc45f482b915e20aa42ac8c510a91f2e46287ca8fdf233c3f747ab919e1eaa434c8cf10d11dc646f8770912f236c3b8489391ba1dc23f8c8d70ee11cde46987368aeb225c2ba47ef912615d23f5c8990ae906963f781a48fb31fc40d247bb8fd60692074c7d901d100363dd800c8f731ee400647b58f6a00323d9c7b300191ebe3d7800c8f571eac006520f8b3e483a9a6c04309b60eca1a0c36d06810d0e1b6834287cf0e541f343eb872a0faa242c3970909461e25e9186a6430e64990531d8aaa4c72988c1cf26214bfe1ba92fea3c315548f0518b8732462a94fc557253d4b6e0ec92daa5930dd496452d1873e4b42935c5cf24d54a2e0e6928aa6971e7491952978c264a5a933c39d24cd49ce3589272a4870e7492152038b46480a8fbc1db23ed48ae1b6922aa29b0e748a6521b8726486a920c5552481478e1bc91e2a3b30dd48ec51b58a9e46d214cc37905310a7e1bc829e88b3156422c425783b2095a12dc1d904b509660ec82588a5f155429743b387320eca1fdc39d07f50fd61ce83f487e70e741f94c5983b63162229c55908a511462ac845088af156422b42ff86ee0bfa181c37706050c161bb8304892b0e7c24a435186ea0d421a5c37506950d261ba83488427075c109420f83ae083a10ac1d7042909760ec825c856b076c15a42b983b60ae224ec39f0939125e1cf8496841b075c106450b8aae142a284c5570a11141e2ab850685fb0ddc17e430186ee0c025a6c0c316990af60ed82bc856f076c15b42bb83b60aea12fc1d904bd0f2e1cd83ca87ef0e741fb43f9873a0fe224dc39f0935140e2ab85028a0b155c282438986e60e221c3c373070d14de2aa85368a67155429945318aaa14c229ac5550a69469e1ce91a6a6330e6c98c531386524c4a967c39f259d4ad60ec92b4a51b074c94651f18aae47c2910c1db244147e61bb91f88c73075c31c53498086470a9a3c09918514d1632e8690a6871efc10985c507b14d0607881208fdb1fb40d2533f81e203ac94f926ca67b00ec1d4533b90160ea23efc8830fbe043a99cc133028921ee447887a9037232440d533780a2070299ac65d0d154cce098833302914cc60e88144a65f057c0c8532d8d8e4cae1d4884311814ca606f92eea64f07541c55325912a2302991c051262e0842990c5b307654c7e31d86410b254c760b491e0a63701641ec42958f1e0a540e0531980b2173c1e55317818e030c01343a987220ea298ac585003a0842989c3770dda04c418053118f3a1582539c46914e54c3e78d8ff702e63a8a8cec16723393d3e7a784a5097e12ec7a6530d86ae4c227a7d30d096612bc7a7530d9ec2131c895530b8e7a153c3ae4499873e1262984c54725bd4c1e09992e6a60b12cc89647e9839222440bf88390fd14b7e0e792dea607056439a930188ee148297fc73f06954bf632c86570b254bee1bb813105f94be644488c79192231a97bc1c90a8e158297ac5c50c0d3b9620384211dc94bce7b69139096245ca978c7750efa1d62977c3910076043c40583a889331ac424c52ed873e0e6427352eb82ba028c0c852e98f4219143ad52e78aae1bcc1e38508a5cb3d2488184b121d941068078f210962410224cc0fb09314b8e3d09227259a164a970c3d907ba10fc1e552df8f3a158491b8382a5bb054c23b851ea5b70e743128592869b0dd41a652d9834e4b5e0d88142a5ab1f74969c1d103620652968c0f109354b3e2aa855709294b362e685c90f1d31a65838c6906ae320a965c39f01e21262964c73f0699318e63a8afd06ae318a913c7a1244d4b1e1cf8498a58b16e402692c38bc20194960c8a10f8f220c3e352bf82620c0a95ec1d70b8a083a428c0b906de194c3cc846f248a)) (q (ReplayFast.packedGroup 6 0x30ee32980b910ce217c3eb8811116230ea9d9c653017222144459261237622bc61dd28f1876035a9c0c7750efa1d7a456c7cf1159300e7518e97080a3a6a3b1c85f08750bbe1228278812b29840e693ed134a268c04a93e3183a1e74a05876317320bbc6148c030f424e041bc93b30a8a14f461b8c3d0aaa46d40b0873d249a14d4246863b229a4c7c06592cd23c54ece1bc87a127c630743ce81cd134a268c6b68ff70ac60d544458c0f2376057c39f92c901ae1d7c3ae80b30d4e478c966931ea7031e845cc8be127660d54607815f0e7e4ae43af807b0c76096a601ca6117320bbc9f18c1d0f3a073429c81870ac64e0444583552376303c06b93ef06ea1cfc96487a1257202cc05d8be100f6478c617865d015615643c7801305f61aac15c42efa7c630743ce81cd19e633c474a8355181e1e840af873f25920a8461493fb0a72158c444888b103646ec06b93ef0166068c5f091e30cba07ac3c786dd05f60bbc6014763a8164fb404a93e3183a1e7453081cd134a505c05280a318524744a0d8d6b1ada158c8d9888b060e46ec06b93ef01662f848f1876325a9506e29e8c3d0f42191492651d1983a1e744d289a30a72061c0c68563111646ec06b93ef016602ec5f08c2f06f215648e8540b94c2506ca05541f847a3e82a0ec4092019506e0459416a833074495b5417812a50563228282a8271bbc3c7541187c2503e32a843aa81b1d0c1a693f78d561e3a9f1c1d316831ea41c548c58caa0a3204aca61039a4fb461f93f7012a23145cc8c2908e6199c065829b168201ec0558029007e4f8c29c853d187a05840e88194a7c718bc3cc928b25c6221c4458859115e10ac33a8673045216a432781e7280e4aca5a0cc3f173230a43178799039a3a9c30d928d27f6192460e85390b564b8c8d98ea504520c1c11c8b40918b025453081cd27ee0de461f93ed134a268c9468c1d185211cc2ac866701960a749f1829b181e091c46293fb014a09dc3b18761281a151429e8c37187a1b6436891b502c21cf429a92db091e0824013540d8f3246cc18392d4a7f73a8c9fd8198812b298404a940ba5122e6261dc26d0ce902560458a61039a4fdc61f93ed185211cc33380cb05364eb4607928d183a23140cc93fb012a09843cc928b2366222c4578c3b0cea19cc32782270b3a0784a04c5e1280f1ec43fa4c3b8c5210843b093492011231606586670a7215442a7928b186e30f4462888508b221f41e08c3aa80b20d44468564a7c7057c9f15403806e02829fbd3f717c15006a00841f081a4002a00d009081240929ffc62304bd4ff63a3834ea7ef30fc3298a6101724fb43cc928d183a09a406b87d123761f549308833117223549a5867703d60c1c2e98221046e2d02134d28d183a1e64329808b27ee2e649fe8675116222ec9308837251e09a49c453fd84ea09b49c49263251d4fde3cc93f7251614e40cc8c2927f7151408e8c36a7f307440a5534fa69e065a9fbc653110a222c93088af251e19d411d862904fd4fd605c8653257d4fc612293ad03664ae29f6cc2915b615245308099038a4fb49f893ed27e71ea499353f1983a1e742b1888b23764fbc5f0865d038a1e742b1888b23764fbc5f0938101ae0d8c1ab80b317324eb460753ef8172035a9f6cc2915b615245308099038a30fc239928b111646ec9f58c1d276e035c1b18357016602e45cc8c0f17c2199c9d653eb8f464c9a9f4c2450ee61ddc1a781b327594f9e44588af2376221493080b90ca6491c46a822301b14f968f0922125914f8e12293e1a75a1dfc1a753dfa4420d329eec61b04b147262ab91c8a7b7072c04d93aea7b3046c08a8026a7af07e418181b723c54f560e79380a6d74dac33a53d3890e4a7a453c7b1114d4f4607f93cf860e05229e6c297053a198412e53cb8ffa21129e4d2610fa14f1e39a83e10a454f16060843ca7871ea49d453c18e9214da9dfc6030d214ea60ea93a8a4b7072423780972516496c44581a12376035a9dec6430b254eee0d581b702854ee6372812b09f94ede2379380a76b04c4180537d8ca24df29d9c0b9275d4ec601f80a8a75f0e0c9c580d6a757194c9d553ad848a0a6a9d5d38f26de19d29d4c32b07194e9e301868ca74b06ac0db814498774c0c61d524fa49e06029d1c5c504214e869c58382a73f058429a539d8342194421d539ba41618da92dc1c924b54e660e8811d03254e5e05d86510cea22e4416843d076a0f5a9cac16b0e9214d29c9c3c108ae19e63c285088ce719e43b48672a72307242b1538f838e4e363cd8382a7171f5441a53898f3a0e0a9c3c64b08b1496e945925b03014e162b1888d101d4e0e07f8144a7031e7491c8382a6ff04c40a3537d817610ea9bdc8af0ced4de62a48c28a6ef402420a8ea2a6eb104c74b53738302496c2b153718e7a14d29b7c83711754db67f084bb1fad4dae9b28564a6d3194433b53678ac64d9644688b8a6c7217c3e853618cba0a6a9afc6670535410632a828e9e9f3d3c820535d9c8238dc25d8e48a6b703649acd2bb0ced4d5e4368840a6ab04740a25353a5164d468de80d8a69f058461e53438f7622128dfc1cd08d6026c8df8562a67f1ee43f5532d8b864c8e2d58606a5c711bc8df928aa5c3069444952bf81ae19d495dc7d711754ac62d2932ca55716ac97a529d8cb61a2294dc3c10a11) (q (ReplayFast.packedGroup 6 0x38047018d89058e00bca915527805e013403287c30fea549c7028d8f2a53169c16381e6aa4f013403287c10f5a16e4a8e83bf09de37eaa92c77b0f121c8ca928dcc812b33ac04a8cc8aa4b37546c08dd9012b1c041638094aa474874a90c8d100c9547e46881e4aa3b166438092c4aa3721bc3fd55198f561f04032551789da4b1c6c3551586ee0de4a89c5cf00b20852a88c5ff0e45543e2c080190429543630c9242aa17006405442ef85de05faa84c5af2699541e03887fb0f9a0282a82c43f23b5540e61e81e8aa0317c411954ff86ea0de430d93210022097aa7ec5b529f91b0e3fc88990d8553f626c918aa9f70dd41bb80fb0d620af2a7cc5af231553de00180050486205415554f586ea0de4a7054f386ea0de49ee54f1821e4c9699286c6a9df1a9c15b54ed80de0282a75c331029553a635294e78b5a1b6aa72c18f2311538e3808a60a9c301ec12b54df8b72537602683bea9b700e4a6954d98ef61e2439552b38b724acaa6bc69f01ce120aa6ac77b0f121c9aa69d1eb03cd53460f494cf8d8e533644c87f8a99752fc19954c98d3a1b1aa63cb39061e3052a62c1b9035a052aa61c6a525a153060dc81ad028952fe3bd87890e4552f63298674a9771e6c9d7c1cb275d52e69e581e4a96f07640eb8298a96b1e94300868aa7ef1abc9fb54b38dc20a8c18682e8a86b009c98b9434a96300e40f054af85360a7412481fd0b25503e060940e8aeb21b42ba54ad88e60f72a55d29f29531dd43c2868aa94f07541c354a580ca23440f354a3809600c403294a1a4e20e92a4fc16b0e9214caa4ec79f0daa1c9a9c5d38b0709526e37a8304a93314f41f0845d2291525e3bb9195053952560e6846504d1225e372812b05d9208e4118896a92716a41d454919c6608a47f2466f9112222c46388af0e221dbc337548fa3721422917c07b03b248baa46c2731d4943861398e92a1bf438486f870523054386380870721c1522e04e8ea6a91309c482853698bba4da2a43d04704e63a82a42c13d0a15455e36f870ca23f4a9c46e911f0842455aa41c0f901ea0702a40d1531de61024899547f832e4adc0ae825ca30b4614898547d801e00640574a8188d61174540547b86ea057c0e04c1d8192196c60e547982be0d3a657ccaf08ca2a22659ccb308de118c54054778cce032c22b54759d2a09947d05473879e08caa20c12b288151c6a25905ea8df01eca35c61b04b5498e931828ca713073c9c44cb3995211746594a8da8d62a342348a7aa8db057c964546b88d611bc6544a6586122992a34c4df0db5519e35386daa8cb072c947879b24c220bc1c2524f838a1f543f3924ea8c746f406b546182be509261bc799039a30daa2fc12b0dca069440e82eaa8bb031c102829ca8b7045c08f8026a31f1dcc8c75459890e141aa2bc04b03ed510e3339442a8ab0a5c0db8304a8a704740ca545190c6222aa27c2a3245551361518342a89703bc15a5449827a1422a23d317053914c61cf839d0a6151161518fc0a887032c14e54418dca0baaa1fc14b0292047c8db543d8fb2219a9b1d36301b150ee18f838d28731dd43bb9430a86f00fc8ef40a7807e029aa1ac247053550ce099929aa7bf07e414c82970f0a4f7aa18c1f9053a4f7e0db8302a31f05ac9ef918ea85f05541a1542d848a4d7e065935ea857027ca14c7cf1089506e3d8883ca81b07ac2e9823698531e0c3af4a6194c230a42358094a70b010499053798e8e09341a7534f86ea50327a2d1091e8a131c87453478c8a02b295fc6450d1d4a261e28452a3a346dc0a55129a252400a714c5790b121b6a61fc24b285130be43c8888983b0f1422b4c0f9cee08747144b998ac646f49f74adb83a2065a4d2c87f110d268e1c1818105df1f9c41a42698176035a04aca61012a26944d193eb183a09a45cc8d5f1aba3fc41b1835515b6303c0af873f25724b24177807b185e096c61f865d0f424844348878f0d56170498f4c3f812a09a45cc93eb183a29847f8836315b60d54607815f25720bbc617807b187e30a4055862f0052010401f90351c7a400c78a86490b5216ac2d89033206e08a490e84c7187b4f2c1d44c378ca202ec95f4c2f8c362f86138903485df02545cc92891d3909a69f58a61268e09a461480a3014a022c60e81cd012a26944d1879d23a240c4a0d85450a7a30fc61b8c3d02c24784920848f004e0bbc81a93f50c8e18fc13b8be10b26082490f42efa06218a420e876109a6400a134c0951d3a09a45f082ef181e4de461f8c29185e14e42a2853d269e107c0cc8c37187a069c80184d523c130be04a90312516153c4428c3d10fa1cd40ac93c70a4630bc1ef845484d330743ce80951d3a073405c8269187e1e84322868f04fe192c3bf823b0ebe0a3429c9384a7d307440c853798f421914908534795b609849f58c1d14c2073404a8ff106ae303c9a3808b26f22f841228fa5257206cc0b58167053630f4325865d0cc2199c61f83fb185e1e6c81080bb07ca4a5c1f080d7257e20143ea88a5117218dc2cb8676a6f3298456d93eb183a4d1c04581cd27de46ec445879d26f2158a9f0d3e9048a0e2c0d381ab27c14d1e04a8adb268e3a72a14c2ad004d509e0b592b8a84b091495c542382b60574013534f8a7214f49a7542182661422a0bc87f10c1502e0af92b8a7f70ed49f6c5d307b1) (ReplayFast.packedGroup 6 0x12a464c55bd8b664d32addc5550a222c2aadcc4d52b2556de1d593cb2a7956d62ab85550ab20fd41f9801f0b1212726e1cdc3108956ce2aa8559010e18941fd55b18d4e0aeaad7c5550ab20fd41f980110af20ecaad6c43d2b571da42b155a991321b02ad3c5570aaa49caad2c03d29720eaaad1c41f0755231606088c4ab4306ec0d7814aa4c7565c2b152338f3a48cc060865524c5567e0dd81af02891f2e3e587c4ab3b1e6c32881cb08ce566e9bd8384ab331e64237928b2b2f4d9433b47b38f961eca411c7351046513a9bdd37b1065547ea8f8068ab2b03c424e55938aae1554ac852cf8d4a4b3aac8c0f1092d563e1d491fba3f62102939c39f24e5563616c81e6ab1733e498c8ceeab1315542ac95338c320fcaa00c60d0b4254ca601d4011805561e7418f1308123c3aac2c1d5065e0e32ac1c47108ad560697c870caaff1e94395472d8f421cb2abec32506054a0606f869d0592043c94082aaaaf70e8ca0dd41b0bbd088638382210bc1467e178919f057155e602781f4aaef1714aa45575843a07da959c071081a4acaab9c273116d55c616382d91c35557e137955eaadf47bc901556d8f0a1a22ab3c4750a72559aab5c2d504de07a2ab4c73d0a5d559e2978517081a3262ab1c517193147d6ab191f4aacb186c3245563912a230436455618b06084aaafc2d302e647bc0f4555d8c320fdaaadc2612479556638086c0aaaf096caaac5810421554e31283f8aaa3501c0f2406d872e039403687aaaa9f4e6c0f2554d90d222f4364554b8b7201341de554985e2084aaa3c73f0eb5515e2dd9456aa8b16e42f0554385e20ae28f5d1eb240555060998504aa7f10841d354858dee5212a9ec03d03d154ee01a802f1c1d07c607382c1055607c40f45539807e0484a9bc01f015d546e29292d0aa2f007c05542a98b4e1a740f382a903e3204c3f941ef83de07c499f49a3838e268aa7dc0e70d3e1212a04c4070c1a18da005c00b05554c963cb870d1bf70e14466c8371199370e3f0810e9b331eac3ed42bd85420af42d485a71b850af66a894f719e2341415e86fb281253ec16c84c7007a3664130951b116d36660568d6102de1a6c99291f4857b53ec15e84b1098e380c6fd42bd807a545ca5882bd05b2079c3fd88951b3205bc08954d3803202aa6ccc37506ee54d415a42bda96200f415e8d9929a554d6009801f015136661ba8377059a3662a58d4b1012954ce1d591ff0c65545ea04837506ee545c34a82b6aa2f0ddc1b9833305b200f410b9516857b037415e4d99a9de3662a04c37506ee5022a8dd51b1ac154ae04a821b1989546e25980e123d5543e34d86c8a9ef0dd41bb944aa96308646a55409856e1a9c6bb532984e60792959c51707d5482e9058632913f0cdca7b485590aa227a6fac5b90bbd214e42983e89b9b2344a584dbf8d4a4b1a6d7c37506f2367a68fcdcd03cd025668f9409012936ae35285929b4f1a0c91e42bd81c20dd41bb94fb057a1a9c6fd4d9f850609e430d825e9b370ddc1bc92bd045a352a048c0910f55330e0188cc29a7f34fc4504d9586ea0ddc1bc82592a1e095a69ec59d0b5236fa04ac0951a7a347a6c7c6192299363626393289b0f00e411294a49aff160c1074d3daa2a0f62664cdf5199235fc1608d9a9a771a9407884d7258d3326a8d8cc9058234ec69e8db09b03127c1d44d3d807a54543ab8d9f1b56369c25a83a91a7a333269dcdaf04523312664cdf52a2a36546c08d8f1a7608a46644d3b9a7600f46c381e49a770984a798d3b04c635ea6c3c5b10ff61fd442187b107524acc24f86fb0db61a943ab8d8709523632a93c37706e6532aa8dcdf5058e351aa8bc1e723f61fe2703cc3d03cd381631587ee9c0301340324df586ea0ddc1bc8de5856e0ad42c18dd9803608526c0c37506ee36026e1c37506ee370ca778d7e9b033604a778dd89bab01ec12f4dcd8ff6210c1d34dc9808e01926c8ccc3074d350e2c082149a7f0134a974d3d805e01346614ceb809a5482673c37506f2334e312808704bd330e422889d8f92019204acd1f2a2a0dd41bb8379012a15dc2ca85790af616bc2da85b3041e085410b80470032006c12f82bd19860eb444e8dd91c0a36547038d43072616e4017860f04ce07943f987ad0fde0efc34f84ed258e37ea44ec37506ee0af41bc825f113a36046c78d3b1b220e4c2dc802f0c1e099c0f287f30f5a1fbc1df869b2a2d22761ba8377057a06e43c4889d0a124b1c6698ce72a4e12946e44ce78e0254aa669c69d1baa37d401782c709de129407381e72a36120a44ecdcd1c020e4c34e837506f2097c2dc8ce70f5a1fbc669889d1a7e10b430683f71a79339e3f98ce5805e0b1c90e4cd38b720e4c3d687ef113a184c307842d07ee3792661cceb19ce334c6728cc31992183c1c985b904ce1a7416387ef0fe6078aa98d52103c954be3e38064aa5b183c3f7552b805e4b12a93cdd51b023764017869d058e1c0436394cd24390256a9380951a3d549e68f9409837206b41bb837928124af2a92c61307d1548e00783b2a81308b40a54095aa2a06e40d6814500860ecc1ed845b0129380e1ba837729dd3626436884a99b71674a04921c8f7b056439a87bc812b1e24a8a81b906ea1dec0d6837706e6052c0a2934909aa1c8ca258333042e54946c48ce5012a336a6c4c04d2a4e)))) (q (q (ReplayFast.packedGroup 6 0x16ec2dc8d451a5207d468983ab058233920fac1bb035e052c0dd81af270616e42dd85670ba6567c0fa8d33005e347468791af05e234a42db87fb03ca09c467245b78b6e1f1c6924d1d8b7616e41d582d51a39344e2ab85591a450eae2dc85bb0756344a695c22903cd15c6a6681e6875716ec2dc83ab0ae2343a1d5d5c50755345601c810e875734541d585b90b76159c7038229198133860c78552875716e42dd849f0756343c9678ce11a56128c68a43ab8b7216ec25284b71a560eac6d9959e99c3127c2dc85bb0ba64b3c69584a70942038c1d594fd19c1348e6c193191a4534ae2ab85591a5a4c646e54d259b9249f2660c5570ab2335498c8cc08ae31ad42dc85bb0ef21e1c2e985709a3b355c672c5570ab24c6469245718e46538c68941f583ea375cacf80e31ae215542db85710ace16ec2dc8d0f19c254346958dad1a52348c93e8047003237cc660802f19ca1fcc3fd88431bd2347403a87ab01ce34b4adc95931b0234526f4c781036a186c13b834d04b936b66b88d458aae156498c85b91aad34d65ca853f155533862ab85592b1507d60718d710aae15640fa85bb0b72562c6b881f50b76375c2dc8d0f0b6e567c670859d0f0206d41a7944b05e234a468e8d2524fa098c16a80471be633040f18cef805e5482670c03f19bb09dc309c07b015507d66b8959f1bae038c66e8d030c2634d410e85552a1a37a4ad38dfd072e1674676802f009601943e087c30ffe1fd40fa945703ca0a1416e826118b251bc34a8dad1a89184e2aa950d1bd2569c6fe83971ae216740f582f119de343c62c8d450d2a184c3f78ced0f8208a40178e0099bb375c3bc878719c21c8cacf82f128961e040da834f2b3e15642ab931901c635c46778cf919ba08a4017951d19fd33be13b8dff28dd33866eb80e31ae21de43c3872323fa338266eccdd1c12333a670c59d19de33fc65e821d0e0233828fecd710aaa54346f982331a9e0b542aa8559166a298459e8b370e020f846f04e0985aa538a703c03d1c0d37fe03d803f01de076c3bc81af0f0e0bc462c838b0b1e009c0fd8723066537de03d825a9baf375c3ab8d6c9baf567c0718cf31bae37dc2aa950d1ab5375e6eb8d629bef571428b8d710aae15542ac83d9263208cc6f98b63080a354a6f9c21d1a4133860178ce09bc71f244274ddf89521014ab14ddb809652926ebc4d72b25365e1148cc69aeb07349714d418b2e54b268cc4cf259d341e01592c488f3007c09040e381c635c46ba8d9708f234646998d072b6a37da699c5570ab216ec2dc8d329a0f375cad98d410b3a15542ac8d070c120fca6ebd5b31a8200d43f98dcf19d1341e1cb88050fde4ab434f869b066a364c65d8e0888f311e46834da585e2083223dc04b23f911e66cb860f00de038cad98d751a8200d46b8859d011609f42aa85592b6a0fd41f98d63003216042bc927d1aae16e423c8423084235b49a68d5288f30e5c2ab85550ab22f045dd8bbf08f60edc23c933e9b2f038cad98d389a8309cc1328d409aeb5624071c0e32b3e365c01a8d710b3a356c6ba82731b4a103c306939a9b4b373c6634d97806a35c42ce95bd1aa6369442287fd1a9e375c13782d51b2d36966d987571b4a377c6f484af0751375e3ab8d789ba313746bc4dcf8b3a48226e3c59d03c934ce6eb93191a6536f630d825c9b671344ac94dad8c261fba6d2c409074d368e0e7879d070a48dc9884da1a8520e9a6cec53f15f934c66f0855b1bb934ae2ab85590b7616e469593191b8d34bea1e843a9a2b155c2ac85bb0b72349c98c8db28f6b0e546be80e70f69146e28d851925c1338602592c281c7038c6704d138aae156469793191b9d343e2ab85591a6a4c646ed4ce18f021de43ae43e580864c821d5c5570ab216ec2dc8d3126323742071c0e31a1e4d2468a8d131b7a102401b8d710b364b3c6f98071072a155c2aa85591b3a325c64c8c8d075611e423d83e510761eac3f78047076e33826ced2cf1be6128c6ff4d139a2a1e046ce8da11a264b3c25a8df09a2710340458d129b4312a4ab34d9d881a4b3c0458781035e06d42aa8db90a2e559c2a3819715f13456967808b1bbe378c6da841f0952344e0d781b50aaa326429f819715e93446314875e9a1f4b3c04581af036a155468a8d0f0326344428b8d9d160612846894d9d9a1e34549678d110f02151cab34d978b3a361601a81e881c7038c6834d7d8a2e53ea670c5b724fa374265dc6a7102f03bc15d47cfa35e364a071cd71093e137c26b8d7d0116155c0d781b50aaa065c0718dbb1b7236d46de8d9d0a2e05e458486d52b75038e01a859d075200d42ce883b108a211c43487cf0ffa54f40f28227043a08a440b840900e2028465d8dad1b4a145c07148179b460b0440b40e38d6a53ec07188179a56365c6c280e585e246ba071d4fb081201c41f380a107d6027c2b981c50176121407180e5102e32ee0bc8ce0902f32ec16d88170fd935f601a859d0aae15641378d9d1b5a36a46d28da30a2e568c41d87ff108e21a495994fb0ada15cc6be848508fe46bc00484ef05ba368498c95751a49573e2d4953cab9b1eb44348483090215bc1f083b8a3eb013c2de83bc90db1a6c8fa47b590da1ed2ae5d2f90e2157263c087790eb5571e0dd81af2b720512ae2c1bb035e570e9a48144ab832b3c29f8c24ab7f) (q (ReplayFast.packedGroup 6 0x58b2b4ed2cd042956062899580ad370aec1825699873e0e642705697917e139ab4ac1b306a15a4e2e98232ad23180c1ec568f82460c12b46c61f04b15a2e2a49216ad130c1c117545583b2075c0ed9454ad0f07b444b56858eee1e14a88568381de53921c0c1c706c20e02b40c4910d6559fe0e684650ac94c4618b9310acfb160c2c48668acf72e3c1f08b94acf3152c9205677892246d2b36d67715560d5c5c4523b8f1a1dfc3c5878525fa48ec0ec81db2cd959de1b08353155d59d618082ff02720842b39c16704b559b6b368304ace315245e1566f834e0e2ab36c1b106a159ae3688758ac4b15245c6413d827a5892b34d25d23e1599eb3092b2ac4b4b9cb1256658b7e181ab31c02f2426373ab30c6150c914fee33193faacbf07ec02d56578662595ab2ed451086d596e2c99659873e0e6c281543b827a0c148f888bf83b60e7c3588592863f0c7ca1d81f9117d595e3bb87850c0a1caab2ac3112a71594e18b8b0e8ecf1a9436d471389124a7a387c7130ece1c3ab28c48923e1593e1928214ac9b003c10a564b819a0702b24c1c9143156063ca86bf0a8a560291cc1cf06c248e2b23c4231d9558d628496350a05591603f825aa82f4f1ca0b9410ac87206c1755581ab021572b20d25d09cd4e7e2a7939e8f671ecc05048238dc2208ab1fc7950ac958f609e83049cfb103c73e55bb88d656eab1dc12b09f5208e1b788228fd31fa42b1563988de118c52256378f2a2df2b1ac13709351f0e0d883048f5f018c3e187aeac670d7ca0252398a9248e2b18c79d247348e41bf562f8f321592b16c7990ab958ae40d82ecac5316e466d5627868a0702b12d4492c470f0433451a5a34a3adc75784071d61588655e8361172d39fe73f8e71081e3852a8fc02f2a3d4c461b09310ac3f05ac0b1849aac3b00bc6e7804d24250c0e09e8302ac371ddc9d45571807a55c2abcc5bd2af158660e880acac2f456477d8409227558567b582c52139584ea41849aaae352e4ae94e21aae238841628e5aac2321f49e3560f88ea1322b06c099162d582e26894e4ac134c649368296985b30b42328a5e94c7298c1868a54ac0b58145b5560780aa084a654c07d015532866548511194131e6639845d18f1581622e8b64ac07016410842f580aa0bd253fca7f08ba29e2b00c3812bff233438855fd8f82018aafdc7770f0a1caaafcc639038157de98d8212abd757ac5d08309177157d620388ce85eb0bd410955f3807e0512af8c40f087550160e79404abdf20ecaf6c7ad077d57ae1868317173557a6370870ca4ef11048ed9276abcf15440565311a62248dc1bf54058f3a50141bf55e58cce11caaf1c703230157863bb87850e45572eae58564abbf07e4abe55398dc21c428adc465178d44f697c85649763118c5d84d99831e54e23dac0710f6904466cc81109dfb44f48ad84091df949de334927707ed577607982b89b1b11048a642c985923632a0dd41b074d576e1488258abb3056c07e523583ae48d20f8c69f03e155be01a956ea3d700d48f55435a96e50d2a57d2af295d0ac62c782b0a3731bbc8dc4dff8a7637faaafc59f0d810aa616382a8a80300d4aaf4d3d880e5002664cd3d1991361e1668d86a91b52348284c3788ce30da9d5c79b27554a0e1649282abaf12ecadb55638b7e558a99fc1cd267d4b162d492c49a5716746955329806a4ca2396c3750e5950262d09408a92f031ca4b5411818250429e3c159278d57560e593eea76f07349db52dd8a864b72922c3712489574e2d495d2aa5b04e4a96558386c64e3a704c49f1c11373e0178dcea8af088ca2b557d826255f2a9dc65b2b05236e01e953a87230e4446d48d9872223621bfc79d06fd51be13b946ea987135ca614c1d88e230728dac5552369574e01e83a6aba3005400b92fcab93166c46755c58b52130c962486d896621b2addc46516b956e625e83a8ab6f16941d455b38a4a0fe29e6d3cd04ad46e62c8858f2372009c1e48508ab4f03ac09054498dee5122ad1c5bf0b821e3aac9c245284d562e03d8077053556162b19451087955d60b08532aacf07449aa55638c2a16ac2c9553d80a60702a96c1ff060510e605d8465087154868178e4101a63a82690c0df1a413d7e7af82c505b242427afcf5f058e3caaa8ed51d214a0b64799551d858e0b147b7506da22e0b1c83654fba59a464c10954e3a7ee0aeaa63c1d70736173c9294de98a2237a2730ce5505823982a52c35306ae2b5216dc2a305b550f631280870a9e0fe29fdc65f0b254cfe05c846f28c64a2a8d9c79d23654b8e05d84670ca210f2295c0850a560fe2962c03d2b6d4b0e03d825ca5671ddc3bf8758a55b1e7c39152858f4e5612904c53d251547f60e9838ca3df1944acc4e09894e12fc25e8dc5259e36e26ffc50d260626942af417f839205fa6f4c79522ad372e4488837269521b601c82d910d90f8e3d687ef07c6552a6e4c517081a2be26d6c5570aaa152429f8c9e9613155c2aa8af70a7a2c22689d5c51a25360e26f959e9b0321a42414d4589de535a699c0df058a4bba694c51116dd3496352849c9a471a9caa14d21807247bc0f34cad995a11945434d1da98e2ffa689d3fb0b6d343e9c295c88aeb15d424148c9916e4a144644ce5aa9621343fd45b78aae15646ab93191a410eae077812083eb16ec2dc8cc10452) (ReplayFast.packedGroup 6 0x5e560e58382af27194c33a880d051d5e469c580d6aed300e40f38109a3da0422b90c6a5092946c68d8972117220d4c5d3572186be0d5460451b1976646c460a4f91aed25c847c853a1a742036aba9d7532012413c2638f1aaf1f130c80254bb88ce52eab6cc1db025a04c4b6c55ffabfe0e12bc6d009207612c478d578b8c420fca9ccc831105e206c410939905d55e262a88760af0f1dfc3b9868aaf0b1dfc3b981130d155e0e2f485f524a559a6b3491f8af031dcc3be8722aeff1df43a692acaefb1dfc3b9868eaef717cc2f39252aef304c418241138bd617dc929410d9a2635c2002c113000a0432bbbc5ab0b02185c93d8606a4c71e640e4926282eb05d40bc8f0ca2430e6c89057758a8e14ec5765773898e30f2adcc02d2b7121b62d3886cac0719f4b9a53c58caa4f12aedc61f2bb5575e01895d69a5700bc69553298b464ca2687d4fd1a1d4e7e39e939e8e271bbc38943038dee0c0a9cbc5cf2c05363630e8d8ca553119c9cb47df81c21f7a625d6e925512d165a28c4b2ee631d2625c30f0636312abb9c31318815c2eb85962e9d63106c2008eb0aee33f9c7eb84211d2544862e385929ddb3bb48908413083610047624eb3aee23acc209841b1d5d3ace759842121695dc686590bd082a3adabb7c7950ac145468ff83a2a16710048594ef1a2623bc42049150aedb3674653576bade21c143839052ae9b10441ff9000976b5d345da82651d4d5da67c884bb097a3c82bb3d4fd05055d965dd846317855d8e30e83f2ae032ebcb808ab2a2435d8c201841522415d8e76883fd1dc55d862df8668aebf30f4801575d8b561922badcaeb0a7e31faa66d4cd0d955d660d885329db7101476d4d1f8b5200f468f575797ce2fac1ab8ac6aeab31b41b18af4aa0700f4a81532b8b4a00ec263932b0d955d1620c841f20055816b0284692e895d4eba98f2109823c3aba9c4c50986403aba8c21d1ee95d3e2e4820e8ce319c4b7d53678f324d9c33a573dae7a5bea7c5cf8b1c652d165b38b5306222d12ba6c26717695d2e82882291c8d5d268d98b14ae8f46cc5a9574588c62d72ba1c5c7088a19a2338d36f0ce15d06b9e938cae7f073c0e48a98ae7b4dbcb7b552580ea5492b9dc4a7097245cab9cc4bf096e12947b15737a63a5572b9ac5b32cc130f6ae785a9007a30f2b99c31b06262e6a711c2251c455cc633d83dcae5f038425892eea797573c9e595d2a30700bc03088d103d1397e2d390549c5716748c14e25ae5e389411382191c5538967128e5eae5f08947c5c22904363e2a89dc59d0b4616a489d572d8b920842b95d055098e3c7a712c21d1c495ca62dd9727843a336ab92c5a70b52403ab91c69d0d915c8682484c71e313e468079007097e3c3a7c1cf831f2239127c1c22904363e0ab8fc2271c895c767898f1b1e1e377c78b5537802654da7c8c229043a388a713cf911cca08747134f91843608a47c8571b9c82086c7bf57199f5a098c7fc57179c8208a482249a386ae268ab8ac79924c5303e607822904363e62b89c2912d4d3de6026804b1ef14e6e139939a94cb1ac4532570f84e63a72b86d70f2e195c46200841320015c3e13882631f5d5c367d082671ff55c2e3cc9596a6f71e6c9bd938eae13221493088c4ae0f0c448d257058a7e32624d1c15113455c0e75b84032189117e22f9410ae030d5c1b18ba4adab1e5cb6a8384adff1e343c59483a906125a057c015004202bab7ecf63095e3d420bfc1530a7e05fab7dc79b07095be6750900720461024ab8c5a92ae10ba637082e88553037c15456f78f3619d2b7ad043200e408c6ef9038ade758b49b2d3650ce55bc67f090450e0641229b5c79926d55bbe0e7879d0aca48dc9c446718f3619c2b76d36f271959ce97f967325915bae36f84f6add30e6c1cc83d8adcf0e6c1cc83d6adcb03ec27356e3848a51e2b70c24504f55b7e07886b2ac47171cb1156dd90320b6ab2dc7132cb55b6e3ca8511227a37a2b6cc2b90b1e46dab6bc1b1036e02248db56b98f1a1e2c30f825f2d7201fc0e05399833e0d0a9b9c54b0eb14a9e07f8148a2ab05849cc511f839a4dca77acef5081e455246ed2a7223e2374211841f22414dce04c854926e55b56466870eada7076413c56d1809e07da50bc36106a6285ab67c8cd22ad5b360e78564ad8f191c2c956afad8e29ba99bc78d0f165abc99b8214a4731e7491c56cba8a2158aae5c7950dbe1444ae556c987825122532c0fb0935298e5328a6314e12996532831706222942532ca6514c15b16237846b18e5071e0e396c4ad8f11a453456c586c25802b61c015004202a2b60c47307ad5afe1e2805aaa17003ca85566b8efe1ddcb3556bd86b63172b5dc24b01115906ad89640ad73020cb4b56b78a7e31c2b5ac6db0eb15ace2e383ca98b71a9c15c4ae795ce306c62d835b15dd5ac629f8c88ac031e5cb0052158efe0d34b4b5213805e48520f0c02f24260782b57c0552d39314636f86e118a15a5e30f825ea91f5964a47515d8d4e5a5a8a3d147224a45746ef9162a5534aa42e383d898f317241194c0d98f2118c2348c6a95cf2b9c56c835718192b9e1b0835315cd5a763c6877f0f161ddcb4e56ad8c3a0fdab55c07900ee0702addd5bb145e117451656a9801e004406656a78c3e096ab52c2a328815a8e2a48b5ead43020c0e0569fa6ca))) (q (ReplayFast.packedGroup 6 0x4b1cc3e84ed3105621e8358e210836108c84d9887212a4b1c2769888b10f4234c4484ef079a41da83cd06b081e108cc4598871c4200cc20d908b212609cc1cb80e120f20f346e79075009a5874c46c7f3011e1eaac43d08130fa426a838c597258e13b4838987d310d41c62cb9070b11741ac71080330836103c21184a720e64b1c276988930fa620e83e85a307a60f348429071b10641c2c44d08d0b460f4c1e690a1310f41dcc41c2292fd2537a839c41b211209cc1e983cd212e41cc83fcdcf045233aa835ce210836103c21185890af60ecc008988320d612fc2539885079a41fc1e983f9310e42842929096a0ff41fc3529086b10f16241fb83f9085a621c35285252145621e2cb907304525fa4aa55885a11a41f4ad99088b107106c2079079211662062cb83cd20ea420411483f72fd210b4aa55079a1160f4c84e506b8af60ecc00885890d2a388420d840f084641ac2d19079211a41f4ad990892a3f0384a009064a0f30f4c1e690a1210a41e4ad983f707f2013484b842d0a2a03842779807090941ae7108e4b8b2e00cc1398dcf04521feca8f88950f8e026403280090215388607f841b081e108c8358e571ca20f4c72c8e551c4261940098e4a877321241dc4e4b8846395c2d1840f1c9e61fc72980e12802392a710c5a31c42396c9018701299941ae72b8e4f20d661940098e55094e394cc3fc6a530fb149424d506b9cb612fc72a4f25858e0b5416c8f249e6b3cd416282d320d53cd67a482c11e6961ee0fc829cb0f306dc0d5811f02895ede37697b6b0ef151c8d953a183960d8c04b93a0b0eb0caca535873838a02649fa538f86ae4e3ab0ec2292c3961c60ca94fd032161be0388179081a0282c36c525298561ae1519056a827155ca09586988ce5d020cec5b10c9105661f0873502b24f1c4d28881033a218c21d586786c229821a0c151068153c634d80e129e1619626c98638b6a0ecaab5c5a72ad521ce7cf8fbf066e3f5206dc62f2ded035606a819d01b5158625c84b71e41132e2b084cb10e6221aa5dc0bb29755a8629e83e113494d8e05d936325c526962b189a50a45473620391cc86871dac1a143898f520e229b2c73f0fa5447e235911ea3fb11bc9b2928a8f4f1e9c8fe561381965f44b09425784ae01fcb50586186364d2ac2fc219043638ca711ce231ee56176329985b8f3237ec2379596b0b31e646fd846f2765615e2c08589057659d2c2ac9cd1392009a768c419082e3b42c29c61907f13bde2098ef6b0a3128c25d8eeeb09f16042bc8606b09b16142be86068aff161c2bf8606af330764bcc584ba3e21efac24d449272e0c0ac23c6010f4a0c9c3955845a5fa1a2a905c5a324164ca2c21c5bb0bbd61060b98acc9def0e848b4841508223bdac1fc60f0c6d05d60ba8e8302ee3a52c1ed42b119d60ee27794de8ae3169c2b8950eb07311a4bf3583781c212cc34d8484b06b010405458338b3a08a46e794072a8960c63d4868aadbb5b7441252379bf648dcb7d487790fe21dac17c6d70d9e164ac16c3790cca1e3ac15d2fd0d21604e0b49812b053116c1eb58278d4a1a8494f582582664cc28fec32323f9608ec05859307de14d2c10c6a30d4a55d2c0fc16b0e920d32c0ec6eb25352336466870ab0371a9494f57fb873a16c4bfd58198bfe1a42c0bc3c128661e14228581580860ecac09c165004d60463898592b01f1cf429b53c182d64f02c06c1b308a5602e3a087450b2560262d384ab05aa543ac03cd890775601604283f8b00717043778592b0030104bffc07d01515ff630b86190a5d5fee30c8592aff321bc46057f78b021922bdac7a52f695fd616c8d2aafe7131c16c8004afe3134496857ef89a2546abf6c07700fa474a0aac6eb253d01ce4028073048605543d557eb8056018a617c7f3185d5fa642787ad0ffa30be44d8dcf0c5e37d227ed62f185e13f2bf3c7990ac55f962cf8630ac63073cb1857e38d9a1b4c9fd57e186ee1bb43c757df83d60a729dec63d2779554e0439552aa2f17cc2f385928043004ca8b4015802a00840555193a3260852beed7dd147a027450a57dd8132026c55557db8de61422becc39f09164c5abebc65d23c65f26be48298afab4fdc15b54d18b4e5342afcd5f923c55f4e00c80c30426478abe8c6ad0d521e3abe7c6ef0f1e1ab428557cdaaba476cbe5c0c305355f26061825caf8f171410957c5865e2bf2be1c6a30d421e3ab67c1cb0f2e5b3c1c257c18f4a4842820c0c120815efe37486e70b255b1e31f96c6af7b19442338674a717072c9c557bba19e436c25790b8af73072c05d879b0ca2119c9ad57b78652488abdac6eb0e455ece2ff957ea7174e2c06c57b1866208c2bd7c6ed2bbd0a9615282eaaf5317b4bd456358e7a1ce43be92ad0daa1b4cb1a83c724a55eb622d8690af571b5495657a58c8a4cd26fdc7992f4937a63ca83171bf637a21f8c3f108b15ea62fc9252a48f1e7c3ac5245878251da406c5dd0f2602e4923880d24895e9e3c9846f2f4a222444588c7115e1c243b78676af4b07342378564af4735446b38d6b1a9a12d48d857a18d9a4ab2249c6eb0a1101a6249853680cf01a40008066af3f412482784b5201d5e762e5878ead6b15e42c496b4af37046c08a8379262e07040ae93d8ad6b1cecb5a579983ae0a7abcbc1cb2e8134962758d2509c5) (q (ReplayFast.packedGroup 6 0xb548334965860e0c8419289d312960d4c0e782292c011e9e29889fd0b1e00943d389b1057251b44e0873505460e7c942815513a627ec18483530dca4e641bf47a78f3e163c01286ed0f4e274c98982bb0e7e51e43af941904ee51bc4b2835f03a204c4bdb8d4f0529623ead8925d01ee4782c45c5770b06179cc2258898d5a1252bdac5ff2f69621e194937eb10b1efca215653962a594c591547b83a251ea87dc1d50f520c841c650cda19a0b2c87d588385aa3cd2c40c7550e9e1e3ac3fc5b12c4d612ebe8849aad53111cb54581186424beab5dc1672d753cce0e4853f0fd136ae29e85490a8a2c0a1e3c39b078e36ac79958078c2a185c3c7564bad56592a8f5c5a923d55fa61e3943b8dee50eab59c65d210158fe2898b38ac4f4abc2c9861b05350be617c9626ac7b29ec2898a74abc71d2c3a784eaab5b1d443aa84eaab531bb4a4e556f88aa35028add15b14915476a2196ad2a3955569f58332aa3f03ec8f850c3880e430aa8ed1db0531546e124827aa9bf1e7c39554b98d4a126aa15c6cd0da6164a8f5c03d23d54cee2358a5ea3d752e41d44f49abc645f20a3c1d12f36051a7a2cf4523d63cf425d8f48a3d712f425f90eca17f510c8ed50a186f2030c04281c0a11f4a0c847509d8a2614345bc509b8f46551a84bd0b7094a42fa849c623069942462e586eb07950e461c88037285541ce30d90729c37162470d508b87360f1cc0850898a2631b2842c51118dd420e01d83a6a1031e84348507d850601ec13d50798eea1e1434850758c8a09ea3efc4a70fbd002e19b800b048541ce6de825900fe0a72703c5a91c0d41c6817903320d71c0481b4fc58cb65aca7dac6eb0e553ece81b902f0976400a799c6eb0a0d3cc60e4853f0ac53cbe2e28e549e53119405d95ac86270c4c5fe4f05839a58fa72cc7a12669395e23694bc9cab04c4b034e53a6760012728c27104de3a9a727c6f72c79392e2928a649c4307549bf4e1b8492487a110c5bb0441087e025821e88fb01341cb87ad0f5611f4a6f4d41b0964c62085c4a7021534261929512843f087c0324c2f899e61fa425c3f907725552294c6210a520fe22cac5f32f7d0ee6aa9935f07e90346040844307e9033e10992bd00a20a6a039c4211f8638841dc841b081e108c039908d1e5641f49a684db269254242ca857b2122423ca8d90890aea422a039ce210772103c1e980731e52421472790812692421c3808273306501ce1e98e21077235047998e1b1e5e165c039884b1e5901ce710804d0056165c1dc84231e6234241c984750a4a554c7828273045201bc307961d185e5fa43d580d1019e01cca6f812701d303a43f64d4187a638841da840f08464d240218d412146395c850909b0b3e15d484a84d501e20ecc2bd90709a834d241e98e2108364d3426d85950af215eca8d8d411f6a396484e90a5006a013427784a50d36392c3f9956b20d1392e3d68869077611fc216851507e535061e98e210726103c2dc8e4b1ca2427c72a951d0d3608a40438c2f1a823eca728c5751cb6212e11497e9307515d627785b90e02129434d857500120efcad4884a9c97394c139983321321c0484943b98772388672883cd1f8921c634d94d08aeb1a6c2cf84ef0e02120c43488bd0d810ee62ba8e210772133424f841b05b255cc3fc88991c9621c47dad08907a6425a725c59f20d621c62cf950e8aeb38841dc84cd09b2127c84f90990216396a1dcce210836108c84683b92146134c72b909b10e242521dcc4231cae108c1dc840f2106021c7da826d1c42127c72543b99c42127c20d840f08460ee42ba9073099a134c841908d214618947da826d079a41dc725c04d0b3e392a839ce511f9215d483c9075009a388424f842321361364839909ea0eb41e41e69074a0f315d4710842320f221c2085c0e1072e00cc085487181c20e5c24f8033079a47ac085c04d09de21c42b783bf109e1f843e4800d0216023403051eba0ee136483d507981c2388424f951e90e30384019804d09de120cc4188709ca3106c7e34e4d872e0134277800d10e2120a2bac41b1ca2388421183b91cae133426c8609093e394c72d8e55072e03842cf869b079a0f4c7268e5909de16e42ba43b99c42108c1dc90791cae133472950798772388483c84cd1f9141e6211840f08360ee4c428e21093e420c84a83f709a641e421f859f20ee01341398e4b85b255cc240d1830ff6026444a80048773388424f841b081e108c07083b9210642341fc83f70a2a10b421f8e5720ee426c02684ef09010ee60708e21093e106c20784d91c9639441e983cd1cb639547278e591c9a1a6c1fb85b909de10b41dc84829c97388426c80e1093e03fc20d82731c9647ac94890a507a63d7a240d807090141ce070839700660b64ab98091aade02443f943b9877221aa835d0930e021b2a710c41b081e108c710906b0026037400f83b30af216d42d7907308ea6214a8e9079097e547e16c91eaa0f3421cad990a2a0e741ac00983b30b5e15e400f8e21081e41e4839951db1024272839d06b002638841d985af0b6a0374019951d094e41caa8ec0ff1c9654748f550798836422c844908f094e392a835d079083641acc4390890b46547ac43d07920d638841e98e4b212e03842d1940120d1620e3f087c902160264030506bb10e41ac710841b081e) (ReplayFast.packedGroup 6 0xe6c80b804d073a408c1cf90391aca15f4b73845b07b24f244f484f5121211c42ff868313c227bc82381cd1e0a02ec2d08885111657d43dd91bb107601b406b49098afa19bc10b839b07320f64c2689ed139e4a144d6823d061e27322bec39b07320f64b73857d0046162c00b839d073e401c81c902313aa1014204904720863a8434186490eae02a413090492522063c78c48e58b520792337c90907360e641ec85d32dce116c3cc866f0e1e565c3cc96cd2c5e08f40e4928d124d1c3e329865112f662444f0466f87360e641ec88e50c0a19bc48485d32dce116c387962d111622bc3cc86770ca619444fc989113191c3e29c853d13562832337c9090f322394b73845b0cde232c44696cd30ea08f2337c9090f320e6c1cc83d90ba65b9c22d89510dba1dbc36f96590cde27ec2a289ba8cdf254436e96590dbe1dac484879907360e641ec85d32dce116c1cf89d70e1e1ad497684e101fe14e4b1688850cde21f42a58551140624c40a9924b081e485a4ebc6e10dba596436f89b313ae48b411e49d78dba596436f8317133d2546484879907360e641ec85d32dce116c388830712a25b34b17823d03860e1a4eac399073a274e80384072045262690383a892a30e644a8888b115e2624203900693130e6c1cc83d90ba62424b73845b0ce525461ce902292130e6c1cc83d911ca180c30296e71212283c4f6845b039a3c14239888b312246ec4c480b907320e7480390230812035a4a2c5a104da18cc8ff88ce92831df43b9872691cb0e6c1cc83d92dce23944a8984d250a08f44e78945061225024e7c39b07320f64c2696e72f6e11ccc48931492a35b9c1cd839907b223942ff895312a243ec11e8317128125464a98945061a2502472c5d308b60e6c1cf89510bfe23944a981cd0f2a3c14ae58889129a231ca42953912892546c268951250a08f447289cd839648da4ddd69f0ced25de2de96d092bf1df43ad49218136035247bc96513c1215e29e9416847b24844d589d710ae022c3c8823d13b625dc47b8025003a008c00b933f0a7a6152490c857011608f44ed88f70f2225dc29c933e90af08f44ed88f70f2225dc42b8539267e23dc1cf895f13ae46d4490495f91ee257c28a879112ee08f44ed88f70a724a2c4429261251e08ec4e685530f7a502c4dd495f8aa224864e680991241215e47b95f9039a1e444bb823d13b6194c1cc839f13564e0c4eb86292b564dac29d96e313a6138436a89de847b009400e8023002e6154b0888f72bf207344e7853910ae1e843c889770b1e009411e864512be275ca0883e1282e218442f89bb10fe221439f85630abe1d6c3b287952496277c49086d528da274c15c86ed13a9257e32287910046162c1ce839f2782097c13e423d91ee57e40e6879112ee0e741cf895f01364fbc8c887d1047a217c4dd94113125273ec4d88578f4223dc0118017015202ac322885713a615443af873f137657e42a8839d273e275c3c889770a7a505c4e79499036606aca294857873a4e7c4eb808b0f2225dc05c81cd2bf2215cb08c9cf08e2259242bc54128220f84430885f10ae21fc44284250ac6157c25187650a3957e622d846f08ca276c4b289ce93ab14344ea496587360e744b255ab8f2225dc32988f7278f0734237936693ab59644ea538387320e7446e89cc9e4b3c9479a535b8f2602ec23386510bba4d6a9a1c2f704254aa6942890a9dc707349b541d383a60e1a3c8d3eb0f213af67e682c7209d26ae1ce839f2ad1216e3d1966f25911e463c8865d25511e461cf839d0f22275c9e089bb06da1554c4e853911ee0734c4889cf139a118495480bb06f21e848da873d0a9624843c7853713a602640a881a70362216c4ef87952706485a42dd7e10dd626ac4ea850d02564d0c2af4791b13a14e447b81cd3122273c4e68461255202ec1f087910c52215c214809b0c8a257a42bc85710b6217c44595ab08751e46c4889cf139a0f84c4e853911ee073423092a9073a57e43c88563110a222c9e391bb12be026c77198991d791e463c88795266a17fc4ef53c7b122273c43e93c71376091413f55f9b13a23dc0e69891139e273423092a906f2008c00b80ab0152063c0c681872c224cd40a28149037606dcafc589db122273c4e68023002e0e74c4d80a90a62275c29e83e120495b8e28893c913a9584629e9891139e1e443b985632dc62214b0889bab1370e641ce8c02b13309d4a4a41598a7a0562c4bc6052dd14aa64e688f73122273c4ed846707320e742398799255218a489456998daa5a62c4ac0991ae962463339890b1274f044eb589187360e740658458a9330e6c1ce865b08b150668b69131095e45ea9e4c39b073e55029ccc1cd1bfd259632d84508f4f12c48af453182c214c20a7c7a702c227f40af89c10366053c4b289d312021e740e78735273227c423296a113cd4e661cd839d08b2199c32d898113fe1ef44f34965a7c625928c8d495279223124b2c7a7036605844fe839b073a259422989f12932279a4b2c9ff0f4e06cc480815f138205844fe839b073a279c23987bd12c9398606591908f4f1e9c4ce4965a32226023d3c58f0afa162c3d386db0ec2259439f947928321d7413b87a10c9125962be858f0f4e1b6c500802507360e7c4e082bb03a2065482f813f0a0a27ec36f85111cc225944d882a3213e))))) (q (q (q (ReplayFast.packedGroup 6 0x425c25d84a321a90aae34f82aa886b074496b819087cf4a4c964439d8a1a1444500438f93f6144c50443238bba473a0b8c331029103a61c785110a1a0e7429c839f086a03a4191855107cd03a61ce838f086a144428680e90b16026416081708b174aa4477823c87cf46d41f345738aa224e21dbc79b0ced0e761c785390a2227bcb7485d30bfe27b4387959911f50e3e9e482ef85de27ec29c851314120e74498838f0fda275a177c2ef14121e541db44f1881243d21dbc39d076e24c2177c39d126214e437d9285047a152c501886113e60bbc47540e9a79203a4278839d126113ce88184a321d90e7629c8399073a0e7c2a8939f13f627a4501851314124a1411e84f311d627cc1f090f309464392279c58f0a262824942823d03a200940118017133e0d4c4e1946d05725b64194814a89e303a427884f30ad3154449344f38a1a279a278c511073a03a421a8323273e154429c850d07cf0e641cd8a0113fa4a141f384858bfe0f621f3c23d0f3a073c4ff983908d22214445885f10fa46ec45783e7090a27c49ce887e890b27fc1cc839b31222604480865327da56621f3c3e113e262444c089011cae103caea43238a720e641cf850d0a2224bc49c9285047a073c3cf854b0daa24cc27380ff12320d7c1a98323122224741f0873f12561d6c97498910c5224dc47b891481d303a428883e6886b265c278840912150f9e07493c90a261e544fd83b793d2240c2a58a0302a614e488f809908d6485c169899e871f275c177c361133d03a60b793c9004a005c1cf80e9071e0edc4cb84f1121610244f382ef094604847a143b782de0e741cf850d14024a1411e8357076e27021c7c16f0a720e741cf89fb14124a1411e838f06ae270c1dbd3c10aa50e3e942823d0f3a0e641cd88eb13e60bbc1c78a0302a63ccc22d846307aa17fc503438f83920e741cf93c1138605443f4845d13d10bbe1cc839f094e12f487340e9a7920bbc074854b140503a6177849f07360e7c07484f102e20e3c27782d505a63b6426e8e84871f0b541698eef09ba3a1a0b8c0230b160e641cf817109de3b2461e826106c6098c3c8825b1d1d05c6011858b07320e6c7618c3d04c609841b189ad1d1903a624f839907360e741cf848502e603a41918171223613bc8894323873a0e7c19184ef1eb20b5426e914e86470e6c1ce8f5505aa137489f40e982e6127c2c7802507320e6c1ce839f01d213bc1c784dd1dba3d2c13785a92a060d8416582b9057608f41918f36871f13bc24f839907360e3c88b82d504de00d4438438f80e2163c012839b006e10241d2883b108a210442387fd11320fac2b485730d823c9c137950313be0d8486082b9064208f2074c49f07320e6c1cf896509ba03a48a1911505aa05c61378c3c81d305cc0b881c909e60e641cf80e9225e0b5401a85a7299a55aa074c071071e0e7c01b8409074a20ec420884711320fac1f385690ae60edc21a86c10f5637e4074496582e6163c0128399073a0e7c76e8f4d04de30f41b082cb05720aec11e8f3906474f041918a0c890b127c1cd839f132e01c4485803708120e9441d8841108e21a444c83eb0ad215cc24286c122061b544f74485893e13bc24280e11e7e137436090f092170e641cd839f21ce13bc87148ff88da61ca177cd2f02a64f2429c81c91e5a0bbc50489f33122260c475836306ae259c4e186d50f3e1cfc4f492e90eb6281c31488f78ca611a49b348eb92064edc9ea8a0708b62592177d3c902a634bc796890b05de23dc27888eb11fe02644f048ebb12223ac04c897a91ef0d844b742ef85de23dc477c36111dd23de29c87ed87320e6cc1493d489e30e6c1cf8ebb09de3afa177c0b90f3a0dac0e48153093e14e41cc839f0daa139c07f82ef06c213c43f687bb0fc622140be8f312516026422d88f713d913c61cc839b073e13c42798d6485df0bbcbca490b8f3a072429c89f93122242c4c689ef013211ac5cc4f2d83921e4411e8f2d250a26340ea8371255202e41c383070642517c4db4f2d847a4a145044ed581324cfa697d3c90a7221824cbc39b073a0e7c87784ef21e521860a9839907360e7c0e4886113de1b5494284e7047a03fc3ce899706c260a43f448618392054c22e8ed5047a34bc942886114113b5622e83e10392054c3ce8563110a21f476a885f10fd3b563ce81c907320e7c50486d509ce03fc3f483611da934be3c8823d250a263243fc5230a3e1db4277843690c30f841b894110caa03044308d2f10fe13c428f4f2787360e7c84c84ef20f53bc68438ead081241ba76ec39b073e3cb42778f269dab4f244cf4d65a22a0e6c1cf8d651da93b2e2888a609acb025c61e4a0f844a381a40ac2191efd0bfe37682fe8557039c19b82ab102a4a5a4efc2cb2b9d276e2d495a493330474271496f933262444b74909a902242488e840f1d95275e942823c92a33bc44a8911d081a3b2a4eac36127d608f24e7c6e308de4f9a484c407121126b63c8825a92a3101420f8edc9213108476e466f8c1a101c31945858dda611a2bec4091d4113d604b8ea080db0c9415c401d87320e6cb7383d90cde01b4720857d0732401c0188217003a1614112821b1fc23dfc27a95491f9515f634188fb13aa411a27ac39f20721a7c1cc90070b0a613492886fb209212bc16392b080db39041cc90070062) (q (ReplayFast.packedGroup 6 0x75c0ec94b724de0a5c47187850c961ddc3bf8907016606cca2a8351275223cc3cc81d911ea073c0ac88e706aa3e94133974082b323d40e788f311e205641b781db03ae07648328fb705ce3e3a0acc8f311fa076447096d304f6363c47c939f02b2241219ac9850686076c0eb81d9296e0a5c3c2877f036651541a88335128e250c28d893e866b0d0c19a94b70f0a51543bb8349275226a21a4c343296e075c0ec83350692076c3bf829703660d444dc89930a370a8c7e34349ac3652da19ac985068623a40eb81d90f3a0d2419a851b271226dca5b82970f0a192c0599455136226ba28dc34903b607647e383371f490cd619a879d06f623a40ec8911135a253c28d8357127a24d4b69827b296e363c4f5864b273e0564505451b817607340eb81d9296e0a5c3c2864b0efe06cc0db9455136a5a243ce836b06fe58c441a8539105a10f421d83b507be142429a8a0514161b94095851a86930d0c1a481db03ae0764a5b926f052e1dfcb4a89c4922323a40eb81d924de27da1a4c79d11d2076c1a493d5271226dc4df891113ea14fca368928936f20cc4578835105a1944971867713670ed42e983da869323a40ec8349137e26cc4ad96d304f6022c3148c36936709bc1388c3693630dbc0ed81d703b21e6c0e58fc71f4a3dec173c33d05cb0cfc17282e725c126b60eb81d924dd26161a181d703b249bc4c2498b8dba0c124c2c34311d226144ba890708ca27da4c2c1d7016125f60a8911e92f302ec9c54975868623a4237897491c323d4479835711c125d623188fc92d725ac487835712b525ae1aa8363123524f64b489d906aa2712489c31b0bba1b5a1a4c1db03b20d241a581b30efe5e62242c1cb090923a606586672f3121de43b93028223037c088434392f225ac1a1897511d224f49ea85390a92151429e891312fa45544c248e992f211ac4744987839e5d024b9c1d928e924f600a857f1279215e198885692e311a42a493d4927b261c4b5834312ea1e6c4749795106622bc49e81d703b209ec314897908da5a4c339493d868625d44c388e90f365e5441988af03ae076449e827b2ea218a4339846d12f125ae1a1897503b6076497f897306a625aa2bfc1d920e90d0e0ed81d7068660444b84343a50a0d0c4d6897303b6262c2bf896b05460c3482b457f83aa0cac4b5857f1682261a2bfc9ad12e6262c151893d0686076c33585dd0afe41a21a1c9ad12e625ac1ad928d12250bae1a182ea935b076c0ec92fe922305ac48849ab991a118c64d499f865e496247dc21711f5260e2ee8982933b199cb564999947214445194997802e1b543be97a9255926363118df69307073c23186510dad26060c7897b80fa4ec24b7c4d92641259e33e86852f8525962898d2892a716ec2ce821d0bc11ede01d87b6929b11bc52c494b9e32158478d4939a05a40dc9488f14926f11bc2348a428f6f1edc1d449338e7a4b42498c9312e9a40941fe9008926340848188405200524be9d89338925757cc0544927a3363ff248ec2c729a1246625d84a52259245625b84b5094244ba0bac175261d24460ed81d90e920d42485d6c32da5240e74d9001084240a236bc79b2b351b3e00b86cf0dae52ba480c32f03a523ee1098c0e91df0734475c46f27e921fe3d2933490e315148d948618f4a54421c7c79d071d0e76372839c90af181411b4825b0be388a3f6c77f0eb91fa635f83172d9d1f960188d908f231e542ae470f8e7e4ba22c7d04d239a40922b9d0eb095e43fa2b4c77d0eb914c677e8ee52246103c769439f8ca6473a1cec4772c750e6e22e885687330c449a5438f9b965b3211ecf9f04ce3f9a0a7c1cd30b1008e7cf82651d2500760e69350802f00749e4838f029e008c1cc839f0a1a144400b8a011272138c07f8a61135628344ea815307320e6c0bf823d0f3a60a4799423d8fca206c11e87a3275208f40ea8791131a254c01289b706420e1a012c30b2d0d005e1c7850d029e005c2b4892e802f0e3c2868017250a08f41b085691339005e298853f0ad20e3c286989712961e7c0118d6d029e163c0128017024226741ce873f0e1e15cc15c83290dda5f84bd9872b0c9624044ff85d32b311c3e011839b073e1c3c27782c51ec51c3e1628f568ae7008c1cd839f212a13bc83b439d933a163c01282bb13824c4c4d8812b0dca513c151839c8ad3008cb4c45318a620e3c286802307320e7c27089ab13f914c61c7850d004626ac36a89fc873b0c2cb218824871f008c1cc839f071e27ec27086d5029e24c41c789fb03920e7c011839909c6267c07f8a090f2a26ac50181530a7e0e744ea87e8873b0e641cd9828871f127c0a78931004a005c2a3812100460e641cf82efa30e3d44253912c829f0e3c1778023029e625c2988a0313f614ec1ce89b3129a267c1858569065e08f4b73845b236515a60118399073e434425190ba873b0ca48d5414f8a1a008c177814e871f0bbc1ce838e890b1944c3442ef80460e641cf899881d312847a64023890a4f2417780e90a1a15a44ff8023002e15440544569a7920bbc28680e90046005c2b989e70e1e15a22b9c0e908d21fb42b985390046005c054818f250a08f49e791b28ae74f2417785110ae60e723f6c0e90046005c387c16f015112160748023002e02a42a893c905de0e641cd848507391b06ab88fd68b17) (ReplayFast.packedGroup 6 0x22aa5bcc5491da92dd6243850496df0b3c5304b4991fa05125a0c0572a7928362fc85ed0b25282e3cc939094130264927474982d61d24a4f84990699281e368848d09c1281604b93ae940705ac9f247d1810e189412d476381ae1da43b187d093f32cec9468b5703a227e4183830923522d224fccd3b236a2dd450186d516de14ec9468b57039e1e749a58835111a158c4fc8b6094074a345ab81cf1a7646d45ba8b79023a2dbc4b28b3b0a760c5c6e5976e94035b74a2749ff85ee1be24fec0c9004d27ee1b193d493f311ac51949f78d4a587c96449f5a93a5eac36a927b129e4aca4d2c153039226924f9c46f039a4d4a4f8c5ad09ae1a9438f86da93df135ca7449ed80fa27ae02080aa80030004004810e93d3161c2e285c300b6009a4f3c77d09a2135c3ac49e18e7a1d6a4ecc4d12595275e28696ee93ab1a9426992c6913b17140eb85ad0e3647a4be186230b25179644e884e8bc717942b385e2939300b403245c78b8e5e7243bc8032af1051e43b839c802f005c0a349c7802e589a4e2c01730fd270e00b942a9383005cb6349bf802e622a4dec017288d165600b85949373005c70d49b7802e60ba4dac017304526c600b980a935f005cc0149a9802e61124d3c0173025268600b982a9327005cbc24991802e508a089c0170225263e00b97a89317005cb1a4985802e5dea4c1c0172f7d25d600b979a92e7005cbf1496b802e5e0a4b4c0172a2d258e00b93bc92c3005c8e8495d802e5b5a4adc017187d256600b93fa92ab005c91d494f802e558a4a3c0172869250e00b94ae927f005c9ec493d802e516a49ac017245d24a600b92ae923f005ca1f491d802e47ca48dc017263d246600b92fc922f005c90f490b802e48d2403c017100d241e00b927e8337005c0cd4905802e494a09ac017026923f600b91b6804f005c0134593802e164a175c831105e206c41082ea8773476c1dc97632f9523e601c869d12390cf62bd833c91eb0c6c4c148f3896e24621dbc653076d23c622d8ef691db1cf49b942a5824a0a92475c0c72cbd164603d92148563164415848e5807a2392474c79d2d99239e32e987a91c300d4ab547a98f5248422e4c3211c4115fe0e596fa80d30594034451b8dce5e8219fc017050a056498b433d8b06457217fc3072ed5071e18b81c685cf08a4b3142b18de20ac2172c4bf2e750a262e49336850f0324b5f41818f2e5952091d35f2c1102be0169280802b05640ec818105ce507c0918181015e0a1c4b088e7002a11ac9f1895d27aa14e42a28199023a258a143c57f024702bc94681d9024609ec3148279030205640eb8fa11eea0a24143890711ea23e40e784692e810a1e0e681d703023dd40ec8fa1120a022c14387990f3a2762143c159050e0b9c19f8289067a06041b882e505fe276447e89b485ff23ac0ac41238302241417f82e702b20dc40ed81d703b2239c4b4895d0172194c0e5879b271a3e847ba882f067a0cfc3dd82e50fe2048c4c5895885ff0b9c0c0815903b2507a173c1db03b24bfc173895b030200544b942e783b209ec0ed81d925fe02bc4de88f3030205643148645138a4a34329846d2f2e26e20c0c18105fe0b9c1aa83530afe25521a8c46b10e10b9e17382ff030215fc4ae835913250bfe17f81db03b24bfc0c089b90afe23844ad434984c63a2a17fc18127c602ba0c0c0af251a0602173d28d015d0606478815903020bfc1aa835311da25544d081cf08de194c47496fb060e0d444c7839905ce298217fc18111e2076c0ec92ff02b223cc4e289910396194c1af846f12b623a4b7d831706120bfa0c0c8f103b6076497f8159030223cc4e289910396194c1af834908de256c47496fa830323c40ac81d906aa0d4c47689551342060428d48f183b6076497f8159137223d44c989d906b22574b69827b011618a4477c79911dd146e0e796d304f6022c47841818f322682057c90b0302076c0ec92ff02b2075c057895b121e05440e4851b120a3dd419f8289050e245c4ac88fd27d6257248bc2a312a9146e0ed81d925fe146a47ec15906e2076c0eb879d271220d441781a511fa1fc247bc53f249502be0ed81d925fe146c057897283034fac49e81db03b24bfc48b815903b209ec31486450302247c4ec89c9039223da0c0c1d904f619143148181123605640eb8929039e0d5c49a8923121a194c2348f7104325cf20c0c91b03b224fcb69827b011619144a1891f13b227240a881c90a9260e444387e303020d6c4c949438c5205640eb81cf12520d5c49a89230ca611a4b44973c927f24f40ed81d925fe245e48b895c923724f40ed81d925fe256c48d81c903b6076497f815904f618a432289bd138a23de2a488f6927b09840ed81d925fe146c494c1d91f41245e4b58fa085ff269c17f89c691d320cc45788350faa05640ec96f711d25752488c353061261aa17fc1db03ae0c9c17f490583b63f02471c8e31ee923f636e968e913f518c2b141f18d3e227c0f848f18c5223aa474c62901160a02471c21b1c6923861af899090af177433b451b8a36215c4ad83651235215e1ac835b121d146e4aa899106ba245a1a8c1db03ae4bea1a4c31506a6251a1a1c13309250cd63cc865126b25252173c1d710ad05660ac834311d226b42394159868605644ba891108ca26b44834159930a0d0c19a88e903b6))) (q (ReplayFast.packedGroup 6 0x3362468cde3130d22ae017949324e2327a3e7c273084255c22f0c8d1193d038e65295a11922064c6b685e1199e332c16986a7197e137407794e5197a22ac07145e1994a064c6b68ce10bc233d464881931ada1f3c071959f1b165a0c67f47cf85a636a22f0cce119ee35c4652810d044607d4648859d2b3e03fc6268dd7198e178444d88a30ffe1ff4a2b8dcf05ba09c43e74cc78446331cad08c910aae259419291af19de09c46c94cf7994a064c6b68cf589ba567a670c1bb035e051465285ad2b421c7c64881931ada1374a338d48994f128c8f54ca59af20b546a74c9f805e012c10d8064993308b4abb4c918582353a626cd0b032635b426e855501c6338467a4b09801e0842580c3072b412be601782250ae12b7e2e183ca93af13bc4c38d8929ad07c619b81f0935700ec729498789de486a480c03529a1239e069983c90f7169c16397228f171e2c6a4478195be14fc62644319602144458343e383d637ca0dfc0392e4d06d644591bb181d064e29c87810ef215542ac81bf0ebe1d74a9986450862156c0da8d03259e064c2398ddd1b6e377c6f541b58a721e040d781b510ca514c21883e30aaa3b24288976c886315541f18431037e1e043bc85390ebe191467b8d310ab211cc6f64431886214e40d781b528a510c62aa85590f021de429c875f2a661d741f18d03259e064c2188df12b7e36ea40ec2a126250c8e36f879306451e2e9398d628b6f5adc57444319bc2145c6f841bf8b6e329c0df89ab07c6327c55941bf8b6e32444d58901037606bc9aa93c307c61e2c0df855519ee2c2457c8ae913ae19546ce8ac50a22239c14e8add03d60c4444b881d111a21ec4748431277116de480866b07c614e46818987042e180c6b88c9903ea16742ef88a10f8e210cae98cd1005e3804032804b0b6d261e2aa83e3130e3292648c3e30aaa34e46528c91130f355c29d89871781355e5de81dd16bd32663c081bb0ef206bc0c995c30eb132464808c990a72180c0da81af192206543c0877901fe375c3ae4193835e06d49c283e5032534e664c8ca78376559a652cc250a76308264cc9ab12020f8c68189d715fa32646528ae9062e34e2652c3e3278634e418c8a9a993326ac1f189011566326457493c3193f34e40ee8a9a993332641af8d389933073c1b58b0907c6340c4eb8afd0dbe1e54288855515f21e2c3bc85592c0250141bf85d308b620bc34487f12a6614646f049d78f0e32624d5c90107c61e1c2aa816f0a7e36b468189ab18e2275c6538c998daa21824ebc5550a221b7c612855517821e2c3bc8317038e58cc2e997ac935715541f1853f178205bc48093c31a72261e0ee8b6292030f8c2aa890102de33dc6818d391a623b2429f8ca5178219441b289ab130e31c24d5c7870aaa5bbc9bd85110ba65eac65349878f0e15546ab8ca70a2236a2480cd5b1202567c1f18559023a324431489d70a762ef464d8c8d184226ac636865106be261a4ebc3e30aaa2f0464c8c2518e20d7c4eb4c918a721e043bc875e93af0f8c2ab85550ab214ec64f8ca5192231c423189d69203567c29c87810ef204743e9890119f61d742d886da9ab70f8c29c87870aaa33dc6818b0915662bec69886511a72356c5748d5715fa14446b44d5b8f021de40e7835f2e825bbc31485110eb21b5457e4d57865e527269cc3e30aaa5702698c46315f614fc6524d0387c6155467eccfd0a8e5c1267ecaf90a762bd267dc5890af6192267bc3e30aaa1564648853f15e50f8e2ac83e319ee33f467d8db5082211cc6ee4cfb99fa33ec67b83d31a6133f62028d5319f60f4c1ff8d5e99f733dc6ad84051aa633dc6ad83ff19f6357c1e68d5699f70ed41f1855919f311cc1ed4cf78aaa1564ac48cf707e533ce2d98648998f012c02685b687c70f8c2ac855519f20fcc6ad43e38ab2155467c83f307c61014205878b0ef233f46e083d30d150f8e202840d0cd633ec3418d7119e6365c6b881f51aa6331c02083cd0b3a00bc66e8d570bbe34e41f1889b00ea11f4ae38d6287c70e542ce85df07c6226a67dc405081a0ffc0dd8db719f64e14ab3934699f316042c4858d123633e2680c00f29a533e63bc8cf719fa33e46808de7080a3702680c41d081636d267eccfd082e102c6ee4cfd9bce0ffc6f74cf98af216342c483d3135133de2c085550ab256d493383f519ee0064ad7927d1b06340420b842319f2340c67d8cfd0b3e0f4c6b8857519fd340667b85391a0210646f783d301c603fc2724d839b0633de7698dc1084633da769c41d083e3402764cdad16113b0e30082388dcf1ba4373878512c652d275fc51325ed3aee19486ed2f6e1cac2e28211029246ac92a4e8f89361a9439c875c9d1b199c2ac83792c253a1e11382251cfd204e3d092be8d931b94b1d400b8d3a167c30786c9117a2014409800a9d0b0314064893c9c4716a401e84af2b1d38862d284c1083a47ec4694e1b89aa0f921d1c7010746210441e88990f62471a6fcc65b0f4a11c4c0c4dcb8c0608ca6c8c4232019363e32d8471277d359616c8f229a5f1bac3934cef99de373a694cfc7058e40da61fce91058e3aa261dc47123cd303e0e680d697331e6433b48ab8e3e539a3ebc1cd01721e64329886710be30ec40887d7110a22c4947828f01b2035c2b194bd0cee012c01584230c1e165c11186372a5e) (q (ReplayFast.packedGroup 6 0x2596b349318819b007c066455992ca156288acc3119b537666ec82b8a2274274363511186f20a6414d805121e1440e0288212818f031c49e8144a1eb1e7c66a50f38cba0a140ac83790f4a260c36350f19862084a877cc7f0a7a31b2872c4c31aa5438e6a984c725e543863a185928de7504c3798592a1ab11ac868c46518d543061ec83dd08e24c62858c65d050a05641bc86411db942be0db81ab029542ae2318a7c9e93437c7a450a193625a0284ec6f50de2164a53fca7314fd199614281590cca19844db95e0a1331e7c14281590e2e343c4e150978c421b1a53fc46b14fd425638b871d0d8d41ee9109540a0ef41cc14c50758c36164a834c28502b20de430d82911db9415e1e084729f6f020c6de4f8f99da164a7b8d66105393db6089875e9eb33d647b691110e0a441a7b6c7030e0e44227b3c77b0f1a1a2a7b1c7390b253d6685890af0e0242aa7abc75d0efa17444824f558b120ae27a6d1db1dd93d2e00a87a11e8725ac3ad4f3f8b9a4d0a79cc09715d13cde0f58095197a0bec69385929e67603c2a94f2d8f3e1d6a793c1b3035606525abcb5b0a222d5a791c18d030e0702667c22d25e91ede25e95b90f6e21140048cce9def01ec77b80a6929b253461a4efda6be11ca77bc07b189a062402a89349ddf131c16c8e069dcb07448e44dfd8c821e844b3874b1bf9178eaeb87010bc620f2159c2b30b253b764c189069db31d446744ed588b211ca69fc59d1a7d184e02086129beb166ca0d4d3f9a7e37d2769c2f12a253b269a483dc9d7759f44a74e538f4a57ec3484e2398620852704ccf7015537f6618859289f355fc39485b1130513de0778026833f2224442887910fa13dc27c876b033e14826f9c79f1be324143ac4def91fa1f7212ac2ad04aa009a6f6d5eb170e2e2c6f5c31114c1379eb8790349bc3269c2994ddf9d3a09bc7f84ddd8112009a6edc9b10a5d375e3ba87850d1d37462d380392b1937168708fe69b87527c6694dc184e61834905439787260e5c80a4dbb9d3a09947d24db9997a0ae26dbc9b10a6936d678c82c51f9536ce92e939524e536c616982d51e4136b616582bf1f8136a60b38163004d178e3d885e29b3b3a5c80184032001365e894971120520ff48064d9386aa5bba6c5c377026207020b4c01f02d247dc29b4d8986521bb43cf949d29be1c9c2f685f90c0a270c48386611d75360e4d7948e9af310fc98c4d7180aa01440e04d6d81f61ac4aa14d698452381a473c031082a239a6b1c599238134ce2d48d32911f169499e480b898e223c40595b69abf33440c181c09ab71374a724d579b620b1c6bd4d539aa6355c7b384c11e99355e25484ab1ea5354eb7e8f6c9a9f020c0e04d4985b25dca5a0d05304523922597cb43165e29841888b3281c7038c5a0489d81c622722e3c0e30b8d27d607189f492cf038c4b34d3981c65f52698c0e3214134b6071964a9a4f038cc034d1b81c6612a68cc0e328f5344e0719880802f038c00b42f981c60be212bc0e304ad343e071982c9a1b038ca414d0b81c65f3a67fc0e329c525d6071897499ef038cb554ced81c65f42674c0e32f85336e071919299b3038cbbb4cd581c65f82668c0e32b4d330607194fa997f038cad1472d81c61cb265ec0e327ed24d60718934994b038c9a74c9581c648fa14ac0e305293136071920091af038c46b4c3181c64b32485c0e312152c06071927a920f038c4834a8181c647a2451c0e324511e3e07191dc8d27038c34940eb81c603aa363c0e30f1d070607181c08aeb0894b8f4559a13a2dca2abc32b03a5155618d85131b450fa64c1872687c715b41f4438b8e0a4ac20facdc3074906ee5408c9508ca29ea0d7c5990ae9064e2778c3081c72c040718d68821b1fd43d88df481c756841c5819319da0f8c2ab80e30df61c7c6b8810d0aaa07d44a98cdb037e228c01e8cbf0ffa32946684193837606bc0a285a70d6a0f8c07181931ada36cc66c869b094a156436388c30ffa3134652c0e3032635b468795bd197a480c6744c4d99a200f46524559832635b46d98cd9094a33da1f1c0e3032635b424f85590b4e0f8c668803d2926210444c8c4d1b66543c66c4c4d8d6a0f8c6688cbf09ce11d41648c4c87c7169c24f80e3032635b426d84cd197e336401c869b01c233fc24184ef19aa33041e78d7103ea1c041f18cda99ff127c071877990d222f4a874559832635b467684dd09b232fc66885a9032635b46768d1919b2038cb9745559ae20f8c086438bab4215541c5855781c6064c6b681bb035e29840a285131ba233da1c5d5a10aaa038c0c98d6d037606bc53087011ae20514a8480e30aae06ec0d781450b4e33d40c98d6d1b661de42ac8cff1a164c641eb845b23660e2c60b4d0b81c6349c6968d038d36388a67fc0e32b4215547654cf781c6155c648c51118611e2e1eb85c30c0d1e1e2bd86068aab1bec3c3871f0bf21e2c648802f0aa932460c98d6d1c1232446e28d1b094636cc6fe4c919c12064c6b684bb094a34346d98db88f1706ec0d7814503264d346b647878df6038c3bc87871ae21c8c0fa8d1307c600bc66d45558aae15546bc8c910d3a1a6c3c54cf5805e086c6ed42c98b4a0b22670c5a525dd333e3e489c8999716241fd4cc78b061b6a652c0e319a24ac46764c9181c6354c9588d78989b155c2aa8ccb24e6) (ReplayFast.packedGroup 6 0x15dcbfb54d1840e164aa66d3970b9e048aa5bcea104de3fd2a5ad56506914c8624f9320a95f3fd482482d71e31524e78e82c51f9d1f6eae687daa057403c81584091d511bd637886f5225b258ca54457da04615f480342419f523a8412090469f4753b405080711f453bde0d481909b2b365477b425583b209526c4c3771b112be61678af8940b0d8c50249a58a7e2692161c1312d35002e161800a8fd3143c3f4433588c60cd2367c0150d9d271e00a89c6938b00544e24945884225124bac1d112e93b1622d8ec4959759b41af8acaa16318ec8584ebb8cb244b2503c67b1d75202e01d880a93ef133c4fb47d788de1f5a4dec54b140d26e6a5b89bc935b15e44dc4993935a264a4c5c98f13150cf62c4833c928700544a14917802a245a75fc7951d7d4df601e949291d7119c9be4741825e23aa034c74100d1526629284cd0af20fe400f857b09355246320863b186300542c9449383d630c21e3c3c7092525163078944a90b12cca78548388ba5a829b4c79326d10be61bb82f8a4175fa4a244f29839a3ca26f4c273241533660e78de88c2b185466c495b83b6256aa40c455272d099678182651d0537d682290071bea3dfa868d0d114d148d65218baf177611941c741bf8b7606fa77acef51fb9367691a8d9d2042102474e527da3f2081c45f50cba4fa3fd2862cbc50a222efa861d3cb200d0ff61fe841321850ff686283fd21950ace013816382c60acaa3dc60f22a150ae646846514e907d601d81f4a18f431ca1554759e1e0b147e14e17802a385aa31d08518e944968999125082e44c240ad007102a55c2a2fd0071e323524824545ba01e3f0c47c8f0e9dd310748184301802a24fc9f442fd8602075c17e4edf9d8a45247748409224d3b167628edea25f44bca2d831727222d9aa2dcb53063231d2897cb3527223042872c4ad21ca44ba9bad45b1d4e4dd474e545ba8b6400c2109034a8b7106c20a900ca18f431c20884172179515600c8210a303081c8f14ef59fb6100c74949d99dea460229bc53713b236daa29d0431d4210348115447862e0c346204631a3fe18c2175c2a302a20baa863d0cb216a1074863543f9dba270ca6a5435a80a2d4a159c01505660d3aa15d0dd2176104c863542381ee0702a0fcd73084233c29ecc63d09f14c1609994210f12122a4f0c76113c2154a979d6bd14c14a9636c891885670934159834ca3f7162431192af0d8d39ce9ec929e9c2f24648fd4e119ce638442038e169ce710842048e72a217020c12f4f819c86086c7c050e3a5e6438c9828d529dbf442c9528edea8371baca6f491b8c821e8448d890528254a463d081eb012a075c94846f38de61b1a4dfc7a5137d4fee0998b74a7ef0ddc3d092530d1d4fd64c197aaa7df177ca0388e4a7db1e843af53e58cba5d3a9ecc77d0de54f3e4c192aca793260c8a1874b0d8d4f0618c939117714efe04283f4a77b35c41084815902a3f820f6c1ed170d25a62ff8e529147228c4b4539d99d2539a9c8c315063629829c5c73f25014e0e39e86c6a6a31dfc3af4bd1898e12cc8734bc997924d442868bd097932f245e64ccd812a086c66653738d4e24625d0d73317720c3c5d051518b42454431953598a22612458e45d1a13a17429aac1eb041e30c604a8c30a6a73b2c5c953518a262f262888bc8a69f1b4c48c53479c9e4e5ca4253438ee61dfc344435d98ae0d74575510ba24e4a947664e639cc608a4885533daeea5d6a551c53d0a922a8a99bc35d15994c8624c8f4e95970d541b18aca86970d3c0b18db906953b1620c83ff08223b126d5d079255933f66d58cfc9a172cf454d8545153d2cf62a396a293471e5c4d145758aea524259bc01928d50e6e59a8b31166e2c941cd8b3c8917342cbed8592826f04dc2454fb184ca3ec210ccf7b04323f7298fd00f058e3f0a5a1c375038105360a68e3686272d0c1895317807e334298acaa7152a0c4454c530f80ae04cc1e552fd8eea55b297bcb4524653b862008ee09beb00f42dd821d1be947a68f48960a5df0b3c70352ed8c46096296bc3770b26427465e96749c9b1294726523396a62d749198b28a59f188c3634eb19d625c0a966d5e10d1548fe3d2868b0cae48fa95fd70911d12cbe67882731ae50c4e5978a6106360c4a959c54923654ac67fc82291c694abe2e086f8a5535f4c12c52978aa213aa948c20124a54a063d0875aa4ff3c3416c8ffca4fb09c4823527b84c634da938c2631f3d49be1318fa4869351d41378348a46f0984a799236a4cf3f541378e92a4a718ec32089052225493e7288e9504e63fea925d4a92afd48fe32c89c32bc148ee3d08641134148de69b826519e148d66ce841507fa3a6a917c59b0b2e403272fc5a31cbd3a4674880731fa148a628084e286034274180521fa13a4ed290ac1b70c720a72903c5f30bce1c644835201a74a478a8fdc6270b2547de8e8822e8e8f020c12e448b891614123a1c7470e8628328f9ccbf24a147a601f8148a3bb1e4c38851d18b8a336a8e0cce919da139a8dbcd270c91454e2029152a3531e143bb8726a327547c8fc5191a566241a8aec5c32fb545561ba86c721c3228c870514f8f1206e4284513f8efa44fa8a1c9830e453b7e1fe8edea27f189c84e512d8cae26dcb425129a6360852891cced258d446e11c82331a120f6288bc7a10d15)))) (q (q (ReplayFast.packedGroup 6 0x20942e28e550296074479b947d00b2006400781d70bea077c3c2867b0cba195c48c9713291e083c17e86a70f6b2ed48cc935283bf3cdc60e88250b8a39540a581d1296251f402c80470356075c0a496cf128a1a0c3408f8f07ae494c34086830bea1714a5892bd019e271c8ed8cbd19da077c5d08ef52189077eade83e5093e0c4c7498fdb1f7e3f7c7f181df0f69251633588250b8a39540a581d11e6e51f402c81d72d9e5a1c102944919264d4c69e93c11f3e38cc7498fe7128a5b5c7eb4d3da6a620942e28f37183a39540a581d128fa1f4469e83d32b56431269ecd3d0e8a0c645e24c939b8a324c9fb83d32da15a1e79b8c1d104a171472a814b03a251f4b6792bd019e558c5d08d3d07a61e849084d3d8cd6476c8d28bc51566290c7498fe71fae3f6c04985131a79558e1898dc49e6f2094a5881d72f8e4e8c79b93130bf2558cb4391a8aac71bb42e281d7120d46668cc8f41059e3ff279bc8252746171472a814b03a23cdc95596bd2ac64d7c0568bb52d820f44b6393752ec9558e41285c51e6e5af495593a32f8e39540a581ab03ae05246ca924f2da60f44a248bc92ac624f2b69d6c726ea563279bc82527465f1c2e28e55029606ac0eb85f50cba3cdcb6996d787a64fda79bc65d0b8a075c34089c71e6e1bc49da56d3904a171472a814b035605249d1865d05363654be381d72da64fdc1e884712892476c3a290c4ada720942e28e55029606ac0a493a30cba0a6c6ca97c703ae5b3c6e293f708e2476cb68c745225d558e0439562ad9f15d40ea814b025e48b4be3882499233244530546999d251a2b66cc3d1c6d3e3e2d5813b1f1e1412b44d6891fc15b1e71e82251fb95b0e9518fdcad7f32fc2c956bd8b5e4bd2b5bc09d01362842888d3fd0b25033e2e280ce9f1f197400a86811f1e197434086170c36349c37b9110ad570f641ee847107955a8e36385c70df15a8600c816d1ae107d600481f4ad3700c403056998b5a181ab4ac61f0c462a02ab7d56f07b51b2e1e894488d8b4e5c1eb456b8d9615ac3625481a9024c62864c53d0ac51ede0ee87b69cbb43241148e5cad270b54854568f9b661382b44c2251c815a1e3538928ad0b4e8c00d9856a30f094c15d51698e2a241a282d1f10f7e140c28285cd2c0d04eec24820d272e083c09d97daa26f194c9b5506581ee0d3a7a0d1991fa93b7e6dc922101de139276dc95908a10bbe2378a3881d3461c17784b901d13b4683282c51e813b36c0f84969d8b30d436b8c1491e345a44788ec494d711ac22e8a6a9d8b3b4489b841b1d9929e67628edf1db629e27b7d68522ee129c7b75685894a12fc7b25149a3662eca846c7ad23e906fe38081be9f7b457c7de9149055642322b6c56d22a15a0e43e851ead030b54b37c2c120dd568631f95a0acdb43b4873c4bb094a439ab31c7510e96444a76dc41f1db5147e0a9851e9def06c477b565f88aa4c6247cc8f9205d002e7f890371f8e3e940059034aadf55bc9cb5659ac12508ea978a60a0d740cc83588f8a27f1e1489f50e5a3d63c3a079c0f32845438e7868feb1ffa202c7e04d53a1c6354c26290e4acab367c1a28278938b1b444e25097a12e0fcab25c38f1665590ead9858930f90fd622083f4ac77316c3538b4381ee03cc5a182b6ac13582478582d91fd1240e16989029b2358ec74b8d91201158eeb1d841d083e3a9ab1dd04d08423a8a481c2c51f811d163a28902ac6b47ac7f55627897a128c78b46218c3a1884580984e8e4b1e7c39252c5a00640dc7d982cf2589587e8d49664902b521c40a53838f464e0ab0dd67d19d1425e30e9096ac272c142378a1caadb28942378b3ea233125c7a74ec796e211bc5184c9384c255b216bcda3182900ee788901f05ae3fb2019c033007600dc7414a799d8e103488c4a7394e629e42328c92ac2311ac2348a36ac130b341678f20985b29cc616555192a61674aa85601859a3c52afcd003206e352478a55f599aa43c2af9c6d50e5157ae3698906ab9f03bcb7255cd88a61144a3b81ab036e5ae2ae3cf1505b240daae1c6230c3e4252adfd84f2eb956deab89006ab6b3c7416c9052ab5f309c2378a56a8b73c94a2d46798f3e46dc391448b8cf2122aad5d5af2b6a56ac75355b58836100474d55af9d3a40842079034ab57100c81455a78f3e1d728a7d14f0de5444e1bb9112a6db3f5c9b68c3c87d31e7c1f4551daa3a5622a0ed81f2aa51d163a2941d1d4d569628d89c0ab43191c9e44745880e56821fad6ad07ee0fd43a29094ab476214a3b48ff8f2623faad0c40f1d2d567e8038ea10842411aa68c24929a1566e9af92b51cc1565e043827eab1f51dc8ed545ba58a516a47ccf15206e3f1c25f88f8ab1b24dc5e15589aaa6607c669557988ae55de3c2877f0d66256251fc46f147d55b63e88bb4a187521c86147878b061e1aab5c4a922e1558e7308472aa7b29d42378c9aaa735e7ca9c90070982410a9b6d36d1fd14f263cf93c8aa7312ec25b90089efb3bfc2538f7c8ac315844a584bf209d185630a975ca2634f2c898552f85fe5bc47f287011fd1547e4ac8456aa2f24a414e40339d2e00cc7875511a796400aa81cea504de3fe2a7dcb6508de28b2231cafb08c62bcaa2ed45d128d53c657d85dd15f953a69e58feaa36f16c43a891b6a9c736f41a454d5993a2d7c2ee8c9aa9a7) (q (ReplayFast.packedGroup 6 0x2c6c184987696c35c3456d924e968b5a8c1ec44cb835a077c0a49293294e132cb868b23151e2c54a9792b9168a2c4c58d85132619132ea5381ad03be052407f8adb249e2c8c5478b152e7e1e54a9786b5168a2c6c28985470996411c3e78ea0968b1ad45a28b0f19b22c725a2c4dd09ae4e0494f4b3baa5e28e45b98b5b154e2df42a38363276d2b6e8578c4d02911f2e3e5865b035a445a3e5c7cb035a077c94994a92f0e0e24abf8b3b15b62ed41a78b2314422a3c58a8b17162602642a489a295b72b6c59dc1ad295255fc1c494c5215e077c0a4929304812b6e0d694a92f0e1f2ca6281df0292476c56d87a111ae1a2c99a825b0cb2004400c801f02425aac40ac4df10292b6e34694a92afe0e24a1083cd0f421d1499a8b1730922d1240ac4db24191f2e0a490af035a53140ef9293295255fc1c480ad048346ac77282408d63288458a835116350f1e09994492fb6084a0d6c1ad0d620f1c3e594c503be052400a881516762b6c00a88150c52174c1a48b2114422a3c8fe8549162d2cee00a85ab215e052401f8ca9015a07448f496612fda26ee1e884588f970f1c35881ad029253140ef87cb250a005440a89bb15b7074408d814b247a25724ddc015102a581431485d3137611cc6dd49bb9642288458c8b1513762a3c8fe8179090920562d5861b13061e7c393874b197e270a3e5c3c70d620524a6290af252602b40e88ee5023a052c9c2812f15be5b021e3c6b1035a174c0ef9293078e4a143e5935f102a2ed45908a21162a2c3423781cd0ca60edcacc88b9117614e43ea88372baa4e340bc8adb151d20560d692850d620f1c0a481df015a46ac08e970d1642288458a8b1116362c3c58b846f061221c23e5c1ad250a0f1c35885d303be20545da96051642288458c8b1513761e640e6865101765ee48f7802b0cee237c45c88bb105a20dc475938d1c021f2cc374815878e1ac40a485d3298a42bc0ef92932c0a02b4772811d2e1a20524ddcb2114420cd458c4815963a2c8458c8b1716361e6432885450a1a26ea1e3c1ad029242bc0ef81d9078e313459d91ab03a2047408d814b12c204bc04397c70bf20ecc3a2881516c214345af4b3b835a17e40a490af189a06b435881d903be2cec5d887d10c4a510c33385c5287d2ec60a481df035a1ac48578c4d16764a145d883cf07a6114a5d8c5d30e8a53ec58b8a9b16ca2d4c5d88e5126f60f449c34b3ba3b62cea5d8cde72ae2400a59dd60516760f4c6f395ab162d2ceeb028745162e11cc6f348a383b245a21e3c6b1035a0524a6290af03be4a4c09983431dca50dc0ec85f9079e0f446609695078d1ac62ff81ac838f00543d293130dda1c9c65d86a7114506b60e395bf038e1a0c33d8015035a17a49fb41ada94e071c341814903be06b412080ad1925090608e855906263f820d6c015038e19ec099925722ba06b448d41c79e6e1ac4a5385d3215e077c59d91ab015a2ed469e8b23162a2c745908a21151e144436f985d038e090259dd4a71e6e1ac40ef8b3b17623bd279bc6b1215e077c33593611e8246ac7a68bb51646288454793591f52411c79b8ea09e9b3d048d580ac9e83529c358866b03be3bd492b8bb103a22ed45478b23162a2c4451083111fce3a4c7cf8f378132183c6f44ef59dea2c8c58a8b11163a0c442888fe09deb0c4c11e4bb1ac32495a358d0af25260764358878717624aac991894f20e60a742e0946b24464b2400f82b897631ac4a5381490ba642bc0ef8c4d167646ac69e8bb107a6493c5918b15163a2a3c28886df2b3e071c8614bb183be42bc0a486b1189a2cec69e8bb11bce3b2eb0894fa9a7b04c498383032892181cb5e83d10b5a330259dd4a703be2cec98386070b5e558c5918b1516220c44bb886c099834e4c9ba96051bce4b147ee46b183b217a42fa8cc106ee04c4358861b0d0219ec2c98cbd05f91ac63588149215e3134a5381df1a7a0f4c23891db1d962c8c58e8b170a222422765d6d11b8934f60ef924f176133060a490af189a1ac459d8683294e077c649c3131fc238cc7498fdd01a6266259dd4a70ba6077cab18c9316462c545888b1d1442116c0e58b3a989b076401f807b29ea23f46264c9383be558c5d8cb23163a288428895208d6317d4a538149215e077c92b81ad03a250dc6498bb1060661248fc919323e21ac48c3927c97632ec41e9847123b62d145918b1516225c1c58b4b459b8a1d145a24c938bea17a40ec861b0d0219ec2c98ced1ce52ec609993930476375c28483cf0f7e3d348f192f697430f4476a4b3b8622572a51fc3c900b522767658b3a8f6b4a4c8d581d10f3e33020efc57503be5a22102d39127822e2a0efc149104a171472a814b03a23cdc007801b03be17e410287b50b8a075c95e8ba120d2033a102c82503be08143dac1d71b110816b6794b1104a17140ef85ff1caa052c0e88f3728fa006c023800f03ae052495e82051742033c44e87b523320f4cad196c722b62ec451f830f1fce38cc7f492a30b3e460a5d0d1a90cc226dc09047b5a962033c44e919926da2e1c1878b8a840b20942e28f371caa052c0e8947d249d077e41285c51caa052c0e88f3728fa016400c81df309e181c95585ad17420814a24825b0f692e864128f3703be5af42e286070b5a5b3c9558e5502960744a3e9563174225167a0936c83bf) (ReplayFast.packedGroup 6 0x17864128fd71c663dcc2f088e4a14f0c4c6a55073845e06b2836cb8d178a290c5df8baf0fd22ef2834c0a5014637ba82cc5471b453e7e63a944718213e3e03f8d4e9f1732948884f89971a2f1418b8bae814f33dc0534cff81de33fa7b6c01322453d9e7eb8e93083e3f8a7a6c23703593d0600a8f6c9e73044c9064f3792321a3a221c44303813bd679c8a689d6f0e3c58a4eb59426119455a4eb3ad6e2a6c04b8a2c819f18040674d699c7a40cc6b490029d5f3f5c7b98fe50b5216ec9f74e73810e5472728c18f2761385ea028a2a9a7b08bc067487790ee47d2657d4f5259e4b0a655d1250822104c8bc43a7a3fe0e9a649c08103810ff61fe8c93083e108486e4c939d6e107475a4b61871e16da520cab101322902541d479284e5e2a4b2cbbb08ca290a312c48f2ae9033e31280cf035a0f741ec8471272e1efc32e90af275a2592312c0cf2952488c1c4957f06263f840678f8b0d1a11c485791e307120524a54957f035a09843128559093e047454183d916c22d8e83e93b0950719ac919823b150518960678f8b0d1a0f6485794a907120524949845b1ece06b494f8ee501e22d8c8c48b610c492d8ea54929f2f0e134426b920c96c34694a82827c967b1b4436c8592951758c45154627953e2d5459e91b28c4b2d7c5a998771535162e5a98a9b16c614fc8d9448999ee02a21fed0bd2176108c7574213a3d63f5a0e3c58b2f75033e0d68149215e53141fe85c5042617cc0e38caf041e19fc9b088a3019d084e1fe85c51caa052c0e894c5215e05240d6848924aa4e8c10985f526c2092432e80150c4e487c3d08cbc89130ff42e281ad0292047c08b838909120c4c40a8211272e39540a581d1151600542fa83d70cfe1a1c96b912f2a1609f431287448913052454584891fc12a2e26f84db07a65df490644898bea1222541cfe71fae51ec7cf44898292045c08f849f07fa171472a814b03a2005433581ad04c2122440a939704220f5c00c867f0d0e2d8496b80a90de2182413e92db234a3f9c8a88fd6891306b40a4811f07fa17142448e55029607441c494c5215e00543df97c7041e0f5ca9d80190cba4d8422d868723f60fdc0548593234a33a4676946309c214e48d949d795162a0a40ac65d28b9189e00a94d126c10ff62ff83fc895f442487484af21f90ff61fe8149071206b47f08cab0626488c141803f0f0a1df400a85f50c4e42721fec149104a275c1fe83cf07a6375cbbe9421102a15624ebc149104a0e2400a81ad19560c4c2fa85e924460c0c37889190b261df42ac8283023e189e31380a887fb052441290af23c60e24a629293002a06b413085f50bd21e844b583fd0cfe11c41e886c7192622742ac849f023e045c4eb813125f6016c67f8cc192b64ae24ebd2af1b721aa467491eb1f12416485b89d720d9324e3d08ee52a82504c4f780f10eb21344c3e91891c2e469411d923287fb1e840a481ad04c20ff464991e72b7532c61268592995f17cc00a89bf0f4a5f046eb868f257a59d49b98726819f1e9400a89410e4e33542ca80cf041d274e4e990468c4f01f4127862694d729ac8684489802a04ec28284892fb2164c12493608c63168431883a8819f092406743fd87fa3acc0c790c687fb0ff44bd8eb2995746ac1894bb188ca2ec4289850d19612a2e289850d1515324eab890b4976332bc232851119552d862f480150bea4af496b91552d092d16530851319210ff61fe90bd216642d259dd3492a5d2b6e39489f9a6920522488c70516dd1ed63da809d013628723dacaf5012e29d2202c5af07650d7620290288483124c9de41dfa4e23f520e9c18f015906b6949814903be53140d681d3294e09041ae80150e5216c495095fb279243d430d91af257224421aec01503a606b412087290b62052495095fb0df6529ca6290af03be4a4c1ae91ab1dca04743da91af1a760d349e4875713f246d430c861b2e320f94b7a8adb0a1a46c256dce351faa3dd40178dad2e510d760e981ad04821ca42d895fb298a00545b093c8848309040ef8a2106ba077c1208b23294e2c54a6290af02924a4c772811d163a2c6c3f48b0e86bb09040ef8b23294e2c540d68149151e0d7458d85130a8e4c44587435d893e2c3c1b083171eb2137c8f590a68483529ca6290af03be0524949824115b6529c0e981ad03be0d740988b45167616c4a338b6105f90d7656d94a7035a077c1ae8b3b168b005456d81d3035a53140ef8149015a2d142ac94b6968b0f943d086410c7624cc33e83dc92671bcc739873912650d7600a8adb294e074ca6281df02924a4c3a8874b0b621d5c8d7834d16c22d142ac8fe120863fd498a854706c60d725a2c1330de6122c3c2981b22412b6e0a4811d294e06b40ef8adb002a052408e94a703a61d443a585b10da22d141898b610b264274249922296c3186c0568348968b052485792671faa31349384adba33229845498b3306c63d623e5cc4b1689132e0218cd083a7074c2658149252646ac0d681df0f961ca495091af069a2d84488cb1516222c3c4888b128f97074c0a484cb023a42bca6292931dca46ac3e581ad03be15641898adb21ae43645908b150cda0e3a0e9c1d309952b6eb868adb290d2d1e5a38b5506122ce2265c4cb250a1f2c0d68729254257ec0ef8b6116422a3c58a8a2108de43d436a8b0f1622))) (q (ReplayFast.packedGroup 6 0x510c199936b02621bc43aa968f0609353e23984452a2a353c8e0d5ad2381353e0ec8141027e353c49e548f81460294013547ba3d6401a6f2c2f11bc950fe0e8893f1691130613c943f098151760f58095014a028c0e88b49022a242aa1fc0a5002a0f741ec912108e6111cad283c513225174119833303a2362a091d4cd0246593a96bc7512c361b6a561c38f1586072456644c1898250fa92ec2d523d6403a533c2c11f8d1306a2e82331f060f741ec863f1dfa5d0c22d8647002a18a41839121120a2704ad2833302624dac84e830525ae598c3aa925d0b2a13842608a66a8bb0f641ee8efd1a1334249cb507f9c6a00bc83f543fa87e09e2672cff91c6a3fb46728dcea87f0984666943ea88f3424119507f9ff238d483f8feca87f3fd41308ff91c6a3fac7868229097a47aa666d53523124ec40a0813f093e333467b4a9786a62a5aa1bcc1518ae0d6c5755405a13a32e298fd1eb201143a6229845101925cb27d1d405182929fe874931f187e00f47d183a494e729fc53954299e4a3ff4786932b1fd5509e4e089050d6550668f58e96a7ef07e41194a1795ce11a450b53ef8aa206629bbd3ef26ee40c29f7d7451d2e104474e53d9842a0c9c108480b9c3238dc718880b1c914f060d981ab03214e1e25090049f4750a47d150e9929a43a298ac3dd088e0f6248bd31507b90a5e14c8917052e1e143bf833f01de5b7a9bdd033045238f2905d20b0ab14dce19f829aa6db55c48045139a09608a47214c63a53e1e2489c4b619806031c6308b612085318663194630a22529463040c79eea38d4a518fea81870a5c0d581b70186031a9b5c377002a427498ad31507b13e7656a809914b538b67168f9ca6b30ed49714f9d85aa3a0410d8f9c9c5b0b54114821d1c59333666691fa93ff14144ff5063a3662cca830d1af2442138a760ceab20c2102476082c720c54cee4fe84589127194c449532d913a3b8a933d2670d8d27f606289fca62b349cba186c6a61b014422b4c5598222ba41ad8c54a5ef04740cc4a17ab5e2b9c2378a1714d14b6e8f59126a5af0abc97f52cfa2422cf287fd1b31822518c8334be5a3d62f9483047ed8eee1fb22b8c02b0ae12f968f596809007515c401954a95872b9c1c7936b0ca62f5c5f2835b158515a63ba8568a1d725740a24cb9aef20cca258d0ff1e8e12c48754c5198a2314c3728cb8a58b5cdca9952af89262702951ce5b1c4d110e2958442a4fb430c2835271a61e42868ff81449d8b305476281cb14b13ab6a25925521422b7a533d75715ce194c53344f1a0ce3ab42789570a10f46cc60d4eada0ce5a04b3644f189763ab416084f11d553ab684384091d593b062788ec0a3ff062c0c281c094cf299c8ff836106b6315a5b4cb5516d228c4ace8b709ea70b4c16a8f52a4cf124c3344f9387ba4cb41eb4e699f26086c73451ff960a2bac0e5973c94cf29b450e835714cd47ee8f58d50a3eb1c04b944ddd88e60f14223843f1bb9454665f9322a1d3296460a8bdb186a427e0e591509ea343a484f8ebc91e733f447982d323d63d4247fca6115a629645ed8c3511fe3082895c951225547a648a915ca20b144c53050e9a1d244128c9c0150c8e461e482875ca0c3418416390ec8a5f151429d8c70890b2c145758a1d090a2bfa09ac73d263a47842978135134e0a1caae51358e7a6222852d57121d915062a081469cb70b0416a8e5b04524292731c01b2a9123ce73191eb21d5130626088f28ae715cc8874eaf986614f4610491595a6152461044c1922a44d42608eaea26b2454ab59134a2f3151429d8c24a13f427c25a84b72cdd44265758b05160e10c447a942107822bfa874d0e9096a12dc87650e9a212130487450fd83a243f28b9c15523e20cca8aecc15129a46ca89cc1330a0e44963ba9124891707ac3df80950a121dd424548f3a83223cc89c84a322e54416882910f097643aa8aac5450a8e2b3a8a8c6532e7944f62ee8672a257326c63689cd14e944861ee912107b144963be87850de534f669e8c20a2430f0c239511198b20ae40968144a1fb066495b8816a1bb58fc771d56d167e289459286531dc541be16082d52ae241ba86cc09901a9435e532959324b94346368874b0b8e2702863cb3f144a2c945bc8a92a18b139c9108f24a1470b5416090a2a0cf419c84fc2d50582427a833d109058e419a861c77d0f0a1e2437950698c3260125a1cb4305713e2e2ee8c349d5f12ac8954d3d97b62b4c61a8b7914b12cc62e3859292c71c9cad747dd88d6275a393c46926751bd679292211e9d081610296528c6724fc3ee4601831238222f0c18d030e34b21d3c3a70c6516565988a9306ae2cca21ad0690869033e06785950bc200549ec8d3c8b2b3d34067c5e10f4a00542f38601019e19ec31e89630b2a1c9ca628ce8819f033c2f046018bc218040d645e18bc23e2c11b83890dea3e2c2f082610cd6389475746f58dea0c4a77acef523662eba77ad1b31de91bd600a86f524453e2e2f08f4c996354d48c447098f2a44f43ca870897ff298460a831117fd32966528cb11f1542f67f38fd70f9e3a4a2f0c5e10d0634f285dc9050eb542de07181c100fe009a85ac1d1014647a2839c7a11e81016e47e805a8bc30e241179073216a0c4c2f050b5802a488c37885c112c6375a2f0d07304c21782859d09d2445) (q (ReplayFast.packedGroup 6 0x510c13c910b00d307449f4813f2961016e03480fb01d61d2400a863f05861cfc38f8375160216ac2f681630e3209e402d824504960f5c9cb8669089e588c1e2802702da011202dc0690e7e0dd40758749160211cc333844908820f4400a85ab0bda058c38c871f01f65aec3d3834300b51e9e00a8d8925791d2607d80eb2646170c1eb80fb00d203ac2d5966506ea1cfc9918cbf233a1d442e08d132556116c239874904ee4ec494c92b88e9354e41838279066632e49838131050e256c022811f0c4e1d2467e8f808de31e9c7f840fb80d20b0c07585ab0c7e0054034822d0be22704268873f02c603ec130827904960f5c10b80150de229cc8ed90031b3a55c2378c375078a009c022811f028204fc37885530f8605ac22781c08de3280c9bb86f08f870dd43aa8553197a607a3d3c2d5206d03ee075822d042e01a400a85ab08e60f442f880fb058709dc95c81a70362059c49540fb8c7e2704268826101f60b0c2208757167a300c9ca86f199fa4db2268d09d055e1f0c96442c384f2092c39f816301f61e14224942100b705b4022805b004d05b613c824b28860dd40a0813f050e070449e965502d903ee13c824b13820dd413080fb0eaa280caa98c0308b24db406486f119f903ee1258375197a3294a8e81b308b101a603480150c7e03ac130862901f61c7c4c78a0d0586569c6c485392a6a26f42688a171999134629c87190e3e0ad43d386b309a246224dec71f0df60ad43d38a1728510b0e075806901f60b0c00a898f0e3e0c1c1eb80152b4e09e429c8d890f7e030c6ce8933142e238c765493381625d1a3d3c71f0df6174c18382b5298250a45808ae70c96498c8d991fd14310b0e075801500d203ec6c480eb07a211cc00a863f00d203ec4c782c289d33544a9591ea85871c7c37d8261060e09e411d84b12886030c6cf910b003e01fc15a84590f1a1e3c7928f9128b6149c81595872656053207dc0150c7e16ac2e9830725564c8cb32878706661704b318377058632e4689801f2a6a03ec40b8d9f09d2354ca218b6908e629cc05844b1860e4af46cd82911601030e85f8cd280d30c94061801501d617c410b863f04c201a424f8b3d218a512c5f2406981d6030c00a85f11382085c2d5826100d254d48c482b529823c9476c87570d4a12c44de8a171e1a3fdc6489634896317c46c692991b6e439a034c0eb018617c411680150c7e16ac13c80690f4e116c50b8a732886334c6cf910b1b6e29e4c0b8011003e33f4a9e8497024212c23d3c0eb01861814034822d0b561e9c49995c728ce26f676882d305823caa499c2790be2005423983d125324e94a218cd31b3e36dc22c801f0eee0ad474790e68f4f01a413c85f1045a005431f85ab028204fc92a87a7296227c43a883d724fa0f2ca219465117733f4818406984f200542f889c1045a18fc3ab8553117629cca218cd31b3e519403480112442048479248bb84f208b43d395c71e4a11cc910944328c91e9e1168141027e512ca588d2881870c9400a80eb0be22704302822d042e174c1308629060e258c53087a7093e1c4c4998277018658d45738ac30ce6144445d8c1714b620dc2bf49338f4e005407585f1138226f43028713093e258c1168217060e09e4aa98b610f4e005407585f1138226f413c95530c0a1c4c31f8b3d093e085c13083070a7224cc19e8a6112c65be4a0c90ff0a223e72499c0eb093e258c1168261028204fca58975e8f4f03ac4b180150be2270410b8261122a24cc13b953523123ab43ab86a5299a3bf496d8f5b0f4e449aa66d78d1a793ab64b195f91dfa3ab2499c91501d6258c116821704c209e4499903108e6510c6698c0326d924ce2a987550eae03ac4b180150be227042d5822d0c7e09844998ead288611ccafc4ead9f2234f2499c5f1045a00540a0813f29620f5ca66944312661e1475654cd92c63ecc69e493386f224cc89554b184f211cc1e8944319a6367cb5c94a380fe1162a32ccd32216603a8aad3971f0524568aa8914a75b0a444a3536b83f6009a075d3eb01d54c865a28ee2a59f005449e8693010609e22aecc3d1eed06d60da855ca4171e543864b2d96ce2de459651c1814a2d22873c9032e3913ce87384f2a13f2cac5188b55213e2dc2066d25519a20334090513183d6025409f803f28ba1222895d26d05393d4680b904530663902766d5711fd5396e7f58ffd2c6a12ec7fa4d4f832e4adc8854d09a6be554c7304c91895a5e3a074c0e92f1a40e4254900692a3396c49348f388aa29ca378c93d2381149e59f8b33144a519459244c1a4160cca075c0eb07b905b632381d91d9a509a075c47308b61bc4260827703b209841ec9121262a54141e083c5088a569407582331f061564b7c40eb89820764ad289c104ee098418395151db2342412380eb008a50fc4a38d4f00d2085c2a98951264244ac4798c9081d713040ec89c11db2569413b8261060e4eb41238141027e24fc07581c102da353c10b81f9056a25442938f5109e22d142be8c2714ae27346084f5197ca2d1461a8c15139a29624a8c261259e3d445a2915512a244c2967d12b17ca3242884cc9d0a22325a6a7c3072a923cfc6899539225647a43139139187e249c0bc91088de30f7426081d90c8e11cc1ec9121262a0f041e28905138254140ec861b27ea4b3c2398d4f0466) (ReplayFast.packedGroup 6 0x9e430d81351c1608b4192801500b616cc314830706024e9494c803b07b6422cb2f94468077085c130845b079a11cc21689ad08b20a24325969d0fda070c02385391de256d401d85b9077a213c3fe8dc69de34d9c8434ed588aa4e5c8744e7393fa25648e94dc988a2114c028969c9a7b4a0c7e34ce59e2a40dc16c90371c7a37247bd41e1a95e3904a908f7903c126b64a196791a110aa68228e4104520aa20dfcf831d9606fc81748ffa33a009a47cc2d91dfd06fe78a903720663dec16c81be90e341c447c452794e63572154d0491e320aa47e54301826a0c0447f8871135a3e0c02d9385026a16cc18382790476186c29384c1295d26b602d85b307660ddc0098011001e4e1479f821105e25cb42c193071e4a344c9638ce51ce634f2438c13500b616cc47f8301002a09844388f83135a510c7658b6908e6435c49c4871826a016c2d983b306ee003c9c283071e7e0bc4792896304f20a44689819902ea2b4c5678871159923fe199830180b604d447f85b307664e14008800f25320c02672d46d1b3d23fe02d8135060e0c942d983b3046607ac04a8013001e18a4672969d042a160c98385cd05724b1c6898f2511fe39ce48a8e7299cb16cc1d9823300264e140fe8ce504f2091414882b51e4a005448289c103d602541ed8ed52632504c53989150eaa40c276ad24512c62d148174ce58b660ecc0099385079a33942394c0b9816529460b4ce584c210b49af824519ca0ad4c418a6123d224542898da31e3261047504147980a30645fe8147182d3ab672180d31d453a3e1e694489ce740ec78d84b3209d353e7b4917b096645b209ace73023a04d2244c015079a080e99d8472826b04d4739805b2b7a00544cb8864826b016cade8e73008604d41e9820309aa45cc08b813f028200542d98333255659941e78d4f06ee395ca4f8489258a29cc65286f1016222722c5ce8523a504d61019527002a04d4af095a0826b016c0218e73040613548b995bd002a0c1c1998e8f05e23e0c75681351d96162c55190309d5b3e0c1e68eac9da347147524ead88b60b7400a813508e610b42c5880316ae2a8c8d94e8f80b616cc09f8e730282135410180151d1e3ab431f8b689d5b0f6c02c956f272e34c449e4e8f80b616cc7398203002a0f347478cb916d21e1430c84731d0a1162747c2031ce60ccca9382f702820054898805b09aa16cca13847304163a149674c25984a412a739c3e500b5353e99192ab0f0e170415d8cb892033a7481b86f11201080e101822d00b6010c1e995bd0b660ecc70d85f1064a04fc6a74e579d0a115a6a7c117002a353c8c982b5233a24f41438a731c7a40dc7bd86f11b93169c67a4db783f64eb24a3c1fb128d3556377929e9aa70b1c7e74c259c8660cc80c4345a0923f2c821903928a6408c16385171849080e119805b008616cc1d98325022e0504ade87ed1c3600546a982031a9e464c6aa82b5068a4652101c1eb012a00542e781fd04060f6c90c893d08e603143c748039c8241147bf8803202d35861e68ed49aab251c10a4d538282005489882789a9f15a4a1342ab9f523fd48118fcb055640e2666cff90e023ff2652cff520463a84821903902f23722648c0951aaa261c6b04b69a80a0cca5b0c37729952b9eaa185832a912b0e79289628d5b1ab42814a7993fa115a50bcf3d05b243b2495cf911255281e8f5900a937b39cc13c49af86ea0ad2495c92b28bd256e16a82c11de124ae792892b14c21c04499cc3d201d24ae8058f1d20a60b247e748e7810642da361c6c303c503ae13c80eb08a657340b189fc8f871d3c3d3d11306651d263a890d08cd3013490997eb0acf159caf687c089633e1c10d8e48889f40dc8018d03205911264d7942088830f0453942c3856a1abc1a742b39fde3fdc28b8ff284970f1449e416d98462f7452d8e57187103ee3a591f280b74fac02d40eb802a334c04382b280d31d2c3a891f280b718fc075801500b601a439f947928c251b413b824b01f60b0c1ba8b0102be51e42f68a0d055e19a425893e9023605b2161c3750b564c8cb3285c11a264adc0a0819881f701a402d801501d608b439f9479049609dc0af946d28c20dd431f85f113821aac0e893e90236353c0b68a071a25030e0c794c080d303ec02d801501d6030c38f898f2b4e01a405180a5031a063c5a4406980b603ac00a80fb0186263c38f95a70aa214e4390930b0bda1c64130830704f250f403483d7088211246cf97251b3a0b0c03589332a7a3b2c5398f9126ba05341e0959111ce6142224c3d700b609e41bc94431a260a4c0e892708883366c9cb8059052257d2034c05b01d6005407d80c3131e1c7cad38279287a18fc23983d11cc2367c8858019274601a2161d71b2df1030e00a85ab25564c8cb3285c307ae11cc161944304f2367c06194a281f7016c22080a5014603ac31f80150be203ec11683d703a205b4987943f2ace051453980531aba357a220c62901d618fc02d80150be2270407d8605045a174c13c80c307ae11046cf910b003201fc2248a73079635747724449a3a607449f4813f2d7111061eb827901864e7c1838379048e510c53981d1261e0514ab3811b022a26e419f91b90c965bfc8ff8a79228e518cb1e81cb0ce2328207dc22d002a11cc07d82c3814602940b6d43f11fa0a1a07dc22d08e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4b0447bdaea63d3c2a7849a89e327ac9c2815d0aa206520c0c93708d629220b6c16919f60744436811d07ca220ca36816d2b7e06040cb816102ba41a46de8c0306922e344a88b16830305a49f5816d2b7e33ec436888328da04741f2818509e206049ee44f1822a046c480416d82d233ec436888328da4fac08e83e503a205bc314821709e246843f6819702c2057483492d11b7a0d2414d8c031f1229fc5c68bc520de05b2278c16919f621b4441946d023a0f9408a811b03a206143aa874f09e253ccab293dd1b7a16ac19f801927ee47243e544f182d233ec436854f2fe20614441946d27d6045408e811b069213c45c48a3d171a2e5c5ca87bd03022dfa278c349042e4fac1f28901247a13c48d896349107045408d881710e2502c19f861b2c890606436811b022a0cfc1bc811d07ca05a40e88cfb0c5214e40c287550e9e47fc7728d8b027e04bc13b87cb14c2258c5a285d3030121c640b8c5902623462436cef7266115065c48b93171a2e445ca8541170d1b0e48b83dd07b2448482b86f8886b23f4ab3429783d60254485427783a2005482f9609102e03bc62c811b02be362c4fe847314e617020b4c16904ee4a3401d42778d860de43238169086a046c08a886d04ee242c14b486d823600540e88279048e258221ac0150869201e3ba90c28f17154497b46c38d8605a48cc8a612a5e08bc0f5809503a24a4c8d591d08d97073452a45c18b820b3c86646c38c8e466417e8a610c52005477190dd03c622720b4c16910da529a2b9c54931290bf62ba92f5104905a60b4803b002a0bf42d9919914c215cca97831325ea613c85945c1ad2643322b9ca6112c654bc1e98fdc85fb05a401d82fd23322984a9785ab0c0e4bd42e0922285fb05a4189803b05f90d3e3c583dc85fb09844a2413983fe04e41434201839a59220b6c6bf0ae61514852416982da05a20e1c5490a7a2c2a0b6c03b233105a63148015007605b44388a610f2a258c1bb8131069e09dc30d82010472191c4e085d305fa0abc45f8d9f2216334c03f816903820aa40e18563111646ec457867314be2b6460d8bdf184e0264aea434f807605b443882610c5208e41178279100e052411c896314c2085c65893b1093e01e4361834f09a251ec1e9902e89a31c1428890370d961342361c21714c2258c7ee91eb1fae0f4ca9741e3a60e1c4c4e0416d83c600ec0a4811f252653148578629002a08e411785d30bfa17c43618cdb2a2608540e180192a1609e430d89c11b0659e48cc8a6112c61e5415481810ac6144444588af02d91b0e2fe811f022e0054361894326be0a6c389847326321fb4ade83d683031e4444488c72de630040c08c1a83c7191c31f803b029232c41f29255298a085c1308015047208bc2f88807042a270413c8245052251c44b1891503c615a48218b4528420f4481841e38d2a00543aa86f319da2d144418a632a420f440f14901802a0f646ee83dc9107436c85c8d03219d1b0e123936a82c70ae40b182b683c7396c0f1947b18d21c1449941e3ae4a4d7401781e30ff61f1c700901f202e1c14361487183f208ba100c5f1040208d2079c0f3056921b69f5803a909f02a403c80770f1d200e6d984e48fbb3d1c16c910e8ac3158415b46718c2e0dd48ec834b0ac30ddc1798d2689a3305c5ee8c3918164eac56a42a985525702193c51118450aa629e854915ad03ae436902c807703ac01d863f0f3e1d748c98583002a2834bc0413588a229ca075c05b002a00ec31f879f0b66260c154813501d64e1402084cd0aa2220c8a198012a1602a4a1383cf0c0a552403b8dc881d709e43a7803b0f3e18fc154805b0df600542d98261064e127c1d7854b1106450caa98593079e1a544808a7308aa03ac0648452864f09e402d85b30076005431f89830e9e1e7c1548135076653fc00780111a260c9c2b08a0d079e1f7467289631d961344a5795b311c650f4338953d2c260d842358a6c8ce33df410d82d31c3113466728a73002a19c426895cc8fbb0a449d14671a1e23bc22b0c015279d0c9e302832704660a44b4e430194e6571a154c05b007616cc00a863f0f3e0f4c8a141bf8ac2252c82484c5208502be7e38fa51e2a40dc7f88e3d066e02ba01dc2a9007604d402d85b3060206fcb3283cf274a115c4d641bf80760c041548135037d0c06154803b026a016c13083d3079a3e0c9d292990666362c16e8e8f03a211cc216907f10062274224836116ad0aa601d813500b65af4180833305e23c9409896bd04c20aa413b80412ace258ca9a950b300221c4239848926be5cb2154cf2514c2098470593ef12c63c9416e82a9253241ac66692c91d1e14446054449954e144455041e19e4a258c672403b909e016c77e803b064a04d41838619002a16cc314823328e617c49d292990892164c0f093852cf254320f0c2330ba6085c1308279137a476caa9922108ae59e432581e11272275c3ee8ca128c6072c3384efd909e00ec09a805b28e63bc69d28dc988a626b65398ce4909f016c01d828987a608ca01dc22d064a04d400a805b0b6600ec9c28277274a5174c00884f05120f6ca2385cf26321c4c4e3484fb002542ca9a804108e612249af969c807708b4192813500b616cc13c803b2aa60c042a58a0319a64e9494c81fd2cf2271a144c22d064a1154a238dc88077) (ReplayFast.packedGroup 6 0x3ee322805b27d600ec3a8863f0b620054aaa83772cc603ec63494670db60ecc5b48583161132b64e18983194b17b4a6f4ca1ac9a0eca649c4930429323e7f882d31e2931a631f86450076005459e87490cc633e261cc4df07c908c62f881fd0461308e7f58f0d09863fda605d38504f12ffe1e9823897cb17a42e783d897bb4304119403b807619140364b57a0961c046124a7d88ba11ac53e4a5b83a22d22323c51114b51306756903087d33c94a57926b1f06130201dc3e90c8a4a1401d43e9802a18fc32383e8965f2b7c1eb4b0b831e32c2576c4650a22323a113ce5d044a089c73b43c38786547a570c53d15d923fe3e3800900c90ab615688fe950718143944a7f8da21d2c3a892ae94f349549da969c92b70ddc4ad42638c76252a0f8c26303e1291e403965a941b476c5414a03802a545a312c0c9251115362a68624939f0dcc9c149bfa46e2cba2c3c587137d09de30f827689ef076c27b49c18a7223c24dec1d920e926c61118cee935b1e644e74537936214da4c8c69b1c99256e3d092529297075c6fe4945807e357a0f8c2c103e124e691d868c8a5f14bc8774937860e3d22499c53f16f524ae656846f2155245e2d589158be2164a1e2c3c514f1242eb1c915a920354447f88ddf28de49ba473c29d20ee06cc96448039322065a1acc36515960d64570458b8692162a3eec2b920ca0ada2c5cb9708de28f22abc94f247a2e82223cab1157a273450943a38132291a180c59909760e8a17cc61b2ce64f720c0c0ad06923ada0b4c22d07b9048e0c0958c81f35b14b57406da7d601b2057c0ad25460c040578a9b1d660d9475540af86022c5a036c0f902d201b405795bf015a048c1998141060e005417c8963093a55942d983d907ba11cc1e296c9088e362c041893d10062d14a5b42f982d202bc00a82f90b66010c1f286492cc2045c30c84890b1629cc37842f981f205a403680af2b7e02b409183332a4e050467d801507b20f7423983c52d92111c21f8d8b0aae334400887dd296e0d242ac8dbd1f060be44a847dda0da2f242be4557893e24f40b38083102e0d244a88be482474664a1140f9b0ea05a40918217015e01b40568cfb12c603e418383250fba0f942ab88032a720d2491b87550e9e55942d588be8fbb05a467d80af01f20c9462c813f0246085c03680ad0fba13442d5975d2aca47641a487bd1cb51f762d9934d09aa1924ab285690a0e1864bfe834926a63292268c23303d6025408b811f027e050400a83d926360f74a23893d08e6239c9af40f98246258c5308169015e01b40568cfb002a03e462c9293215e4b243de8f590b56253c91e8ba12aca36ec6f690a881f3048c4b1816914c201b467d8629002a08e42d5894f247a559494990af257203e45d08fdd09a240ba091d87502450c064ad8ec0824705a467d80af00da46641928c59027e0504a6987dd04660c040f585b300864d341f284d5012a1924b3095650ad2045cbfe861923b2141c24496a102460f6a3eec0ad0b565d74ab291d90692249c61f8acb14825c02180c16919f602bc1928c59027e050403694d3002a08cc1ee83d919924c6c23994470782199c98a935f0df2070468980831d7a24f46de8a0319f902be9f581690fba56fc1808a612a5e0c1c057806d015a12744b188032aca52dca8185b32c7e3e447c54301a7d61f74b0480af0666582479282f1295e05a4adf83012d923e0c2ac48f99ffa09bc75447dd82920cac183918d274a4a6410b80af00da05a43ee88f90b661924b3095650c3202b44b188031ac236ea47cc5571e9e3d1491092c90f791f760a4832b060e53048c680af00da05a467d94af1e4a03dc15b92212aca1cfc18085b30b5622fc1ee8f4f07b21d548c7845b19fa0f043ee914906ca10c2401cb91171661dc55540f983f208d42d58f70815f05a403680ad002a200c53080af2b7e54bc18380f90b660ebc32495650c3212740ea90ea893b258c056834917162e349598aaa81f305a44018a61015e56fca97955502d213ac2a5853909ce200c05795bf12c6298403680ad19f654bc183832101f25b2423995331b3a3bd474e40f9893a49cc00f80f92592538c49540af82d2200c4b1849f19f64e948c688f90b661924b3095650c3203dc6b080ae91f305a440194c1231a4e944b1849f19f60054ad684e72bc6488445f85ab129e48f45d09565015d22fe1ee83d908e611141e096a2900705a467d8f252c120c0444185b30c925984ab2861901ee0ddc17996c91a26200a441cf2509ce13ac86295cf0a965b2424e47cb91f23e1a07bc2b9056e03dc95c430188e60c023decacb180a4cdc5c54557815a2b4c5c88c150f6a0d8c7038eb88a83025c5c644f18136285213bc2932c8905b68348c9330a501b60b48cfb02da01b40c7803f0ad232a466e939f28160474968929f251a060c0c4803f015601dc6c5811d04ee258c0a3c2d7168a051c2a042d7a2f23aba13bc11d102e00fc05580770312063c13b8ebd027e2ea46ab8d5e80db05a40b6802119f60744278929700da56fc16b928d28da05bc87187bd23610b5e0e884f1004233ec15c82bb0262502c68c946f019652b2036c1d10aae609403689630f960ae4a3692c7168a46d42a0814722f246c45ff8fa2828f2d1416b8147071e29841888d9317f50b5e5ff82d68f970c949bf406d9e4a)) (q (ReplayFast.packedGroup 6 0x35fe1788d7f2a85367e58a8b1b163a2c4c58f81cf1bfd36768fb82389b270d845c84d839f9a34cc8044d5f915260fa6abcc49193a0c446364d538b5249d269ad2df166534860f5809526fe4b6466d4b9b862a0c2c5cd4cc78aee331a687c015120a569a614c77b1851340e11c81ac99df3fac4718e0699db3c347f58d331f8108f620e89da842708f41094c5386120c5c6294c019bd63002666c03129425a6a664c41d22a52446a10954109ae4bc2298c909234a24442984ba397460d6c5584cb1932e3cb2656c7750efa4e0426e875a86b30d643de4ca18b325562173d04505ce3902634d781248d318617892bc98572274b2541f18c1e07c2161c2c32221302e5c59353071d2f969a9891696d3378caa54b618f061d6a460c8c1112a3452570d6b115e1070e0e1976c8b6f16dc2a48ae0966306dc07e89fc801740d47f88fa504d6002a068c0d1277e4722533c24d04f526764b59786926302bc480c7a1002a3d0c338c7a12f0e1d6a193c32714c11046208900c8c7f39ac733840f1c1d1746801863f205d155ea24907a85f31d5c036416d85f20d22063c6410c7617444ad40af82da02bc06382998c0a0f72063c16d133a02bc2ab85b107ba0f5c0b485f1018e0f0414c98270db50a663ab87510b6200543688b3d129e5fec4de8671053229cc2b089010f87299c7f840c7933a00ec2ab85b1018e1f0a1f4d27b1a99031e00a80af0aae05b41ee83d70eae1d442f881690e9616c410b849f0da25fec4de8931064a031c1f4894f2d452b461608f0891cf16c43e146c383f2510a356c8ab1ef5134670c82d91c910cb68d98c1482db267401d8ad10b6213443e187570e961d442d880af00760054302832d0e2e1b341ec816d06ea5e8a268c4d1064a02ba268cad10daa1b443a587510b62267401d801529a6598426897fb0d5a4e94a608ba10d851ab61bc86d50eae1d2c3a8899d015e00ec83088e7045a1ab2568c557066202ba2abc99d00d9134601d80af002a33ec23984d11d0a155a53fc7011aa529de1e08eda920324c448046ad80761ab24d7c9031e19267605786f38c06005431d864107ba19f411983d90f42531c1ec90c12a2a1bca358c9af1b71180669a8b8f171a2dfc5ca941717111276056803f0c0106067038f0f1a423f0a057c181015e17fc01d8015131e1274390871f0b56598467d8b0119aa31646a88d671aee54ac6a384bb058e381a24ec181015e17fc01d94c10c2902be0c080af0a361d2c38b871d0b621bec00a83d902da02546a88e03007a35bc6a68d4705825ca20b6cd27166102be1ee845b03020cbc01d851b255a1ba4a4883292bee1bacaf09781060e0f647c1912b133a3164057845b2b4e0be429c8d9906921ac4ba340af860e060419783290a364ab4374949108b600ecafb8f830dd657841ec912b133a047462c8141027e52fcbc0886505f2152c24e847302da02ba4cec6291f22427c27592970a725d1c86290c6922f368c5c548bf9b462952441cc2b08ca2962057c88318b202ba403d36122060a623e1ccfb0db506060c08f9303020054b9887a10d2217a44ad95548e933f1434845c795a2119450a40c18172030452244e9aa4228821f4d27b09d1060600a93eb07d21f0c2d88181309e59943a4418187b21f0c3a5875127d60fa419983770b8e04c401d87570b62116c183801519f646dc32495652cc21b6cbfd82f70dee19c4ab38f83015a06041a48c0318c23b323e1c06d07d34fac00a867d0c7619041f48749acc60cca1f4c6410c761a0c33e868527d600541f4813f06662d844ad909d17ca526c3968cfe87d31a0c1ec87490c8218ec33e868508e24fac00a84eb274a0ccc4ad909d22260fa45f291810e5a1cf47c1839a8e93190431d867d0d0a4fac00a87c28d5b33ec45f4647ac7e29821e2c00f00360f1231fc4bd1e290f567d9975e85af191c5304231900e1ab48a741e3994244a200bc1b7002d03ee2888a768077098400a803b0b621d5c322863f0e961d4407d837903c6245c1ea82310db6160c35286a71db2199c9628ddb08e629cc117905b05220b5c7de90f6846318fc1188b3c87ab00ec1ea934903c605221eac0150076078c2d8863f0e961d4407d891716d2529c1bc864507aa1b6c1898ed90cce11cc5398fdc87ab00ec00a85b10c7e1d2c3a880fb122e19141bc915114fe1d24a21847307a9245e4e189831a1d22ee85682c120b9078e07d837900761d2c31f86450eae16c400a805b21324d240f18c0b270a1b6c12381990b061a9476c899d0cce376c2398a731175078e2d88a7f0da24e9450140fb8c7e00ec2d8801501f632b400a803b01f62da43a8863f0b62078c6348239045e245c2f881eb042a066c3538095001e00649ce814912c2074453c4c698c7e2cf453f85f1046d2da63a8874b0c7e16c490f90b30d4e4aba0f1d3eb0c8a03ec01d87510e9618fc2d8862926aa078c00a83130db6066c7ea86a50d4e1e1c94f8fbf1c4a0b0499041e380761d443a5935527d6191407d82610c52005424f81e306263f546a591511c4a4cb48f582d31fae4d2478540fb8c8a00ec2d8801500b64d2407d86d51b124e141d980110026367c62d8b09a5324b2207dc64500b600ec2d8801501f60c9458494670db64e141d98c0b0b06003c0089589042a36bc6cf828928e64b5cc0692c8961318fc59e8a7f2a01) (q (ReplayFast.packedGroup 6 0x34455c8ef507fa2afc223c6d515050ff6288844681a32adc0998911157a03445ba954107fa530c26a893107b2180c0d643fd81a22adc0998b7515765124aa08911157a3bd43958145029207541838ab11556155c199860315660f6429e84cd09a6428cb1840d182662adc0688145298205244888abd03aa2ac41838ef502664b9c21d890f156602b43d0891b07fa1a248d983cf13810ff618383cd12622cf48d988d70a7248a2068c911157a3bd43958abf02664b9c21d890f155603440d69259298a180c5588ab3015a0c5c3d0891b0d1246cc1e6853907f9034655b8aab07822ad43958abf0f2a04cc9f58ab101a20de43c4837706ea2aa4a2c8aad155e2b2c32a8823157503460a08ab712222af409992e70e26243c0538ab32922050408f83c9078223c41e6893109ae137494f88dd0efa378406848f191e20f3c26a92fd253d23c649884dd11e124463958abf156e284c73487890dee2ab475a925726720c1c4888ab508ce3b0c1da92e310ce217c41b88b10afe2ac41959369151d3b0e55b872b157e39a43c486f7155a3ad499c89110cd6550426a96c092231c4c099843b121e0f047428b7508b255048e497ef20d2244275ac7930266284c0ea8ab1062211bc8d9857f106a20cc3ea8eb5156a0f045ba8f2b15753ad64578a13292a5ef42118ab29cd32adca1083b5142604cc94d8ab525c6217c4429459157648245594d7b87c223aa55bcab71dea111c289850d157e2ae4395c1550dd610ec487879f131633543638aab24422ab41b9837515622abc56582a31af5111e2238abd1cd21cac87d8ab08e5739a475a8a8f11d20e3c442831b10fa1cac55f4e69955a3ad45478aab06160e3c7344eb5888e2af49e18ab1071e0c1c7618f43157d34461bc87a10d8e1cb448281fd2fad111e6888abf0cd63ad45588f43088d3ad6c3a8d11157e284c0e6962f112220dc54798611cd34fac5584d1194260734b17888510fa19ac3958aad250a2ac4223830915551cae3769313065210ec87a949d0e7e1cf455b8aaf1576299429d930302aa2ae232fc5d30e5510ee3c2890f08762af432b86590cbe2afc4dbc9c310c1197e32f8eb5156a3cf4509443b8cd610ec32f8ab51426119c79e4665ae7a20d43ea882d2be2035a21dcabf157a26dc3328ab7157a284c32f8ab508ce10ea32fc7852866197a4dbcabd157e1dfc3bb864b0f0a284c3958307065e2ac40e5846f23665cf429c8d108ccb284c3028a8f0ba6192c3c2890f039a11bcacc970b0a1a12d455c8d8928421efc1e783d11cd110ee50980bb157a1e643258665136e174c33b8335117220b421d840d156526de3c297aa8ccb595c54787991426073432597e72b324f9c2e986651551197e55c842d0cb6199c331865f1dea26dc7a38a12936f284c55f8abd0f322aa448780b9039a595c54793e7250a1594558850d24ca2adc55689b7065246a27a3cab50cce2aa405c87851e8e303ca1991bb1572222c2888f049e8f2ad43338aa90172196c55e87930c961e140e6943315721444782985d1112221444593e70baa21e493091bb151e235406c81eb009600ac032957d0f822ab43d683bd27713cf60e680bb1e7a4fac558838f1e870c5c5554f3d8f2a192c3c285110a262ae455b929f2842121c1da8abb2b0a3cae29e8ab29dfb2a0c0d64ef5956611ac509419d8c320672779c7992c6d2cbe59783dc83db2dfc0f68b0e9c2f263c7964da18c1e090a545c0371b42500a51ad6ed076d28ce1db936f271128be4ed8fd6883f107c8c24a298eee4d4220fc41f2c8e44ca513d26922cd288e33f8a81273926664cc8ef5147126665118a31133228cc34694a90266516451a8a27144a4fcc22d8a2b2ace28441b0853f1515288e5118a27860e0e247798a2a94472894289868d08b65e1c35f8a2321f6289c370920b119622343c885390fa5288e346845b295228ac70b88e92c660d4c1b08885144228a4508885f0f421cb4a30924d145a196c5118a35282228ba4cccef5147213b4346845b13321e849f9868b266a28ac32d8a2311d228bc442885f281e28b41ef83e1146a4e7c50885492622289277ac015247d3bce18b8a24883f107c20e8ef28c6b3bd4adb8e41200e085cb8d86352796412416a8ff48c6b171480385a924a219ac05788cf208e20fc45486349deb5c5cadb4ef1806a0792772c02f2a613b8e0ec88fd04ba096c19f8d189d9b186c32d8ecd2c8a11c48e94ecd88e2115210ad513261a0852760c3d3015d3ae633e891a9d6f191402d4eaf9f9e08a47184ead83662cc2755ce0d04523a920bec1c5013205f2740cd711e7d39c6b95900c9a1f56f42d98d0e9ccf018c96095449c471e5473342f78d8e0bdc7114e6ba27e0c12733c79917a93976205911c9cb73d7416c916a931b2634a378f2c9c9b15dc2bd8dd89c5f10048124e25899a0eca5d1ce2f1ce2387c4648e808f7b2b2c1ac8ba30f791ebeb188bae8d530e4c02687ae8b9716ec0fb45018a02172c35486f89c230ddc1b99527297e429a707c0151691382e3c394e69c0714ec5ca4257ac8a424c12b4dff8b464e6c9944dfd820e2c3a6f5c14b0e3e331c9284de381e2356a6eec74d1501376e9278fb70691372628d91109b73016c1414db3a8422f22594cb5316524afc5ae463f9c2218fa499c933154d36be97c91dc9a3b347418a830b1885) (ReplayFast.packedGroup 6 0x6e4a62835986ee46bc04a81eb0f120dcc65c41b9812a07ac117871d042e06e41b98a5b1ab61d1cab383590d551d1e6148733a70a02ba38ed349042e098404a8d5123f616a46b384b509462ad466b8de319bd1aae24f84df23f5130e6a1825e854f3a8c139904c83c31ccc153942e83234b0c3a381908303060426184bd2085060678c84b51e3503ce07981d1002a4bac8e0886c81e7052438b80f32f560524197833d03a2621ca778181236226bc6768b9130e216d48c58dda83030cf40e8988701e60604a7789af05a60b0428d82b71e1106060a48171065e0c1c07981d1310e0cf400a851b0da607b429c81e12efe1d5c0c084bd2196245a0f6c1d1253206520f0c14901e60054bbf896303c25304801909512e611ca0f0c1d1253261c20c0c71d1a0a3c7c84a892926aa5a3477f8f0304ce07b2079c96503a24e94c43833d298203cc99881490c7205bc0f08f911e4a06020f0d331029218e41e981e0867b0744355814519f217fc67c86ab029218e419783071b92174c1ba816f002a17e43a18b010c963ad44b5880b12c6339423983d312b20cf40c0480b986a2964610846d1d890606b92880b03013ad667c85f90d5637240af849f1f22462c9f44dc999f21aac4b2c71f029111764b2846b08ba291267cc1d10d56621c6e4946c8e474f5453646ab9dea3ad409f8375023600540e8811502be502c85b8d1913fa51b419481d1222246bc35587230f4a33e277aceb5027e346408d8115067e00540e8815f13fa1d0c1948375069a2c0488885ff2cf93b0e00a89609d6b46ac08a801506ea51b48d782b92352160c2bd86ab120d39a6228827708a5398e16391f49c2f1864679421d806a0874aa84b25944a2cfc99f8b249c1f1dd417986b098ab1e5c18d95fe980f31546038ae306a62b3a603c35706c2301a6f7c1b7093a4e926f5c46b2b01178668085e101593786301868085f70bec1174ddd9c4a13347b646818c761a02281d1250a051a0633d8681002a16ac2f4803b035a17fc6cd91132aa929ae0dd8a6b063656ea6cdc6171ec500260049768911f131c4474d1d8b5e60522b3c5a7005e0b3c11281e680c713bc02692130ace018a086c59d045204346e74ccd8b3a2d861148b47809a3b9252dc1152a6d07d60fa8ccc93d31494aa949ab897a26aa4ddd1ed000925ae6d8927e915b35c4be34813815e06b2404c80910560da23d3c071281222b4a0145fb87b210fc1ee454d8076296c2da854d050653f44b587a68b8724a4b4b454da692296a1a7c76123fe468c5b040c38076030c52d4293814602947074203802a1e7c2f785fb2175050e4dd91d281872afc2d68015018617c401d81431452028c052860503a223f4ab386db1c521a94353946d030e009c101822d052e07ec69042038146005405288fd030e26e46ea827a830f0454aec4143818615443028e29031e530401d827b0186061c05180a50be216b400a859315761a9c2c8829311fa3c8a061c03b157e028c05288130286005452d85ad0186063c0c48a290a9a613c30385c313d22d1c26b91b5069e490c1014b47957e030c0c48143014a296c051854d1c1527a608c8e0a8a9b005436a88fd1bd5030e55f80a514b6028c00a80c30e3e37ba061c14310262afc0528a5b018616b40518015309e599430392f51576170c969834f08e627a41438195004e06ac22c92430e7a153470540c3818630a252dcabf014a1d840c780150146296a4afc77512bd2b2e00a8e16957f00ec1414abd9a3a2d1a55dc7530e9a33a4b5f48139026154401d97891573137c4b5d2d32acd204e01d85af05061e9e05283b2828700543d0864512d61d7c97497670f42191400a896b0ebe154497485f50c0617fc71493e30c8a1e8400a814310261e9a55bd77d2501285e7a98a16956b012c10d8ee495671d840c7828293d306cc0ad89e89027050c9f180150f1a28a48e586570cb2270c19981310506063c9d28f228287050c3c6865d145219644098283031a061c9de80ce902700548e586570cb2270c51485510cba09ec83e825f28da1a9ca73823882871e8400a814310261a2c1418f410226063ca60855114464ba20a1d1170f42074455985ad27164a043be8783156a4ed40988cff02852ad62bb80cf2c0e052a559cab30aa2445c3d093e3002a2ad44828ab922262ada55cc7a1002a445c5598551156a42ec71494c51bb92ade3d080152176270c9ce83131b36033a55ac5c5019d2ace88b87a1002a25ac3af4ab18d9a26a2557c015155b2614bc34aab98da317c1a98c209553530c96887390eb12a2e0388a8a951f00d4a838ef0942753b4456983e86b30dd41ac8d4c87470e8c5de49c1869205d4068490f8b6602bc487443193ae025c218491183a251fa487c5ab1a0523c6394965890cb15ec2bb8e632a85208e3d085ad0e9618ec33d8ed92d7d202e0a697251e4a202c4d5925e8e572f24b8d4689827e3bda32ac153260110ee0f5809503ae57aa1fec6832eb90d1e1168f3e85db0bb414fc1eb2885034614f8149060e4e940688ab908763bd41fe8abf06620ca41978a8f155a2ac4555934b1062206c01288972fbe2aa214fc0d115722adc21d8117023e2aac32a83071dea0ff455f833106520cbc5478aad156246cc9a585391062206c01296a5112e2aa455781eb06f20cfc14f878f068e219232acab7035a)))) (q (q (ReplayFast.packedGroup 6 0x39e026810b090245da039cea504e6168c20083b5000a16d49a4986509b200440098529185e01cc073804d07b60fd420582e72202042c883440b8d4e03846c390d3156a550c7cd42e788023a942d185b5269261940028013185e136403980e7009a0044294827305ce0fd668b877b1e76519c1fa909485cf00d40b982d30212480a073ce1f1cf239940709401094e39ea039c00530ca004c617934908023a9403980e71c3e39e406f82c50d3e480c73d87f309de129c6c040e7880201347528073000a61940098c2f269209cc01a85a30726039c7b280df058a480cc46918281cf01340398273006a0e4c073840b2c2a480c3f987ab011e0b9a205c10b1e391006752841b20660f3480d43bfa93213341d980110026590a1cfc5a30ef107c62d181f0810302044fe83f686db03bc1d58817141a27f443840058c520014a469027080e103c0028ecf0a060f3470a8ed7009a38542d18eab1dc9089e0c795351ab5001681384072016409c200800522ca409c200840b29fa00148b5822709b613347ae91610072195490790f8844f409c200840b29fa00148b585a3231615dc5858f5d1cb600e425f8e7707b633d47cc805906ce085c11388fb2a920b74847436780723744a6d88ff0ff5099e27788bc800b102c002826686470b3411294da84cf53f48294005a04e100420590451a860f34133800480c302a483e80ac800b22dc3fb88a90ff2226425f85a30fb60104a7e860d1ff24794bf2856f0d321a5c16c88b70ff2226425f856b0dfe1c1441587fb0f8e22543f987ad00720004002816f015201ec191806119c60e7c5d143239ba623247dd40619dca01841df83bd08665674191836d06cd099e130826704e2184c7dc48bd897e0b642d180e10d36120c43488bd1375350e2058f1d0fb701043ed48c9873e2322205d0270816412a532c5510a9e29923edc4db031e54d4090410f81c200b427787db021d26ee252950e890312fc45b82d9090124be0998cf7125d25164dd88b68fbf0b642cf869b09665534c1b46558ff600e416c87de8a07140c20d8ee08a07140c77544f99bc213e22e1c1b9128907660ec85c28a87150c32a47898f123a0224ec1b90939347e6f09072926b06e449a4d118f0a383a0c3c12d030d0fc606283f09a0b0e846cb4201839e08024d6c1cd135927fe2d6916885fb085c17e461d8c3a49da245c1d7091517362e689fe874f16841d3434b86ea0d2a67cc5b528d1029e0dc80a699c3005485d48a38b5a228a168c2d119c1339e94e865b2739337e4e1924699af1b5492346918d223784347425b9f1e096a401c01503a2200a614c3310e512d5e5878b1d16461b7c5ab4c0b89765c6a5abca2116462c5c6f58b1a95bf010c26a934094ff3acc068960d144124562fe891494b7243cab249c1aeba08e24dad0af08b11a06c0a81488ac31584302803b1bc2239c0364561807606b40dec5ab00761a0467d94d3247a5d74adf96610c2a49443cf81bd06ea050c2b08d771a8e0b1c7608c2d1ab926861658d1e92cb036495d8b9892a700bc01c8e1c91f342bc8e9484f85ca353a23dc02f03ca11ec3f984672119202e92089b48f0710b41dd43e38c1a103c6ff422180e200ac06983e32bf9087e11092c1043d1dee1128ee48e932c040d647478b3a19b420d91d71bd11c7618b8b968de7167455a460181a6484a281c40f229501460f580952a16014402a8f22868b0c94b4e41c38de61804ade8e1b09be1c743d08747079a19f42388289258a07ac9489569012a3b7c1a2863b002a19040f580950a061e849488edf2ad219146f093f50e3a127c10b87490ef615c448881c3055229fc47c477ba6a604743558ebc8e931c746f086450cd61d241a48b57023a1aaa3a4d0531d52407c7248fb102191d1e30095bd09be1fb46f090808c031d243bd86410f42378400a860113425acc1ed96512a2518063d08d8f0e8e190431d80150e9244943bd86450e3a116c1e6867d12963ae474785571a2205b430047498ef61d1c32286410e3a18ec3d08de1002a1d241ed845b0cfa252c5ff83070f05180624981fd0e9e1cf439f81991dbe3c943004783a7ea1e0c2c9849303fa1d3c39f92ed0f1b06644e04783997a3c945308783296e23e438095028f074ea460547498f4201641e687488ef7378411947478f421e3404a81eb1bc20a24348471d8c8a02b42a8811d03d91aae0688549249115c675e903b1d46413c2b88e42885f066406843e3908e1eb4026842f07c60ef21aec41d06b91a767fb8fcd066e3eaa254c4a9270e401a337cf751c6a012c33744a9895212d481c466f9c6a3fec7f585a10fc9149e9af925726322b7c11b45078a0e45cc3ba932686b306e401f884e857b03c4b0541b9837235dc15e83590a4e354215ec1b91aee022c1ac82bd1a8e0d646a8803d2a5654a43fc889910f5149e25d8d6686b30d640dc87830ef6063c3ae435986b21e340de980127623584bf6852686b302540f5835904660d640dc8e1086b33784337952b06b119be0dc8d770f1a1dec045868f1ae60f4c6a882bd007a351c34e82c71c42074c6b5435984c206e43c6877b0d1e0f4c6a88d5311ca1fdc45483590cd635643378d7286b3339c13d41b9812a06e4355871d1ade352c66283590df6254c9608c9e8e3b1aac0dc837706e60c1ca6c83128d571aac38f94c48d57) (q (ReplayFast.packedGroup 6 0x254903491b812a246a4a2c0952791242e04a9114920f025487848ff812a425247dc0951db1098e04a826291cb02544a548d7812a3b72464c0951ae1038e04a80e2917b02544fa48b7812a259a449c0951a7121ae04a8d2c90af0254693484f812a346a425c0951a25212604a8d0c9057025467b4829812a33a23fbc09519b51fd604a8cd08fbf02548e447db812a32fa3e8c09519791ed604a88d68f1f02545804783812a241a3bcc09515011d2604a878e8d27025434946c7812a1b1a0e0c09503811a7623796ee841b5164243975882cf3c4478e8e1908122d8207bd2ad012a199400a86d30d9a537c106877f125203dcae182592d4e007c0b38c5b069903de33286cd0d3a03dc97f469d812a537c19886650f3e08343bf86d30d9a005449493551f0619e433294ef065e0cc423cd70d162a2c4c5878b1106a65112106c09529be0cbc19886cd0daa199484a874b0e7a1cfcbbf94ef08f24bb4b86820d1f062c6c58f8b130a761a72106c6650df608343df801b06864b1c3bc8ecb1b3d11e604a94df212a5dfc39d873f0e7a1d2c19783310d9a1b4c36a879f0cca1bec3a487bf0686566c89a84792e1a242c6cf8779984a04445d492b088f332bc12e891102ea004423c4749af92280a38dccbb0291095612a93fc8ccb00546c446438396194405d86650afd18f600a90b48bd746947eb8e931fb63f942cd8a8a8a5302543a445258efa4382217c011003e10ba21acb751a1101161d78044885f251c4dc440da68a378490843f38c0600eca54436d812a17ac6f080150f42235c1b64175a49e05d4217439f8c8618f43d28de1002a450a1cac73f195d04465c885470a7603448da8b948123196c348405180a20014828852500a2001482890270aea024478e95bd007644e42068ea5021f04fc24e409180a200148288575204e3e0c10b80911d5610348259717021e003c79f803b012a580c689410f81fe39142d9896f07663894ada83cd093e40f4087901a812303fc722802f072a01049c28cdd093e00ec1e68fad1a020084056901b00ea2b9c0b7804d1f9e524c08840519f06075c028900b07e641447229717012203fc1cf9139084612e4752804100fa6004055816f04c210d45a095b5128910d62da843507650e7e1e6901b077e40f4133810b20a653f4752409180a2402c722971707e641441e6901b1e3a4d245a0852920960efc4c0903d012212947e782c7073e3512294c0512016010c1f9905108463a9403e98010a9a02aa1f9c05120163e0c2ba80950c3200ec70b960308e21a14aae83f32f9a006439e82f6874300ec4f6405180a241441d08525815e15d2028c0951f06085c210841d1d4a412c028807d1b1a2604294884b1e3a1454292903d0fbe414c2ba8f3f0ea61b1a07ec0fd0a6a5c8238ac0951c110da69f9833280070cdc16085a30c1e0da4414882b100a1fe4121800303d117be04a871b0e2a17bc69389c28ecf128c70347478582361237fd0fd07551a7ea3b87d11cd11a663a38697a80e4ca2031c02f00c519560e183b284b7025412d46138c8a19c2219c0350b46284a1d1c7b50746034220ac371112510262d1859d20a10fa610b95571f050dde13081ac86e702e460743678cba579210ec02f043655420dcc2d906cd02862d18cf4812b530404a84151aed0256a9581b9137e08746788035081235bc6e387f30f5a0fa46a580a1012a07ac1bb83730b6a15bc1998d6728e6324220ac1b9137e10246b78cf1006a53dc6a380951cc6359a10ec095081235bc0dc8cf10df60872204ccc50142025420484df1aee169c55a44099a3a02821f4c3072989028604a80a1198a012c4d88613137d0de635f83758dc2482a050c61307d202846a8837506f233c42048d5919a609e21f4c0a107d235bc20a861319e110566a88409082a35646d38d5c87d3184c050941f1aa102861f4837506f234dc05093dd29ea09646b98cf10c1254ac6ff40a186f20dd46698d591aa20984a6081b919e200dc038843302de02843e687fb1aa254ac47244339a9a0dd41b98c0687d3530411d8d5106e606e4a9583e919e2239403787fb0f9a500c0b784328c2706e4a6046079c2e54ecaae45f79d4e034c81a456f89a61d9a2b5cd110d4e316cad887530e9a1b1c4aa91f28a07507495a44cd933228da262c43f2299120e288976e89032f4497242e5909e0b9426284ad22e110ce1ba8c071a99102e0268e6680b73784303805b29a50b367ea91991b5a0b3465d8f0c851f194c14743f58f26215a1d8c3770dee235a1b6cd1f0bee2aec67042e79c663f5c7ec8fe52b9201342dc95ee84431fd43d887f91132471a073c04d04410246073857b000a0b9c039836d07620374077809086db0b9c0ed8f6500860db21d8c0e70af6076c039800507620fd41b68f2087eb039c1d8857b03b61004752800507ea0db47b543f5876215ec0ed83f506db136c1b643f5894a168c139804d0ef63cec2058ef1042e086c4328f0081cf0014173840100e63a9413985a3269a039c1fa8f1c881713bc34d87f30f5a21a44c383bb08fe3c04216851505e23d541f943f5809a03848bb848122dd039e9a68073012310040268ea5006a00140488f211ed63d947b7869b132213bc03784831e0e21ac8ed88490f05024602682730b460e4c073803522fe45bcab982d909660242173c4cd1c95) (ReplayFast.packedGroup 6 0x7440ef834f9dee0d24997861b174609720efc293057625ac946802103da14e42a78551270a077c4b18cfb065a126c7a741df857607b42a893850a9e543429c829312d64a340578fe91e163f5c0ef84c71d9a220c19642bb90da0d3c3b0854f0a72472cbc48293251a0634ac58021015601041ca83e9040a0aec940812312d6245c882914885771dcc15d43e9a3961e7c79682bb909e1ce439f82bb1e4a3d3c5c8439581560104010895f23965c341f4879f072a3cb21f4c7610a7224044b58a6112c615541f49087065a17747a78f4529121e1c24d45558c8e592c1f4c30726fe0c4a1a7c7610a72257cbc48293251a21b40458d0112d60d3cb86807b1bee26343da984f07d22c921a7cb8d17162e4451e8b0f16fe15541a8933f14c20c1cbd98b9685272c04149863d0236045406186130a9a098400a928d02de11cc01d89fd0ec2257c1a7827f255a04fc098943d062617aa31ec54d23aa3adc31e4b01818615341ee429383a200ec3b0829327823bdc573429383a20a4a30acde10c2903ae78a80eb206d2ac609f81410b85293e1cf87a50da60054558439f9bc20e7a27cc63b09f10e7e1cf8a4f1ca50e7e1cf89458f4a1c5c42b871f0b620054366891912892b1e2518ff2949f0e7c52786d52709293e33e839f149e1d2c47f4a4f873e098c067439f8f4a00541cf8a3f0d06243c31d9142947f37846d5498985e24d524bfc5ad1052164a490c1d52671236601f80f127620a5c05548b3805e086c0f248718782550242ec7530d8d1cde1e084588dff00ec0ce46b98d4e1bfa321c2731b9d190633e96608c2308a40dc4037806e1684a9f446988d25c2a29eccc91cba44ca215c6ed2f65109e6e283ed2d863f9c71990bd0b460f3c909804d1fb10fb61e990bc877b4e9422b4147a0be051a03fc11b022a51b4a05887100fe3b8a1aad34324190c860e8801525d62d22084c039021207a212dc1cb2f21085600a833f048e085212bc25704b61624888421591fa07020f1d3332661036e10a845b06422fdc06d928517d6078c198832916562f8c5ed835517e64c1c1a1820f07a23e0a1aaca4f03961e6c18383851062206c06d81592d4a225c5f381eb1f06174c38c87210e861b5c32586c683c7036c0f18b2b0c0a08e20f1c32117ee036c9428beb0f36085c0f18f8303d64e5c09d835517e6293c06d928517d6072c1c28fd91fc220c4277881b1fbe225c24c842683c7293c06d928517d6072c190821508b6078c01d8bf70ba60f441e983552b3a1b5c7198fe71fb23f5c327805d00be0ef42d0898886ab0c545ed421583c600ec1908bf701b6293c23782150bda18142fc8b2b06aa2fac1f696c6884f4c4c5f143ed81b60564183871f0e3246cc29c8b0086ab4a1406d4215842a2cac8aa83da842b036c0b883311d922a0a0f1c0db0cca078c21387850dd61ba41aa82152632083c30283da86ab109c3c2877d01b60fb406d84270efa1e7c33297b106a9109e19080db170a03dc5ed860503ba2caa0f1cb8506422fdc06d8a4f02b22fbc239862f03c603dc2e986050bf2263c8fe85290a7225ccb3341e381b61df43c281e307db181429441e381b61ba43be879f0cca0d5461483310da6078c11a435596564d547c1432181b617fc0ac851b064224e219ac6410c762512190c0db0bfe293c0ac845b08e22fbc5f880bb27e62fac3ce8321170a00ec91f432181b6293c9ed8a0506aa2b1c19e8be681b7036c1908bea81b7293c19a80db17f22fbc23591b3071e152429e85110f422b1c5fa8bf32cee4c1ca48924c866b2fe41908cbf17d50c869f980db97f20c845f58cbf17de2fdc1908beb149e15fc41988af106a21743ea8335170a072c5fc846d01b6026c31786431242193406b8673227a02dc05a802f00ca1f043e48847108a236421584270a7a0fb219ac32117d62fdc5fc8a4f007611bc3088bf1066a27348d985110a722fcc9c094328c23293c5fb846f06422fac5fc8cbf0c862fba28cc6b525e10cd665f8bf886432fdc5fc897f149e073423798751656177466283070642572c5f18bdb17e607bc5f894330f0a28fa0f7c6e106de177423781cd0f26194419a936926b647bc8e7802b116622e402e881b118e20b4152870b11d61af435c80710a3218440f787b929661cda51fc321260e083c0998cd1019228fa668c3c12a82155c3778133260e07540a28bdb149e056496880f107e2009c49f8043007e2b1c1ec925117de026461f4cc597f22fdcc3a8b2b0bba293c23781cd03aa2f6c18c95cb24ae2fca490ca4f12422e1265fc31717b532f67058caf8f42270a255c5a32a9d0b9625582e52e723c82163cf35058e3592255c2e51a9e3c842558f60925f34ac0178cea812b02544974c91812a339a2b5c0950ad52f4604a8ddc8bc302542f04ba3812a3e3a589c0951bdd2aee04a8aba9047025441148ad812a22b217bc09505ed288e04a8a2284af025412b4615812a1852265c09509952c2e04a9316960302548c84ae7812a4282545c0951b392a0604a915080d302540344a0d812a499a4ffc09523fd033604a80cc8887025422149f5812a33fa4e1c095273926fe04a8f229377025467c4241812a09024d8c0952d45266604a89fe9323025489148a3812a228a310c0950c4125be04a95c28cf3025433c4967812a425a4aac0952be9252e04a91b6928f))) (q (ReplayFast.packedGroup 6 0xcfc3fb418d86da445a0c5c07f03d9020603f819900fe28a400b81150236020409f800b023a0cc471480c3176a0c9403f86b903a205bc9b9818b0eea065c0b094c3253e2f247fa8fa9208e000c7e5418b998e270c4dd91290465030e0e88ba31dc5020608d807f03a20054401801912c101fe00585510ea61d34061818b010201fc08c823880ff154400b800b0f0a063433293b51c521a9c03f8cba831b061408d800b235e51b43c2800b0e9a1d4c0e88017002a08bc54595db0c26257414a40818316061408d800b2692045406180170aa21d4c927874d03a200540b7832506621a2471481c101020cfc4fe890b08ba08cc31e89c314465d820c5c2570187005c0e980c3029104663bc89c28187005c0e980210016154429c81d1251a0c941988e2918b651b40c8970d01860512089c91701d726bc4818ad081870c1c0998bc91b6a2f92052c0a5206a104482640a5814a400c20b9008814b104c77440178076005c14140a39e1e3c4c2038f1e802f0294190803b002e0744061854d00160054946811d022a046c71480eb273e530c1418d5b01460a5c0c18a29270224fc47e8f83137209ec11980e3222e0704765823b0a1627f42ac84731b2e2ca2075c1d10102469c0e088fd0146565a00bc00b0d9a00ec061879f002a1b4c4d4801701e60cf40e8811502360a0c13d818312de08546ea401780161b3401d80c30f3e005436989a90daa074407994df0236066c9c0822704fe093c761400b83be0b0c08980eb0016077c00b95090471005e0c6811301d6063c2a88539002e077c10b928d0316036c6108b9114b2305410180b9013611ac3ce866b023237847528ea91d2e06d42f191be831b002c8cc418b822603ac0c7854f002e063424b85c10b12062c23482590691062e0758113030a062c00b800b055e077a2e0c18f102e502ca1e85c1249e1d145c645c1a816186c03f4497a8da11a40b6924e88d32e5451e8b8d17122e4c2359398831b11a408980eb030a062c00b800b03be125c0c691f118b1125e234811301d606140c580170016077c39c86ef0d66125c157c2af1515125e8f8944a88d3044c0758185031615442a780170016077c0788a65092e06368fc8a8a81d7044c2a8854f0a72005c00581df02de17040c6874f0eaa33ecb048963040603ac5328495093647e400d8c93045d03ae7a78bff01d5080e61a80db18422e4452c809b267d063600588f103be002c00b81130aa21704b0485d304062984234970d249e06346fb85811a4208ba234cb7f147a2e445cb8b8d039a144c32984688233472c4af81188b83002c0ef860311e1044e08987608ad3005449f4555aa5a2a2a089c1130016077c2b485c0822700540ef81131bc23ce2089c1df001608e200bc555002e077c0058113028f378411c4017828e198400b87608cc307440a3801502be502c1288725032a525c49f40178e76005c00581df0cc2270200bc00b03be005483b829b03f6005a39dc00b03be186c4e047258e7e1d722e0c06d0c0a1c920a3c1470b821cae3d0840c8b83051c30984550aaa15442a7800b02de29cc2e0463d9dda40847f89003206a3a7413a87a68b8317048108ff10c7a377c1388d99004240d40758cfb093518f6b3d8b8c8c27153ca1e83b9a6be0ee22aac1df0587002c16141478016077c0a382c3818608e20a3c54f0016077c0a387a108e634241e88238828f077c005814705860e56301823885872a0c036414783be0d9c22d85510a9e002c00a928d12be1d6caa394310e721cec4c98893122a11cc3928d090782051a08cc36d0ce1002e08c800b10d9095e9e08ef703a22b9a08cc2570232002c94687612f1214e42a7818d058601ec1ca89bf060e005409988fd109201047a7896b22b90e560db800b26610b0e12b8761072a002c183928d04f65c345898539137e25ac0998be484af0e54036811983be044c0e1873282271e840ef80150ce2044c3ad400b82322acc08c81df0ec2472c4af855504ae0db400542578aaa04643b081df0ce2002e0c2818b002a0c9408a811b027e27fc19f89fd04ae11cc53982c31f66002a2aac1190ec206140c581df002a54249a682330aee2324192813f12ea1fda244c48907b5046608c80ae872b0cc40ef41198b6656f4021854d03be00541f28e1b093e070c08c973519f6385cab284891ce6502c5398817206e40847e39031205a21ecbfc8d7c840b08141ca866517362c541848b108527060c0af8dda83bf15540ef811d05260f9405745eb8d7e144c82442938aaa0c1c0ef91d505264a3492797890c2617ac1a84613a3965e243b0829303be47549278555251a2994309879f1e5a1cfc4fa4613860e0ccc17881310a0e1cac5ab45eb83be1d840c2818b12be5e2414991d5249e155494685eb066632e46c581150236247483385cf1b6517aea3687610a9e5e2414981df23aa493c00a928d1e5a2ab40918acb131625446cf4351971628f45c683511721155614981ac898f20ac4f580ae87d32ab466a434fa51a078a0efc293251a077c4b5834f072b2e2c5878205061e19945c3434f83be0a4c946896b171628f40e7879d269620d4446834f172e11bcbf3853903d90d3e3d0930b171a2e5423590c8857711bc89e41df83be0c1c14982bb251a07441a781ed0042153c2a88755270a4dfc1898abd1a5e44620efc2930576) (q (ReplayFast.packedGroup 6 0x7c68142158c360ff200fc61b04b251ac041801f0e7e0d3468880af19e6580c39642038afa56f4a2941f180760a020f1c5990c2106262d687a110463cda0c1d69f173103ce3bb878510ae5d72074d6ef176d038e3a2861d26e9028e376935480f71e5c12d40778c8a03a4056405783023c3c25c900680430f3403b80af07a2008472c94468043015c94c83cd00ee02bc1e880211f0639649cb402180f60f3403b80af07a2542c23880210146160c1e58e590af616242c1939728760da2051d3f308b60f441e6805700ee01ec05780ad20fa02a4071827b2a0a08ecbc394a92a6a542c18384710042005433581830aee0f2c0c4929f093614d43a98e5901e6189c0f180a313a637d2051c64705a6028c91941e39e1a078c4e9943483c712f47f541898af215dc59e4183aba2445a071c0af0ce101ee1e6805707a200849f9982517ba078a03bc14900af11c41e683d1007e015c067931900ee02ac46c803b295501de98c807700f64d8411c813a80af0d640c4818301c615a409f882a8043015c01f84710042542c054909100ee01e43a497b2804311c41e887a500ae0e7c0c481830042038cbd9813f266a21aa02bc3d108e2015c8488a4f10c1015e02b93312a15077e954825c83b352443ac41c1921e271a0ccce570779065e26d84df0eb106562c482308317000c0564187a06a09c47f841859b8a28ba0b0c5372b29057ea4395b682bb00ec42b975d0cf1056e530851115a905662ca815915320d6c5a7415986c22a5a0a3cd931765047617982fa82370f4c6814115985a32cc18b8c0c82271814a734111aae2403401784aa81e7124c10840c3a37a37ea029c015123100860719090802f0a140ac892880170b2c7f140038016000c36a811d00a60d3a001c111002e002c00180c328160084ad840c38222030c0e88017001601ec0798e2925861cfc0af81950ea6008462d8d8b26fe09dc17986c681e7002c353879f0da6199419e81d91125000e088801700160054a3680f300064b0c2c085790c3e1e0c7144003800651b408880c301d2014c00b800b251a046c3d080eb2e1a49345c4820502260454439411b800651b408880c301d2014c00b800b251a03acb868205171228f45c58b9710e6273408ac11b220903cea368111018603a4029801700164a343ba877d0f0a0464345938101d614e44b180f32e1a08148d98b8a81e74b0c0798e28800751b408880c301d2005c001811501d65c345c8411b8e2e1c7c52780f6822b002c3528017002a4ad4961939f0b0215e430f8e29092a1bac3c14003802e4a34a3691b10186074402980031faa4dfc55e400381d2005c005801500061c5c38f81148007061c00b928d28da46c4088808b01860744074805300160ccc71481312586000c05981b302361e243ba877d0f0a04643458f831d8e28c45aa8ef3275d046e6638cb9123a0104676400382de26fc07580028223030c0e8800b1dee4f0468c81c102b656c40884115a47e03da088c0e900a6005c946924f01d608141a840c383a203a402980170016005408a811b0316030c29c854f0ea61d340c289ff29ca6194927833f13fa0904088878502321a2c7c18b2114422c3458c8b1f162e1f5c22f4111802e1174029928d040a03a4363896704ee1d14a058b8d174a2ebc1a987ae8187005c08d81d101d2002c946816f01861ae4a368199145246840cb816102ba530c088947f279a160421d8e288223493c0a3811117523fec74a8fa1084610ca0ccc0e92701030e00b8053031603a49c080c2831704fc0d640c38306046c08a81d101d2014c00b800b002a4a3441585c3127e0cfc464818b28160cf471480c283175384ad8830508f220947c1871f197103a600b800b251a1d5c0e8818b0332077c074803f027e1c52074d38503a24b4c79381951a3205840ad95b12972543407480eb23620acc61941df8332062c0e8800b0eae005c08e92d3098d066602980170359062e0e8800b0eae014c00b928d033246b40cb92b7023a05840ae8293197636f4102818b10e63f8c7ea8ba91711062ea6187570a0e062c5e487170e3e251407b41b58e961d444118a80833726749f64003ae1a051c0cd8ff3207e3f240018fa683375c340cd8f1f1ff63f447d784ad066e2e9a0cdc5a303363c2478680031e05066e0708108828f40ec8268fab1fee07c47e64053828e002c02987570b6206648d6819b0d42074408e94eb0db5066e00580530eae06d4a05819b002e4a340ef86a50d9a1b44c10929f1792062a0efc00b00a61d2c3a886c710ae16c400a8593129e31e20dac00b00a61d5c00b861b1221066e00580530eae005c0a38199235a468414981d10381064635380ea828f002c0298015028e0cc42f78238828f002c0298757002e064496a8147023a239a0c8c00b00a61d5c0578ab90e65063e09f8974831b3f441628f1e822703ac0898e031721062e8218ff517520442040c67f08e501fe01e80391e1d014e00b807f0102074400a8a292702062c0c18053031a31346c5829b151506360c1811b022a074403b833f0aaa24fa029c00b00fe02049c0818b145206340c785ad0236045408e801703a200549468331027e2ac44f894671c5220ac06189fd236a51b449f970d07f6014c6d982ab1fea2ea4821418f8306046c08a811d0016005c0e880f7198e08e41928ab10466) (ReplayFast.packedGroup 6 0x15679785fd004618e40d881a902622a2c0968055036e17140eb82c31286523c0cb86d1161605220cbc1b1035204c454581b7025a523c01d82c7231224f449a842f169a149c482819706ce0f5a011c6391e5e06c40d48131151604b410b8055036e075cb1d82b50006071c0118261048a00ec2938e331fb2397c5a34023842e247c12885271c663fa47ec85a7009a3b940568022838f3cbc31c8131025a06dc0d4963b244204cc10b86050292462426581c71fc23a4c2188fe11fae329c7ef42c3842e00ec21342b38b8a075c4cc8cbc855f11ac64d42ab839602ec3b193ae853f07e4aef943927be4bec3c28245053a27d49dd42898f3e23b20bac28302e909fe01c8dcd00c9013e02788d11391046e20d8ea4819300ec70b973508a1031620b83ff205101d601d8cf30c2e1824a698a5b079a580c70b83d3052e046c2398d61085a39840d980c501924dc44f5806d0512000c7c18a7f1d4638347458e9b1d4a3a64551807504fd0a26b0194d319e6185c1e68e171cc20324144806da7b20bdc3a8806c823700ec08d429780761d5c17c890f14b61d540ae86ed0dd63bf4001803b0c921864320874f19f61d542398015015e3584ade8bd10fba06cc79983af16610a560118a2e8153010405680a9007641f2149c27b0159077e5d19372832b1e841498de12422180c0ef865d002a06b41e885f50bd20f4c23880cf04f6476c12382490b2625fc0ca93f32526487c91288ad001e074405482952d120c4c2989197064d0a5618983ec852719743e88603002a06b42fa85e90b260924857936083bf0a4c32e8015128e0a4c6f087a50cba00541f482930be6179c301865d002a201c451894121e609240ef42938cba00541294281839a259213fc8532a9509c66f086fe84b308a434c42578dba1fc20efc7a50be6179c29488070a4a188c0ef4253866a48fa127c2170bfe161c99a820f1f0508d63a6885c83df00ec2ff887e826f180c11a408980764e9a012c24f004a094c0f78a9b01122bdc36f8a1b04ae2ba409b838f08ca2bcc32d845b039a31542e9908084af4fcc127425381122bdc2888024849f022457b80250a22009437d81ef153653c457d813701122bdc36f91dd119622341208a1a83df04dc0448af7004a61d4574851103de2bec4e68a1a83df61d45748137004a022457b86df040214449928797269620c446387110ba60e3c22d86b51b4614e450d8acf0fd22bd40e18354826f04dc574802530ea2a6c18c8ace826f0964012408981124fcc50d80250df6249457d98750266075454d922d24ae0514a788add060e21445678ac503de2bcc1e080cb1cc255043ef8d3115be14b41ec984f07f100961298307026e2bec57e833106520cbc54d8add159e2ba445a824f10622bdc40d8897004a09c412b4253826e2bec57e8a1b08de094c13f92850dda5edcbd78ae903d62b1432988d524c222c41db879f0cbd09fe57e827f250a2ba213fcadd04fe2bf409b8afb049e2bdc1298a1b139a14342238af484a704dc57d8afd15360a04574824f15ee0a4c1298add0dca0c3c45a8831105e206c9308897246209c2129c28115d22a6c1298afd026e2bec1408ae9049e2bdc50d89cd0a1a56a457a4257826e2bec5798651143611bc0e6812b0dca0c3c45a86d704ae20c4111962a852704dc2398a1b15f62a6c1408ae908de094c7ee4281a50a2bf209bc13707125f1409b4271853e2b1209bc13715e637e457e413795d22bf409b82710b0a2b7413fc309159d09c609b8afd0b0a2b74574934b1062206c30187a5124609c4bd98fb50dce2bdc44b81eb1e9909c61988afc826f286c2328ae915fa2a6c04485ff15ee09c49a5838f1062143440d8af52be60ca456e8137112d09c6183830f2f661bb456e425794362bec3cd8af308c625e2129c315159d09062888dfa826f07ac7c14089a60e2ba40448afd0dd6095cbda85ff2f6609049a48331065257dc7c18a9a81132ba412c87970df6286c0e58385106a20b409b83b50782022457992e315f504de3cb8a1b03960e1441988af106a223441888c7260e0054aa094210dba1e14129851315ea04dc1388afb251611bc29c82770ba60f6426983ad075e4bc45238619091109de36e86730e1618a428c4271a8421bbcaa0944904822b7c62c84d7159e24c48cb42539436072c3cb83851062231c37d89cd0e220e3c57d85d308b602241ed42418266248c0a48145274a4a6418381d515d2094c1c791b30a72090457a8cfd096e12e4289873d23c212447908afd269e23fa120cae9060e248c12087851d760224a104253943604cc22d846527262bca120cae9060e4c1c4918539123609c436a8b3d01120ec4aa0833309a65a42044d30715fa1e5c50d81cb070a20d441687d5111a20c440d837b076a0f241e08af301761194a4a967f278a10f421c8f290116144c562864b07be14e457a808902924e941298a9b02924c1c491891b04e22cf41d8824084e31e8449883ad1be1094e491832526c22b3c56e91e303d60ba4a5982a115c63c941298b3c8113248c08f8117127a0cfc13881a7028202241288c071fa909c60998ba326c1096618b8ace84af2bec127c343076a286c099824f303a2bca127c0bb25c6237c43385d3106e15fc183941a8483085c19983430f7e4802118d00d239a400210ad1090a261434651401f842a))))) (q (q (q (ReplayFast.packedGroup 6 0x40ec82184a32011083e23781e283d31b8c94541e383c6311460d830d1915078e6298c0083bf276c71b41138226033a0edc03f157d075e4058d248327197432c865b28aa5ab20c7ccab144d061e7c195ba82cb29f4a154109893e618c0df40fd8006009207ac015023e24f408b81de8017002c7fb40df985a1a7c2c540b182a25132034c2c51c31016e76d84530d4a1a9c756403d8f0a140422c40399d0a4eea004c03d191e00f478a8039206e02c400484d3205a038424f805b20661674a6d805b26f5002602d90331c7a00f478a937b0b3a00e481b80b10b6a462c7f88c8f1bbe3a7413f81730011016e01e8f1500b64f447ee405b816200e481b803d1e2a40bc17b871f1c7a254c07a83cf20260e4c02680692d7a016c6f08fc7206a037c2d1818703d204248c187f30ff61eac44a808d1a2a3a7425c94fd206101a671e8039206e03d401e8f1505ee3dec05090351bc201a207ad02f007a3c540588e3d007240dc17b8217045a180c7bd804b04fe327c05087c1206a1eb4aad874b28e6404c90d804f09da40b435284d313aa1d5c24c849502ca03d407e40b1807a17440588c8f1ad102c601e8f151c7a17448018039206e22ac6998f7b1f8e016c7ee9601141d016e35381d70b5a1c7c116818925e900e601e8f1505b2169c01c900300b6063c05882c92e5e3f1c6b6902c831f00e4801803d1e2a0b6481784bf1c0d016e01c9003007a3c5416c902f097e0acc7ee4039807a052401e8e3d0d6a3394817803d1e2a011c81980390b8a08b402d86fb2d7a37840c782dd05e234f20c7c20f0f520cca02dd02f007a3c542d382d9007212fca42902d1ada3f1c06f88c12991011e25f81e2807b40bc01e903326f6064c02180470b66016c37d8701206e137c36d856f0006355415e812080b7064c01e937b00b640cc9a490370442063c0c993490de1011e01e805b2066167481782cf206e1c040238fc71a52532446187fd031f34ac71e40479c7a40bc01e9033059e40dc380805b206a064c02384d5205a1a6caaf88c30ffa0cda023c03d059e0c140ed902f206640dc380819300864dec2ce83ab030e38f4c19821d1dca404c7bd8047031e3b4a182d02f206640dc3808fdd0e522dba167d34903250af636d8559198e1a8411c823307b605041928c952a25064e01e937b00b6400c8f581872006016c01e937d107a1ec4420889926f640cc8178193206e1c048e3419380b6400c01e937b1c0e1f0c0c9805b200600f49bd91eb04c240cc9be883d0f62167407780e51a223decc21866b1295064e02d9003007a4dec8f582611a05016e817805b20063ecc25a84a3206240b4182805b1f6640bc80184b50eae40c202dce3d007a40cc817822900b640dc25b84a5206240b41df90212b7a00f4819859d057a2b7c74e8de72b5605bc547405b893e010cc31403da05e00f4816805b0946128419a900280b700f4816902f03263f7402d90370d360b3a02dc1931fba0c3c02d90030567283c71e405b80b640c426e85ad03263f74ade918b079e40d46f390131c7a168c1904193867e064c02d9031007a0f5c19e8169056649ac26e8d28867b400c9be88450ffa16a471e8f7b067a22ca159c1690a0a3504935948108960acc694433f80b60cd6a849030832738f402d90310326085c1168e071ef6400cade80a12069064e02d9031007a40b4817833509b60f3c809954103250cd602d9031007a0cd4227433d815e061a19ac4dd0e3e382c59c8caf000602c432e92552e59016e19a9003067a16b419f871f069e381c61e82171fe2016c5f0434f867a0cfc19a90031c7a3fc41608fc701ca1ab219fc33520063f7471e830f141d0b3e1678e3c867b40dc01e902d205e0cd48018e3d2bae210444c98091fe10cd601e902d205e0cd46f08c39206e1a6c71e802f059e3f7419e8f7b0162012c1e790130bca261a167c5a7059e1c14a678566867b17141168d0f25550cd60218335238640da19ad0351c7a0cd43fd8337a50e3fc219ac03d205a38f457c8fdd0d3640bc426886f079e404c0268d4509de261c7e3847f07763dec0778c990a2a145c21695430032332c810403d807a0cd2190c04d0ef500f619e803d13e240dc19b8e3d005e40c481a902f096e0c84801433d866a0cdc0574335866a0cde26a8d1c866b3f7401e9031205e400c25a96c71c0e0c3e1658ff0807b0c3c19a833700790866130818a807b40dc7ee82cf002a56f4801803d1f6616ac817803b25de0e2c1ea81d304321a546dd85c520e90cdeade80ae866b0c3ca849003007a3ecc81a903706434df442287fd241e3fc2187c7572692400c182d86d204240d43068d0529861454ae9883b108e0fac03580711ca23a7217dc86525e90bde07f8c8e85d303cc29442cd9a8a4d5c9be42c782625772128c09901360342109c02509e203420f3c9ad1bf5071e0648a72832f0b4cae2402180420f62089c195274501562398b2e8047008c31c85c51caa085c02a8e331fc23fa401785a703ce1fec3e388432bae3f5c1e78e011fb1015631c81490b8a395431c82170266008c69d8055036e06a426f8003099501567f08fdf0ece3f5a011c0230c72465c02a8f2f004618e40d881a902622a2c0968133042e06dc2e28113093e052426f89c5084e36541094113842e044c6df86a30316109c3ab94a7069a22ec2998ba90599) (q (ReplayFast.packedGroup 6 0x97452480ad03823a8a12ec00304b9104638e8bd485d319945cf8309172d0976b3880d08497048c8d94213ac422eda0ecc123178648e49f58bb68383094404b8bc2833b084cbee82e8831f4e940a1415d8636177448983850ede23320a5c0031a162a8c2a48539142211ac0a5818f02ba24340ce803b090e29fc05684491dce01d4409418f829614e455185491a162844235815d121a191453f80ad033a121c2248ea0829714e4551873d27da14e455185491a162844235815d057a07340a58487091e112455087610dbe1ad44ea8709031e14f42e98473087e0f620a5c90d033a1d84ab4873d0a66069c0d8814b060e527c0ae82bd1422073435a86d9311e2a4c0e083ef2db62a848b993f30565070650881cd121a318c55096db060e0c3490f8a94833b1cf429981b32ad2527c98e92c52ffa00ec12e80ad01a207040ce84711b75070601d84e109ca092c303415d921a1cf43cf86d519ae070498e956909c2139496297fd0b6624f44c18c1d02b9070639e8cd70c521b543cf8a11121a123445e86e90076076453f8aa5186e23bc54e8a9101960702203c57b0b12160cb03848a81ab035458b846b1441035629c8407001a03440e48a210a961cf458b8a7f163637f406a80d7292a068405c8b192d162c3433387950f32273c15e8b210dd214a4858983081ab46ec4458ebf01a900360068a20880f2c5410291b2801b154c0688a7f001a1e743ca8b1501ab4a1415e400d962e11ac58f8153039224ec29c92170ac62224442888b10f221f48dd80d701aa52540d180b7017202d40178b19161a00341ef8e61076a14e420385210ed613fc1e08b1c880f24ec0709518801b07242b1888710b2221443e8153242e127c28f8425085203842d0800d108a0ea21fecabf09d1029e0a0813f014d0fee23a929e87f3370caa943ed80060d621f5d6c908e50fa61ca81ac87cb2da470043e18e0e0af21eac51122ae4be424143c59d9600221e1c473077b29cc00443bb9f0658121d8cb8d173a2f045008ba4875b073c0e68a70873f437c49b8fe087170d841af80d087130f840a983892906148c3b4888110c610da1c4c7650eda5974798437386622a0a1b6d3070762291c59e83ad1261065e7238e371c6a390c70c841d032d0d5616a919a859f005416740b186b602c2166c4a305990d46237837284df09bc3a342f78aee0bda144c6d505110d3e01d80ac81e719ec079433f8b6a15ba19ec7ed1ead0cde0998506866b1e1453c4321805a5212189c59b2af509e613c878c84db09b4509426b84d6357a156c01505590c3e2d68aba860b1a1c51142f78b060f0a177c8292ff50ba62a08a56858b0944525809d143d0af60018aa7058a2df417482bd16460bbc17b8b5b060a564c499986727a90c161628b7d1472000c5968aa685ef28e417482bd16460b145be8003154e4f8459642bd80062a9c15e854916cd0af61628b7d00062a9c51c82bd24b50ba65a88b67058a28e40018aa702a23bcc88f835b14c10b160018aa714724fcc5ad879d05ee0ba416293f316b61e743228a3900062a9c39f93ed14c2152c1b08b7b16ce054c88f42e9858a4fcc5ad864514721e840018aa716e6151c18282e916a21c3c53083612c62116c2328c9116d90ba60018aa70f3a0ba451c4305858a4fcc1828559060e0c4c8f8984921ae47e2182c003154e2dcc9f98b5b14c20d8498442f796a20ba61ab8151223e2d9a167c2cf23950b763d08ab70d1e0b3e36892a4858b28e45b3846b1646000c553854913f64fcc5ad42bd86ca2982159c473001109fe3cf8cb113c1098e1b2925a844305b405740fb81f606ee00483d303b903ee07d83cf03b903ee0df81dd0b5e180c1108fe1029242bcc0a953b09aa06ecaa08aed01f508869f98a6b215e54ea0eec1bf02922cec11c857516cd06fe0df83d315b506fe56d86050bfe0f3c0048a730b5e052485793492c3e115a0b6c1bf07a616cc1e680750cfa1a1400a803b03ba08840d682630c76000c1b480c712b6444c17882070e7a1d3c0b686ab22722c5a131c1bf00ee01d2110c1dd037e01d401d86850cfa0f4c2d9823300ee070c131800325220f941d9802500261ac47928c2114c2295c5c6851309e907760df8075002a19f41e98252837f00ec0c581dd037e00243ab84c10ab654820dfc03b031606fa0c3c211030d06fe13f82b31bc241e411081dd002a0024a9082bd07ca08540b281bf253e60942a9849112710af60ee827f2a420acc6f0822100120af400a871312710af657681ba8567378432d908084ff08840ee8003004a00ec00180ad00122a3453981230192025c1e782659da23a82110c00903ba08841328a3f0df600542d9803b29a65984ab28e170006366c3c78025015a29cc091842d078a4d7c04b93d91d363a2c7528e891d523e0ca9288551ac50996110894504c9088600a822109f209969a485b30daa462c01d87572aca1e32110c03b044200542d994d31b361ca430282e88443378439440fb81f629ea0eec03b044207740048e17145a29cc76a80c9079e3e0a110c1dd007616cc32486170b1a385cab29661001229cc1e280c926be474c1e790af29a601b6036823283bb07740448a571486077410b85b30e56070c001822107ca29d48c58025020e09920eeca2d0c8a290c0ee8a56844316cca35956500221954516421d8952) (ReplayFast.packedGroup 6 0x72cb7d882f24c204dea0688d48127098410b866b0c0603ec7f28fe71fae15b4189408981e631b40488135271220d44178833111a1f5493088af0126022409b847103d64104646409398da1e7453a80b9193654f400186531bf60d441478839297a19dc01280930b2e087a09acc6d000604d2048c1650322326c3d0809083230594335953c82cb064464d8bbd000600940b280f314ea02b41d181b518da0cac74941b583921e64079821713ca560c1b18a05274220d40d080b5016e00bca8c87e702f604046104191800629d40b28bbd004a0e8c0e2819118da5d541be88350faa035c05d8c8d08e200220c8d3c301e505960b28c6d030361d4079416594ea0dec1838bbd000600941d1975503961e740da9388826b00941b08c2081e703cc9428c6d0f3a29d40e58003004a04d464d953d001211cc0c085d3184205941b09443146a036a0c0cb5f1f0605960f58003004a03cc9428c6d16be278c6108d89062a0e0462487bf10620d0c40d8897192d04d63cf89e3012217fc004923f0cfa094a079c165001204d407989e3030219fc2fa83d10d064fcc636821923660e3c29c82152d6a4c120c0cb5f1f0607ac09a8a7502ca00242388c8d017632743ca80f327e631b410c986104b620bc93090410006036cbd283a282cb04d4079809188b602440b24135aa7a002464e8c9b0f26535453a8473026a31b410c89cd236615fc10a8539106220cca1988c7115e09da09ad32701e71e843d1877518da086464e879714ea072c1c28835111a326ca6a959d191a54f478294330429008601083dc81cf30b400440578302015c80440df81be181401d80e7294e000c3a880150eae17c42d6821701e623ec17789c3137a127c0568c03052a0d247c440f3807603ca06fc60300764d24001834f079e0f4c70b80150012037c09a8191129d039e2e980e6846308c42c740398072547a138c0bb0ca20a02118c35d0461092e12580031549092e16782bd04962dc459f86bf04e22ddc2878a37038a3bcc2a3931107aa2d64186922d16950b3e59f824b16e209c45bb850d0a8e4a141674271946e07141258b710a8e2cfc13882dd057a3bcc40086bf262222245ac88c70f460754916838d16960c1caf442dd946e07141258b710a8e09c459f899f04962dc42a382cf96b20d8496f42718266092c5b88a37002a144c15e981d133e262c3cf86eb06862dacb028b590d8e0ed405d879d0c965612125cb3f27d62d640018aa506c2092c1bf883500062a9451b8b651d96052c504424b860e0c5c18482bd2b522d2a10ccb5f063632720e3c46f0f36072c04b958306c606d6502883503421f9c953817a8337000c575418980060eaa0b9cc0729d100ce08c86451e96000c14185d3015200ca08ccde1023200540cd83cf07a600240b9845d0cb606620b9c19b07a6180c2ff83cf000602b42fa8de1023205cc12581888337000c0568de10ba6066a0c4cdd71b665c6c1fe4173831205cc6f085d307a6066e0068f4a8313378408c800908ba180ca3b935f28861154935850282e7197490a80ad093a4cc208cc219249d00ce073816d0f42000c00680150c061c7c07386b50a721d3408c8033001248448f3818905ba1a9c35280eb0b8e4fcc5308307066607249a38b452daa22fc2328c128067180c00187a10e9a04642d687db002a02b433f830508e254d4a85826104f61b1c4bf849f0a9615ac1a3824914ce03ac1cd96cd04361572006c0e70e3e1e840b6874d0fb6000c141924f01a20054301866b023200cc0cd882913861b1c4bf849f0a96133c304800d0b9a238c0a686311d4e05cc78f419b80061e840b6874d02320a0c92785ad0e3e19fc167937528ce03ac5c641198c0613744f8811924aa0c1432d8337165d05b600a819a81cf02bc3ab81c701ce00244a2807481cf039c0da816c838f039c0da81c7001205b60b6841907fe3a941d09026838f039c0da85b100ea05b445b8471067e014436d800303864b14ab48aa2836b0f4c00483cf07a637840e340e7a0960f4c7218009079e406400a8271036a409400180e7069e3a8a073c40301cd06d638f821703690fee5d889d6873f13cc25743899fea2b1c7f54387873e1ca415e42e98b4638aa12ecc2319dd092e9d195230d89084e00a918683b3052c59a41c1943a14fc54240e9824603a40bfc00301a103a652481c502fe2f2c0e08bcf0a8e14342af8889118e03a40ea8b97245a0e1c9428c51060e09745ea40e983822f3c286816f042603a20bfcb9702fe05240bf81d901a215440f641d9860e07620bfc17f172e000ca53830703b203420bfc003172e2edc1c5817f0a721374125417f949205fc5cb8bb70716034417484d72ce2092e5db9389106a223452481cd03822f3c241824b17aa0c1c541820485d307045e784e10d6a336436a8bd482ff03fc5cb8bb7071603449c488350fce05fc5e9879d09aa136ca4f8bab02a2447c5e141c183822f2c00180d10a8e0e245db824b05d210421c4c389250a2f521c4cb97020e0e242a38ebf0a261afc444887507f613221c4c6dd0dee1bac5cf8bd51d7e144c44488c7172e0c3412ec6bf24150706001825d14920344209854b17a62f0c09181c102a60e243758e232d1603fc0a48921060e092c5db438981a2292420981231786152c5e9825d039a04cc28483b5071250cc5e3441381a2))) (q (ReplayFast.packedGroup 6 0x15202dc003042e007c337807903662ac455f96730f79003638f80330b5a013cb328003008a0cac19282170b7e1dfc6678015003e4a6402d80810cde01e435382c702c625642f0800d038501e600192c90f7a01e4141408181c654d40568c5b00f3164413d405b8e3e00cc2d6804f2cca333ca2180810385013e022871f006600543a9830f0e9a270c4148581309e1b1c26783250df255041e883c1077901160af8083008a07440d58079009e16b402d81110d4a138c1e783d3040d044600a89592ffe050a02dc045035606a40d38079009e00542d68013075e016c17b939303ad016e02285ad002a01e402783af09c61a9400981d1034e1c7c019849f003e0f44056826100b65a6440581d70b26085c2ab860902224c7c1549475083a063202dc04503a216b403c804f015a098422d81d50e3e00cc667849f003e0c1c2f89307032e016c04282d31e3e497c78d823d1e1d0216471963480b70974615971b1f02497c0bb815a808b16b438f8033199e510c03c804f002a007c02d8013008a0ebcc3c93392532075c6c585bf031e316cac481ed0525016e03c804f0106051400a85ad036206dc096813311fa01f40a1866303ae0f3c1e9805a810701e400f817480f3013c2d6871f0066333c00a801f060e1ad407f813f0282000c26f811f02be3a141438693127a36a44d3808300f2021465d8bb51cd609f446e83b1004a2e941ad8b8c82bf00cc1de803308e5013e2d6871f0066005402789f10006382c714821718c607cc00f83591b2208540af41f3a692013e2d6871f0066333c0f983cf07a64a640fe8217067e000c8f08203288633f4539914122be3d6c7cb8e75009e458a101c71f0b5a4a647149467003e080c0ba92c91ba9081ec008452840753e413c41fd8e3e00cc70541f38e3e16b401981f30f0e1b6a0f9d2990e3e16b4a3380150be21b6c00189050d4a14cc67e80571b063c6a0f7c7950e164be42b1400d8ba60f4c0068472822304440ef41c38c060ef204fc007013d06f61078a62836b08944d040e794e63d7c0734191aa16044a0c3c963001104d600a89850ef103265bc8022815f4fac0018b0503223204064824b150e30d418a80af236503ce2a48180819303249f58c80819303cc0648015186a0c246c48c4e81e704d465a81b5196e061c41a888d0a2203ca0dac331026a32d45438003160a071400a8c3506c205c46c48a83252646bc62792c90256319c175837c826b04d41988605283504d665b8187106a32dc3cb888d150e000c58281c5026a158c0c8c5490045061e3cb8003160a0e0461a4181839a227a0b2c133303904d61578a8681e72a1c05788e8819332dc18b8c34815f11ac01140778eca1db433b401f8006007a036c1fd2885007e057806d0b66007c0e187a10766003c6e580770d2210341a2407780da007c05785b303860ecc6e587a11b1e18ec00883f7002660541a78015042e0f3433e88e525221ac494c93051322603c7998cfd05ca15c2036c07700da0022063cad30a762b5a036c0af0076385c2d98077002a007c53994d32e6a366c064862508aa0f3c03640a780062b7a00fc01f026a01de03a80ae803f00ec0de8015015e16cc09a9603003e212c31d8253213a0da200fc0af026a0f3400f8e1b2a82000c01d80a72692088423896030b664fcc0798165037a00541298213258a0da43ae833d0416081c10180931b4a4ac4493889c803f02bc09a803b2c060f340de801504a601dc1b48279018e256c103801e82cb1a14004413581e60022082c075001103ce01d8615000602bc1a780f30b6600ec08281350cb6196422e8187166e0d2209ac03b015e16cc1a7810508b64202082d4b5024503ce079845b2d6503ce01d80af08b6385c47940938e7e1ef2048c1591a6902264048da080470604048803b0112036c01196e11555008e0798023064a3124183818118da29d40e5837d106a20b4418881b0112036c6108091007604d4b708fc10546317a044c00314ea30840c08c6d0396008c18380f3042e2794012836106fa20c441a882f103620b44108089193a0c9462486e1054a024c082813502ca317ca5982a303e638c41a0823f2a3105960118307030231b453a81cb184200941b0837d1062206c41a882d026a03fc584413581e6008c1928c4914ea0c1c04882a12442510464b929f2a820fcc1da83c119364b8c646409381e6008c53a8089064a312464e8307030231b40e58c21004a0d841be8831103620640488261042e04d40a081db07561fd40d980932592317a049d4b305460b6c0f980931c6104d60c08c6d184200941b08f0c81271af4772408980460cc40794023a94e0244079808901b6008c0498c9b07e607bc9eb8d56812731b409a9389106a223404880f30112036c53a866b08de4a2c00180090a7233f48578149252611cc1b3829b03b64784a2180f11b6d008e04880f30112036c53a8c6d0076098410b89e30126326c0b2959d1fca32349af94430cce032c12381fb0046050c31986c130020b0a0b2cc6d14ea072c07980910076024c64d96fb106a20b4418881b0112036c7f38e33042e174c2cb823703ba07ac0fc8fd718921f9444b804d192e0b9c97183c119190226636808914ea072c07980910076024c64d96fb106622bc329879b02ca54f433b416594ea03cc048803b0112024c64d865318da) (q (ReplayFast.packedGroup 6 0x71c17c84eb09c200eca698cfb003e00245468a732a5e16ac107923d028609a40d9816081db03dc0768104838f069403a801f088d069601d81a48353485c0d0818080eb00ec07b825f052e01d40d49539003e0a040d641a9800603dc12f80750076062c14b801f038e069410b8a83049e0f441d18e971d523a6470685a5009a330c0d4424faa5e2a245838bcd012e3a5c7508ea31d4a3aa42a48300838f00ec00f81c7042e06b20e3c03b01ee093c0578003003e071c140c0df1a05071e5188b551636071c54f425f801203b42b083dc849f007ca534119a0fa0462054c003015108460a480c707b106ae15a82b7003655820b4c7a501ee093c194842a82ab052c5a9413d86e202e43ec4095812a1cfc0068021003e000ca859535015a5b8413d813d04660a4c1a695890366055439b83c282ab08ccb708a292d3a27dc8f8413d803e025400180ad14ce5b84a9a802102d228a49f5813d18b60ccc4fb815482d3000ca9a80950e7e003400f88ff02d24d9442d823505e6316a0b4c003015200841408332812b007c0c580032a1654d4ad8809527d605a483e827b27fe5a5c12f88ff0b020ccc1088e4e82d3062c00180952a16003400f832520fa09ec2618232812b4fac151800306b202a404a833306861b4c36693a50f7e280a04ac3310316000c151800d003e025415081a703561e149c086ef12860f6414e951b0db2140479984c502d10a8e37b82a1804250cc1e1429ba67e2dfa13cd1eb04f10a561e680088527467c6f24287aae24032140c3eb07b909fe70c8eff0de63c7213cce37156a3dda0c8c00507a6002420b8e2e802b00540c841b7802a06da01cc015007109de00a836c82c300540b04199802a0662134c01514ed097600a8cde84a700546d44247802a547a11fc0150e85088600a88d6843f00544cb4219802a263a10ac0151305084e00a8958841f00544a7420b802a24f2104c0151209009e00a8026840f19b408d41918f4a26a2069c3892c69027e01780d3013e1802051c7a501ee55fc9509335014505b600a80f7247d0086103802102da00cca7e860300060642103c02101ee3d2a02dc7a101ee30ea010c0f70006062c02d802084070c5418b82bc82db03dc0b641fd88b605120f9c0f7295107c6654823083db165c0ebc02b043d03b607b80ec83ab16a43db89aa83a303dc88b41c381ee492a0b1c5d3060e1c1cabf82bc828b03dc346412f81ee4e9a071c09901c5035e0f5828a81671b7c0e680990a92436406b822b016606840d1870908b205f427d83df01c212cc1688424825b02e43b892e110220b7c46a40f79bc200ec00f8d0281db116c2d9801f0076385c539966111f1039e0068824818f4d2406381410e520f3c1e981ab2352115c1de40c7802203b400f80e718d24d2406340e787a60ef42d7801501da00341e783d3018e029c02180e72aee395c20240c7818e03b419880e7262603dc00683db0f7e0cc40e840f781ee17b4076801f002a00442d787211be103de06380ed0662039c98983db0f7e0742063c0ed003e00441e98c6901da03dc0a280c701ce03aa063c3cd068604b44ea871700064a641e98261003e004437d8f5102ce309425c91e12f56031c29f8c3281ef03b4097800907a603dc076812f00120f4c008801f18d104be0738ac301da003407bc71701ed03b60a481630006039c85783cf07a616bc00a80a70996137c004957914e5039e073804300060eac07680e709be46a4394801507a60f3c72b83bc81db0044073832918b21abc00f80150b06162466f40e7802200549d2988701ce052400f8b430b0615ec6f940e7b10e58ea008c0ed0022070c00a847301ce25cc09740e78386007c07397811e590046076801101ce070c19883290f3e146cbbf82b90036241c0e8cf83078903b6076801330ca039c3d281c3003e4b32076c01103860ca462d8d1110c100460e18011025e03b43d2801f01ce1a2a097c717046903b60e1801f002a03b40e8827e81db07540e18331065e039c076845b060e14e479290631f06070c19880e72f0207540768145025e00443cf8954827f169c17440ed8086000c0a0813f09b64d3405381210af203b423984431e6507560048ac301ce070c198832907b61efc1dd81c301ce0f6c02184db0006048407680a702821fd42268f328023039caf085b529fa0754073934d30ca4a6400887850a3603dc96480172d2e07c20eac785002a196432b89b681cf0f4c0e18721001a0ca400a85ff079e54249d281d508ae1e3c3a1889301cd07563bf95090bda0f3c2ff83d30b5e070c00687210e320cc400a81d5077e18842c986b30efe00241988a731d96258ca3b898909a2086c3e541d587a60f3ca8493a508a617fc1de41c3838654240a441c38e5213642da8680836f1efc1e384072842082489641b189023c32049c0931e5906a601883a8834b007c0d641978e060af20c7c2291c7505de002961682c74d24394408980de02220afc00315b104660ed84f6822323aca28928a81c711841344083817227ca040c421072101e600f82830231016e054828280ab00340a4404f834a203c1474045ab1e0fe2006c0450066007c00683d329fa2afc92781230011003638f80330b5a013cb328003008a16fc3c28ccf003e00344f8929f00aa0d64071405589ba38a419291af00064954195805b2886) (ReplayFast.packedGroup 6 0x5340e6814f021231bc0e2817b18d6000c029856313e622240d1881b030206863328c4083032d4c372830b05d905ee0e6842d26c609c423989b2821331cc534814d039a05941a181cb18d5040610b8baf18e629a40a68003001211cc216810914d2009404b8799029a07344e5836524b6014c2b280c3110e068405b80b5005e1f8ca8c810102f5053e0088372802b29a40a681cd007658bc2af8c730a72005412a81c10e7a14ba058cc730ca629a405c879901f207344e580b12c5e00740a7913730ba030c1098884816331cc3298a6901721e6407c81cd139602c40db84730006014c2b181812b324f1c44293b304274f9c2cb926110424a3c46a85bb009605c2058c0b101f231cc53481cd01064d8c63581e18006014e01d80250b6e151c02980230432518a058c3b5000602c4092c473036d02c62168a69017231cc3cc80f9039a02c4b17801d30ba030c9f3802b07c902c60db80f918e600ec53481250df60594637850d004602c429c81c08163194c05c8799039a158c4f981812b324f1c9f380b0824b009453480b906e231cc3cc80f9039a272c63a9463211204cc1f58b75188231c42db880d1e62054c4f98181110a1eec015804d011a0494a8c41b781f200220b8c60f00de00ac03295190f821f1440287ef04d607846d040c782e2031c14c413b8df6518c534814d0076052408f81170276084c63583c1286655043ba89e6827706b407d80cf0276065440a81b6842b1bec8978fe0837729a4782888b115e2d4c4e58c730bba0fd415d97a70c9a193c35d86b70fd648144218261000606ec01280ad0a8e025c6ba88cf1d2d053686a805b01f1039e073814d181612c2109c42d0565072e1da9362838b000c5668a551822026408481cb1836119c05d879901e5070610f8cd68213072c60d8a55021211b46084109802e02ce0e08c13060e298452a8003159a02cc60b803b078250ccaa087850dde26d40a497ef014e25ec608841f0bf602642a4870513de3be2059ca6100062b340848a5500062b340e281cb18361e4c33382410a222224443888b10f21f8c42c91bb04262ccc608809901660ed409a421380062b340e58c1b14aa1b0c5fe86c927720ed47308c1107be02642a48429084a18bc3168b8b2e5e50b4b458151180907066098a6100062b34084935f288607ac10a8c15043a222440d824d182e144444b81c1042509361e08133086908760018acd0396306c3c98a5504823cc460b8c1904330f049fd421583d6000c566803b1d7e144c444881b118e084c0fc8bfd112e0dd460b86b5078250ccaa08e6113d24bc2109c6cb0396306c52a8b330bba0822084c1cb183629540848bd68413616cb17876f1b5d072e0e5879514c217fc0b641cb80062b3452a81cb00b6304460980990a9202ec0c041cb94aa11942378c1300b6306a0e0c6c317f904d623785110dbe13f40d180c282132de460840578246016c22e40538512008a00bc01100763cb410c97808023014c0088017007605d4084805680a7005400880170daa1e7c063803b0ebe1cf4554821c80231b34369801100a6084c1e140b18b2e341a008c74d11fe05243a6879f0d8e1bac374877911fe1b3436a80032596495400881c0802f04d4058879f002e1b1c36a877911fe1b3400186e90dd600440a492cb24aa070694992271e6504d6058879f00761d7a00bc03b01621e7c00b85390ebd005e36a92850d9a1b4c00b8053015e036c109864b00061bec09a81c1040224ac9ea87230fae2de43cc959914164d9c92d8c7711d64b8c2cb93e70c1a55144538636838304d436a92850d9a1b4c02980af0426000c50e8aeb15fe12140e5879b070652ec41a882d11d6103c01141358daa1b343698053015e005c06d8213026a4a1400181c1143a24b45758aff03960a5c3cd835f08ce26b42b141c18daa4a1436686d3002e014c05780db042604d4001836106ca50dc4e88a6d18ee119c0e0413581621b5494286cd0da6000c3cf8ad3182a04d41b183571722302410a803b0ebe14e4104421599aa1b1c1a5824d042908264cd8a590426005c0298c2d01b602bc0e0c9ad141504d636a9285182a000c5698015015e25c401140158d9a1b4c0298135002902c636a9285016230540018ad30e7e30241ab873d1866296429f93b704d202ba058c73f0daa4a1400180b1052e50da058c6d5250a000c10080b1104220bc413888d0e7a09a4057938d14da4cf494540b1a50a1cf439f872f0daa000c05881c1041102c6a1b8c5718fe02c4915881d188507061bd80030e9a080439e874b0e7e1cbc36a8307001a0ca413480af0f325bec41a882f111a20840e08ad3129a3cc461941c186f608040e0829786a60d8457241c18f323fe40e085630cda44320e0c799038211bc14b80b10f010a5e5728f3118c902c6058944f1605082636982090efa329200ac0f70029038e0e280e28503000c8c4426981ee2aba12fc0f71cb1095607b920c84a700ec3e9424f81ee4cd2107c0f70d15079e07b9786830b5dc40c241c7829e079a084c0410211069610d847a82c300ec4f0414384a60952082c229125d03b61ef851c809f0dc417082e3009d030e23780c3181d0076237801d1bf501d61628025178a025c53d403b803e00ec0d28281003e01d485780f70076243c32486190c82069400f8ba1047101d603a80ed01ee)))) (q (q (ReplayFast.packedGroup 6 0x62010c051081e063a00cc06f0066051402d83cd03e6079c363865b00960064031830700424fcca108079162e48d40018bbf02d23aac288807480f3012c9f9806f006607cc0f386c70cb6093c0a2845b0032018c183802101ee01ecba58eab081e000c0848a4080df008407b924e806700cc025405b80de05b407b801900c601e4010874500de051422d805b013a28b458b82bd16ba02ec3ca93f3002a000c5028024813b01bc00c83d901463e0a037c04b001a24c2031c0212829012e9f9801906ee01bc07d80790032018c02585ff225d018e07b866b1c663f6c7eb8fe70c1a018a025c06f01f60f6400c806f013a012c051c25f272d0276037804b00b2006407d811280df01e4037802101ee0272037c07900de030411580a30182174c0e1801900de030411582bd0e0e01e406085d300de08ac4fc80d88183030403c80f7019e0f4c08040cf804203dc3a240a38ba6033c010801901ee242405183e081b3008400c80f713b21ca40cb406f818201e407b80210c7e0f4c0f9802100f203dc060863f07a63a1c010807901ee030431f83d31cfe00640b1802101ee01ba060d3f3018203ec025801907ba065436240c180b6002403c8021003203dc758896914d501e602d807880f7052cba44079a3b601e401080f704fa0fa203cc003004201e49f9801901ee476c010827d01b20f7c335814508b601ec3d28665041e4f947c184cd163229fc58a8b0f07160aaa03dc14508b64fcc00c80f723b6008413e830701b219ac0e8865d03263e0c2668b0d14fe2c5415e80c100f5036606c802101ee2ed206cc05b23b502ce05b80d88163390408690168033008400c406380620e9a00cc0190c06097a00cc063042e03dc33580b10032391c753802b01ba34fc80e4019803202c40978063016616e409283cd1d31049603185b9042e19ac06e9011081e370206ec3cd025d02ce0318597016204bc10b866b0bbe0f3444d88a10f5a1f1c05982170b2e1a5c2ef40b39d42383474c983b009a3a7c4e480a71d050066301805b04660e540f387a1041e124cb5680192c9d02c6301911a813b3f9c749840f1fb5022e04d809d27aa2862031c08b01ee180c02d806301623a9482882170cd603748ed80b281bb018c07b827c8163414400291db04f9018e0c580030c0607f403180b10c06085c07b866b20a23a94059cdc1204d02c602d8395060e180c1ef91db01662eec058940f04be2e0a058c867106e4d2c9f9801480c702c40048603042e03dc0028e7f22b205dc77d83cd00e20944015917d228a1aa406e948d009a484c3348063027e13b44ea91748163180c12f805b23b602cc1ef860301623a94084c0d10392026451d8a450f3a1524b65940e8163016c8ed80b3072a02c41958a408167180c07b92788117022c0594101800a4142059c0210163180c752408d9c8e327c7c2406f9cde39f4709406594c202cc531831101322b22025c0fb019d005600a806518ea012c037813b042901be032804b225e31d45a98a69029a07340378c6f210a572c2e9971680df012c029806506d209dc00ac04b00ca44bc0e28c7514d205340e6802321121afc00a96db111231bc43a80031fc200948b98547020e583a032c04b16a605a4029404b8096053c63a404b80a6180c12f80030f2a014c534814d039a00ec5f4804b0ac614e42db87a10e7a1d7a00aca69029a3c1400a8c748097014c301821700b631ac534814d039a272c44488851116206c930885f2376231482093c5252a5254037804b0b7a0ed4015951900ca0f643e080fb0f5a1ffc183833129ba25dc63a81c50dbe0a92029ca69029a0acc0468c75020202c4001805281631814198821080a7023463a816518de29a40a68c730f32073402985651112206c0588be902120ca40e28c4102560602084c02501622fa40808e6107be023463a866714d205346398799039a014c2b2888b115e08442e985f90bda01dc4d28c7107de0882080c08d18ea05946378a69029a31cc3cc81cd00a615944448879076a4ee40d0408d94d205346398799039a014c2b2888b115e46ec4448879139604041da83c118de1b7c09a96eb09fa068c093812901b2000c0158025011a54643dc82bb0bba0fd4bd3864d0c9e167c34d87ea820302c45f48667020204943a081090292000c01285b70a8e0fc4105802282130404092853901622fa4333842d14d205346398799039a014c2b28889118e206c43c803b060e0c9462081c506ea1ad435f92f10046000ca1985b718de0fc4084410180a631cc534814d039a0404011817b16a617741048307037505ee08080230df629a40a68c730f32073402985651112231c0588be902f60c1c1928c4106f207120bdcfe10d863e7a080c0b117d239841ef8667085a29a40a68c730f3207340298565110a21f4444881b10f20404637812502120fc468441258df6014c6398a69029a07345a985dd225e0822084cbe9042e1d041058149231a0c1c62093b910ee225a080c133000655045ba802508ea147c638405381622fa4639879914d205340e6810118ea518c84481330006009409283c100a655047308b750ac611d41ef8c712d062212080ca69029a0acc08480b117d231cc3cc8a69029a0734065816518de143401181c50cca310409581e10ac6222440d818102021b3c1b9410981622fa4639879914d2) (q (ReplayFast.packedGroup 6 0x127c0068e3f03be00b61668f8301ca3aba014d00b1c6e2d847ff4021803e493a009c063003218a403a802d015201442cb8013004200a47548265006a0024ad58207077e3a7c25280af09b63a0c70682d9064100d60098075005a02a4014802100a202a41328e0d1d5208a4023802f1d06010c26d8189079a30fcb148e988053008400980750152014420d840f001200d401482290c861fec3fc87c71132380403983bf079a405480f869b094a3282039c3cd202100a62078075005238fc1df8e3a8053106c0048029079a38e2014c021002602a402881af1c910086009807501520144010841b081e00248119049077e0f341cb9039202e1a6c72082730b72165c321810d1c0a1fca010c0a91d41004e05480131d42004c03a9865005200b405480510b2e18a420d840f00120f34a4397171c8202c48119017265218ac1df83930b7258743f987ef2072023c23e401380ea4d24054805100263a0c70c8259081e190c0048f130fe60f341df87ad1e2260ec78b401380ea00b405480510b2e01e400983b507b601cc1398021077e2d8471f4021881e00845a38e3a80e718a49278072802701d4c328013015218a403d8e991d3e0f3461795aa80f701d4c3280130836103c00483cd202a30bc8084079803201d426c802d015201442cb80e1094e02bc103862f00120f3403c8e9928023fb203cc4a701c201cc08594011c6901ce6668e0c80a30144016807300e901460168ea50236002402893290fe621a403a9045080200141df903d20a6099c2528f1d1a8a010c26d81891f9d00b600c80750c5254241e985af0012106c03c8e0d1d0656ac750802d077e3a7c07084a70b460c8c749800d1d5225ac0dc94850142085c37d92f51d1101e600c94fd07a60024a84896b0e4d01d603a85d307a60644004841b082e3a8c001980080eb02a43148075269205d203ac0751d46105c00483cd1d3218a47528e0d04ca493cc1940758c52106c2118009054e412c1e69019199a390a029d24f0506000c06893eb0126014c03a85eb028d01d61c580d117720d6c84d8bac80df0fb44b54053a33200ec3b095e70a72000c9f5806700020c1c0378053269620d4446924f0032034407481231415014e00c805301f2022c520406f803209d41c58a4100a5019e75482d51d2900de01b883f115210842cf983e80c700ec000406180320bea02dc2f10355013600c82fc8083013401f80410026003c00b80630da2052402a8307012a019c69285390e9a1d4c62583dd00c208d422d85c905e603ac02d40678032013401f80630082015494c873d0a9614d42fd83c280c7013401f8041002600642739299029200ec3b0854b002e018c84d92c9066649cc4b583eb030d018e00c8149060e00ec3b085392c823c944b193eb00b501861ec8c4b1361016e8d981c4809b00ec025c00300c1011600c847280630d5449382c11fa50006723804b1d4e011401884092e964144823804d00024154380805b1b9e60cc3fd901d0f9a027c14a405b8096493a000c04d26920002026c04b008a00c4ba5924f050d012e02280312e9600040258063050d012e000804500620fb40ee404580625d2c000804d269201141f68239070d0116000804d269241540188409005e5d2c8288ea7008a413420c8009079a411c80e8701009501167538001009a4d2482a8031081200bcba59051208e1c0402283cd203a012ec19809b0815011600c8001269241540189051208e1c0426d95ab0bee0efc81f84a51462031c54440318062013400080430b5e0f4c202934d079e002426a904d0832031475389ed008a09ea018c05b000200c41e8901d009608947f383ed00b6403401883d1203a012c1128fe72ba621143fe800d00de4152018c05b201a00c403a8fe6806300041f6803080c7000c01f826123be5c32018c05b201a00c4033849f074a21143fe8ea700f23f9c006806320a901e602d900d00eb06d47fd40678012016c82383d70032016c80680010046128c25d903f20aa110469d405b800216bc9a6904d07a6411c2ad80088003052402d9051000200347389055201a391c78f804d00ce3a9c44788450fc2352416c81f5012e5fca033c14900b641447238f1f0002403400690551dde086c7c28d4904c20b646a9904713560b240b78fd128fa326202dc0011c8e0134000922f201a3c7c7239083108a1ff402d97f520a9016e2e9974b000248bc8068f1f210621143fe81491c8e00b4ab8921d04c20634927805b1a4654dc0b781d5208d016e78f8001245e403484188450f920232000cf1f00020b4c7fd400180b65d2c8288f1f1c8e00b4082921d203a1fec44a87c700ea415482389c900ce000425c904d29fa0f342fb40759c8e3c7c02d9051008e411a02dc0191e3e0524006905505b20f4c0c3404da08e40342d4804d1e3e56e442287fd00ea075402d948a80eb16a401881e51a925d2c1129055001a3f9a02dc26103aa05bc056404d80ea415402d804d203a01e4113823080f300fc03e8981015609eca8280a480b701d482a900d0b523a9c3a28d9100b64df442287fd1ff6493c13788b313be3f447c280e51fcd01d680695d7108a1ff42b38fe707da01be753806391c23fea02dc4bb09464154c36903e809b40342d4804d007e0fb47f3877b04c2074c0f8404ba01a01342d487e48067004463440198f42) (ReplayFast.packedGroup 6 0x1c5ec402b80fa10b40228008800f073432989130f324a2c99f802f276e46cc442888b111a00ac1ab831124c222bc00340238032008c0018ad280470064010801d0192036a00ec01d0046000c29c82a90e7a094a011c01d0a72001400c802100fa00ec0e280550012000c1548367008a1cf421793f1019601b49af824904ba011c0518c0700461a741268326808f00140018539003202ac01d98350ec205cc023854915a5015600b81cd003a0714530802100fa14e43cc803b0ec21ad40ae81d8803b007400c805516724fac00c807d038a0cb400b939080ab0074010928b112220dc002804100aa529c0e293b70afe005c9c8878b02b2018e949942480ab00849458891106e0c1c2bf8058803b0074002807d063e07148d98307053d00769f5801c808f1b643688942803b0074010928b112220dc0018ac9000a00ec0e2938f016d007603e93eb038a46cc1888090800b011c001801901562e440028b9514c228f40108083003a07143cc807d00760344c3a8b0f0bba0674056854b0f461cf40d48ea50eb203fc02a4005815628f4010895700060344002804916fd001600e81c514c2000c3d180ab01a2018c51e802101064a2c44588af110a21f403e93a9161e17749b48077171e23dc1ef84551cc20f440028b8c808f02c400ec01d01560dec00c8b9100fa00ec04191b3008e2dfc00b8ded2bbe32b48c640838156000cb1280d0803b005c0558021147a0dec102934b106622bc03e8b0f106a1f54417926101762dfc1c78019172229849a988f5049a2e3a00cc0ab003a00640bf401d800600649f581c50106008450a801d158201f40e797e7112220dc2bf8017060e29849c8831115260a7c56440838a8a006407e401d803202cc29c853b003a094c39e800315ad007605985450032008403e81c5013e007428980908057194c442888b112249848dd88af106e235441c83b70cea07b41c2401d8172073c32988e9003a616c89b80c3110a00ac2cb926104da4a3a027d7e7110a4984446865326ce5c543cc933f01064f9c94788d501120ce419d8415009e1bf418e881f28ad011e010807d038a073cbf3888524c2194c14293672e2a165c8d98307015628f4102829b010623540eb804681670064055817f004201f400b8a610a2658b44429261003200ec0018a15251e08ec13d409f8006285200cc0190123005c530405d80ba02ca003c7990ca60edc89b85d90dfa10543058637114a20143ff80910486001c05e85cb051d0246146828b017e07da023c653026e6172017c5d50c9e498a00cc51327d6071482c93eb038a144c37d854702de01f40559391005e44bc0488205003200241b393f0805f4fac0e2809f0a261bec0e4802100fa151cbf38891106e05bc05a80c12712011c01d80b50392008403e85472fce071413d823b27220c1c44588af110a49840178a4d0ca60edc2e980d7046d030618381c501820a7c53140c1804200ec34e8357053e02deb708bfa816b07149c881c9004201f42a397e7111646ec0558a3d1f1237b4071802f0d862e3a023cc0714ae26540e38bd8805f151c010879900fa2de404c8573008e25b40d480b5016e00bc0819518814b02b4052409f8a26027c06090590389030628981c9004201f42a397e71112231c04f83750d6a05bc24f87a302c1027e1838311294e0712047c60b0e624812010c07d004201669f581c4808f02640794021802e29843ce837b008e073405580950182222c44891bb106e61841c28097060e023c14f80592baa027c04c802081831e7402381cd0ac6027c2a480208177194c41c83b704462352058d2850389004e0098744815f29c40198015038a000c5788b790a922fb4057816b284a098c5dc40af80661e645388c5d25e625f2027c65301720dc4027812c815709840c5803b249d012623787991e62222c45791bb110a2084930889102a614fc0e6865316f202e409e828f251e0d4404193e7297a566402485bb0b2e05c2052c0131b22007c7b340a38026364202bc05700110286aa983b880330064863409f8032057a04ec0190379026e00c80ae812f00641254095803203a2049c0190229023e00c81e2811b00646dc408b803203e203ec01912c501ee00c8a0c80f30064539407580321e1a039c01925e9016600c8bde80a3006453740478032297a01ac01915dd00ce00c8c8a8053006464240218032309a008c3ed2692004400683d8802300341ee80190042007c0088d910c6a00d40ed8029001a00cc82b8bc88023006401a801120ae34ea008c0110042076c00f80010052236c6638e290ea61d3499380470a561d14028821722e641b2028c4ab2ae21834800404783b6000c3a496a924da47c48b991af042e0d343de80d2806b000c014814124aa0084006801f0fea04840c481b3262a03c40668011198e0f2c64a91f10eea1df49938283069a0ccc3de821701a500a626f800d07ba137c01a88db0052173c02c80e5001a007c89d84d7093e00840008051042e35049cb82f5088a011a028d41923d607943f98869200a3f0c1f194d7200213b46bc4047828203d201ac00d09be127c010802d803e44ec7c182788053003400f84df2276137424f802111b600046c8802911a621143fe802d1d3238e4321901a805b137c31a800d003e44ec26b849f006a2d84503802d207900d626f863509ae))) (q (ReplayFast.packedGroup 6 0x85c9fb8233244207ec0058119021e014c069400f800a001c01d800f035a09ec122871b2331003e0028007045e07e48cc91af0291002e00280130041001e005801f000a003c24f80070002168c013800d004a25aa013c0050016007c00085a3001e001c24f801d002200960c4803f002b014c00a401d81560054169827e802b02ac71a8ab51ee9003e0078005001600540068c61003702ac00d82d5201e12c48f5401b8156021200ac005001e002c00f80010b4602ac00d80ef002235fc00e8014803702ac0078005001625ac0168da50036348a00ec2d51c5a47ac01340159c6a389c8f58014801f0014005801f042e007424f80070466003400780ef050200040298e950f9e3faa007c233001a0c940094007893e00146b682f11c9a008c00380ef0312003c1494023802e519a00ec0ab042e0014005801f003a00446a98023045a47ac01282d5004f39b455a8f94804b02ac8f5801f0022354c00a8e348047002c00e80110156085c00282331ada49740694021a3d6285a00ec0ab042e00148f5801d05a63c3a00ec0ab2c69002e005800523321a9c16393f88017002c0a481ad007600665b18282801708e401d822f0b8a085c00280190d4e16b46ec8c31023a54b40a48cbb0286000401f800b0cca539a005c0ab093e13740c2800b059608f47f54019a332001200acab51f19004e37a800480130074a5380130c0a00741e783d3000642bc0a480430012029caa080191fc200841fd8189002a115c19a822e80430f4c00e8149001200ec1e785af00f2066401c84db2cd500661e9801d002605240048043215e000c302801900760f3c2d78093013a091c09c84530562021cc00827c8027007400c826100760f3c1e985af004201cc00480010046004c00282031c663f647b9804d0b46069404b4023803a529a010c1bf003b003400c800500de2afa00cc3d30156015a00ac3d328ed004e00b80210f32004c04580190156005405789dd14e20eb46418c890a764a2c44293e710be21f45f6801d0bb6175c0118131004a321c98184770a1a31740cf83b5004e31ec0658e611a320f7c96e8af0804f11dc29d928b111646ec02e88af110a21f442f8799252a52540888d7b2f7a017c038808f0a8614840ab87b2804b29c4b64944926b231ea011c0190042022c00a801319060eb43cc8a71015e322429d928b27ce2fb400e85d70bb6222c457888510fa217c444887913ba02ac623836f004a321c099802318f619449718d7b076a1424bde808f04ad008e0578c890026032ca19887100461dd401e8e8d0e6a554c0d392b918b9007653880af191214ec945888b115e221443e888910f247bc03b8c7b019600746238023190e0096286839c804750cc438803d08ea03b200ec0af191204c4b648c872606150c62e8d1915e100560108013011600642ee801514da144c01187911112231c0c185130bba1e643b7801d0e21008e2a380031431005600a8013004615142a4819a8047006401085dd23de0734009808b0076008cae58209004a144c35a8c7718fa257ca194023803a0062009c013015e3224010879901562ee453889dd0116008c5788ae11e6201244438bed0fc600540578c8902a61e64538911f02fa03fc94c942525e5004e00a803b0026152c0134013802a00ec00980278082028a009c0210032177404585390aa20804b8a86530082005401d80ab0026009c0508b80804f00ecaa9827c804b1774acc876f03dd0086010804101562afc04a402380821e2a010c021000600d2010c09b00661e540458019000a151c02885131e0a22244638875039a0c6408386bf2db61324386802908ea1b7494f401d8632001200cc019004200740b78158804300ec010802304f500760018021007609ec00e8023804209844a48a2b012e0914593815503d100860558b14803b2d3c04b8a2b0f322a640a8911f002900660018a98800f36c40d84005802e001c0018a150076000400e801914b20014010807d015629849f581c500460c1c9c88a63144a0a7c5268149045e047c08b81ff004e01ac04080250ba61c1c17f84df200d009632981c92e2a05e45194023800e01f49f581c5000628549598a56803b01641bd8017000e001403e801d00460e3c1838a6327220a7c5124023803a001c0018a1500b201f400b8a6100322964002803b05ae008c52e853f134646cc529830700c5008e2a5938127a50076003802100fa005c5308059003229640018a15039229343298913144a0dac1bd80050f3200ec00e82d70046294453183990dc246cc41787f10a7214fc3979381041a2972011c3252cd24634b6494490dee0c0c8fc92930e7e4de408f807b07920ab200ec007004201f400b8a6100b2006452c8003142a07243298913144a0dec00296ef071e0d5c1838a6314a60524117929307ce047c0ff8cc0800f000c00b8a610056008403e93eb038a00740118007055201140178047004a307c0bc869d04320c9a023c02100fa4fac0e2801d002e29840038045005e02e4329802b039a1e645bc84232f2644dcb9e81eb02b60c1c1818064808b2b042a48bd8805f1e6432980b906a2096c06187d50e0e22e45cc4007804201f49f581c50f3246cc183802f000e4a9c0d4402f803a4fac0e2802100fa46cc9db81cd0156013c5604007802e298400e93eb038a008403e80ab0132) (q (ReplayFast.packedGroup 4 0x240038b1700060354052400785060fb4003400b92d6003400080111d5e08a40344009842e0004002800b0472052482f80df001200fc02540098012109c15f8013015600047489570802700047e182bf1fad00460008f25001a524a005c0050002002c007c0110061002e002800781d6000600080a90002002c2da93490076001a005c03b000a00044b580430312136c3b04007804613640ba400181560014007801f000200440068007042e3e0c958926b05a6059a003c00f003e0004006913b00220014003801d24d60f62003c00f000200340088005000e4fdc91080ab01a60b4c78c8f0f2c4e4392000c00f003e0014055800700160084009896b002a043c000801700a63a54030805b1ffa3fac01b823f0f1e0a447d04017800a039c00d4015803e09ec122944b102e0ca403a40138042002c0078013002e0182009c013001e007c6a98005004a043c00a402587da0232009c00f003e004a010c00b001e007c0028007042e08b40098021021e014c0129221073e006a012c325001d008600f827b048a0c94a2540139aa60014055807f1b62285c0f28e351e1a1fec42195b9295d002e002800b25620b545a0400b800a003c005896b0006004c0878a7f00cd004e002800f001625ac00180ef011a01048c4400b801e007c00280ab000e) (ReplayFast.packedGroup 1 0x76002400081ad0292000c00c40018002001c002800f0015001e00280ab060e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39260 : (runProg 6 (evenMask 217) (s39260,get4 s39260 0) p39260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h48 h68 h72 h76 h82 h88 h90 h94 h100 h102 h108 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s39260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R (R Z7523 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z952,Z4668,Z952,Z952⟩,⟨Z1927,(R Z5518 u90 90),Z1927,Z1927⟩,⟨Z2691,(R Z6678 u108 108),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R Z7607 u108 108),(R u65 Z233 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4881 u72 72),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2105,Z5735,Z2105,Z2105⟩,⟨Z2896,(R Z6882 u68 68),Z2896,Z2896⟩⟩,⟨⟨Z465,(R Z4024 u72 72),(R Z7720 u94 94),Z465⟩,⟨Z1390,Z5172,Z1390,Z1390⟩,⟨Z2229,Z6096,Z2229,Z2229⟩,⟨Z3085,Z7065,Z3085,Z3085⟩⟩,⟨⟨Z695,Z4344,(R Z7848 u108 108),Z695⟩,⟨Z1629,Z5316,Z1629,Z1629⟩,⟨(R u113 Z2530 113),Z6414,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R (R Z7539 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z979,(R Z4768 u72 72),Z979,Z979⟩,⟨Z1943,(R (R Z5552 u90 90) u102 102),Z1943,Z1943⟩,⟨(R u113 Z2743 113),(R Z6747 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z272,Z3799,Z7627,Z272⟩,⟨Z1235,Z5067,Z1235,Z1235⟩,⟨Z2137,(R Z5804 u102 102),Z2137,Z2137⟩,⟨(R u113 Z2940 113),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z510 u90 90),Z4148,Z7746,(R Z510 u90 90)⟩,⟨(R u76 Z1426 76),Z5205,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2318 u47 47),(R (R Z6240 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3115,(R (R Z7094 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z732 15),(R Z4410 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,Z5350,Z1712,Z1712⟩,⟨(R u49 Z2547 49),(R Z6500 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R (R Z7556 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R Z1046 u17 17),(R Z4788 u72 72),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2006,(R Z5599 u102 102),Z2006,Z2006⟩,⟨(R u126 Z2790 126),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨(R u15 Z320 15),Z3848,Z7659,(R u15 Z320 15)⟩,⟨(R u18 Z1293 18),(R Z5088 u90 90),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2153,(R Z5968 u68 68),Z2153,Z2153⟩,⟨(R Z2986 u62 62),(R Z6991 u94 94),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4200 u90 90),Z7778,(R u76 Z603 76)⟩,⟨Z1468,(R Z5233 u90 90),Z1468,Z1468⟩,⟨Z2353,Z6344,Z2353,Z2353⟩,⟨(R u127 Z3162 127),(R Z7121 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4488,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1796 100),(R Z5385 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2622 113),Z6564,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3351,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3682,(R Z7578 u94 94),(R (R Z163 u12 12) u36 36)⟩,⟨Z1076,(R (R Z4824 u72 72) u90 90),Z1076,Z1076⟩,⟨Z2034,(R Z5674 u102 102),Z2034,Z2034⟩,⟨(R u127 Z2847 127),(R (R (R Z6834 u68 68) u94 94) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3978 u72 72),Z7687,(R u1 Z415 1)⟩,⟨Z1350,Z5127,Z1350,Z1350⟩,⟨(R Z2183 u108 108),(R Z6016 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3025 63),Z7013,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4278 u102 102),Z7820,(R u79 Z648 79)⟩,⟨Z1512,(R Z5279 u102 102),Z1512,Z1512⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6378 u24 24) u88 88),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u126 (R Z3228 u94 94) 126),(R Z7158 u108 108),(R u126 (R Z3228 u94 94) 126),(R u126 (R Z3228 u94 94) 126)⟩⟩,⟨⟨(R u18 (R Z885 u17 17) 18),(R Z4592 u102 102),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨Z1873,(R Z5429 u90 90),Z1873,Z1873⟩,⟨(R Z2671 u36 36),(R Z6612 u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3420,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3522,(R (R Z7527 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z962,Z4688,Z962,Z962⟩,⟨Z1931,(R Z5525 u90 90),Z1931,Z1931⟩,⟨Z2700,Z6712,Z2700,Z2700⟩⟩,⟨⟨Z244,Z3760,Z7612,Z244⟩,⟨Z1142,(R Z4887 u72 72),Z1142,Z1142⟩,⟨Z2112,Z5745,Z2112,Z2112⟩,⟨Z2906,(R (R Z6918 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R Z480 u12 12),(R Z4040 u72 72),(R (R Z7726 u94 94) u108 108),(R Z480 u12 12)⟩,⟨Z1395,Z5178,Z1395,Z1395⟩,⟨(R Z2240 u108 108),Z6117,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3092,(R (R Z7082 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z708,Z4360,Z708,Z708⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5328 u90 90),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2534 113),(R Z6430 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),Z7333,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z35,Z3598,(R (R Z7544 u24 24) u88 88),Z35⟩,⟨(R u18 Z986 18),(R Z4772 u72 72),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1948,(R (R Z5557 u90 90) u102 102),Z1948,Z1948⟩,⟨Z2753,(R Z6772 u68 68),Z2753,Z2753⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3813,(R Z7636 u94 94),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1259 u17 17),Z5073,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2141,(R Z5814 u102 102),Z2141,Z2141⟩,⟨(R u113 Z2952 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z530 15),Z4158,Z7752,(R u15 Z530 15)⟩,⟨(R u76 Z1430 76),(R Z5213 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2329,Z6260,Z2329,Z2329⟩,⟨(R Z3121 u108 108),Z7099,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z743 79),Z4426,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1736 u36 36),Z5358,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z6516 u94 94) u108 108),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3299 127),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u1 Z90 1)⟩,⟨Z1053,(R Z4796 u72 72),Z1053,Z1053⟩,⟨Z2013,(R Z5618 u102 102),Z2013,Z2013⟩,⟨(R Z2802 u102 102),(R (R (R Z6805 u24 24) u68 68) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3861,Z7670,(R u79 Z344 79)⟩,⟨Z1298,(R Z5102 u90 90),Z1298,Z1298⟩,⟨Z2159,(R Z5978 u68 68),Z2159,Z2159⟩,⟨(R Z2990 u62 62),Z6995,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4211,Z7799,(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R Z1494 u94 94),Z5241,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u48 Z2363 48),(R (R Z6352 u24 24) u88 88),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3166 127),(R Z7127 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4518 u102 102),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u100 Z1800 100),Z5397,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2633 113),Z6578,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3359,(R (R Z7495 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3697,(R Z7585 u94 94),(R (R Z167 u12 12) u36 36)⟩,⟨Z1084,(R (R Z4850 u72 72) u102 102),Z1084,Z1084⟩,⟨(R u48 Z2044 48),Z5691,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2855,(R Z6841 u68 68),Z2855,Z2855⟩⟩,⟨⟨Z429,(R Z3990 u72 72),(R (R Z7692 u94 94) u108 108),Z429⟩,⟨Z1363,(R Z5139 u102 102),Z1363,Z1363⟩,⟨Z2187,(R Z6024 u68 68),Z2187,Z2187⟩,⟨(R u127 Z3049 127),Z7018,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4302,Z7828,(R u79 Z659 79)⟩,⟨(R Z1525 u62 62),Z5285,(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u49 Z2510 49),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3234 63),(R Z7163 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R Z4600 u102 102),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1894,(R Z5455 u102 102),Z1894,Z1894⟩,⟨(R u100 Z2679 100),Z6628,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3458,(R (R Z7511 u24 24) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3543,(R (R Z7531 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z966,(R Z4751 u72 72),Z966,Z966⟩,⟨Z1935,(R (R Z5533 u90 90) u102 102),Z1935,Z1935⟩,⟨(R u49 Z2717 49),(R Z6723 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z256,Z3764,Z7617,Z256⟩,⟨Z1168,Z5058,Z1168,Z1168⟩,⟨Z2121,(R Z5791 u102 102),Z2121,Z2121⟩,⟨(R Z2910 u88 88),(R (R Z6946 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z484,Z4128,(R Z7731 u94 94),Z484⟩,⟨Z1401,Z5195,Z1401,Z1401⟩,⟨(R u48 Z2248 48),Z6148,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3096,(R (R Z7086 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R Z718 u94 94),(R Z4374 u90 90),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5333 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2538 113),Z6442,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3264,(R Z7350 u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R (R Z7548 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4777 u72 72),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1983,(R Z5566 u90 90),Z1983,Z1983⟩,⟨(R Z2775 u62 62),(R (R (R Z6793 u24 24) u68 68) u88 88),(R Z2775 u62 62),(R Z2775 u62 62)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3826,(R Z7642 u94 94),(R (R Z299 u72 72) u102 102)⟩,⟨Z1277,Z5077,Z1277,Z1277⟩,⟨Z2145,Z5826,Z2145,Z2145⟩,⟨(R u113 Z2958 113),Z6974,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4168,(R Z7759 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1440 76),(R Z5223 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2343,Z6280,Z2343,Z2343⟩,⟨(R u63 Z3136 63),Z7103,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4444,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1754 100),Z5365,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2572 113),(R Z6530 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3320,(R (R Z7410 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R (R Z7564 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1063,(R (R Z4813 u72 72) u90 90),Z1063,Z1063⟩,⟨Z2024,Z5640,Z2024,Z2024⟩,⟨(R u63 Z2814 63),(R Z6811 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z364,Z3868,Z7674,Z364⟩,⟨Z1304,(R Z5107 u90 90),Z1304,Z1304⟩,⟨Z2169,(R Z5992 u68 68),Z2169,Z2169⟩,⟨(R u126 Z2997 126),Z6999,(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R u15 Z621 15),Z4244,(R Z7808 u108 108),(R u15 Z621 15)⟩,⟨Z1499,Z5256,Z1499,Z1499⟩,⟨(R u126 Z2393 126),(R (R Z6362 u24 24) u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3214 126),Z7133,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4527,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1850 100),Z5406,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2645,Z6588,Z2645,Z2645⟩,⟨Z3392,(R (R Z7499 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3706,Z7597,(R u1 Z201 1)⟩,⟨(R u18 Z1094 18),(R Z4857 u72 72),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u100 Z2062 100),(R Z5720 u102 102),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2881 u24 24),(R Z6860 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3998 u72 72),(R Z7704 u94 94),(R u65 Z441 65)⟩,⟨Z1369,Z5146,Z1369,Z1369⟩,⟨Z2193,(R (R Z6046 u24 24) u88 88),Z2193,Z2193⟩,⟨(R u127 Z3057 127),(R Z7027 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z679,Z4318,(R Z7836 u108 108),Z679⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5295,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2516 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7293 u24 24) u88 88),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z926,Z4624,Z926,Z926⟩,⟨Z1912,Z5481,Z1912,Z1912⟩,⟨(R u100 Z2683 100),(R Z6656 u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3467,(R (R (R Z7515 u24 24) u88 88) u94 94),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R (R Z7535 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u18 Z972 18),(R Z4757 u72 72),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1939,(R Z5537 u90 90),Z1939,Z1939⟩,⟨(R u113 Z2732 113),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z262,Z3773,Z7622,Z262⟩,⟨(R Z1177 u88 88),Z5062,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2133,(R Z5797 u102 102),Z2133,Z2133⟩,⟨(R u49 Z2917 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z492,(R Z4136 u90 90),Z7741,Z492⟩,⟨Z1409,Z5200,Z1409,Z1409⟩,⟨Z2303,Z6164,Z2303,Z2303⟩,⟨Z3106,(R (R (R Z7090 u24 24) u88 88) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R Z722 u94 94),(R Z4392 u90 90),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5338 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),Z6490,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7380,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3620,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z4782 u72 72),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R Z1999 u47 47),(R Z5574 u90 90),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R Z2779 u62 62),(R (R (R Z6797 u24 24) u68 68) u88 88),(R Z2779 u62 62),(R Z2779 u62 62)⟩⟩,⟨⟨(R u15 Z308 15),Z3831,(R Z7647 u108 108),(R u15 Z308 15)⟩,⟨(R Z1285 u90 90),Z5082,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2149,Z5860,Z2149,Z2149⟩,⟨Z2969,(R Z6982 u94 94),Z2969,Z2969⟩⟩,⟨⟨(R u79 Z555 79),Z4184,Z7765,(R u79 Z555 79)⟩,⟨Z1455,(R Z5228 u90 90),Z1455,Z1455⟩,⟨Z2348,(R (R Z6296 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u127 (R u126 Z3151 126) 127),Z7112,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4470,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),Z5371,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2597 49),Z6548,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,(R Z7441 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,Z7568,(R u65 Z130 65)⟩,⟨Z1071,(R (R Z4819 u72 72) u90 90),Z1071,Z1071⟩,⟨Z2029,Z5658,Z2029,Z2029⟩,⟨(R u127 Z2837 127),(R Z6815 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3881,(R Z7680 u108 108),(R Z378 u24 24)⟩,⟨(R u18 Z1308 18),(R Z5112 u90 90),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2179,(R Z6008 u68 68),Z2179,Z2179⟩,⟨(R u126 Z3008 126),Z7008,(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u15 Z634 15),Z4262,Z7815,(R u15 Z634 15)⟩,⟨Z1505,Z5265,Z1505,Z1505⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6370 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u126 Z3224 126),Z7146,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4542,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R Z5422 u90 90) u102 102),(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨Z2658,Z6598,Z2658,Z2658⟩,⟨Z3403,(R (R Z7503 u24 24) u88 88),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3719,Z7602,(R u65 Z225 65)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R Z4873 u72 72) u102 102),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2095,Z5729,Z2095,Z2095⟩,⟨(R Z2885 u24 24),(R Z6871 u68 68),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4014 u72 72) u102 102),(R Z7715 u94 94),(R u65 Z450 65)⟩,⟨Z1381,(R Z5160 u102 102),Z1381,Z1381⟩,⟨(R Z2211 u47 47),Z6068,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3068,Z7033,Z3068,Z3068⟩⟩,⟨⟨Z691,(R Z4334 u102 102),(R Z7844 u108 108),Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5301,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2526 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z948,Z4644,Z948,Z948⟩,⟨(R Z1922 u102 102),Z5492,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u100 Z2687 100),Z6669,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3493,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R (R Z7524 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z953,Z4676,Z953,Z953⟩,⟨Z1928,(R Z5519 u90 90),Z1928,Z1928⟩,⟨(R u100 Z2692 100),(R Z6686 u108 108),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3756,Z7608,(R u65 Z237 65)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z4883 u72 72),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2107,Z5736,Z2107,Z2107⟩,⟨Z2897,(R (R Z6887 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨Z466,(R Z4028 u72 72),(R Z7722 u94 94),Z466⟩,⟨Z1392,Z5173,Z1392,Z1392⟩,⟨(R Z2236 u108 108),Z6100,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,(R (R Z7068 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z702,Z4348,Z7852,Z702⟩,⟨(R Z1630 u24 24),(R Z5318 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2531 113),Z6416,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u65 Z30 65)⟩,⟨Z980,(R Z4769 u72 72),Z980,Z980⟩,⟨Z1944,(R (R Z5553 u90 90) u102 102),Z1944,Z1944⟩,⟨(R u113 Z2744 113),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z281,Z3800,Z7629,Z281⟩,⟨Z1236,Z5068,Z1236,Z1236⟩,⟨Z2138,(R Z5805 u102 102),Z2138,Z2138⟩,⟨(R u113 Z2943 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z512,(R Z4154 u102 102),Z7747,Z512⟩,⟨Z1427,Z5206,Z1427,Z1427⟩,⟨(R Z2319 u47 47),Z6244,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3118 u108 108),Z7095,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4414 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1733 u36 36),Z5352,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6504 u94 94),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7403 u24 24) u88 88),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R (R (R Z7557 u24 24) u88 88) u108 108),(R u65 Z70 65)⟩,⟨(R Z1048 u17 17),(R (R Z4790 u72 72) u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2007,Z5601,Z2007,Z2007⟩,⟨Z2792,(R (R (R Z6802 u24 24) u68 68) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u79 Z340 79),Z3849,Z7660,(R u79 Z340 79)⟩,⟨Z1295,Z5091,Z1295,Z1295⟩,⟨Z2154,(R Z5970 u68 68),Z2154,Z2154⟩,⟨(R Z2987 u62 62),Z6992,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4202,Z7786,(R u76 (R Z612 u68 68) 76)⟩,⟨Z1470,Z5236,Z1470,Z1470⟩,⟨Z2355,Z6346,Z2355,Z2355⟩,⟨(R u127 Z3163 127),(R Z7122 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z758,Z4492,Z758,Z758⟩,⟨(R u100 Z1797 100),(R Z5387 u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2623 113),Z6566,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,(R (R Z7491 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3684,(R Z7580 u94 94),(R Z164 u36 36)⟩,⟨(R u18 Z1081 18),(R Z4827 u72 72),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u48 Z2038 48),(R Z5678 u102 102),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u127 Z2849 127),(R (R Z6835 u68 68) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z3982 u72 72),(R Z7688 u94 94),(R u1 Z421 1)⟩,⟨Z1351,(R Z5129 u102 102),Z1351,Z1351⟩,⟨(R Z2184 u108 108),(R Z6017 u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3031 63),Z7014,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4286,(R Z7823 u108 108),(R u79 Z656 79)⟩,⟨Z1514,(R Z5280 u102 102),Z1514,Z1514⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z6380 u24 24) u88 88),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u126 (R Z3229 u94 94) 126),Z7159,(R u126 (R Z3229 u94 94) 126),(R u126 (R Z3229 u94 94) 126)⟩⟩,⟨⟨(R u18 (R Z886 u17 17) 18),(R Z4594 u102 102),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨Z1874,Z5436,Z1874,Z1874⟩,⟨(R Z2672 u36 36),Z6616,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3452,(R (R Z7508 u24 24) u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,(R (R Z7528 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z963,Z4698,Z963,Z963⟩,⟨Z1932,(R Z5526 u90 90),Z1932,Z1932⟩,⟨(R u49 Z2705 49),(R Z6713 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z247,Z3761,(R Z7613 u108 108),Z247⟩,⟨(R Z1151 u24 24),(R Z4892 u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2113,Z5750,Z2113,Z2113⟩,⟨(R Z2907 u88 88),(R (R Z6932 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4044 u72 72),(R Z7727 u94 94),(R Z481 u12 12)⟩,⟨Z1396,Z5185,Z1396,Z1396⟩,⟨Z2241,(R Z6128 u94 94),Z2241,Z2241⟩,⟨Z3093,(R (R Z7083 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z710,Z4362,Z710,Z710⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5329 u90 90),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2535 113),(R Z6432 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),Z7340,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3602,(R (R Z7545 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z990,(R Z4773 u72 72),Z990,Z990⟩,⟨Z1950,(R Z5559 u90 90),Z1950,Z1950⟩,⟨Z2756,(R Z6776 u68 68),Z2756,Z2756⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3816,(R (R Z7638 u94 94) u108 108),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1260 u17 17),(R Z5074 u90 90),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2142,Z5817,Z2142,Z2142⟩,⟨(R u113 Z2953 113),(R Z6960 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4160,(R Z7754 u108 108),(R u15 Z531 15)⟩,⟨(R u76 Z1437 76),Z5215,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2330,Z6264,Z2330,Z2330⟩,⟨(R Z3122 u108 108),Z7100,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z744 79),Z4428,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1737,Z5360,Z1737,Z1737⟩,⟨(R u113 Z2568 113),(R Z6518 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3317,(R (R Z7407 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R (R Z7561 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1057,(R Z4797 u72 72),Z1057,Z1057⟩,⟨Z2015,(R Z5623 u102 102),Z2015,Z2015⟩,⟨Z2806,(R (R Z6807 u68 68) u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),Z3863,Z7671,(R u79 Z346 79)⟩,⟨(R u18 Z1299 18),(R Z5103 u90 90),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2162,(R Z5980 u68 68),Z2162,Z2162⟩,⟨(R Z2991 u62 62),(R Z6996 u108 108),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4228,Z7800,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R Z1495 u94 94),Z5244,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2380 126),(R (R Z6354 u24 24) u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3208 126),Z7128,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4519 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,Z5400,Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z6580,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3375,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z194,Z3699,(R Z7587 u94 94),Z194⟩,⟨Z1085,(R Z4851 u72 72),Z1085,Z1085⟩,⟨(R u48 Z2045 48),(R Z5717 u102 102),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2859,(R Z6846 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),(R Z3992 u72 72),(R Z7693 u94 94),(R u65 Z434 65)⟩,⟨Z1364,Z5141,Z1364,Z1364⟩,⟨(R Z2188 u108 108),(R Z6026 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3050 127),Z7019,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4314 u90 90),Z7831,(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5289,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2511 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3237 63),(R Z7164 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z917,(R Z4610 u102 102),Z917,Z917⟩,⟨Z1896,Z5457,Z1896,Z1896⟩,⟨Z2680,Z6632,Z2680,Z2680⟩,⟨Z3460,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R (R Z7532 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z967,(R Z4752 u72 72),Z967,Z967⟩,⟨Z1936,(R Z5534 u90 90),Z1936,Z1936⟩,⟨(R u49 Z2719 49),(R (R Z6726 u68 68) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z258,Z3765,(R Z7618 u108 108),Z258⟩,⟨Z1171,(R Z5059 u90 90),Z1171,Z1171⟩,⟨Z2128,(R Z5793 u102 102),Z2128,Z2128⟩,⟨(R Z2911 u88 88),(R (R Z6947 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z485 u12 12),Z4130,Z7733,(R Z485 u12 12)⟩,⟨Z1403,Z5196,Z1403,Z1403⟩,⟨(R u48 Z2254 48),(R Z6152 u108 108),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3097,(R (R Z7087 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨Z719,(R Z4378 u90 90),Z719,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5334 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),Z6444,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3269 63),Z7355,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,(R (R Z7549 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z4778 u72 72),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1989,(R Z5567 u90 90),Z1989,Z1989⟩,⟨Z2776,(R (R (R Z6794 u24 24) u68 68) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z300,Z3828,Z7644,Z300⟩,⟨Z1280,(R Z5079 u102 102),Z1280,Z1280⟩,⟨Z2146,Z5835,Z2146,Z2146⟩,⟨Z2961,Z6975,Z2961,Z2961⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4172,(R Z7761 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1442 u90 90),(R Z5224 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2344,Z6288,Z2344,Z2344⟩,⟨(R u63 Z3137 63),Z7104,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4448,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1763 u102 102),Z5366,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2573 113),Z6536,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3321,(R Z7418 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R (R Z7565 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1064,(R (R Z4814 u72 72) u90 90),Z1064,Z1064⟩,⟨Z2025,Z5650,Z2025,Z2025⟩,⟨(R u63 Z2815 63),(R Z6812 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z366,Z3871,Z7675,Z366⟩,⟨(R u18 Z1305 18),(R Z5108 u90 90),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2170,(R Z5994 u68 68),Z2170,Z2170⟩,⟨(R u126 Z3002 126),Z7000,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u15 Z622 15),Z4248,(R Z7810 u108 108),(R u15 Z622 15)⟩,⟨Z1501,(R Z5259 u102 102),Z1501,Z1501⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6364 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u126 Z3215 126),Z7136,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u79 Z787 79),Z4528,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1856 100),Z5409,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2647,Z6589,Z2647,Z2647⟩,⟨Z3395,(R (R Z7500 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3708,Z7599,(R u1 Z211 1)⟩,⟨(R u18 Z1095 18),(R (R Z4868 u72 72) u102 102),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z5722 u102 102),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R Z2882 u24 24),(R Z6861 u68 68),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4002 u72 72),(R Z7706 u94 94),(R u65 Z446 65)⟩,⟨Z1371,(R Z5157 u102 102),Z1371,Z1371⟩,⟨Z2198,(R (R Z6048 u24 24) u88 88),Z2198,Z2198⟩,⟨(R u127 Z3061 127),(R Z7029 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,Z4322,Z7839,Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5296,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2518 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3248 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z934,Z4628,Z934,Z934⟩,⟨(R Z1918 u102 102),Z5488,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2684,Z6660,Z2684,Z2684⟩,⟨Z3488,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R (R Z7536 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u18 Z973 18),(R (R Z4759 u72 72) u102 102),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1940,(R Z5539 u90 90),Z1940,Z1940⟩,⟨(R u113 Z2733 113),(R Z6735 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z263,Z3793,(R Z7623 u108 108),Z263⟩,⟨(R Z1179 u88 88),(R Z5064 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2134,(R Z5799 u102 102),Z2134,Z2134⟩,⟨(R u49 Z2920 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z496 76),Z4142,Z7742,(R u76 Z496 76)⟩,⟨Z1412,Z5201,Z1412,Z1412⟩,⟨Z2304,Z6168,Z2304,Z2304⟩,⟨Z3108,(R (R Z7091 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R Z723 u94 94),(R Z4395 u90 90),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5341,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6494 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3273 63),Z7385,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R (R Z7553 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z1023,(R Z4784 u72 72),Z1023,Z1023⟩,⟨(R Z2001 u47 47),(R Z5575 u90 90),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u126 Z2781 126),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R u15 Z309 15),Z3832,Z7648,(R u15 Z309 15)⟩,⟨(R Z1286 u90 90),Z5083,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2150,(R Z5910 u94 94),Z2150,Z2150⟩,⟨Z2979,(R Z6983 u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z556 79),Z4191,Z7766,(R u79 Z556 79)⟩,⟨Z1456,(R Z5229 u90 90),Z1456,Z1456⟩,⟨(R u48 Z2349 48),Z6298,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7115,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4472,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),(R Z5382 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2598 49),(R Z6552 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,Z7458,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3675,Z7571,(R Z139 u68 68)⟩,⟨Z1072,(R (R Z4820 u72 72) u90 90),Z1072,Z1072⟩,⟨Z2030,Z5660,Z2030,Z2030⟩,⟨(R u127 Z2840 127),(R Z6817 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3882,(R Z7681 u108 108),(R Z379 u24 24)⟩,⟨Z1311,(R Z5113 u90 90),Z1311,Z1311⟩,⟨Z2180,(R (R Z6010 u68 68) u108 108),Z2180,Z2180⟩,⟨(R Z3015 u90 90),Z7009,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z645 79),Z4266,Z7817,(R u79 Z645 79)⟩,⟨Z1506,Z5266,Z1506,Z1506⟩,⟨(R u48 Z2465 48),(R (R Z6372 u24 24) u88 88),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u126 (R Z3225 u94 94) 126),Z7154,(R u126 (R Z3225 u94 94) 126),(R u126 (R Z3225 u94 94) 126)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4544,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u108 108),(R Z5424 u90 90),(R (R u100 (R Z1869 u68 68) 100) u108 108),(R (R u100 (R Z1869 u68 68) 100) u108 108)⟩,⟨Z2660,Z6600,Z2660,Z2660⟩,⟨Z3412,(R (R Z7504 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3722,Z7604,(R u65 Z226 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z4874 u72 72) u102 102),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2096,Z5730,Z2096,Z2096⟩,⟨Z2886,(R (R Z6875 u68 68) u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4016 u72 72) u102 102),(R Z7717 u94 94),(R u65 Z452 65)⟩,⟨Z1382,(R Z5162 u102 102),Z1382,Z1382⟩,⟨(R Z2212 u47 47),Z6076,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3071,Z7034,Z3071,Z3071⟩⟩,⟨⟨Z692,(R Z4336 u102 102),(R Z7845 u108 108),Z692⟩,⟨Z1606,Z5305,Z1606,Z1606⟩,⟨(R u113 Z2527 113),(R Z6406 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),(R (R Z7313 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z949,Z4652,Z949,Z949⟩,⟨Z1923,(R Z5509 u90 90),Z1923,Z1923⟩,⟨Z2688,Z6670,Z2688,Z2688⟩,⟨Z3495,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R (R Z7525 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z960,Z4682,Z960,Z960⟩,⟨Z1929,(R Z5521 u90 90),Z1929,Z1929⟩,⟨(R u100 Z2693 100),Z6706,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3758,Z7609,(R u65 Z238 65)⟩,⟨Z1129,(R Z4884 u72 72),Z1129,Z1129⟩,⟨Z2108,Z5740,Z2108,Z2108⟩,⟨Z2899,Z6892,Z2899,Z2899⟩⟩,⟨⟨Z476,(R Z4030 u72 72),(R (R Z7723 u94 94) u108 108),Z476⟩,⟨Z1393,Z5175,Z1393,Z1393⟩,⟨(R Z2237 u108 108),(R (R Z6114 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3087,Z7069,Z3087,Z3087⟩⟩,⟨⟨Z704,Z4350,Z704,Z704⟩,⟨(R Z1631 u24 24),Z5320,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2532 113),Z6420,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R (R Z7542 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u18 Z984 18),(R (R Z4770 u72 72) u90 90),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1946,(R (R Z5554 u90 90) u102 102),Z1946,Z1946⟩,⟨(R u113 Z2745 113),(R Z6767 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z290,Z3810,Z7631,Z290⟩,⟨Z1238,Z5070,Z1238,Z1238⟩,⟨Z2139,(R Z5808 u102 102),Z2139,Z2139⟩,⟨(R u113 Z2946 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4155 u102 102),(R Z7749 u108 108),(R u15 Z524 15)⟩,⟨(R u76 Z1428 76),(R Z5208 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2326,(R Z6252 u94 94),Z2326,Z2326⟩,⟨Z3119,(R Z7096 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4416 u90 90),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1734 u36 36),(R Z5354 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2549 49),(R Z6512 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3295 127),(R (R Z7404 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3641,(R (R (R Z7558 u24 24) u88 88) u108 108),(R (R Z87 u68 68) u82 82)⟩,⟨Z1051,(R Z4791 u72 72),Z1051,Z1051⟩,⟨Z2009,Z5605,Z2009,Z2009⟩,⟨(R u126 Z2794 126),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u126 Z2794 126),(R u126 Z2794 126)⟩⟩,⟨⟨(R u79 Z341 79),Z3854,Z7665,(R u79 Z341 79)⟩,⟨(R u18 Z1296 18),(R Z5093 u102 102),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2155,(R (R (R Z5974 u24 24) u68 68) u88 88),Z2155,Z2155⟩,⟨(R Z2988 u62 62),Z6993,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4204,Z7794,(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1490,(R Z5238 u102 102),Z1490,Z1490⟩,⟨(R u48 Z2359 48),Z6348,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3164 127),(R (R Z7123 u94 94) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4502,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1798 100),(R Z5388 u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2624 113),Z6568,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3353,(R (R Z7492 u24 24) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3686,(R Z7581 u94 94),(R (R Z165 u12 12) u36 36)⟩,⟨(R u18 Z1082 18),(R Z4836 u72 72),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u48 Z2039 48),Z5688,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z2850 127),(R (R Z6836 u68 68) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3984 u72 72),(R Z7689 u94 94),(R u1 Z424 1)⟩,⟨Z1355,Z5131,Z1355,Z1355⟩,⟨(R Z2185 u108 108),(R Z6018 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3037 63),Z7015,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4288,(R Z7824 u108 108),(R u79 Z657 79)⟩,⟨Z1517,(R Z5282 u102 102),Z1517,Z1517⟩,⟨(R u48 (R Z2479 u47 47) 48),(R (R (R Z6381 u24 24) u88 88) u108 108),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R u63 Z3232 63),Z7160,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R Z4595 u102 102),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1885,Z5443,Z1885,Z1885⟩,⟨(R Z2673 u36 36),Z6622,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3454,(R (R Z7509 u24 24) u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3536,(R (R Z7529 u24 24) u88 88),(R (R u1 Z18 1) u17 17)⟩,⟨Z964,Z4704,Z964,Z964⟩,⟨Z1933,(R Z5529 u90 90),Z1933,Z1933⟩,⟨(R u49 Z2706 49),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z249,Z3762,Z7614,Z249⟩,⟨(R Z1153 u24 24),(R Z4901 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2115,(R Z5789 u102 102),Z2115,Z2115⟩,⟨(R Z2908 u88 88),Z6937,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z482 u12 12),Z4122,(R Z7728 u94 94),(R Z482 u12 12)⟩,⟨Z1398,Z5193,Z1398,Z1398⟩,⟨(R u48 Z2243 48),Z6132,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3094,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3094,Z3094⟩⟩,⟨⟨Z712,Z4364,Z712,Z712⟩,⟨(R Z1657 u88 88),(R (R Z5331 u90 90) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2536 113),Z6434,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3261 127),(R Z7343 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R (R Z7546 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z1005,(R (R Z4775 u72 72) u102 102),Z1005,Z1005⟩,⟨Z1977,(R Z5563 u90 90),Z1977,Z1977⟩,⟨Z2765,(R Z6778 u68 68),Z2765,Z2765⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3817,(R Z7639 u94 94),(R (R Z297 u72 72) u102 102)⟩,⟨Z1273,Z5075,Z1273,Z1273⟩,⟨Z2143,Z5820,Z2143,Z2143⟩,⟨(R u113 Z2955 113),Z6970,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4163,Z7755,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1438,Z5220,Z1438,Z1438⟩,⟨Z2339,Z6272,Z2339,Z2339⟩,⟨(R Z3123 u108 108),Z7101,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4436 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1752 100),Z5361,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2569 113),(R Z6520 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,(R (R Z7408 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R (R Z7562 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z1058,(R (R Z4799 u72 72) u90 90),Z1058,Z1058⟩,⟨Z2016,Z5633,Z2016,Z2016⟩,⟨(R u63 Z2808 63),(R Z6809 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z349 u72 72),Z3864,Z7672,(R Z349 u72 72)⟩,⟨(R u18 Z1302 18),(R Z5104 u90 90),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2167,(R (R Z5986 u68 68) u94 94),Z2167,Z2167⟩,⟨(R u126 Z2992 126),Z6997,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z4232,Z7801,(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R Z1496 u94 94),Z5245,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2381,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2381,Z2381⟩,⟨(R u126 Z3209 126),Z7131,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4520 u102 102),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u100 Z1845 100),Z5401,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2635 113),(R Z6582 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3378,(R (R Z7497 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3703,Z7588,(R u1 Z199 1)⟩,⟨Z1086,(R Z4852 u72 72),Z1086,Z1086⟩,⟨Z2046,(R Z5718 u102 102),Z2046,Z2046⟩,⟨Z2871,(R Z6847 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3994 u72 72) u90 90),(R Z7696 u94 94),(R u65 Z437 65)⟩,⟨Z1366,Z5143,Z1366,Z1366⟩,⟨Z2189,(R Z6028 u68 68),Z2189,Z2189⟩,⟨(R u127 Z3051 127),Z7020,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z669,(R Z4315 u90 90),(R Z7833 u108 108),Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5290,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3238 63),Z7169,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z922,(R Z4612 u102 102),Z922,Z922⟩,⟨Z1897,Z5462,Z1897,Z1897⟩,⟨(R u100 Z2681 100),(R Z6636 u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3462,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,(R (R Z7533 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z969,(R (R Z4754 u72 72) u90 90),Z969,Z969⟩,⟨Z1937,(R Z5535 u90 90),Z1937,Z1937⟩,⟨(R u113 Z2727 113),(R Z6728 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z260,Z3769,Z7619,Z260⟩,⟨Z1174,Z5060,Z1174,Z1174⟩,⟨Z2130,(R Z5794 u102 102),Z2130,Z2130⟩,⟨Z2912,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z486 76),Z4132,Z7735,(R u76 Z486 76)⟩,⟨Z1405,Z5197,Z1405,Z1405⟩,⟨Z2295,Z6156,Z2295,Z2295⟩,⟨Z3099,(R (R Z7088 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4387 u90 90) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5335 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,Z6446,Z2541,Z2541⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7361,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3618,(R (R Z7550 u24 24) u88 88),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1020 u68 68) u82 82),(R Z4779 u72 72),(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨Z1990,(R Z5569 u90 90),Z1990,Z1990⟩,⟨(R Z2777 u62 62),(R (R (R (R Z6795 u24 24) u68 68) u88 88) u94 94),(R Z2777 u62 62),(R Z2777 u62 62)⟩⟩,⟨⟨(R u15 Z302 15),Z3829,Z7645,(R u15 Z302 15)⟩,⟨(R Z1282 u90 90),Z5080,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2147,Z5840,Z2147,Z2147⟩,⟨Z2965,Z6978,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z550 79),Z4178,(R Z7762 u108 108),(R u79 Z550 79)⟩,⟨Z1447,(R (R Z5226 u90 90) u102 102),Z1447,Z1447⟩,⟨Z2345,Z6292,Z2345,Z2345⟩,⟨(R u63 Z3140 63),Z7106,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4458,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,Z5368,Z1765,Z1765⟩,⟨(R u113 Z2575 113),Z6540,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3323,Z7419,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R (R Z7566 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1069,(R (R Z4815 u72 72) u90 90),Z1069,Z1069⟩,⟨Z2027,(R Z5654 u102 102),Z2027,Z2027⟩,⟨(R u63 Z2826 63),(R (R Z6813 u68 68) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z376 u24 24),Z3875,Z7677,(R Z376 u24 24)⟩,⟨(R u18 Z1306 18),(R Z5109 u90 90),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2171,(R Z5996 u68 68),Z2171,Z2171⟩,⟨(R u126 Z3003 126),Z7003,(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4258 u90 90),(R Z7811 u108 108),(R u15 Z630 15)⟩,⟨Z1502,Z5261,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6366 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u126 Z3217 126),Z7137,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4532,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R u100 Z1865 100) u108 108),Z5415,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2652,Z6590,Z2652,Z2652⟩,⟨Z3397,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3710,(R Z7600 u108 108),(R u1 Z213 1)⟩,⟨Z1096,(R (R Z4869 u72 72) u102 102),Z1096,Z1096⟩,⟨Z2083,(R Z5723 u102 102),Z2083,Z2083⟩,⟨(R Z2883 u24 24),(R Z6865 u68 68),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4006 u72 72),(R Z7711 u94 94),(R u65 Z447 65)⟩,⟨Z1375,(R Z5158 u102 102),Z1375,Z1375⟩,⟨Z2204,(R Z6060 u94 94),Z2204,Z2204⟩,⟨(R u127 Z3062 127),(R Z7030 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,Z4326,Z7840,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5298,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z6396 u24 24) u88 88),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3249 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z940 u17 17),Z4630,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z1919 u102 102),Z5489,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u100 Z2685 100),Z6662,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3489,(R (R (R (R Z7517 u24 24) u88 88) u94 94) u108 108),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R (R Z7537 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u18 Z974 18),(R Z4761 u72 72),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1941,(R Z5540 u90 90),Z1941,Z1941⟩,⟨(R u113 Z2738 113),(R Z6741 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z267,Z3794,(R Z7624 u108 108),Z267⟩,⟨(R Z1180 u88 88),Z5065,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2135,(R Z5800 u102 102),Z2135,Z2135⟩,⟨(R u49 Z2921 49),(R (R Z6952 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z498 76),Z4144,(R Z7743 u108 108),(R u76 Z498 76)⟩,⟨(R Z1418 u12 12),Z5202,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2316 u47 47),Z6236,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3110,(R (R Z7092 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z728 15),(R Z4396 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5343 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6496 u94 94),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7396,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3633,(R (R Z7554 u24 24) u88 88),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1025,(R (R Z4785 u72 72) u90 90),Z1025,Z1025⟩,⟨(R Z2002 u47 47),(R Z5579 u90 90),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2783,(R (R (R Z6799 u24 24) u68 68) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u15 Z314 15),Z3842,Z7650,(R u15 Z314 15)⟩,⟨Z1287,Z5085,Z1287,Z1287⟩,⟨Z2151,(R Z5956 u68 68),Z2151,Z2151⟩,⟨Z2980,(R Z6984 u94 94),Z2980,Z2980⟩⟩,⟨⟨(R u79 Z557 79),Z4194,Z7768,(R u79 Z557 79)⟩,⟨Z1464,(R Z5230 u90 90),Z1464,Z1464⟩,⟨(R u48 Z2350 48),Z6318,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z7118 u94 94),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4478 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),(R Z5383 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2610 49),Z6556,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3335,Z7470,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z147,Z3677,Z7574,Z147⟩,⟨Z1074,(R (R Z4821 u72 72) u90 90),Z1074,Z1074⟩,⟨(R u48 Z2032 48),Z5661,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u127 Z2841 127),(R Z6822 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z406,Z3885,Z7683,Z406⟩,⟨Z1341,(R Z5118 u102 102),Z1341,Z1341⟩,⟨Z2181,(R (R Z6012 u68 68) u108 108),Z2181,Z2181⟩,⟨Z3018,(R Z7011 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z646 79),Z4270,(R Z7818 u108 108),(R u79 Z646 79)⟩,⟨Z1508,(R Z5277 u102 102),Z1508,Z1508⟩,⟨(R u48 (R Z2475 u47 47) 48),(R (R Z6374 u24 24) u88 88),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u126 (R Z3226 u94 94) 126),Z7155,(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨(R u18 Z875 18),Z4547,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u108 108),(R Z5425 u90 90),(R (R u100 (R Z1870 u68 68) 100) u108 108),(R (R u100 (R Z1870 u68 68) 100) u108 108)⟩,⟨Z2665,Z6604,Z2665,Z2665⟩,⟨Z3417,(R (R Z7505 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3733,Z7605,(R u65 Z227 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4876 u72 72),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2099,Z5732,Z2099,Z2099⟩,⟨Z2888,(R (R Z6876 u68 68) u108 108),Z2888,Z2888⟩⟩,⟨⟨Z455,(R Z4018 u72 72),(R (R Z7718 u94 94) u108 108),Z455⟩,⟨Z1388,(R Z5163 u102 102),Z1388,Z1388⟩,⟨(R Z2214 u47 47),Z6080,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3080,Z7036,Z3080,Z3080⟩⟩,⟨⟨Z693,Z4342,(R Z7846 u108 108),Z693⟩,⟨(R Z1627 u24 24),Z5310,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2528 113),(R Z6408 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),(R (R Z7314 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z950,Z4656,Z950,Z950⟩,⟨Z1925,(R Z5510 u90 90),Z1925,Z1925⟩,⟨(R u100 Z2689 100),Z6672,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3496,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3521,(R (R (R Z7526 u24 24) u88 88) u108 108),(R u1 Z8 1)⟩,⟨Z961,Z4684,Z961,Z961⟩,⟨Z1930,(R (R Z5523 u90 90) u102 102),Z1930,Z1930⟩,⟨Z2695,Z6710,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z239 65),Z3759,Z7611,(R u65 Z239 65)⟩,⟨Z1141,(R Z4886 u72 72),Z1141,Z1141⟩,⟨Z2110,Z5741,Z2110,Z2110⟩,⟨Z2902,Z6895,Z2902,Z2902⟩⟩,⟨⟨Z478,(R Z4038 u72 72),(R (R Z7724 u94 94) u108 108),Z478⟩,⟨Z1394,Z5176,Z1394,Z1394⟩,⟨(R Z2238 u108 108),(R (R Z6116 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3091,Z7079,Z3091,Z3091⟩⟩,⟨⟨Z706,Z4358,Z706,Z706⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5327 u90 90),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2533 113),Z6426,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R (R Z7543 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u18 Z985 18),(R Z4771 u72 72),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1947,(R (R Z5556 u90 90) u102 102),Z1947,Z1947⟩,⟨Z2750,(R (R Z6768 u68 68) u94 94),Z2750,Z2750⟩⟩,⟨⟨(R Z294 u72 72),Z3811,(R Z7633 u94 94),(R Z294 u72 72)⟩,⟨Z1254,Z5071,Z1254,Z1254⟩,⟨Z2140,(R Z5809 u102 102),Z2140,Z2140⟩,⟨(R u113 Z2947 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4156 u102 102),Z7750,(R u15 Z525 15)⟩,⟨Z1429,Z5211,Z1429,Z1429⟩,⟨Z2328,Z6256,Z2328,Z2328⟩,⟨(R Z3120 u108 108),Z7098,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z742 79),Z4422,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1735 u36 36),Z5356,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z6514 u94 94) u108 108),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3297 127),(R (R Z7405 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z88,Z3642,(R (R (R Z7559 u24 24) u88 88) u108 108),Z88⟩,⟨Z1052,(R Z4792 u72 72),Z1052,Z1052⟩,⟨Z2010,Z5606,Z2010,Z2010⟩,⟨(R u126 Z2797 126),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨(R u79 Z343 79),Z3860,Z7669,(R u79 Z343 79)⟩,⟨(R u18 Z1297 18),Z5095,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2156,(R (R (R Z5976 u24 24) u68 68) u88 88),Z2156,Z2156⟩,⟨Z2989,Z6994,Z2989,Z2989⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4206,(R Z7798 u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1493,Z5240,Z1493,Z1493⟩,⟨(R u48 Z2361 48),(R (R Z6350 u24 24) u88 88),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3165 127),(R Z7124 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4506,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1799 100),Z5394,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2632 113),Z6572,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,(R (R Z7494 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3688,(R (R Z7583 u94 94) u108 108),(R (R Z166 u12 12) u36 36)⟩,⟨(R u18 Z1083 18),(R Z4842 u72 72),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2040,Z5690,Z2040,Z2040⟩,⟨(R u127 Z2852 127),(R Z6840 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3986 u72 72),(R Z7691 u94 94),(R u1 Z426 1)⟩,⟨Z1356,Z5135,Z1356,Z1356⟩,⟨(R Z2186 u108 108),(R Z6022 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3045 127),(R Z7017 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4292,(R Z7825 u108 108),(R u79 Z658 79)⟩,⟨(R Z1522 u62 62),(R Z5283 u102 102),(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨(R u49 Z2509 49),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3233 63),Z7162,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z4596 u102 102),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1893,Z5447,Z1893,Z1893⟩,⟨Z2678,Z6624,Z2678,Z2678⟩,⟨Z3456,(R (R Z7510 u24 24) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R (R Z7530 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z965,Z4724,Z965,Z965⟩,⟨Z1934,(R Z5530 u90 90),Z1934,Z1934⟩,⟨(R u49 Z2707 49),(R Z6721 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z251,Z3763,Z7615,Z251⟩,⟨(R Z1154 u24 24),Z5057,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2116,(R Z5790 u102 102),Z2116,Z2116⟩,⟨(R Z2909 u88 88),Z6940,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z483 u12 12),Z4126,(R Z7729 u94 94),(R Z483 u12 12)⟩,⟨Z1399,(R Z5194 u90 90),Z1399,Z1399⟩,⟨Z2245,Z6140,Z2245,Z2245⟩,⟨Z3095,(R (R Z7085 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨Z715,(R Z4370 u90 90),Z715,Z715⟩,⟨Z1659,(R Z5332 u90 90),Z1659,Z1659⟩,⟨(R u113 Z2537 113),Z6438,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3263 127),(R Z7346 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3614,(R (R (R Z7547 u24 24) u88 88) u108 108),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4776 u72 72),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1978,(R Z5564 u90 90),Z1978,Z1978⟩,⟨Z2769,(R Z6790 u68 68),Z2769,Z2769⟩⟩,⟨⟨(R Z298 u102 102),Z3823,(R Z7640 u94 94),(R Z298 u102 102)⟩,⟨Z1274,Z5076,Z1274,Z1274⟩,⟨Z2144,Z5821,Z2144,Z2144⟩,⟨(R u113 Z2956 113),Z6972,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4164,Z7758,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1439 76),(R Z5222 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2342,(R Z6276 u108 108),Z2342,Z2342⟩,⟨Z3124,(R Z7102 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z746 79),Z4438,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1753 100),(R Z5364 u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2570 113),(R Z6522 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3319,(R (R Z7409 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R (R Z7563 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1059,(R Z4806 u72 72),Z1059,Z1059⟩,⟨Z2022,Z5635,Z2022,Z2022⟩,⟨(R u63 Z2811 63),(R Z6810 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z354,Z3866,(R Z7673 u108 108),Z354⟩,⟨(R u18 Z1303 18),(R (R Z5106 u90 90) u102 102),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2168,(R (R Z5988 u68 68) u94 94),Z2168,Z2168⟩,⟨Z2994,Z6998,Z2994,Z2994⟩⟩,⟨⟨Z618,Z4242,Z7807,Z618⟩,⟨(R Z1497 u94 94),Z5247,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2384 126),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3211 126),(R Z7132 u108 108),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4524,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u100 Z1847 100),Z5405,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2636 113),(R Z6584 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3380,(R (R Z7498 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3704,Z7596,(R u1 Z200 1)⟩,⟨(R u18 Z1093 18),(R Z4856 u72 72),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u48 Z2050 48),(R Z5719 u102 102),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2880,(R (R Z6858 u68 68) u108 108),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3996 u72 72) u90 90),(R Z7697 u94 94),(R u65 Z440 65)⟩,⟨Z1367,Z5145,Z1367,Z1367⟩,⟨Z2191,Z6040,Z2191,Z2191⟩,⟨(R u127 Z3056 127),Z7026,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z671,(R Z4316 u90 90),(R Z7834 u108 108),Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5292,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),Z7171,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z925,(R Z4616 u102 102),Z925,Z925⟩,⟨Z1911,(R Z5474 u102 102),Z1911,Z1911⟩,⟨Z2682,Z6648,Z2682,Z2682⟩,⟨Z3465,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R (R (R Z7534 u24 24) u88 88) u108 108),(R u65 Z23 65)⟩,⟨Z970,(R Z4756 u72 72),Z970,Z970⟩,⟨Z1938,(R Z5536 u90 90),Z1938,Z1938⟩,⟨(R u113 Z2731 113),(R Z6729 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z261,Z3771,Z7620,Z261⟩,⟨(R Z1176 u88 88),Z5061,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2131,(R Z5796 u102 102),Z2131,Z2131⟩,⟨(R u49 Z2914 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4134 u90 90),Z7740,(R u76 Z489 76)⟩,⟨Z1407,(R Z5199 u102 102),Z1407,Z1407⟩,⟨Z2300,Z6158,Z2300,Z2300⟩,⟨Z3101,(R (R Z7089 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4388 u90 90) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5337 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),Z6464,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),Z7379,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R (R Z7551 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4781 u72 72),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z1998 u47 47),(R Z5570 u90 90),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2778 u62 62),(R (R (R Z6796 u24 24) u68 68) u88 88),(R Z2778 u62 62),(R Z2778 u62 62)⟩⟩,⟨⟨(R u15 Z305 15),Z3830,Z7646,(R u15 Z305 15)⟩,⟨(R Z1283 u90 90),Z5081,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2148,Z5850,Z2148,Z2148⟩,⟨Z2968,Z6980,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z551 79),Z4180,Z7764,(R u79 Z551 79)⟩,⟨Z1452,(R Z5227 u90 90),Z1452,Z1452⟩,⟨Z2347,(R (R Z6294 u24 24) u88 88),Z2347,Z2347⟩,⟨(R Z3149 u62 62),Z7109,(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨(R u79 Z751 79),Z4464,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1783,Z5370,Z1783,Z1783⟩,⟨Z2594,Z6544,Z2594,Z2594⟩,⟨Z3324,(R Z7437 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3671,(R Z7567 u94 94),(R u65 Z129 65)⟩,⟨Z1070,(R (R (R Z4817 u72 72) u90 90) u102 102),Z1070,Z1070⟩,⟨Z2028,Z5656,Z2028,Z2028⟩,⟨(R u127 Z2834 127),(R Z6814 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3880,(R Z7679 u108 108),(R Z377 u24 24)⟩,⟨Z1307,(R Z5110 u90 90),Z1307,Z1307⟩,⟨Z2172,(R Z6006 u68 68),Z2172,Z2172⟩,⟨Z3005,Z7006,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z631 15),(R Z4259 u90 90),Z7813,(R u15 Z631 15)⟩,⟨Z1503,Z5262,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6368 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u126 Z3220 126),Z7141,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4536,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u108 108),(R Z5420 u90 90),(R (R u100 (R Z1866 u68 68) 100) u108 108),(R (R u100 (R Z1866 u68 68) 100) u108 108)⟩,⟨Z2654,Z6596,Z2654,Z2654⟩,⟨Z3399,(R (R Z7502 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3718,Z7601,(R u65 Z221 65)⟩,⟨Z1112,(R (R Z4870 u72 72) u102 102),Z1112,Z1112⟩,⟨Z2084,Z5725,Z2084,Z2084⟩,⟨(R Z2884 u24 24),(R Z6866 u68 68),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4008 u72 72),(R Z7714 u94 94),(R u65 Z449 65)⟩,⟨Z1376,(R Z5159 u102 102),Z1376,Z1376⟩,⟨(R Z2210 u47 47),Z6064,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3063 127),Z7032,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,Z4328,Z7841,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5300,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z941 u17 17),Z4638,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z1920 u102 102),Z5491,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2686,Z6668,Z2686,Z2686⟩,⟨Z3491,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3581,(R (R Z7538 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z978,(R Z4766 u72 72),Z978,Z978⟩,⟨Z1942,(R (R Z5551 u90 90) u102 102),Z1942,Z1942⟩,⟨(R u113 Z2739 113),(R Z6745 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z270,Z3795,(R Z7626 u108 108),Z270⟩,⟨Z1181,Z5066,Z1181,Z1181⟩,⟨Z2136,(R Z5802 u102 102),Z2136,Z2136⟩,⟨(R u49 Z2932 49),(R (R Z6953 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z500 76),Z4146,Z7744,(R u76 Z500 76)⟩,⟨Z1425,Z5203,Z1425,Z1425⟩,⟨(R Z2317 u47 47),(R (R Z6238 u24 24) u88 88),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3112,(R (R Z7093 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z731 15),(R Z4400 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5349,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6498 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7399 u24 24) u88 88),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R (R Z7555 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1037,(R Z4786 u72 72),Z1037,Z1037⟩,⟨Z2004,(R Z5584 u90 90),Z2004,Z2004⟩,⟨(R u126 Z2788 126),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u126 Z2788 126),(R u126 Z2788 126)⟩⟩,⟨⟨(R u15 Z317 15),Z3847,Z7651,(R u15 Z317 15)⟩,⟨(R u18 Z1290 18),Z5086,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2152,(R Z5960 u68 68),Z2152,Z2152⟩,⟨Z2981,(R Z6986 u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u76 Z594 76),(R Z4198 u90 90),Z7775,(R u76 Z594 76)⟩,⟨Z1465,(R Z5232 u90 90),Z1465,Z1465⟩,⟨(R u48 Z2352 48),Z6342,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z7119 u94 94),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4482,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1789 u36 36),(R Z5384 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2621 113),Z6558,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3341,(R (R Z7489 u24 24) u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z153,Z3680,Z7577,Z153⟩,⟨Z1075,(R (R Z4823 u72 72) u90 90),Z1075,Z1075⟩,⟨Z2033,(R Z5673 u102 102),Z2033,Z2033⟩,⟨(R u127 Z2846 127),(R Z6826 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,Z7685,(R u1 Z414 1)⟩,⟨Z1349,Z5120,Z1349,Z1349⟩,⟨Z2182,(R Z6014 u68 68),Z2182,Z2182⟩,⟨(R u63 Z3024 63),Z7012,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4272,Z7819,(R u79 Z647 79)⟩,⟨Z1511,(R Z5278 u102 102),Z1511,Z1511⟩,⟨(R u48 (R Z2476 u47 47) 48),(R (R Z6376 u24 24) u88 88),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨(R u126 (R Z3227 u94 94) 126),Z7157,(R u126 (R Z3227 u94 94) 126),(R u126 (R Z3227 u94 94) 126)⟩⟩,⟨⟨(R u18 Z876 18),Z4548,(R u18 Z876 18),(R u18 Z876 18)⟩,⟨Z1871,(R Z5428 u90 90),Z1871,Z1871⟩,⟨(R Z2670 u36 36),Z6608,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3418,(R (R Z7506 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3735,Z7606,(R u65 Z232 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4880 u72 72),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2104,Z5733,Z2104,Z2104⟩,⟨Z2891,(R Z6881 u68 68),Z2891,Z2891⟩⟩,⟨⟨Z459,(R Z4020 u72 72),(R Z7719 u94 94),Z459⟩,⟨Z1389,Z5165,Z1389,Z1389⟩,⟨(R Z2215 u47 47),(R Z6084 u108 108),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3083,(R (R Z7054 u24 24) u88 88),Z3083,Z3083⟩⟩,⟨⟨Z694,Z4343,(R Z7847 u108 108),Z694⟩,⟨(R Z1628 u24 24),(R Z5313 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2529 113),Z6410,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z951,Z4664,Z951,Z951⟩,⟨Z1926,(R Z5514 u90 90),Z1926,Z1926⟩,⟨(R u100 Z2690 100),(R Z6676 u108 108),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3498,(R (R Z7522 u24 24) u88 88),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39260 ok39260)
