import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s27297 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771570872336) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 9150566962934502342742) (lf 100617059360903) (lf 100617059360903)) (node (lf 131955422773392) (lf 9002812823478508863496) (lf 131955422773392) (lf 131955422773392)) (lf 16577650871)) (node (node (lf 10403029131) (lf 105563585773596) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971431) (lf 945837291984273428) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718605853) (lf 828753594659684388) (lf 68725718605853) (lf 68725718605853)) (lf 2105595)) (node (node (lf 5570453523) (lf 9298167911833444024360) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 107758515421232) (lf 1515577) (lf 1515577)) (node (lf 16443547845) (lf 936849882931986480) (lf 16443547845) (lf 16443547845)) (lf 3490079)) (node (node (lf 121506572230797) (lf 138550948364346) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231119008) (lf 108864469794886) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175194287) (lf 9002956971651933814852) (lf 16175194287) (lf 16175194287)) (lf 3178833))) (node (node (node (lf 1409359877) (lf 9297942718657935556624) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 74773166424072) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089990970954113170) (lf 9003001974662858768392) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16712114361)) (node (node (lf 10537246859) (lf 8855419025868775440412) (lf 10537246859) (lf 10537246859)) (node (lf 62126769446929) (lf 107758515421220) (lf 62126769446929) (lf 62126769446929)) (node (lf 794719) (lf 1098976173398310948) (lf 794719) (lf 794719)) (lf 8658067521)) (node (node (lf 85771907383428) (lf 9298023799943902789678) (lf 85771907383428) (lf 85771907383428)) (node (lf 16711688377) (lf 134148203995184) (lf 16711688377) (lf 16711688377)) (node (lf 66528037642341) (lf 990899676335603760) (lf 66528037642341) (lf 66528037642341)) (lf 3457327)) (node (node (lf 778263) (lf 113262583201856) (lf 778263) (lf 778263)) (node (lf 118211393151111) (lf 990907373118521426) (lf 118211393151111) (lf 118211393151111)) (lf 132507192107217) (lf 3318163))) (node (node (node (lf 2617319431) (lf 117657408552976) (lf 2617319431) (lf 2617319431)) (node (lf 11342758024) (lf 1098983321566609416) (lf 11342758024) (lf 11342758024)) (node (lf 14430134423) (lf 882782497342455820) (lf 14430134423) (lf 14430134423)) (lf 16846119099)) (node (node (lf 13892706443) (lf 7896026211044618059816) (lf 13892706443) (lf 13892706443)) (node (lf 16308920467) (lf 860280998456541222) (lf 16308920467) (lf 16308920467)) (node (lf 15101304993) (lf 1098999263142838308) (lf 15101304993) (lf 15101304993)) (lf 17248821441)) (node (node (lf 1261038684136980500) (lf 7084387493895012302902) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 138001260044443) (lf 936849883938816056) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040960235) (lf 1098999263142838320) (lf 16040960235) (lf 16040960235)) (lf 3522875)) (node (node (lf 4362346525) (lf 1785946) (lf 4362346525) (lf 4362346525)) (node (lf 128657491845258) (lf 630578718649188360) (lf 128657491845258) (lf 128657491845258)) (lf 16443662547) (lf 3178861))) (node (node (node (lf 92918464454791) (lf 95667980976156) (lf 92918464454791) (lf 92918464454791)) (node (lf 15906201741) (lf 945832893937762316) (lf 15906201741) (lf 15906201741)) (node (lf 121510733439131) (lf 990873288056373268) (lf 121510733439131) (lf 121510733439131)) (lf 139105067180253)) (node (node (lf 114908697059465) (lf 117659019165736) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633258023) (lf 1098983323579875366) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990887) (lf 936839988938145830) (lf 1990887) (lf 1990887)) (lf 3440913)) (node (node (lf 14698111115) (lf 117659958689846) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 936856487451033668) (lf 516155) (lf 516155)) (node (lf 16175177963) (lf 945863679390810172) (lf 16175177963) (lf 16175177963)) (lf 3342661)) (node (node (lf 160535408869413) (lf 136353267253326) (lf 160535408869413) (lf 160535408869413)) (node (lf 8781650092566125297806) (lf 1098953083654012936) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16712114405) (lf 3187075)))) (node (node (node (node (lf 155655) (lf 92368640737296) (lf 155655) (lf 155655)) (node (lf 1035927981531660455) (lf 9298240000213807661152) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1728595) (lf 882780298319200264) (lf 1728595) (lf 1728595)) (lf 66528440295481)) (node (node (lf 13624270987) (lf 113260167282716) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 1062930883168428052) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8389369885) (lf 97859890708516) (lf 8389369885) (lf 8389369885)) (lf 2056439)) (node (node (lf 14161191059) (lf 100067235512366) (lf 14161191059) (lf 14161191059)) (node (lf 3825655849) (lf 111057050353712) (lf 3825655849) (lf 3825655849)) (node (lf 7986815079) (lf 107756703416368) (lf 7986815079) (lf 7986815079)) (lf 3227941)) (node (node (lf 121506572181645) (lf 136351925076026) (lf 121506572181645) (lf 121506572181645)) (node (lf 1867973) (lf 936859779543466058) (lf 1867973) (lf 1867973)) (node (lf 16040911023) (lf 1098986069003403332) (lf 16040911023) (lf 16040911023)) (lf 3342673))) (node (node (node (lf 4630618117) (lf 7084387473004291375120) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 882810539452432392) (lf 26940786647049) (lf 26940786647049)) (node (lf 7852417093) (lf 76969035464716) (lf 7852417093) (lf 7852417093)) (lf 8389615723)) (node (node (lf 10537246853) (lf 6715398561528040243240) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 111057050353700) (lf 1466419) (lf 1466419)) (node (lf 1843423) (lf 114354578489380) (lf 1843423) (lf 1843423)) (lf 8657969249)) (node (node (lf 5838921751) (lf 136351119769646) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 936846585403932722) (lf 1531963) (lf 1531963)) (node (lf 108807751488355205487820840) (lf 936857579513495600) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162419)) (node (node (lf 1319055) (lf 131954281152576) (lf 1319055) (lf 1319055)) (node (lf 117661570228358) (lf 1098993770618060882) (lf 117661570228358) (lf 117661570228358)) (lf 132507124990160) (lf 3473761))) (node (node (node (lf 10134560903) (lf 138548129792016) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 76972189581324) (lf 1400875) (lf 1400875)) (node (lf 9076798001593970114710) (lf 882786895388770324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727732019261)) (node (node (lf 7600842263877932630150) (lf 102265856147496) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416606357) (lf 105014501015590) (lf 12416606357) (lf 12416606357)) (node (lf 9445746397716005126304) (lf 828753594659766310) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3219847)) (node (node (lf 1269787) (lf 105565330604086) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 1098979471933562936) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040943819) (lf 1098976173398392882) (lf 16040943819) (lf 16040943819)) (lf 3350935)) (node (node (lf 794657) (lf 2064508) (lf 794657) (lf 794657)) (node (lf 100949364644900102929465358) (lf 666607514862911496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846315731) (lf 3285391))) (node (node (node (lf 92368171745412) (lf 9297942725255005323292) (lf 92368171745412) (lf 92368171745412)) (node (lf 15839084684) (lf 1062954524816015372) (lf 15839084684) (lf 15839084684)) (node (lf 138003407855819) (lf 9002812830075578630164) (lf 138003407855819) (lf 138003407855819)) (lf 139104664527069)) (node (node (lf 114909770817673) (lf 138549740404776) (lf 114909770817673) (lf 114909770817673)) (node (lf 101717107957927) (lf 105014769451050) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315726437) (lf 9002812842170206535722) (lf 7315726437) (lf 7315726437)) (lf 3375385)) (node (node (lf 15944730714125) (lf 138550679928886) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564859) (lf 990899682979577924) (lf 1564859) (lf 1564859)) (node (lf 16980517101) (lf 936857579513495612) (lf 16980517101) (lf 16980517101)) (lf 3260743)) (node (node (lf 1368103) (lf 136353804124246) (lf 1368103) (lf 1368103)) (node (lf 62128917192783) (lf 747672311913824264) (lf 62128917192783) (lf 62128917192783)) (lf 8121147479) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 9150341744470226436112) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 12818645087) (lf 1384489) (lf 1384489)) (node (lf 133605361377491) (lf 7453367386077380771848) (lf 133605361377491) (lf 133605361377491)) (lf 113643749955258445950943288)) (node (node (lf 1155085) (lf 113260167282716) (lf 1155085) (lf 1155085)) (node (lf 26941189333009) (lf 12818186276) (lf 26941189333009) (lf 26941189333009)) (node (lf 139103053766813) (lf 108856349163556) (lf 139103053766813) (lf 139103053766813)) (lf 2023615)) (node (node (lf 14161240211) (lf 102266258800686) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 115461539381296) (lf 8120705081) (lf 8120705081)) (node (lf 7986798663) (lf 120952453562416) (lf 7986798663) (lf 7986798663)) (lf 3162407)) (node (node (lf 990878240020267148) (lf 9298167921729048674362) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15302434948) (lf 111057654505546) (lf 15302434948) (lf 15302434948)) (node (lf 62129856946281) (lf 990907373722501202) (lf 62129856946281) (lf 62129856946281)) (lf 3293523))) (node (node (node (lf 9463472261) (lf 8043645186436697161744) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 909832137216704520) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241689621) (lf 828739301008605196) (lf 6241689621) (lf 6241689621)) (lf 16980599027)) (node (node (lf 3154255887) (lf 95668786282536) (lf 3154255887) (lf 3154255887)) (node (lf 1378133375436873746) (lf 115455096930340) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1843297) (lf 945863679390810148) (lf 1843297) (lf 1843297)) (lf 17249050865)) (node (node (lf 14429642887) (lf 131953073193006) (lf 14429642887) (lf 14429642887)) (node (lf 67624059232299) (lf 97863514972210) (lf 67624059232299) (lf 67624059232299)) (node (lf 13282196226605860028456) (lf 945870276460675120) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3424567)) (node (node (lf 1564827) (lf 8043744292016778559552) (lf 1564827) (lf 1564827)) (node (lf 1486246157188972619) (lf 1098999268176199772) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 1990771) (lf 3162467))) (node (node (node (lf 13355835527) (lf 6862945485923151052828) (lf 13355835527) (lf 13355835527)) (node (lf 1342130966160039946) (lf 860288693293219852) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 2031830) (lf 7748380189865518874644) (lf 2031830) (lf 2031830)) (lf 68727329366077)) (node (node (lf 44531361882121) (lf 105564391079976) (lf 44531361882121) (lf 44531361882121)) (node (lf 12349489300) (lf 891803992060379174) (lf 12349489300) (lf 12349489300)) (node (lf 876647) (lf 936839987327270950) (lf 876647) (lf 876647)) (lf 3178761)) (node (node (lf 85232590957988797898440714) (lf 8855301946572114755638) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860061) (lf 120959097602108) (lf 68723570860061) (lf 68723570860061)) (node (lf 15772246187) (lf 9002947954557074407474) (lf 15772246187) (lf 15772246187)) (lf 3473729)) (node (node (lf 10805813393) (lf 131956428636256) (lf 10805813393) (lf 10805813393)) (node (lf 131405666967751) (lf 747672307484622856) (lf 131405666967751) (lf 131405666967751)) (lf 2007157) (lf 3539313))) (node (node (node (lf 1006739467) (lf 100066027552796) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 860278798225293332) (lf 26941189349415) (lf 26941189349415)) (node (lf 9224371956933029675162) (lf 9002893894868871446548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153060609606910172)) (node (node (lf 936836693155233932) (lf 131952670539816) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 135802102669479) (lf 105014769811498) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852630117) (lf 9002947950159027896362) (lf 7852630117) (lf 7852630117)) (lf 3277083)) (node (node (lf 51131384569877) (lf 105565599039546) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222010417) (lf 1062957277017636932) (lf 35738222010417) (lf 35738222010417)) (node (lf 7584211023) (lf 990907372917112892) (lf 7584211023) (lf 7584211023)) (lf 3195211)) (node (node (lf 10847144912193109426215) (lf 138553095848026) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1513271053890756686) (lf 882780298319101960) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16712130803) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 95667175669776) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 74773166325768) (lf 57727112241189) (lf 57727112241189)) (node (lf 133055538446547) (lf 9002893888271801679880) (lf 133055538446547) (lf 133055538446547)) (lf 136905775554745)) (node (node (lf 1206980094170578948) (lf 131951865233436) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62125695688721) (lf 105015708942372) (lf 62125695688721) (lf 62125695688721)) (node (lf 1135030266232520860) (lf 120952453464100) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2105473)) (node (node (lf 172051) (lf 7600923345159537033262) (lf 172051) (lf 172051)) (node (lf 12416639145) (lf 12818645040) (lf 12416639145) (lf 12416639145)) (node (lf 16577781959) (lf 891820483057057840) (lf 16577781959) (lf 16577781959)) (lf 3195179)) (node (node (lf 221207) (lf 123158187999296) (lf 221207) (lf 221207)) (node (lf 1468229558850871302) (lf 990906273606893648) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 62129454063665) (lf 3473751))) (node (node (node (lf 13221601413) (lf 9298023783451228373008) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999369) (lf 990866691188293640) (lf 57728185999369) (lf 57728185999369)) (node (lf 12618104422856248672278) (lf 76972793659404) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16846315739)) (node (node (lf 9731956871) (lf 9297942731852075089960) (lf 9731956871) (lf 9731956871)) (node (lf 12282388627) (lf 6980100132) (lf 12282388627) (lf 12282388627)) (node (lf 106390194929471084095471648) (lf 1098986069003108388) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 17249018081)) (node (node (lf 3825377289) (lf 8855446057362144362542) (lf 3825377289) (lf 3825377289)) (node (lf 94905178124558541550600218) (lf 1098976173398679602) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315742795) (lf 990907372917112880) (lf 7315742795) (lf 7315742795)) (lf 3359035)) (node (node (lf 1564815) (lf 9150666030031676768320) (lf 1564815) (lf 1564815)) (node (lf 12175328519692063694858) (lf 1099008059235991647) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 8255332403) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 8264898035527627112476) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 891789698409218060) (lf 15772016811) (lf 15772016811)) (node (lf 51133398278219) (lf 882786895388868628) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672121417788)) (node (node (lf 82209907429036952849072140) (lf 9150449844055423057960) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16376070292) (lf 990883183862710310) (lf 16376070292) (lf 16376070292)) (node (lf 1892581) (lf 7231952430489609371686) (lf 1892581) (lf 1892581)) (lf 3244301)) (node (node (lf 14698127515) (lf 123157516910646) (lf 14698127515) (lf 14698127515)) (node (lf 1423205656064114716) (lf 891820491177246788) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1639378441600868458) (lf 891813885987225656) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3178821)) (node (node (lf 15100813457) (lf 138554572243056) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717199) (lf 882780298319003656) (lf 131405532717199) (lf 131405532717199)) (lf 16712114419) (lf 3424633))) (node (node (node (lf 2885902347) (lf 8264979100320919928860) (lf 2885902347) (lf 2885902347)) (node (lf 91277957943850287122169870) (lf 882786897200971796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510321755) (lf 9002956945263654748180) (lf 6510321755) (lf 6510321755)) (lf 1007735)) (node (node (lf 3422724115) (lf 8265105207707556298792) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 105015708942384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564517) (lf 101159096746032) (lf 7852564517) (lf 7852564517)) (lf 3359007)) (node (node (lf 85837127663781805736280084) (lf 9150449853951027707962) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288176160) (lf 936857580520210502) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7449731119) (lf 134148204068924) (lf 7449731119) (lf 7449731119)) (lf 3359055)) (node (node (lf 96218610196615) (lf 136355548954736) (lf 96218610196615) (lf 96218610196615)) (node (lf 132505178595473) (lf 74773770403848) (lf 132505178595473) (lf 132505178595473)) (lf 16577880279) (lf 3539327))))) (node (node (node (node (node (lf 90117) (lf 85771570872336) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 9298140915524447191126) (lf 127005875364007) (lf 127005875364007)) (node (lf 1080987069898670224) (lf 7231952413996934955016) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 9150697582724241866934)) (node (node (lf 11476770955) (lf 8265006121918684200988) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 990873288258060308) (lf 131403384971407) (lf 131403384971407)) (node (lf 8389402717) (lf 936839987327189028) (lf 8389402717) (lf 8389402717)) (lf 2105591)) (node (node (lf 10134659219) (lf 9298275998224501112872) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 108864469516336) (lf 35737953558569) (lf 35737953558569)) (node (lf 134156258156740) (lf 945857082320945200) (lf 134156258156740) (lf 134156258156740)) (lf 3522847)) (node (node (lf 88521223348365) (lf 117660227125306) (lf 88521223348365) (lf 88521223348365)) (node (lf 140750441922720) (lf 108858631249990) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040943823) (lf 990899677141106756) (lf 16040943823) (lf 16040943823)) (lf 3211601))) (node (node (node (lf 2483101701) (lf 7084369458605781860368) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 860285394489851912) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241804357) (lf 1062924286098735112) (lf 6241804357) (lf 6241804357)) (lf 17249018041)) (node (node (lf 86321394720901) (lf 8855446047466539712540) (lf 86321394720901) (lf 86321394720901)) (node (lf 11215908654132681310224) (lf 108864469516324) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 778331) (lf 936849882931986468) (lf 778331) (lf 778331)) (lf 8658034801)) (node (node (lf 1237015) (lf 1425454) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 882810542271004722) (lf 16711622825) (lf 16711622825)) (node (lf 62129454227497) (lf 107759119401008) (lf 62129454227497) (lf 62129454227497)) (lf 3506479)) (node (node (lf 86441664369572614215221262) (lf 117660629778496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486173319) (lf 115461539561554) (lf 127007486173319) (lf 127007486173319)) (lf 141303419347153) (lf 3375457))) (node (node (node (lf 4764803079) (lf 123154966773776) (lf 4764803079) (lf 4764803079)) (node (lf 101166412513416) (lf 1098953083654496264) (lf 101166412513416) (lf 101166412513416)) (node (lf 16577650887) (lf 936825693676208140) (lf 16577650887) (lf 16577650887)) (lf 9298289549712696230074)) (node (node (lf 11745222791) (lf 8264961092519480180776) (lf 11745222791) (lf 11745222791)) (node (lf 133602945163411) (lf 105014500917286) (lf 133602945163411) (lf 133602945163411)) (node (lf 17248821457) (lf 129749620686884) (lf 17248821457) (lf 17248821457)) (lf 9482761497348356702400)) (node (node (lf 1261038683465875464) (lf 102266795671606) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 855786745484361882) (lf 945857083193573432) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16846266603) (lf 129749620686896) (lf 16846266603) (lf 16846266603)) (lf 3178813)) (node (node (lf 6509830173) (lf 1835104) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212746) (lf 7231754255613330292744) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16443662515) (lf 3195245))) (node (node (node (lf 92918464454789) (lf 95667980976156) (lf 92918464454789) (lf 92918464454789)) (node (lf 1392780) (lf 990868890211549196) (lf 1392780) (lf 1392780)) (node (lf 138003542139083) (lf 81370840170516) (lf 138003542139083) (lf 138003542139083)) (lf 141304224719085)) (node (node (lf 88520417976457) (lf 119858042454056) (lf 88520417976457) (lf 88520417976457)) (node (lf 93694038668630720082395158) (lf 1098969576328912934) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990891) (lf 9002956955159259398182) (lf 1990891) (lf 1990891)) (lf 3457297)) (node (node (lf 14698373275) (lf 123157516910646) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 936856481008582724) (lf 516151) (lf 516151)) (node (lf 16980484331) (lf 990899676335603772) (lf 16980484331) (lf 16980484331)) (lf 3162439)) (node (node (lf 1315106069458231300) (lf 138552290541646) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 8781650092566125265038) (lf 747672308155727880) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16980549861) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 92368640737296) (lf 155659) (lf 155659)) (node (lf 1035923583082487942) (lf 9298276037806919712880) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107619411) (lf 936823494652952584) (lf 6107619411) (lf 6107619411)) (lf 70926621122665)) (node (node (lf 11476885643) (lf 123155772080156) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664260750) (lf 1098959680724262932) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12839492374438441861148) (lf 101158828245028) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2056431)) (node (node (lf 12013723795) (lf 100067235512366) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 114354578513968) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047274567) (lf 108856349261872) (lf 7047274567) (lf 7047274567)) (lf 3260709)) (node (node (lf 720662262378037388) (lf 138550948364346) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613956) (lf 945866978798223434) (lf 1613956) (lf 1613956)) (node (lf 16040714415) (lf 9003074065242245660740) (lf 16040714415) (lf 16040714415)) (lf 3162451))) (node (node (node (lf 2483200005) (lf 102264245534736) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128485) (lf 882780300131205128) (lf 57727649128485) (lf 57727649128485)) (node (lf 5570600981) (lf 76969840771084) (lf 5570600981) (lf 5570600981)) (lf 8389615707)) (node (node (lf 702640716170477700) (lf 6862972514117985091624) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439284424723) (lf 114362027737124) (lf 32439284424723) (lf 32439284424723)) (node (lf 1827035) (lf 120952453562404) (lf 1827035) (lf 1827035)) (lf 8657969217)) (node (node (lf 12282159251) (lf 138550143057966) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 945860937054306354) (lf 33539064487979) (lf 33539064487979)) (node (lf 13282160193960349040680) (lf 108858631045168) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3195187)) (node (node (lf 1564833) (lf 136352327729216) (lf 1564833) (lf 1564833)) (node (lf 126457663250566) (lf 120959097700444) (lf 126457663250566) (lf 126457663250566)) (lf 1153054011731837136) (lf 3490145))) (node (node (node (lf 11208302727) (lf 8855446040869469945872) (lf 11208302727) (lf 11208302727)) (node (lf 32438747488267) (lf 860280996711710732) (lf 32438747488267) (lf 32438747488267)) (node (lf 16711950551) (lf 945837291111481364) (lf 16711950551) (lf 16711950551)) (lf 70926889558077)) (node (node (lf 1187857) (lf 102265856147496) (lf 1187857) (lf 1187857)) (node (lf 16443187379) (lf 882810541465698342) (lf 16443187379) (lf 16443187379)) (node (lf 843877) (lf 91263492030502) (lf 843877) (lf 843877)) (lf 3285391)) (node (node (lf 3959660571) (lf 7896071254737473241142) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 107764957872188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040943787) (lf 9002893911361545863218) (lf 16040943787) (lf 16040943787)) (lf 3375425)) (node (node (lf 4362346513) (lf 119860592590926) (lf 4362346513) (lf 4362346513)) (node (lf 100949364644900102929432590) (lf 7231790284410349322248) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846315699) (lf 3375473))) (node (node (node (lf 92368641532038) (lf 6863008536317934354460) (lf 92368641532038) (lf 92368641532038)) (node (lf 15839084684) (lf 1062926485121916940) (lf 15839084684) (lf 15839084684)) (node (lf 120410684874907) (lf 7748515297854340235284) (lf 120410684874907) (lf 120410684874907)) (lf 9445872513900345131228)) (node (node (lf 720655664502898824) (lf 113260972589096) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107957911) (lf 882810541734133802) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852597349) (lf 828755793951522858) (lf 7852597349) (lf 7852597349)) (lf 3408153)) (node (node (lf 33537319477269) (lf 8855446061760190873654) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564855) (lf 990899676537126980) (lf 1564855) (lf 1564855)) (node (lf 16980484325) (lf 990900775847247932) (lf 16980484325) (lf 16980484325)) (lf 3293511)) (node (node (lf 30239724216359) (lf 138552827412566) (lf 30239724216359) (lf 30239724216359)) (node (lf 53331750412305) (lf 7231889363602151653384) (lf 53331750412305) (lf 53331750412305)) (lf 8121147447) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 9297915697060171284496) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 630578720997998600) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410953375891) (lf 7748515291257270468616) (lf 120410953375891) (lf 120410953375891)) (lf 13872528070710259515448)) (node (node (lf 9887580933094851559428) (lf 117658213859356) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62125695688745) (lf 6375735332) (lf 62125695688745) (lf 62125695688745)) (node (lf 139103322218653) (lf 111055640854564) (lf 139103322218653) (lf 139103322218653)) (lf 1958111)) (node (node (lf 14161436819) (lf 8855274920576303972398) (lf 14161436819) (lf 14161436819)) (node (lf 8120639529) (lf 115455096930352) (lf 8120639529) (lf 8120639529)) (node (lf 6912794663) (lf 6979813424) (lf 6912794663) (lf 6912794663)) (lf 3211559)) (node (node (lf 990879889489035404) (lf 9298239979323086733370) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630279) (lf 1062960575552520266) (lf 1630279) (lf 1630279)) (node (lf 62129722695761) (lf 9003002015344788996178) (lf 62129722695761) (lf 62129722695761)) (lf 3359063))) (node (node (node (lf 10000343173) (lf 8265006115321614434320) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061833) (lf 936823495659749384) (lf 31339370061833) (lf 31339370061833)) (node (lf 7852498965) (lf 76969840869388) (lf 7852498965) (lf 7852498965)) (lf 16980599019)) (node (node (lf 5301739535) (lf 8264925063722461151272) (lf 5301739535) (lf 5301739535)) (node (lf 1378164161762451474) (lf 120959097602084) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 12987084341976450695248) (lf 990899676335603748) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 17249050849)) (node (node (lf 14429905047) (lf 136351119769646) (lf 14429905047) (lf 14429905047)) (node (lf 94902964506261946789871642) (lf 1062954527366152242) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925227) (lf 114356189265968) (lf 1925227) (lf 1925227)) (lf 3506487)) (node (node (lf 1826971) (lf 8855446067257749012544) (lf 1826971) (lf 1826971)) (node (lf 1486237360290619402) (lf 129749620686943) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 7852679251) (lf 3309923))) (node (node (node (lf 11208417415) (lf 7084306414808068325404) (lf 11208417415) (lf 11208417415)) (node (lf 1342130966965346314) (lf 105012756185100) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 16644833494) (lf 9002758786880050085908) (lf 16644833494) (lf 16644833494)) (lf 68726792364093)) (node (node (lf 44533509398541) (lf 105564391079976) (lf 44533509398541) (lf 44533509398541)) (node (lf 16376070322) (lf 909832139229970470) (lf 16376070322) (lf 16376070322)) (node (lf 942183) (lf 91266444820518) (lf 942183) (lf 942183)) (lf 3211529)) (node (node (lf 10537361555) (lf 9150449851752004452406) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 12818645052) (lf 68723839311901) (lf 68723839311901)) (node (lf 1941613) (lf 9002956961756329164850) (lf 1941613) (lf 1941613)) (lf 3506497)) (node (node (lf 12953329821) (lf 136354475212896) (lf 12953329821) (lf 12953329821)) (node (lf 114912858267791) (lf 74770012209160) (lf 114912858267791) (lf 114912858267791)) (lf 8389599349) (lf 3277173))) (node (node (node (lf 1812045835) (lf 7084387479601361141788) (lf 1812045835) (lf 1812045835)) (node (lf 25841409253391) (lf 105013292957716) (lf 25841409253391) (lf 25841409253391)) (node (lf 9224371956933029609626) (lf 7674737328758622568468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1139548161054703836)) (node (node (lf 936836693155233928) (lf 136350717116456) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 100617327796375) (lf 93465468461098) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315693637) (lf 882803388063301680) (lf 7315693637) (lf 7315693637)) (lf 3391773)) (node (node (lf 51131384569869) (lf 105565599039546) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221944865) (lf 1062957271447494724) (lf 35738221944865) (lf 35738221944865)) (node (lf 7584210991) (lf 120953259130940) (lf 7584210991) (lf 7584210991)) (lf 3244363)) (node (node (lf 10847144907794660253702) (lf 131956428636256) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12396716473473078771728) (lf 909801896485978120) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16712130791) (lf 3408255)))) (node (node (node (node (lf 80273610948740) (lf 8264925050528321617936) (lf 80273610948740) (lf 80273610948740)) (node (lf 31339370061863) (lf 860278797419986952) (lf 31339370061863) (lf 31339370061863)) (node (lf 119861130453138) (lf 936823496263729160) (lf 119861130453138) (lf 119861130453138)) (lf 16712130745)) (node (node (lf 1206980094371930116) (lf 136349911810076) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 35737416572945) (lf 12818284580) (lf 35737416572945) (lf 35737416572945)) (node (lf 138553297944732) (lf 6979715108) (lf 138553297944732) (lf 138553297944732)) (lf 8658067577)) (node (node (lf 237589) (lf 8265006131814288850990) (lf 237589) (lf 237589)) (node (lf 16711622839) (lf 6980100144) (lf 16711622839) (lf 16711622839)) (node (lf 16577781927) (lf 909834881834975280) (lf 16577781927) (lf 16577781927)) (lf 3309867)) (node (node (lf 221199) (lf 131954281152576) (lf 221199) (lf 221199)) (node (lf 1468229559387742214) (lf 114356189388880) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 111225898279995991999184944) (lf 3490135))) (node (node (node (lf 13221666949) (lf 1179664) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335497) (lf 105012488110088) (lf 101716168335497) (lf 101716168335497)) (node (lf 12618104422856248573974) (lf 1098955282677366796) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16846315707)) (node (node (lf 11745239183) (lf 7084369471799921393704) (lf 11745239183) (lf 11745239183)) (node (lf 16308953267) (lf 129755190755364) (lf 16308953267) (lf 16308953267)) (node (lf 12987084341976450596896) (lf 114356189265956) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 17249018049)) (node (node (lf 3825475593) (lf 9150666020136072118318) (lf 3825475593) (lf 3825475593)) (node (lf 102816351084699) (lf 882810542673657912) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315742763) (lf 115455700910128) (lf 7315742763) (lf 7315742763)) (lf 3391803)) (node (node (lf 8191210140627507527822) (lf 9298239982621621616704) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128657491869899) (lf 6124949611188743929864) (lf 128657491869899) (lf 128657491869899)) (lf 7718199347) (lf 3228009))) (node (node (node (lf 1122313) (lf 9297915703657241051164) (lf 1122313) (lf 1122313)) (node (lf 12550758539) (lf 909832137485139980) (lf 12550758539) (lf 12550758539)) (node (lf 104576584825608357357961242) (lf 891794094777827348) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792886373586534460)) (node (node (lf 82209907429036952849072136) (lf 9298023796645367906344) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 105014501376038) (lf 1499191) (lf 1499191)) (node (lf 1925349) (lf 828753597881057318) (lf 1925349) (lf 1925349)) (lf 3293453)) (node (node (lf 12550627475) (lf 131953610063926) (lf 12550627475) (lf 12550627475)) (node (lf 1423205656265465884) (lf 891820484734795844) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1639378441399517284) (lf 936849884542795832) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195205)) (node (node (lf 15101075617) (lf 138555109113976) (lf 15101075617) (lf 15101075617)) (node (lf 131405532684431) (lf 936823494652755976) (lf 131405532684431) (lf 131405532684431)) (lf 16980549875) (lf 3449251))) (node (node (node (lf 5033385995) (lf 8855274910680699322396) (lf 5033385995) (lf 5033385995)) (node (lf 91277957943850287122137102) (lf 891794096455729172) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 68725987057755) (lf 9003001981259928535060) (lf 68725987057755) (lf 68725987057755)) (lf 1007711)) (node (node (lf 5570207763) (lf 9298122875837170237480) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 12818284592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6778560549) (lf 882806686598234160) (lf 6778560549) (lf 6778560549)) (lf 3408159)) (node (node (lf 85837127663781805736280076) (lf 1523770) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268019740704) (lf 945864779774967878) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16175194347) (lf 8117459212916736180292) (lf 16175194347) (lf 16175194347)) (lf 3457359)) (node (node (lf 127005338443943) (lf 138554572243056) (lf 127005338443943) (lf 127005338443943)) (node (lf 132506252353681) (lf 1062924286098276360) (lf 132506252353681) (lf 132506252353681)) (lf 16577880247) (lf 6198808649475800924176))))) (node (node (node (node (node (lf 155653) (lf 6420223621556246741008) (lf 155653) (lf 155653)) (node (lf 127005875298439) (lf 9150593986731289870426) (lf 127005875298439) (lf 127005875298439)) (node (lf 1080987069898670224) (lf 7674674271766769500168) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2039929)) (node (node (lf 13624254603) (lf 8855301932278463594524) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 105013293416468) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510321693) (lf 91266444738596) (lf 6510321693) (lf 6510321693)) (lf 2105583)) (node (node (lf 10403094675) (lf 6863008546213539004462) (lf 10403094675) (lf 10403094675)) (node (lf 4362543159) (lf 108858027065392) (lf 4362543159) (lf 4362543159)) (node (lf 1892455) (lf 990893079265738800) (lf 1892455) (lf 1892455)) (lf 3178789)) (node (node (lf 121506840682645) (lf 123157785346106) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231119008) (lf 1062958370959122502) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943791) (lf 8707854102468317904964) (lf 16040943791) (lf 16040943791)) (lf 3244369))) (node (node (node (lf 4630585349) (lf 100065222246416) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 860288693024784392) (lf 57727112241161) (lf 57727112241161)) (node (lf 7852499027) (lf 1098953083654569992) (lf 7852499027) (lf 7852499027)) (lf 1153058410315284664)) (node (node (lf 9731940485) (lf 9298167905236374257692) (lf 9731940485) (lf 9731940485)) (node (lf 11216124835161333678120) (lf 108858027065380) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 778327) (lf 101162049536036) (lf 778327) (lf 778327)) (lf 8658034785)) (node (node (lf 450583) (lf 123156980039726) (lf 450583) (lf 450583)) (node (lf 136902151184553) (lf 882803389875388466) (lf 136902151184553) (lf 136902151184553)) (node (lf 66528037642281) (lf 1062957271447273520) (lf 66528037642281) (lf 66528037642281)) (lf 3211569)) (node (node (lf 1319067) (lf 119859653066816) (lf 1319067) (lf 1319067)) (node (lf 127008023044231) (lf 115455701016658) (lf 127008023044231) (lf 127008023044231)) (lf 1153054011731837136) (lf 3408225))) (node (node (node (lf 4765048839) (lf 131951059927056) (lf 4765048839) (lf 4765048839)) (node (lf 101166412513416) (lf 666609717040283660) (lf 101166412513416) (lf 101166412513416)) (node (lf 14430036119) (lf 990868890009960460) (lf 14430036119) (lf 14430036119)) (lf 2072701)) (node (node (lf 13892706439) (lf 9150404808059149271080) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 860285396503117862) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101206689) (lf 134148204068900) (lf 15101206689) (lf 15101206689)) (lf 3162371)) (node (node (lf 1261038684136980488) (lf 9297996782744185028662) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 1126004372998078634) (lf 105015709335608) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906726091) (lf 134148204068912) (lf 15906726091) (lf 15906726091)) (lf 3277117)) (node (node (lf 270353) (lf 1966192) (lf 270353) (lf 270353)) (node (lf 1695823) (lf 630578721601978376) (lf 1695823) (lf 1695823)) (lf 16577880275) (lf 3244397))) (node (node (node (lf 756683911430455428) (lf 8043564128240474112028) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1933482) (lf 105012756545548) (lf 1933482) (lf 1933482)) (node (lf 121510733373595) (lf 1062930883168043028) (lf 121510733373595) (lf 121510733373595)) (lf 141304224719069)) (node (node (lf 114908697043081) (lf 123156577386536) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855638) (lf 93464864096298) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 133056612319460) (lf 828755793683021866) (lf 133056612319460) (lf 133056612319460)) (lf 3490065)) (node (node (lf 8043618171440365453450) (lf 131953610063926) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 945863686705791044) (lf 516143) (lf 516143)) (node (lf 139104396091621) (lf 107759119401020) (lf 139104396091621) (lf 139104396091621)) (lf 3211591)) (node (node (lf 1315106069458231300) (lf 119861129461846) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 8781650092016033906830) (lf 6789149491433807593480) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1135043461982863588) (lf 3375485)))) (node (node (node (node (lf 1161938600137375748) (lf 8264898028930557345808) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1035927981128999046) (lf 12818571300) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5839151123) (lf 990866690986704904) (lf 5839151123) (lf 5839151123)) (lf 66528306077753)) (node (node (lf 13624369291) (lf 131951865233436) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664227982) (lf 105014500835364) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 139103322218715) (lf 4026925092) (lf 139103322218715) (lf 139103322218715)) (lf 2056383)) (node (node (lf 14161207443) (lf 8855256906177794457646) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 114362027737136) (lf 8120639543) (lf 8120639543)) (node (lf 7047274535) (lf 111055640952880) (lf 7047274535) (lf 7047274535)) (lf 3309861)) (node (node (lf 990879889489084564) (lf 8043744288718243676218) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15302434948) (lf 990902975072010314) (lf 15302434948) (lf 15302434948)) (node (lf 8855513644349823500462) (lf 7674755370644922777670) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195219))) (node (node (node (lf 4630683653) (lf 105562780467216) (lf 4630683653) (lf 4630683653)) (node (lf 31338833158153) (lf 891817738707189768) (lf 31338833158153) (lf 31338833158153)) (node (lf 7852417045) (lf 6789149493632830849036) (lf 7852417045) (lf 7852417045)) (lf 8389615675)) (node (node (lf 1171471) (lf 7084333443002902364200) (lf 1171471) (lf 1171471)) (node (lf 63225610002451) (lf 114355585286180) (lf 63225610002451) (lf 63225610002451)) (node (lf 1827031) (lf 6979813412) (lf 1827031) (lf 1827031)) (lf 8657838145)) (node (node (lf 14429642899) (lf 113261375242286) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487963) (lf 990889780932476978) (lf 33539064487963) (lf 33539064487963)) (node (lf 13282196222757368004648) (lf 936859778536783920) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3326259)) (node (node (lf 1269911) (lf 138551351017536) (lf 1269911) (lf 1269911)) (node (lf 126458200121478) (lf 120953259155548) (lf 126458200121478) (lf 126458200121478)) (lf 140753663541456) (lf 3514795))) (node (node (node (lf 13355786375) (lf 9150666003643397701648) (lf 13355786375) (lf 13355786375)) (node (lf 1342104577880973322) (lf 105012756086796) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1835222) (lf 1098959680723779604) (lf 1835222) (lf 1835222)) (lf 70926889492541)) (node (node (lf 26939175854089) (lf 8264979106917989695528) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443138197) (lf 882796792805621798) (lf 16443138197) (lf 16443138197)) (node (lf 876645) (lf 882796790993518630) (lf 876645) (lf 876645)) (lf 3293443)) (node (node (lf 6107144219) (lf 8043645207327418089526) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 111063492804668) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846250187) (lf 9002902918560800620594) (lf 16846250187) (lf 16846250187)) (lf 3408193)) (node (node (lf 6509830161) (lf 131956025983066) (lf 6509830161) (lf 6509830161)) (node (lf 114912858300615) (lf 7748299118475156291592) (lf 114912858300615) (lf 114912858300615)) (lf 16309182643) (lf 3457393))) (node (node (node (lf 92368641532036) (lf 7084369465202851627036) (lf 92368641532036) (lf 92368641532036)) (node (lf 1933452) (lf 105013292859412) (lf 1933452) (lf 1933452)) (node (lf 138003407855771) (lf 8117450179329202356244) (lf 138003407855771) (lf 138003407855771)) (lf 1153060609606975724)) (node (node (lf 7674566190327676371080) (lf 119858042454056) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669491) (lf 945860936517435434) (lf 135802102669491) (lf 135802102669491)) (node (lf 7047258181) (lf 7674728333653995716650) (lf 7047258181) (lf 7047258181)) (lf 3424537)) (node (node (lf 33537050976269) (lf 9150593966940080570422) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 107764958167108) (lf 1564847) (lf 1564847)) (node (lf 1135039063399416036) (lf 936859778536783932) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342663)) (node (node (lf 30239724199943) (lf 123159932829786) (lf 30239724199943) (lf 30239724199943)) (node (lf 62127843434513) (lf 828737101985349640) (lf 62127843434513) (lf 62127843434513)) (lf 7986798647) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 6715398548333900709904) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 666607518017028104) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605092909203) (lf 8117450172732132589576) (lf 133605092909203) (lf 133605092909203)) (lf 13872528070710259417144)) (node (node (lf 1206973497100812292) (lf 119857237147676) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 35737416622097) (lf 105015306240036) (lf 35737416622097) (lf 35737416622097)) (node (lf 138553499295962) (lf 114354578391076) (lf 138553499295962) (lf 138553499295962)) (lf 1958079)) (node (node (lf 7748434236364146507923) (lf 9150422825756193669166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308769138242404392) (lf 120959097602096) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16040911047) (lf 129749620326448) (lf 16040911047) (lf 16040911047)) (lf 3227943)) (node (node (lf 270359) (lf 1572928) (lf 270359) (lf 270359)) (node (lf 1468229559387799623) (lf 1062960569982378058) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 62129722695729) (lf 1098993765584797778) (lf 62129722695729) (lf 62129722695729)) (lf 3408215))) (node (node (node (lf 13221568645) (lf 8855301925681393827856) (lf 13221568645) (lf 13221568645)) (node (lf 57728186064937) (lf 945830694914506760) (lf 57728186064937) (lf 57728186064937)) (node (lf 7852302357) (lf 882782497342357516) (lf 7852302357) (lf 7852302357)) (lf 16980599003)) (node (node (lf 5301985295) (lf 8855220874082240544808) (lf 5301985295) (lf 5301985295)) (node (lf 1378164162030886930) (lf 120952655151140) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 12986944728738600452128) (lf 107759119400996) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 17249050817)) (node (node (lf 963870385950048390) (lf 138550143057966) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550665770) (lf 1098976173398417458) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7449976939) (lf 1062963868517138480) (lf 7449976939) (lf 7449976939)) (lf 3522871)) (node (node (lf 1237135) (lf 9150593972437638709312) (lf 1237135) (lf 1237135)) (node (lf 1486246156383641610) (lf 134153237332072) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 7852679219) (lf 3342691))) (node (node (node (lf 13355901063) (lf 92369446043676) (lf 13355901063) (lf 13355901063)) (node (lf 12550791339) (lf 882810539720867852) (lf 12550791339) (lf 12550791339)) (node (lf 2031840) (lf 828743699055116308) (lf 2031840) (lf 2031840)) (lf 114852675792889672658419804)) (node (node (lf 44533509398537) (lf 8265006128515753967656) (lf 44533509398537) (lf 44533509398537)) (node (lf 134152768077972) (lf 945860936248999974) (lf 134152768077972) (lf 134152768077972)) (node (lf 942187) (lf 9002812839971183280166) (lf 942187) (lf 942187)) (lf 3293449)) (node (node (lf 10537361547) (lf 9298023804341949300790) (lf 10537361547) (lf 10537361547)) (node (lf 1423172670715281436) (lf 129755190755388) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 13429788193594314408036) (lf 1098976173398753330) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3522881)) (node (node (lf 15100813469) (lf 138553498501216) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717255) (lf 828737101985251336) (lf 131405532717255) (lf 131405532717255)) (lf 13724936103172250681444) (lf 3252619))) (node (node (node (lf 2885787659) (lf 102265050841116) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 105013293056020) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224371956382669815962) (lf 8117513229723985657876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1153060609204256988)) (node (node (lf 936836693155217544) (lf 138549740404776) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 135801968418983) (lf 1098983323848310826) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315693605) (lf 936846584397054000) (lf 7315693605) (lf 7315693605)) (lf 3490077)) (node (node (lf 85835946946058649289785356) (lf 8265006138411358617658) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 70922862567473) (lf 1098986074036666436) (lf 70922862567473) (lf 70922862567473)) (node (lf 7449960527) (lf 1098999263142838332) (lf 7449960527) (lf 7449960527)) (lf 3293515)) (node (node (lf 10847144912192706764806) (lf 136354475212896) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 132506252353743) (lf 936823494652854280) (lf 132506252353743) (lf 132506252353743)) (lf 16712130775) (lf 3473791)))) (node (node (node (node (lf 1089541) (lf 8855220860888101011472) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 860280996443275272) (lf 26940786663433) (lf 26940786663433)) (node (lf 133055269986450) (lf 8117513223126915891208) (lf 133055269986450) (lf 133055269986450)) (lf 17249018101)) (node (node (lf 86321394720907) (lf 138548935098396) (lf 86321394720907) (lf 86321394720907)) (node (lf 62126769446953) (lf 6375833636) (lf 62126769446953) (lf 62126769446953)) (node (lf 138553499295900) (lf 129749620228132) (lf 138553499295900) (lf 138553499295900)) (lf 8658067569)) (node (node (lf 10537312403) (lf 8855301942174068244526) (lf 10537312403) (lf 10537312403)) (node (lf 136901614297257) (lf 129755190755376) (lf 136901614297257) (lf 136901614297257)) (node (lf 15503777959) (lf 936856480001851440) (lf 15503777959) (lf 15503777959)) (lf 3359023)) (node (node (lf 778267) (lf 136352327729216) (lf 778267) (lf 778267)) (node (lf 12027736550504854511622) (lf 1062963868517261392) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 111225898279995991998988336) (lf 3391835))) (node (node (node (lf 882786900221427845) (lf 123154966773776) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 101166412513416) (lf 74773770788872) (lf 101166412513416) (lf 101166412513416)) (node (lf 14430134471) (lf 9002812825677532119052) (lf 14430134471) (lf 14430134471)) (lf 16846250203)) (node (node (lf 13892722831) (lf 100066832859176) (lf 13892722831) (lf 13892722831)) (node (lf 12550824083) (lf 134153237332004) (lf 12550824083) (lf 12550824083)) (node (lf 15101305041) (lf 990907372917112868) (lf 15101305041) (lf 15101305041)) (lf 17248952545)) (node (node (lf 10330428900450144256008) (lf 9298239972726016966702) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 138001260109995) (lf 882806688410271800) (lf 138001260109995) (lf 138001260109995)) (node (lf 8255266891) (lf 1098993765584617520) (lf 8255266891) (lf 8255266891)) (lf 3440955)) (node (node (lf 1318945) (lf 1687630) (lf 1318945) (lf 1318945)) (node (lf 119860593516682) (lf 630578717843881992) (lf 119860593516682) (lf 119860593516682)) (lf 16577896691) (lf 3309929))) (node (node (node (lf 2751602697) (lf 6862972507520915324956) (lf 2751602697) (lf 2751602697)) (node (lf 15772115115) (lf 909804096918732812) (lf 15772115115) (lf 15772115115)) (node (lf 121510733439179) (lf 936830091722620948) (lf 121510733439179) (lf 121510733439179)) (lf 139105067245805)) (node (node (lf 79724190736521) (lf 1376296) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796967) (lf 91266445205542) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990885) (lf 7748515307749944885286) (lf 1990885) (lf 1990885)) (lf 3326221)) (node (node (lf 14698111123) (lf 136351656640566) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 909834889686761540) (lf 1564735) (lf 1564735)) (node (lf 1639378441600868452) (lf 891820483057057852) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3227973)) (node (node (lf 1008911880453062800) (lf 117661569302606) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8781650092566125297862) (lf 74773770305544) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104933028069) (lf 3506553))) (node (node (node (lf 5033517067) (lf 9150422815860589019164) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943849737030778894) (lf 909808494965243924) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332555816989) (lf 1098959680724336660) (lf 53332555816989) (lf 53332555816989)) (lf 974943)) (node (node (lf 3422773267) (lf 8855446054063609479208) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 107756703440944) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443613413) (lf 891813885987192880) (lf 16443613413) (lf 16443613413)) (lf 3440927)) (node (node (lf 86322065875085) (lf 119859250413626) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624272032) (lf 990900782491205702) (lf 106115624272032) (lf 106115624272032)) (node (lf 16175194343) (lf 8117513256112264724548) (lf 16175194343) (lf 16175194343)) (lf 3490127)) (node (node (lf 100616656707719) (lf 138555109113976) (lf 100616656707719) (lf 100616656707719)) (node (lf 131956429430990) (lf 1098953083654111240) (lf 131956429430990) (lf 131956429430990)) (lf 16577781975) (lf 6862891436130552741904))))) (node (node (node (node (node (lf 90119) (lf 7084306408210998558736) (lf 90119) (lf 90119)) (node (lf 819750800968704134) (lf 9150666047623862812768) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 131956429430928) (lf 828737105206640648) (lf 131956429430928) (lf 131956429430928)) (lf 66528440393833)) (node (node (lf 11476787339) (lf 1277980) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 81370840555540) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725987057693) (lf 93461709930532) (lf 68725987057693) (lf 68725987057693)) (lf 2105535)) (node (node (lf 12013707411) (lf 7084369475098456277038) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 111063492804656) (lf 66524816023607) (lf 66524816023607)) (node (lf 7449944167) (lf 101162049536048) (lf 7449944167) (lf 7449944167)) (lf 3195173)) (node (node (lf 121506840682637) (lf 131953878499386) (lf 121506840682637) (lf 121506840682637)) (node (lf 178127595151364) (lf 1098987168514957382) (lf 178127595151364) (lf 178127595151364)) (node (lf 16040911055) (lf 9003002007648207601732) (lf 16040911055) (lf 16040911055)) (lf 3293521))) (node (node (node (lf 2483134469) (lf 8855256889685120040976) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061861) (lf 105012487749640) (lf 31339370061861) (lf 31339370061861)) (node (lf 6241804309) (lf 666609713886167052) (lf 6241804309) (lf 6241804309)) (lf 2056315)) (node (node (lf 10537279629) (lf 9298239962830412316700) (lf 10537279629) (lf 10537279629)) (node (lf 11216124826914795094032) (lf 111063492804644) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 778319) (lf 107756703416356) (lf 778319) (lf 778319)) (lf 8658034753)) (node (node (lf 712727) (lf 131953073193006) (lf 712727) (lf 712727)) (node (lf 1116998273120780456) (lf 891817741525762098) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 13282196226605860044900) (lf 1098986069003108400) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244337)) (node (node (lf 1319063) (lf 123158187999296) (lf 1319063) (lf 1319063)) (node (lf 126458200178887) (lf 1062964968028889170) (lf 126458200178887) (lf 126458200178887)) (lf 140753663541484) (lf 3440993))) (node (node (node (lf 9597689991) (lf 136349106503696) (lf 9597689991) (lf 9597689991)) (node (lf 12349415560) (lf 105012755988492) (lf 12349415560) (lf 12349415560)) (node (lf 16577650839) (lf 81367081975828) (lf 16577650839) (lf 16577650839)) (lf 68727732084797)) (node (node (lf 13892968591) (lf 7084387486198430908456) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376620322962) (lf 860288695038050342) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 17248821409) (lf 1099008059235991588) (lf 17248821409) (lf 17248821409)) (lf 3187075)) (node (node (lf 1261038684136964104) (lf 105565330604086) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 1126004372998078618) (lf 1062954527768805432) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906726059) (lf 9002839868166017318962) (lf 15906726059) (lf 15906726059)) (lf 3326269)) (node (node (lf 532513) (lf 2031736) (lf 532513) (lf 532513)) (node (lf 44535523139655) (lf 666607514057605128) (lf 44535523139655) (lf 44535523139655)) (lf 16577880243) (lf 3342701))) (node (node (node (lf 79174032212100) (lf 8855220867485170778140) (lf 79174032212100) (lf 79174032212100)) (node (lf 15839084684) (lf 76972794044428) (lf 15839084684) (lf 15839084684)) (node (lf 138003542139035) (lf 1098959680723877908) (lf 138003542139035) (lf 138003542139035)) (lf 141304224653533)) (node (node (lf 114909770817677) (lf 131952670539816) (lf 114909770817677) (lf 114909770817677)) (node (lf 93696104730989123407757334) (lf 860288695306485802) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876069) (lf 882798990016774186) (lf 1876069) (lf 1876069)) (lf 3522833)) (node (node (lf 1286173) (lf 136351656640566) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 945863680263340100) (lf 1581247) (lf 1581247)) (node (lf 16175177957) (lf 1098986069003108412) (lf 16175177957) (lf 16175177957)) (lf 3227975)) (node (node (lf 160535408844804) (lf 123159664394326) (lf 160535408844804) (lf 160535408844804)) (node (lf 1712209) (lf 7674593206973476683784) (lf 1712209) (lf 1712209)) (lf 2023543) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 8855193839290336739344) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 107764958093380) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12470512453668972421138) (lf 74773770502152) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 70926621024313)) (node (node (lf 13624500363) (lf 138548935098396) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622121) (lf 105014769303588) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709890977949) (lf 107756703318052) (lf 123709890977949) (lf 123709890977949)) (lf 2023663)) (node (node (lf 12013756563) (lf 7084387489496965791790) (lf 12013756563) (lf 12013756563)) (node (lf 4362543145) (lf 114355585286192) (lf 4362543145) (lf 4362543145)) (node (lf 7449927751) (lf 114354578489392) (lf 7449927751) (lf 7449927751)) (lf 3326245)) (node (node (lf 990879889489084556) (lf 8855446063959214129210) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15302434948) (lf 111063493050442) (lf 15302434948) (lf 15302434948)) (node (lf 1974385) (lf 9002947965552190685254) (lf 1974385) (lf 1974385)) (lf 3277139))) (node (node (node (lf 4630814725) (lf 7600923328666862616592) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999397) (lf 891787499385962504) (lf 57728185999397) (lf 57728185999397)) (node (lf 7852499013) (lf 747674510937079820) (lf 7852499013) (lf 7852499013)) (lf 8255135803)) (node (node (lf 1140973579) (lf 95668786282536) (lf 1140973579) (lf 1140973579)) (node (lf 63225878437907) (lf 115461539381284) (lf 63225878437907) (lf 63225878437907)) (node (lf 1827023) (lf 134148203708452) (lf 1827023) (lf 1827023)) (lf 17249050873)) (node (node (lf 12282159239) (lf 123156980039726) (lf 12282159239) (lf 12282159239)) (node (lf 33539064422427) (lf 105015306682418) (lf 33539064422427) (lf 33539064422427)) (node (lf 13282196226605860044840) (lf 111057654333488) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3359031)) (node (node (lf 1269903) (lf 9298086860234290741312) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 1062970465587028060) (lf 1663051) (lf 1663051)) (lf 140753663525072) (lf 3539297))) (node (node (node (lf 11208351879) (lf 9298239956233342550032) (lf 11208351879) (lf 11208351879)) (node (lf 1342130966965370923) (lf 76972189679628) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 16644833494) (lf 7231871355800711905300) (lf 16644833494) (lf 16644833494)) (lf 68727329366109)) (node (node (lf 26939175837705) (lf 9297996775047603634216) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443187349) (lf 891817740720455718) (lf 16443187349) (lf 16443187349)) (node (lf 942181) (lf 891803990382477350) (lf 942181) (lf 942181)) (lf 3318163)) (node (node (lf 6107389979) (lf 8265006136212335362102) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 115461539381308) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846250155) (lf 9002920932959310135346) (lf 16846250155) (lf 16846250155)) (lf 3440961)) (node (node (lf 6510092321) (lf 138553095848026) (lf 6510092321) (lf 6510092321)) (node (lf 131405666967755) (lf 9002677715489687502856) (lf 131405666967755) (lf 131405666967755)) (lf 9224480056519836713138) (lf 3482023))) (node (node (node (lf 1138699) (lf 100066027552796) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 81370236092436) (lf 1433647) (lf 1433647)) (node (lf 8191345281055680184474) (lf 882786897804951572) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1153060609606975708)) (node (node (lf 936828446616682632) (lf 123156577386536) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107859607) (lf 990896932791222314) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047258149) (lf 7748569353144496685098) (lf 7047258149) (lf 7047258149)) (lf 3490073)) (node (node (lf 51129237020685) (lf 9298167919530025418806) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 107759119622212) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 114356189265980) (lf 1957999) (lf 1957999)) (lf 3162443)) (node (node (lf 10846928735012546469894) (lf 136354072559706) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 62128917192721) (lf 74770817613832) (lf 62128917192721) (lf 62128917192721)) (lf 7986667575) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 7084333429808762830864) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 105012487553032) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605361344659) (lf 882780300735184904) (lf 133605361344659) (lf 133605361344659)) (lf 16712130805)) (node (node (lf 1206980094371930122) (lf 123155772080156) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 62126769446959) (lf 97862910623780) (lf 62126769446959) (lf 62126769446959)) (node (lf 123160135155868) (lf 115454224236580) (lf 123160135155868) (lf 123160135155868)) (lf 9445859000902036996286)) (node (node (lf 1220629) (lf 105564793733166) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 120952655151152) (lf 12953526455) (lf 12953526455)) (node (lf 16040911015) (lf 134148203708464) (lf 16040911015) (lf 16040911015)) (lf 3162411)) (node (node (lf 778273) (lf 119859653066816) (lf 778273) (lf 778273)) (node (lf 1468220762757849094) (lf 945870277333106768) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 62129722499121) (lf 1098999263142936668) (lf 62129722499121) (lf 62129722499121)) (lf 3424599))) (node (node (node (lf 10000375941) (lf 9150449830861283524624) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 990896930509520904) (lf 57727649128457) (lf 57727649128457)) (node (lf 1761367) (lf 990868890009862156) (lf 1761367) (lf 1761367)) (lf 16980598971)) (node (node (lf 9731956875) (lf 9150368779262130241576) (lf 9731956875) (lf 9731956875)) (node (lf 12550856883) (lf 12818645028) (lf 12550856883) (lf 12550856883)) (node (lf 12987084341976450695200) (lf 1062957271447273508) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17249018097)) (node (node (lf 1543675913) (lf 9150512897748741242926) (lf 1543675913) (lf 1543675913)) (node (lf 94905178124558541550665754) (lf 1098983324385181746) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8255283307) (lf 1098992666072973360) (lf 8255283307) (lf 8255283307)) (lf 3211577)) (node (node (lf 1564823) (lf 9298167925027583557696) (lf 1564823) (lf 1564823)) (node (lf 1486246157188947978) (lf 134148204068959) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 7986896947) (lf 3178857))) (node (node (node (lf 13356032135) (lf 92369446043676) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 882782499154460684) (lf 11745452171) (lf 11745452171)) (node (lf 1794139) (lf 81367887380500) (lf 1794139) (lf 1794139)) (lf 114852675792889672658288700)) (node (node (lf 82209907356971112272592904) (lf 8855301938875533361192) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16376021140) (lf 990896932522786854) (lf 16376021140) (lf 16376021140)) (node (lf 1594336947366314084) (lf 828753594928267302) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3326217)) (node (node (lf 12550643867) (lf 1490998) (lf 12550643867) (lf 12550643867)) (node (lf 1423205656265465914) (lf 134153237332028) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1639371844329750628) (lf 9003074055346641010738) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3547567)) (node (node (lf 12953329809) (lf 136355548954736) (lf 12953329809) (lf 12953329809)) (node (lf 113813078204559) (lf 74770817515528) (lf 113813078204559) (lf 113813078204559)) (lf 139104933028083) (lf 3375481))) (node (node (node (lf 5033271307) (lf 102265050841116) (lf 5033271307) (lf 5033271307)) (node (lf 91276186993368266130636814) (lf 882810540257738772) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1810525) (lf 945837292588253204) (lf 1810525) (lf 1810525)) (lf 1056863)) (node (node (lf 1204243) (lf 9298086847040151207976) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 105015306240048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852564549) (lf 1098976173398310960) (lf 7852564549) (lf 7852564549)) (lf 3522845)) (node (node (lf 85837127537679366701088780) (lf 8855301948771138011194) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 1098986069003329604) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449927727) (lf 129749620686908) (lf 7449927727) (lf 7449927727)) (lf 3342667)) (node (node (lf 100617059377319) (lf 138553498501216) (lf 100617059377319) (lf 100617059377319)) (node (lf 123709085573265) (lf 990866690986606600) (lf 123709085573265) (lf 123709085573265)) (lf 16712130743) (lf 3506559)))) (node (node (node (node (lf 872488965) (lf 9150368766067990708240) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 105012487651336) (lf 57727649128487) (lf 57727649128487)) (node (lf 133055538421906) (lf 9002956938666584981512) (lf 133055538421906) (lf 133055538421906)) (lf 141303956283577)) (node (node (lf 9731940491) (lf 8043744272225569259548) (lf 9731940491) (lf 9731940491)) (node (lf 62125695639569) (lf 107764957872164) (lf 62125695639569) (lf 62125695639569)) (node (lf 1826911) (lf 134148203610148) (lf 1826911) (lf 1826911)) (lf 8658067553)) (node (node (lf 10537312389) (lf 9150449847353957941294) (lf 10537312389) (lf 10537312389)) (node (lf 12953526441) (lf 134153237332016) (lf 12953526441) (lf 12953526441)) (node (lf 1108016365720617126) (lf 945863679390810160) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440943)) (node (node (lf 188431) (lf 138551351017536) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 990907379560972370) (lf 127008023109831) (lf 127008023109831)) (lf 111225898279995991730552880) (lf 3342685))) (node (node (node (lf 1105927) (lf 131951059927056) (lf 1105927) (lf 1105927)) (node (lf 12349415590) (lf 1062954524547579912) (lf 12349415590) (lf 12349415590)) (node (lf 16577650899) (lf 828739304229896204) (lf 16577650899) (lf 16577650899)) (lf 16846250171)) (node (node (lf 11745222795) (lf 100066832859176) (lf 11745222795) (lf 11745222795)) (node (lf 16308986035) (lf 134148203995172) (lf 16308986035) (lf 16308986035)) (node (lf 17248821469) (lf 1098993765584617508) (lf 17248821469) (lf 17248821469)) (lf 17248952513)) (node (node (lf 1261025489326342152) (lf 9298276001523035996206) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 138001260109979) (lf 891817741928415288) (lf 138001260109979) (lf 138001260109979)) (node (lf 7181262891) (lf 120953259130928) (lf 7181262891) (lf 7181262891)) (lf 3506491)) (node (node (lf 270365) (lf 1753174) (lf 270365) (lf 270365)) (node (lf 128656686538890) (lf 6789032397843495747592) (lf 128656686538890) (lf 128656686538890)) (lf 16846332147) (lf 3342697))) (node (node (node (lf 9740061023700435124228) (lf 7084333436405832597532) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053944579064422538) (lf 936825694683004940) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 138003542139091) (lf 945837291111579668) (lf 138003542139091) (lf 138003542139091)) (lf 139105067245789)) (node (node (lf 114908697059469) (lf 113260972589096) (lf 114908697059469) (lf 114908697059469)) (node (lf 30239992635415) (lf 1062954526560845862) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925351) (lf 9002893904764476096550) (lf 1925351) (lf 1925351)) (lf 3375377)) (node (node (lf 12550627467) (lf 138550679928886) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 909834883244310596) (lf 532543) (lf 532543)) (node (lf 139104396091627) (lf 909834881834975292) (lf 139104396091627) (lf 139104396091627)) (lf 3293509)) (node (node (lf 160531382312964) (lf 123159127523406) (lf 160531382312964) (lf 160531382312964)) (node (lf 8191291231262545068174) (lf 1062924286098178056) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16980582645) (lf 3539321))) (node (node (node (lf 9597722763) (lf 105563585773596) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 936830092729516052) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241869853) (lf 91262686642212) (lf 6241869853) (lf 6241869853)) (lf 115457138689183988937637950)) (node (node (lf 5570256915) (lf 9150593959243499175976) (lf 5570256915) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 107764957872176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906676933) (lf 909828284765110320) (lf 15906676933) (lf 15906676933)) (lf 3473695)) (node (node (lf 121506572230805) (lf 123157785346106) (lf 121506572230805) (lf 121506572230805)) (node (lf 140750441922744) (lf 990900776048754758) (lf 140750441922744) (lf 140750441922744)) (node (lf 16175194319) (lf 945863680867319876) (lf 16175194319) (lf 16175194319)) (lf 3539279)) (node (node (lf 127005875314855) (lf 8265105228598277226574) (lf 127005875314855) (lf 127005875314855)) (node (lf 123159329751184) (lf 7231925392399170682888) (lf 123159329751184) (lf 123159329751184)) (lf 16577781943) (lf 7084252365015470014480))))))
set_option maxRecDepth 524288 in
private def p27297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc33f47038fde19fa26bc7b109ad1c063da84d68dff1ecc26b41a38e02068a37ec6ff03451be638181a28de31bf40d146cd8df2068a0a8c6f102a10036366800c8d8b1b14006433386c20cca19bc361066d0ce61b083388873129421c443b894a10ea1e5c4a707953aae25084b68967128425944b5894212d2743c1cf1d0d39fe1b48e7e87030d9c1c04e6786d2399a716c51d1c5938263568e08984314fc6104ea989ea37a22aec36d0ab936c62488db09d4f00ec1c5428986da0a221f2c4af07c90f7e25783de87bb12bc1ee43e3895e0f8a17cc36b05f10bf61b582fc85ff0dac17f434b86d20d2a1a2c36906890d0e1b48342889312b422442f786d60bda17dc36b05f536ae05f8daa86ff0d9c1bf437d86ce0df223ac4ab08e911c6255847088df12ac2374473895611ca264c4a909913a960e98e429bc30dac6f04ea380761dd2750c5810b593a7e079804f04153a760a08e9b8f4e1bb63ed86ec9d33327c3278c989d2f0a1c06180bb00c93a5623081ba8df71bec0d1479b8f5a1e6a398c7db0e613a4e02781ba9d2316042d34c5380ba2fb2627cc4f18a53a3e28d8624872313fc1c84e8d8abe159427242858d2e0a140dd4e8b8c6e18c41634e89818602fc00d4e8789421ab425b4c3798c234440b68c369c3f1ab4242811b1cf2387c7414c5198a20c3c18288bc99bb18d4248866e98a3251c18488d0989f313c628843519b9313e2168429189d3a161b680bb0ab93a0e0e0834d029605e26bec42d1af93a0621a842d1afd1bde0b0862f816e06ea22dc7570ded053e0a7862f0816116a73fc637068912ee25084ba9cfb00d41c74e7b8afa15ec27247d98fb61f6273cc4a10386121425b4e7786260c4418688ba9b27029c0c84d8798f6361c2158d929ce717347394ce382aa02840c54cdf8d6215a43364c5398a6338c2158cde9ceb349c633842b1a7939ce089841c868f0da41a3495392a60c3c18288c492a7236418489529ce3042420f4e6f80960832736c51b0a2e1a5a735c2550689247e14c891e9cd3042420e4e678c6e0d1a732c9ab11360d344c44e038d62380a1c0c6b50701398e3de86d58f421b52730c6af1c3a38d427285410cd9371601980688e3b371438e4e5f816209ea1a4c369069139761b486370691396e0ab818e9cb3074405380f0851b0db41464e5786ce074c1be4e5589da14b2729c2891ca316242c284e48d9f14fc3678c209c9f0da42df85c30689308603e82528ebf1e843af4c1d983a30842148c149c9b137c27086429b5f14746d743e189520fdc05e83e09c970d9c36081db0701392636081db0705391e2b98365053202c413c4e45817603c2721c6b50705390635083769c7f075c1c14675814e028433a804f003538f627983869c7713c401181e69c7313c4328855a9c6f1c5c3824e359c3a1abc34b4e1983b23862394c07d04a103d63f0872881df03d40d480ee9c670a4c14e88169b1702f40764cb7996e13e427a8d8a996f32dc2788cb89c6313942eb856c85cb0d8c1724e0986be3822717c025070d38b61748dae9c57006c6d982c305f538a604283bc9c4f12b46da801b02a606ea712c74b1c471fc438e4e21894212e40bb8e1f8f4a1bce3f486f29c3b18cc31884e49c37075c70cc0bb01e5385e04283be870b0d9c1c24e158c6a12443384e138ae60a4c2cf4dcd895e031c6e64e11810a0f02707c0bb01dd383625081cf1c1212e4705c7530f571eb43d54e09839e0dea703c36303d615cc13d819f05cd38161b4863f1c0715ec34b4e0189560da432086969bff00ec1c64dfd8176064e0eb80ea832306440d2819283cb13bc0f24dfb8a2601141cd4df98116137c12f815b003537de10b8df583c61b4e02f87070fc61b4a6f9c5810b5537c631b86969bdf1f1438447938f261fc4374401f803e034404a4ded8d8e1d626f5c22b03c537a601381e69bcf14e42ab4de58a76155a6f1c3870ab61d743e2c7d50f893786300813305f51dbe3b787e10eb1377e3b787e10e09377600a80111bb703940334dd989f2079a6ebc6ef0f5a1f722d7c1a9034e0a3434782fc8abb1604146406d86c604942f582e70c2a1cbc3f887d680d701b4007806a8ab3157426685588b5316a434285ae9bab14e42ad4dd38aa2023c1df4dd189ca16342df86969b9f13442954dc1820a040c0dd47118a5a37043884dcd8b160f82145c36d05153676257858b07c919d60be8183014206ec0818d9c8ce719cc34086749b3b02ac00d817d030636726e5c0031b7d372625783e08ed71e843b54dc78cfe167c3f78dc58fe21f2a3b1c7e10edd1b1e36387629b8714340f94dc18fc21eda38bc7e10e2d1e3e3b287708d971b2c3c747b98a160e62364c6c90f711d9636487649b7f14e41da47138e261f8c39546cf876a1b3c38d4dbd8ab61dbc3f087c08eeb14041c7428786da0a1a367c6cf0ee91c6638987e30e3136ee35186129b731f843884db78a1a14b2371c7cf0dc536d60968131003536ce097812b00350e0e1b383829b6318d40ac84709b5f015c106437986be0de26d6c06100c6006a6d5c6870d0a095c1454da9834e06b40c74da782aa05641e04da5835206bc0c74da38d0e1a040ab83469aef35dc2cb85931a2535de68a85991aed36864e289c307de20ea6cfc04f1b3b014c0dd481f852e0a8440f4d9b80720e426ccc1cf06ed) (ReplayFast.packedGroup 6 0x21c27d0c8710d3e121c75587a30e723c0c4a14f9f814e37f27cdcf7f00353e467cd8f909f3b12ec7c587358e6a1eba7cdc1d70d320e0a7c8c1d701763e5c0f48f91062e0df27cccdb300360ae417d4f97851a3e5634283829f270af41a34f919f1a02ec0eb83830d0a0a347c98daf1ed21aec78c8f2b13fa3e444f183e913f53e4e0eb83830d763cac1f389fd1f23072425d87a70e623e2c4b44f8f80da25ba7c6c1d71f1922361f4888c9bfb075c6fe8f8d863e0df27bac30d1ee93e2e18681250bd60b9a7c4c3610c5a15c43814f87826611227c2c1c902893e0e2f486129eeb04947bb4dfd9bfa38fc35f80bb0d0a0a340eb8f751e5609641be83171cde13642b6826c9f03054c0c54f7f822204340dd4f7d806604827bdc125024e25827bcc011002a01a27bbc6a51df3072477c4f7585160a1c3428589070a0c7c18b8e6e9ee7055c0c54f7186d2055c0dd4f6f891e13227b6c15706913dae34085ac9ed3162c06383e28eff04a43bf474d8e761d327a3cf47070d391e0e58e470d56388c3a5837a8e7f1cfc0bd4f278e063c9a7b3c0c304020a3237ec6fd01b13d9602081f49eab162c7aa4f63853216727b0c6ef0e653d7e4fa8f5d890e226a7adc03300cd0bde09582f69eb31dec3d44937816602c449b4e418d3e39027abce890519066e2b7819a9eab031c1464f5382ae06323bfc5ef05c91be637c877e9ea305740dd4f4f8d8213223f6c6810d0a11cc0d78dc88e7f1bd439f4657829618b43f6817a88b7116c32b4f4d84ae0a2a7a5c1f705120a1c34781b505f9397e0638e5e9e931b743b04f478a5a3d16364875a9be709846f94f438d1a19c277fc1d51dfd3bb6776837a9e8300e41c84f3f8066383400d4e339c663aaa79ec1af01e53cee01a838a9e4b1bb43a7837a8dd715a42d54177837e046c0a386eb02ed39e60e1811b1e4a39e279cc159091e063a75ac1cf1d693cde0b1834697cf306c5ed821917cd3cd637a87529da71acc7694f059e0e09541c181a503523c12799c68b1db93cc635f8e3e9e5f12f4338415582a605546d64f0182963c02796c15302aa006a780c3511e013cae0eb8e429e5305640c746fd8dc61bf2793c7cb0b393c9674d81469e471a0c34486709e431b743e34f1f8bf21a5a78ec5c70d2d3c6e0e98f198d7e0e0a78bc57904f13c562968f138d921c1a788c68505193c3e01480989e1b153c12f46e7816215cc3734f0b84aa3b740d78e5c8aef0d442bb4f09890e1a7c1b14f0784aa1a043428349035e3b72782cedd0d160d22781c14b1e0318b419c4eff8d7a132277ec6bf0b593bee32c87c90e993b160fb82fd036a15720cdc0ad03363b1277cc4bb1d36051277bc03907153b0e3558ec29deb016c0f482409de71c3c3b04ef180c602940774eef86ee3bb675781449dd736cc17e4ee9816a0f2a773c64108e93b962b384e48fef029404f801a8bdb127423945778c5a052c1b084870d3e070c25087a30f4a1ce437987c906720cdc0bc817b0cb2195c3fb80750a7616d407c85570f821c5c07a84d704a20acc2f685770e053b8614a80b11dc13b8e01b80aa9dc30de475e80d89dbf02ec76ec25505153b0e7618eb10b391fb632c845b88b61fb276dc24904cd3b6605d8e589daf012c1054e419c820d8a76ac4ff07113b4e0ea849309913b460ac84729d9f15c41e44ecd8a3a0eb2765c4f51d523b266f7855a9d8f046c0bc4ec5867209241454ec383823afa75cceb91d831d4c3d584ba9d7f1aac1bc4ebd8dca1d4a75dc0bb05153ae635683789d6f02ec7354eb58d5a0de470583628b3f1f342cf4eb38c6a11ca758c7550fa11bae37986ea9d5f1bbc3a94ead81760954735c5810515397e2c5828a84f715e413d4e539d56390632c8e338f921e92718c225193538ae3a987ab1d0d38860e983849c1b011c02481ba9c0f068c3d846e781b2167437387d080cb00540324e038afe16b26fbcc8f09ee327a6f5c69f1b33121c75549538852316205fc0bf050d1fe62c082888e831d043d747f78cae13c432c4675806e19d2142c36d05091fd61b58e2a8fe713f471847f186da394a3f7c1c31c411fa61498e068fcf008c6fb44b78d4a12da3f1c35f1c1901b6186806c8def12ac37b414f8946053a3f0c6331c051b3e03e86ce8fb70d9472f47d586da39aa3e7ce7712a51eb614f8e328f430d7c72047298a7e1ca22d7c1ab0b5d1df60158dd8897313bc6f5437b86be0dea13cc36504f10d8e25084b885cf0d8c173427b86ca09ea13bc36504ed0b8e1b182e2866b0d8419a427d86ca09f23abc35f1b310dde1af83768793129c1e446f98eae1be23aac7570ea91d063ab87408e6b1d5c39a46e78eae1b9a0d1c7ad03451bd63d686f48e931eb43be46e58f5a1b92377c7ad0ddd1d1e3a487468e1f1d2438746dd8e921b7236bc7490dad1cb63a4872c801b1e8400647878f421e1a36dc7a10db51e463d087908f9b1f3c3e6477b8f9e1dea390c7cf0e411e5e3ed87968f931fa43f3479d8fd21e7239dc7e90e751c0e3f887028d9b1fc436647798fe21de239cc7f10e711cbe3f8872e82a31f240a847d38f921f4a3a2c7c90e891e163ea87848ee71f543b947278faa1c9a36cc7d50db11e0e3f187828e6f1f8c39b47258fc61c9226bc7e109ad1b163f086c48f171f843c5467f8fea19fa3dac7f90cfd1ece3f9867e8f63)) (q (ReplayFast.packedGroup 6 0x2ccc5da82111fa62b247f3c429155d2ed61b4836b06da081c10480171fcd0abe1b4836b06da0abc5da8b332026005c02582c709c2170c1048b7514822af41088ffca0272ccc1b5836d040e083c108850520262a7c5b881e1202f1c1c364852b202b165457f501386d20dac1b6820f09c20b1c083820704223f4c8038aaf201f10ac5365007805e401a599cfb706d60db45918b27152a2ccc017900f040e08440f282110a161c1c364852b0b2a2bda807c02f0096288c7fbc2311fed2ed65b68bb5165e3f4c1668ba308562a12157c2af16da28c655b8a31201e28ea808c08304bd403e55b802f163208a47fb500d89be141470b900b878a0e62518c02f1f6208445184de580ea02523cdc4bd080d0abe1b5836d055e1e6c3dd8acf16ea28a45b88fb10096084457f820f0b2a136426f84e103c21c2438387c50d9214a43028b710bca19146f285550a762baa6f2c36906da097c041826c959300bc518cac903c51ee67db836b06da081c1048fb1007e005426f8a2d14620efc1e287b88f773edc1b5836d0a0a142c107804b14591e6e1578fb7142e2a8c55d8fb10a16084454885950a561eec3e2879b1bce2a9a3cdd0031bca2a3a157cfb706d20dac1b6879b042208c41038209153e2a8c55d803f002a137c282802504be2a3c1568aa7077e0f143dc86c70eb238ba156c53b06d20dac03e83870eb2135c36282af055a250a3cdcfb70f362d647fe8aa2a00f3fec1c34ff7a00e078a3cdc35d1fee2a7c5068abb1fea1e6c55350058b2627127fac0250a16010c29c83870eb23fd43ad479b804a2834285804306ba400c547853b200a1ef437f852b0a5a16ec2dc85b70d4616443d8879b070e1d64363873f0735402626f820ea00f1c34802c75f1c5d3fde28580431f6e1a540dc835d00463ff45078b7103ca3fdc382870d0e0e2bac36386d50d92400c3dc805f0a560f94065858f07da10045b0500386d20db4800c551011e097a7ffc5950a553ff60178e2f1ff71d847fcc70f03c93fde28580430a76078c38287071feb1b1c26b86c90f720e6c2dd85b90b6e14ac29685710e7e1a8c3cd87b09fe7008c0f24ff194360e241b6836b09b2083c007838a9fbb13bc1178fdc9fdf0a8414c89169fd33fa44b34fed905a206414b88449fd7137c1df4fe9860a0c344d54fe789c20b1a7f0c4ef1fbb3c540f24fd9894e02d40d147918f221c327ebc5bb09ad3ee6006870c9f6f0dac1b68fb58a3a015c1074dd58a8a3842570c4f503ce37bc6ea4adf80ce2b6e00a80aa95af13ec5674a1b94362b6a56ac0771fb92b2e2ef8454951b0f346e943958a160e52538c1890241286e50d8a71151a13bc7538acb159f00bc0f38ac98e1a2b063af838694372b045708435085a2b2c56a8fb50e0a1b1c56d8ac909ba0e2c79d801314362b3c20e4ad388ba3842564cac11f722b82563c43d158b01341d64ac195822b5c2188acb158714041c44ac195b62b1c3108a8d15920dac1b3832704223e8c38286c70e1a1d7c5618a1b15a603d41658ac51fae3f9c56a85bb056a3edc215832b15be2b2c7f08ac09f6f3f647db4fe78b822b3c2f2844f091a10627ecca8d005638f2569ca8d0056140427e8acb1c7a2b7a561ca8d04223e8c38487c50c423eec56d8acb158613bc218842b15ae2b542e08fd90bca13f45698ade9fb32a3427786450cd23f62563c117158e04e450d8fbb159610ac56a8fd305a13f9625e844c9fc716c415a4fb5951a00ac0f384e709f62b2c73e8a1b151a3ed47d14fc7809a376a569cad31f8d3f861b4836d0a8e0e44008825e9fbf1ccc37781409fbb1c3436d80989fb71c2c3e985d49fb32b7c2ca8ad30aa93f5e07d80f915aa3f4c5624fd58d3601b27e9c36906d63f4608985cd058d3f3e2a2856c9db7024476d4ad38a762b4c5604fcd8f8a15527e5c6d901293f262748fc78b2a155a7e2c4bd09392b4e1b4836d0a6614e412f808f15a51b6636c87089f8713fc73e4acf886e10f45678fc18a16010c1cd4fbf8a1639527dec43d1cd13eee2808e7c9f7310d47dbc38915953ed61148ac29f6717047384fb186d60db47d7c04b040d3d8e2b98f629f5b0d8431687029f571cbc3a547b58eaa1ed27d4c4e10756105620a84489f4f1adc2d34f1d8b963c7232cc62d0cb13e9625e83fe9e9b006c7448f4c9f4700ac0ef4f978a02366a7cac6bd03b20fec2644f8f85160a347c6c25903f613927a7c6830d1e169a21dc5e9024e10ea6fec1630c8211c24c7c0b70172006a4c2cebd06f50cde0a5862d066d228e0ed8f4e8e7b075c05d873d1f2a0a2a39fc1270bd210e239ec1d71c3637f479580bb04923e347cb81e91e621cfc0538f051c920e0c1be8699062e26145038a091146263c39e896a930b27d47c78897130a258c39ec3511e063e2c398873c9f1f24042928f8e9f431c3c3804cc38552174416b473f83ae386c39f4c239a86308c1148cc29f23075c1be4f5d845a326a70dc3210d760e1239fce1b1f2237f41248091014e3c1444d8f5d039226240a583510e7d195e1a886568e7f1cfc7814e1b83ae386c1be4f9f9f3e3e8465282291a0d3e8611b823119153e7e5f68c0704562f5270dcf9f1f221a7c0e481d701763e5c0f4824906020c5c70d8fa103ae02ec7cb82811db9386e0e481251f161ccc3d586ef097605141f3805b1c353e867d0894306a2) (ReplayFast.packedGroup 6 0x1c2c36a874500be2c640e286c70e2e286c7db8b81055e28ec021830114220da41ae836b06ce03340678a6504c22bc45a9832f04960c8c45d88c7024a0e6a197c1c514220d7414a83750e522e3c2a28e17078a0e641cb84d10a1e1444093824f06620cbc703424b9422286c7db81b706d20dac348836d06ce1bc44a0832b165e3f4c483824b08922e8c362840d12951bc61b4835d06ce04941cd83571faa25e21cdc32b065e0b8c39886f086b728ec1148b1881332d1404c8211045a3ec451d4099968a00bc7db8b8106d21a1c348836703c61c3436a80991476010c09c805f150a0d6c31282cd165e2d4c58c8247019e0dc453288c704c21fba1adcb4506d60d9c12387ce813300bc0f1870b0e8a1c3436d8b4506d60db40258b19041e136426f84e101321ee42b6864516a60e6c1b8866906ae0d6c5d5817102e62a1453282cd04c22cbc3f7c32b15e11ee62b487b88f77032c7ad47b98bca0e6a04ccb19168a0da434a86870d220db41b386250bbe15b42d6879914ca2d4c131837104be26b44b9806f06a202623ccc0311bb50cb650d8ff100020ab43438691065a18143dc862509fa177c3f78a310fde0dac1b6802f03c6283438386c90f76016c3cc8505048e08223ddcfb706d60db43dd8a2d0a52012c2c7820f143b137c2b647ef842208bc1188fb114491ee650d8ff10f7218141b5836d055e0c8c10485050fde1e64118862114811e6601787988fdf0db450d836b0646082426c82af1fe22dd451485df046228c23dcc6050d0e0dac348836d0ba218941578323041214143dc8a2904623c547f947b9805e1ee43ccc1e30e0e1b2472a432d94363fc400082ad0fde2874196477b8ef61e6250ec00115921ee6017836906d60db41088231040e08247d88bb50f76005426f8a2304be16d450e81e70e0a1b1c26b853f0f710cb67f88a1b147e078450d8fb71fe22d6428587070d9214ac38386c914363edc7f88b590a160cb4296439b85b21f6c169432d8e1a1b5438286c714363edc5ac850b0ba2154c346868706da0d9c306860b16760abc51480230086017c1cc839b07da15c421b844f16c20cb425e8aff0542174c337892096671b242944a3f842208c47d88a289463286c7db8ff116b2142c2a9836b06da0784382870d0e0e1c5c36386d50d9214b4295858f0d4615b426f85450a8e083c5ae8aeb007e012c3948399145215cc1e38023065a017a3f7ca1b1fe2000451887ef0f7e1c3c0f04a3186d60d9c108822f04623ec41938a248fdf286c7f880011f6e1fbc5ac850b0a5628c45148023147d28c650d8ff100020ab45ba858f155619a45a581e10e161d145b48645055e2bfc59d837106b605c45184a3f94363fc400082ad03c21c3451f8117146128fe5ba858f155619a45b48a3f14ed2aae27e85e509c615b251fc6d5022e3edc5ac81ab03620db423b842716ca3f4c5a582d1031a05c41578a290086017c431829915fd28c67f88b7514ee0b3c59d8b4b1fe20d9c57f837113291fbe50d8ff1159200023edc36906d61d1e08382c68e3b049c7c186d79bae0502196c2991ec61c743ed4001855a3edc1b58367153e2adc5518a3100022d1c3b686d70e8e2ccc536832d1fea2af2196ca3f14da3edc551850b06da0d9c1088fbf0a5618343058a99055e0b2450b8a9515362a44012804300be166406782a1053210bc2e98aab06ae0d6c55984bd065a1fbc48d4b47855a2a7c5188b47166629b25a3c2ad153e28c455b80011f6e2a8c7eb8ab31fee2a645a38abd0c1a3efc10882391f62285a7fbcfb715462adc28582af142e010c1cd843708a13f5e7eb8fb715460dac1b38ff5859e2a6454d8ff5142e08e47df830d062225227facfb715460dac1b38fb104222a447df8371003b0c344a340019f6e2a8c55b850b0f6e1ef4363875f166629b400e8ab300023f5e2178abc88b3151470b4001859e2a6454d83871f6e2a8c34681b106d60db41b38001005200941cd8a47142e10dc0258a91041e0dc4270900d1cd22a9c23a8aaf08b2269200ec7bd0ebe2ccc536801d157a2d1e27e8b46803b10a45578109070e00740148a71148d2d1e1b5836d059e19a42f284e10412083c0258246966710ac21a8431155e2af455985c1158313f433485e4947f0dac1b387cf064e2a62518cfb715462adc1b5836d14620abc1918a17040e08245da8015002e137c2708a9506d20db412f8a8f0086142c71787590d8e0e641cd83c5086e0efc20e8aa7155e14fc7eb4a318c0a3edc5518ab70d2a1a1c1b5869106da2a6431284fd0bbe28c450b8fb1009608441078fbf09be1ef42b6875f0b5a0e1c00e802900ce03945234a31804a08e47df8ac10f7928360178a0d03c51bfe2e08e68855f08ec7d842ad855e3edc1568b5916da2a7c5b8850b0dfe28a41188023202e078a37fcfb716b2142c7d8823b04222bfc59d85950c1a07847898528855b0abc7db8b33055a2b3c55142ad94620ab455d802f0dfe28fc7d8823b04222d1c0f1860d141b1c1c3648fbe8dff00bc7fb42ad9462142c2da836906d60db45678ffd142e010c0128a0d0422081c104801509be097c547853b055a1bfc553876b20160efa506c025141a142c1ae8ff5154e400c547853b09ae1d6471e4ffd8ba21a5434386911f6208ec2d38a91153218942ca860d13ad2cce1578b33165e3f4c2148ba29667))) (q (q (ReplayFast.packedGroup 6 0x252039c0ff00e61b12529c455145a1adc34b4a4b892a056424e4a3b892a12740ac8474945b11542fa844c942308c47f945578a72164c2ab495584620792455c50b00860e6243ec0771b7d21ce2868f648e5b142c29647159e061a843a683768e271a2434186cd8bc619b2326c6011f0d192626d84d9079a0eac2dbc015077d0ed603b85391b7a0ed21a1c25b02be0d0a158c101056a0ac40f3455583e60a9c3938714881b084c0f1435d8d4e0b7e1bb83150c250ac607a870483e30ac438281e3099e132c159871303e10ac66dc80f5149509d600c825e84e71b343a5424f9d92078a0b5c4fb005e079a03cc2e1054a01e45a58a5304e62d5401784fb14ea05ac38487c5085610d45a78b570b82093c5748a2d0a66136c39682d0849f29d421a8b5708562d3c2e0827316aa00bc27d816b0e121f143828717000214ec2ad864505a218842f284db049e2d3451d872884e729d401784fb02d61c144bc8ae90e2e000457d82710e522d342a2824f885610c45a78ad316a105ae00081e304262bea03cc2e100f22b5c52a40fd80de097a03cc2e1054a2b5c53b802b1646283c00082d105ae15544398b7109ea079c382870b0e121c1c38b80f50f8a1b2403c8aeb145a136c2718aff0bca084c3028b6d0a1a103203cc745060203e4000835d065614ec0b582b50562093c129864d0c9216dc16f827104ea09cc03c87b1034606fc07e487392f213f4575832b15fe03e4000836906da084c1388fa311561c1419180f51fc617922aaca7700020da40d581b106da19142aa8b7112f219a45758b69031a0cac0b88a1110b915560158a0f09ea079c382870b0e121c5c07a87450f8a05ac5758a2d0a662bfc2aa87038b2a2db20b5c0f900020d74195853b049e094c15a835706b20ac42aa827504e601e42db85b90d5605ac16f8e0686ab14ec2ad415180160ad207ec32b0e8a0d540e386a106f61d4c3a581a30e0603f403c862b02a11cb62ad86450d9d1c6e27d802f070d1b3e31085e48b63184c1bd83158eaa1f7a170c2a5153e291c18a800d9532003453682cf157a00dc5ac400d95362a6454a81ab0362045c16b82e102ce063431085b10c8a2d1c43e8abb09e600b407c8001065614ec43985e509b2136c55b850d0e0216ec5578ad3154e01f461086cf0e360f14006803f008a0eac5514701856a1cb4380487d89fa1794439c5c108562aba2d8c0f910e62aec4bc84fd0cd22a3c2f2832b0b620d6415a80f50e8521ce43985330a762b7a439c4f3005a378a170c5d1005a2a6c54c842b155e170431082e1151e25e45168abb0a66136c27985e50c8a378a170c00106d20dac1b683670656046c42e886b10e621f413882e1128b1a9c30987df0eaa071c1bd47378eaa0dea18ac315148d1cae0848120862b251454a800105ba0c041b4836b06ce2a6c16882d3062a2abc08485c1083e1cac52d8a8e8e5700dc34681b1200629c4239431580020b742dd810105661cac39b8a9104360dc418a4945950a2a5400082dd06020da41b5836714820c444a08b2f12aa174c55e8945155e2a6c2118351156606244364b2f95762a543228a9b05a60cac4a28a8f155e2cbc2dd81010f8203d41594b59885210bc5578ab3021229c25a3ca8f145a136c27185e4965f13cc51685330ab5251655d868d0d0e06c408485c1083e2cbc559847320062a3c338836906d62a6c329832b12892cbe0c48a9b06d20dac1b3887112920d344a14adf945a2a3a542ca9512f22a3c00082dd06d20dac1b38a9b14b72a4419583711281292e0f884d30565290618082d0854b3f4c1528a9f155e290455e82cd201d29061528a9f1fa63f9a51fc36906da0d9c48b834f122128ee1388afa946336e40f942a581320a924a5c03115bd1f6e009801901550a96152894b150a1f6c4a58fd308562e8a50dc4bd01e11f6e4a58b6c854b252c00082cd0fb6138c26e82c91436295459d8037042a078438287090e2e1c9c5168aeb1696000415280cb15fe09c41b882a2854b2bfc5168aeb16960004343827106e2099439482a516ba163c6ea80850ada33740554a1b94ca041c1668fd314350a9613882a4945b0da41b69010943700dc50d8037085210bc5388b9e94372ea42118a711761252e0008219200e252a4aec0311f8d252e000821903c2295438287090e0e1c5c6dc87270d9225745148a1b16e24054000850d043207a434a868706ce14a44a58b7505962d2c59d85a715fe08fc1b888d6943700c44bc8aeb14362bfc000850d043209c40f982a7007e288e0658066943725e457580010a1a08642c78aff0b3209c45b081f30e5203940228b5d16b20f34200495d8e0a36e452a80010a1a086402081f312ba2dc44bc8aeb142309c457f497986d20db42a3901092bb000410c850d00b61c1c364895d202a14a24aec00103d20dac1b3894b16ea0b2c1218e771675252e7e98b650c1a2cec16488bb885a29da3f7c4e1041d1ee60f0878f9bde155a378c50b0b2614aa288c5990a55143e525900314b510362ca85288737142c295435b80963d6a198c78f07690cbe2e0841c865b194c57042af86d20db406642ad860a0c444ae424b89c6097a066c26d04c6151c12f40019fe2000404cc09909de13b454f409996da13ec55b40019fe2286c7db82ad00020cb45b68b81005e02641578a3b00860d6c0f187050e1a) (ReplayFast.packedGroup 6 0x438e040807f0375438602883aaa1bf39b41074f3d834a3cf286ec1ad05f5436e00c81209f5307647a28ff9016e3ea285dd0a905ad3ea62bf86950d261a3c73d8db51f5242ea86bc30d21ad430e0d390c2a1b30c4486450d78d3606fc08d90d58ba6431a869c4a71f59434615f901ea19f176c2e744118822173a85bc1c106a61e8418a90b6a19b1384271858c82f306fc0bc8376a19704cc22850c98236071c1a984890f4205e63a787530dda1bd40bc50c7824a17ac36b4f37857e3cda097c2fb05f204bc10550c5836a03ca861c1b501e143065088f151f8142fe08d86d6a17b055c15b834682f305e40a050bb931e06ea369c0230da628422c1c5870b0542e615f8346a16f1a6c2e98612a16b3a6c09f50b38d2a1a4c6e08120a163124c33850af82ae399a094c7d9025217447c150ad806e0482855c2bb05f11dfe342868f06461dfa854c5cd09c9429e18f837ea14b0aec17d4ff5806201a23bfc5d90c4904a62f781290d161a3c3cb873108721dfc20482a90b9d08ce7fa82331f3d423e84785a8a14703240dd4c4f83d6313a850c475213f06b4224509d8392049474e46fb8e761bea84dc1e9047d0cd631683349c6738cc32c4f6581e602e47b250998456084c5f45097a12e32ec1098ce09d3f3b5c74f50978456087c6415095846e08741148c84a127012c033509189223b4236bc6d70c25423e2bf83fe9d3b3a7425a508d856e3782845c13305fd196e719865aa11304a421c409b824a1bb43ec8145046e026a843cef51ee9421609281271181420e0fb823ea10301341ef507f856e0b5a83ec6e301ad409e0ad9027068d41ee0e884ae8f271e4c0a25079890e0d4c3ab507783ee41d618c823ea0e732d41148c16a0e30adc8388e66a0df41bc11b822b17b541c60d682fe85cb0494172506f997608a460d506d8d4a3e760e48f9ca0d71aa425d5069891a11ca833c11705520b5a832c3e92049418e18f9022a0c3142c7f0505f8086398c1cd46158bd60c3430a505d821e06ea6ebcdd702891c9613782a70e4a1c1c0f0505b8a260e7282cc16302b6107a82bc0231422010c3695055828a375c309505381aa20fa828c13305f9413e01781e2946328c4382504d802e019a677c42919dd40de23988309f9b3f343844ab38a262aca6f2c1c106a61e826efc0eb206e03ba36ccf7f083d066601381991bc91b36013809703331b640f141959bbe0eda0a3c68b0d0a1b320a1c147032a050a0bcc19902f1412e0a5862d1c0d412681d80570b163f5a24cc4750931411e4ca90458622271a821c15b1b59410611a821b19093bbe35381c71ddd40fe01a8066a07b0124224503b80ae082a81ccbd1043e2f72817c053205d3eae35381c71f5540de0ec83fc9c0f17ac0928e06a06b012c02482fea0671a9477cc1c909751c660928ef883e71c640f950318b161002817c2ef041940b61e880570755405e00890169f573e2c7d58376a05711040dd502980422f62813c10b037540960e790249c1706d407547579d0e382c3ab50258d5a3b043ab4e639cc6017a811c1d70709026e2f58614812f026c0018096a0430b240c5501f82ae0d1a80ec347021636b280dc0bb050d4066140858ca02f00540335015834a06bc07546d1804a01046f886d100bd404e0e8818aa01f0f3c70b500d809a0eaa56fcadf070d378e29c8de2a01712f424c5007853214aa7ffc017058d1ee627a87b8856316ec1584f8f9ca23e3a7b5c68b1ed51b9e14c86e69bc713cc6f146f1804e1bc255ec4e9157928362768a0c9dc3072c7704ffd804e078a7ecc02b03c52ba61b48ae88aaf13a42ab4fc786ca3f62723c2a11c8d12de25084b69edf1a940364f39825e3f1a439c22510e510562fc8414866f0d4419b4f0983aa3dba6d8c1d51e711fa60e18f0886170c2c2f587e88eaf1ab43ab44ab895636c27fcc1a5035e03c27fbc4ed1c5d3fd67cf8227046a2f727f9c0750a7609427f8c45d07813f9e0268dc48707074c1c142e58bd60b927acc08300fe0a2a1e5c3631eb20f2a238c15908e13f8e02a83a89f53005c0968fa89faf14541d54fd580a206ea7e3c1fd05f93d7611982391eb93efe18d832304113ede00082170426287a257c4af017a06ea7d8c1c702813e8e28e8e1c9f0f1544047849107813d962d682410afa083a2c1c58309c91f8e35687e29ea3170c2f24465811a11941e04f4989563d427a2c1d907f603c278bce87053a1ebc3aa8e089c6f3fe43df47298efa38dc3944f158ed61c32159c0f905653c0e11781e28da336e43684ecd84e21ca2288c4ef0456144273bc7b71cab1b1c6fd47e780821f9a715c09104cd12e601384b887330f1c1cc4df18a1a010411281f29bd3073c3568e2b06f5376e7a483868df31be41e44dbf806608ec6dec04b00d1308601d8390976b13bc6f44399808a144c1cc4ba3895212b42264b81895a12bc5a34b6189c610825acc2fb05fa0aec0ff84e496ab02d478b4b519b3603aa2cfc37b0b3e1d425a6c10908352d1e02683a88cb71a7c32d4b2f8c82058c1a445b98b7218b415a488d80ae3b32444c88d11112ba63588df095bf3d142954abd846e3ffa559c04503e52abe5428388954717f42724a958a8a0efa547c55107811bc627486f11e26078a542c03909fe09b253ac32308a929c611b8c9e94db0344077883a94b712f41fe40ff80ee)) (q (ReplayFast.packedGroup 6 0x441a0a6c685214e05343158881052a218a315c977100605361c189b908aa249c0a687e50ffa1e8434d81bf0afe15ec2b7826d04c61684315825f0022006441c86fb06ca02c44d084a712e6412c4a446fb84da168431581bf0afe243c48c8907102e0d840a584a70166049437d47a1837e0c4414a83530f421d2c39c87e5102f09b413185a1049218ac78089108ffb26b414a89348fcb159c136414d924e11544dc838312ee310c1f391331ada1a6c0a687fd0afe1a2c13682630aa609246e9862b105243dc3f247fd92ee0e0c4dc892718860f9c8998d6d029a06fc18887a10e961ce413182491e0220ac4dc8c4307ce44cc22a862b8afa15ec345868509ca3cdc15f8347034a126c264414d8d3606fc2bf857d0af61a2c2b787fd06a63e0c40b882f104613941b280b5094e3cdc0a688310c56381a6b6c9771091310e4dc838312ee21247f7857f04da098c2d08d6f188632a46e98027097244dc6b64fef86a620b27c1c31921b9249e4938fee9baf049c6eb8f829f3b005480b90fe9deb1a5434586930d0a0c64891913d1cda41d2763c4dd1eed36662448ec68fff1a6c6cc47e59e021ce43f2865908ee120481b47fd8ffa1ffc1a88828925b04941868ef4909f176c16b4815909e2052426c68b0d0a176c3378f37092d0e0e896857f12ee3e741c181d5125a428c7ce884d070524b67ce912d070607542be89770d2a1a4c496884d83aa2132851c5a11dfe06048a290cb2145451634a869303fa38341204f39891e3b42496c5a11dfe060474982411c1a209a426c0a101523ce21c1c977125a1a147ce8383109a210a872c0310155428e34a869321ca428a0a6c831029a1ffa3fec34f06a61ff28a1c017104d45062248450a27f176c7698583080144b68968f9d0d0a0e0c41b512d9f3a25dc34283831fd93bd67d58ef51ddd3ce679c83190d2a1a4c132910702ae442400d8e0d048243cc7494839863241d40ff84e5057620e283ec1c7037e1ffa49ec9bb052a24f27cec9771336252c87f4f778a8215b2496c685214e26e42bf907d125a3e740e6912d0d4a024425d87a90dc63ddc02d82469eef073406b8f77016602c41888918925b0fac496829513413e76896907d063244fc7ce8948a27f0a547ce890a9eef07347bb507d92ee20ea41cc12105a1208641088389eef1a9425d8f770f52067c83e49b993721a14853513d8a8244e62b584e49e731a3c79c9087848e08fc02590de937320dc4dc49298f921952427c9290542213a7cec6a5210e3e72885d12100353a4e34a869322163a4c1075093847e00c4849512d9fde1a148538926a1fb1a2c87e8569028e39ea4a8c113083d19ae246866a925324a44a84fa99f52099286ec68b0d1e416e15b90dd068d26ee4dd829912413fbe4bb8846937325dc7f6499d87de26a249dc04520b5209e0188066902b208c40a882692530a64483492792520a544ce491f8d2a1a2c34986850d1e099433685db0b0624362a58dd0909f0a544864815852e2052425c3a100b120864108297109d20de7f789269037206c41b82a12259206e40d884a909b266414a8924906f26cc14a8938903f20dc40f89b9052a24ea40fc81f123d20de41b884ca25b0a6448d481b90360a5c4194837903e20da7d4c08301552b6e2cc8f6e9337003c56d4927924e0a544cd4977a27244b44bb80a700c6114422a83fb22663ea289dc11d03150b0e1618daca27344b422a845112ee3e5403183fb22660764030857f1fae15ec89d8569093644e47d4513b87f616a289cc6950d26037470b90a108823a52850c68b0d1e428289bc0771f9544d605a827ca267159c2d4497584da027c07180dd12e944c607285a88aab01142aa512780c6018434582630c5e37e48958346a24b076434a86930d0a039406e912709921fdc3349124a25f098c7fc912b1ccd38ce2438e32a043055c8108346a25b1a1483190f4a257096c15e8daca25313f42b651278a821a5434980e301ba15b427e87f7224b370489082d6a247176c15d82d2a2431a54349810b20b942c63458685216109ce05a82728c5f1a54349910721ee18ba821c15f2085407612d901ca23f076405e83f701e144763558376a2330bec11d82fea1ef022c88350278b1a145c11f497592ea36b24dbc6a706ed25d634a868b0d26099481391069107220c4ba8351136d3d967b2887511393d9683c898b869a262a7afcf5f13f925de342911912ee091c22a81d906323d924bbc97722323cf486285410d2a43dc257911b83b2115288cc9770a82168488bd0f7222b0fdc22a42e3824a0b8a43ac34f10e9444e05e83dea2231a9435389b2a21f02e402c510d8a162af26fac0231be9442e02990dea2131a2c1328f93220d3ce679c8f98a20f152c12f51018d161a1488081470cda44162ed8582a207074405380eaa1f314541d34e0b834e382a878c4d921e125de22a81d921f203cc05c90fe910b26ec442835112ed43e687c845507ee440687b854b04c943fe12082470632437a87ad0f5132943f62ed8cde8feb3ce43fa50c5834e431287cd0f90b5143ee0df8882a1f30fec22a50f7a1e6163287ac9c5052e248a879c517048143c626d858ca1df11d424d50ed890227b27cdc6950d261a3c02c8f9b089143ae345868514b619ba86fc6950d161a4c34290dea1d315241df50e7817a0ff2872c6950d26) (ReplayFast.packedGroup 6 0x9541a4491b92360a3c14e893891fb3b044bb47d191fa235239bceb112d91b4e13986d304d916762ce86ab038e1cdc3e8484d856e39fa369c56b04e61a54349868f01de4054705826307fa12bc2c58587079e074422a85df0da6213473046d38d161a142ef866f0a82097c00886d29f3b145c80c4bc585960bfa5ddcbc504462eea0bcc11b02f13e6e5fd823119393cde28a83d10b193a760e48e9c87d30fa44e24eb19d621672779cef302d5307e2178423183d3cbe13980ee9deb075c1c046d184e21b42760d095213240e25eecbdd064d321627b8cc4980f23cc18888d2923f145c1328281123d2fa616c8bdd85d20b5a5e8cc8517ca2f745e8822317a92f965f2822f042a2fa25f2cbe5180d32167608239044208b46424ec19d7e32041128ca49d7f08c410b8cda9d73145c1054be584322f926fbc50d04323f825e7cdf709f213ec69346d1844a1b425e6ceb917962f342148bce9d733ae421a842b183d3ae660c842d182538c62158cbe9a5f164c5fd4cdf806e1caa4bbccdf17f225dc5e94cdf99be38c463f4cdf8462085c6694be397f208bc5e949b39cea10b421a8d1e92ef08c410c8be28b3732c4624842d197109ce2cd82730b520fec3458acb19bd166e139868b0d0a19b42ef845504e6166c34586851e5d166e13987e50b36027c1398147218a3cf434a868b0d261a1448f91091cda443c3fb459b84e614540a387e5123d09ce2b4827288c334ac1e38d2e84e71504139859b01be039c1fe900f07a2029c230491b93660a4c48d48fd91fa0a5c45944618d161a142308ebe911326544e1897b0eae0d3444447e991a22154464834d1d81166e8628f3d04e6150449e868b0d0a15ac13080a5013e029c72e859b03521fa454a89771d7e150434a868b0d261a1475c86d3003639b402c49778a2a412479b47e9927a09cc052809f014e098479e8e5d0b3606a4862868b0d0a3bd41ef8ebf0b0e162c2b5854115a6160c3f489770576082402c4f8382420b5a77ac5870ad61504345868507aa1b4c75fcacb0cdd1b4e33484971d7211d409090ba8b37431479e85410aa63cac49e80cb0d2a1a2c34986850ade03cc25780b901762a547eb858d003639b475c866f0bbe43d43698995138625ec46e8889069a166a75cc669092e11d4084811305ad09ce2a0868503b209cc2f186690bb6177c264826101be0fdc7c18e51013e02942a086950d161a4c342858d1cda3afc228427383b23cac34a868b0d0a19bc24684931dea12f42258f3d218a38642578261069243d41394be7915e234414b88e684e7221c4ca897b069a09ca369cbf5192a34cc5f38eb90da53bd634586850cde12f477a4f838a2a40b479bd01b0b193bd634586850cde12340ec86950d1e3cf48628e1901e612bc86680b91fae1fdc8a0810912a20b5a776c68b0d0a19b40a38ec38bb639ea641c30f13292f9e6418be69d83234447388df20ca23922cdc887138a271c4ca81c10a4a166a75fcdb51f3533863108454989f255c62789229907338411282311905338665d821719c13ae60218041199d3a562e689509d2700ac5e54e6589ea078a4bac4f3196d25560128ff71de6255249ed0fd127a1f944ba4e078bc6140a4bac9751c0d118634a86930d1e113424b846120564282139c1c706be27144bd8923110e27044df89bd1d7e052c251812704e525d649e897498db071c6364e07927a4402230c1ad089a125c230844898eb26ac44089a912921a8c08d81bf061a431a636c1c921f5310e34a869302663a5432645558622155236cc6950d261b625accc75085231b24bbc68b0d1e433a4b6c6ab06f525ae27d8ac8927b24f44b582630b12095c2c0858b0176377c03180610fd125ae49e8589014a25aa2cec6ab0b3925ae04f8261203607e43f4493d8ad224f24a9c95318bd24f649e896a827f071c09f496b92d6029c77a826303a225b43458b5900c2437c11f90210c5636a4249845492d724f44b6868520c625dc5ac805b18860ff477a899512d6421a6b6cec11c11310e4b68b5901ca098c074806300c2016c4bb83e70d0a418c2a085530d1615bc1fb858d204e449c6fc8301024640744ca8c43113627e47328ec298871a9c0e38eec96b3150488b496d8a8225b472c80a7016e03bc131912f04bd25b64b683230bbe26ee77889b985b20b4c4c8c107024125b64c889b908a90fa61f489bc92d70c042b5896b1c121d3c376896c92d7071c4b586ab06f61d3c4e386ed0e6225642c1812505ca176c833813c92d7281c4b59111024a3bb24dcc06103b2449413190c3225e18ba4c8d0ff04823cf487981fd22363a4a4b6c957024a3e1249ec6850d1e0c8c33c49278a2e139248cc1cf0d5a3ae2483c6850d1e19e62ef86248b371aac2cd8eb11d7d0ce633c8338914b0c645ac40ed834e06d40764879914a0d3c1a98878914b26441a688a4907309547b6483184aa0afc73f482f8122098a414d121058d208e16382d6902f095413247fd8b121f942ed913c8fd31a2c347801b227a176c16082d70212173a3f2c68b0d0a19b40a385db1ca11d063f487411e011556182896c8a27144c2aa47a1a1e23dda37dc549079e0eea315c6950d26152c12f90f7010e06ea1c1c93d054226ea0a6c14d13721bec2b3838312ee39ec34590d10c551bee1c1826c829b0e0c0a689b90ad209b2315c2631f3a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c7ec8abe8f0f0acc5a490d102722a2a159c2b321b90ec625384a30a720ec2159cbb70566290c3c4870f14222afa159cbb721ba1e0436390b50f0e1ef407a90b316ee00d48688a8b072a2e1c1c88bb90b2613a4159852b042201a2159c4d30a1a2b8c11d8daf1c5a0b6c1598b38872b129c2528394a1bb2edc25084a721b9438603b83b2a1bb0fc42cc8b20a1a342cc7538b76a19f042400d50cd8d8e3f02865c3110dad42ee0218396a16b129c252803f009a0e5c5c350b396422edc55f859920d142963c28708a0d3129c25090688d6b1ad41bf43b78a720eda206c4fb0819428e3b690a18e1e284284cc6a906c50fae41d89c307d626f284bc48d11453b962b08ee4a12b16047ce4a8f811e2a3a843c057210d42462fa86249b3f367c10750878a3a0eaa2e2c5c90b8a1a5a83ec5f90d2e17242244cb1884a32c2838c42f197b10a465e50698e361d741f850679076017446e475d8f0a1d722dec5bf0b7a1a5a832c23b00d53846708863f0aa20d226f9c11d023e3a2213dc0b504f5203e75b86bd07f637cc40750638ad216a2828c5f30be21392825c56322713a3635b8e8d0be2175c31249858396261406d5049854225b281ec3f50afe1e5e35e85ac8e7f049c2f486a706f61d3c37687970fb23ec439f842d0c253abe35d902299973abc4b648d786420dfa45ac5691d21105e20b8474901f02ec7a24805900a22d4407829511ad301e6038ccb045e088c63f4fed8a321a5a41bc8371fd9201681e82a1052e201281ec8ad0532201a81dc88d051a162c87c4d95884610bc6ca503980363a24025828c99b7084c1138cda86f3072c1bc46e18fb21b8281bc98501b140b634782fca057170420c4c4b9896362275ec1cb01ae3af41bb502789c24382630c9511a42350421a8c60a03b10c468f501985b20b442e182c6980f341c6038c8a9a7734ec691842b18c5403e6908d39085631827f7c1a9035e029c809913b023e263a7dcc68b0d02169a6b6c5df0ce5073e0e78d6c9f3b1adc2d64217842e01047dc81de9e6f08a44c84f2f8a723f22428c34f10a105ce5259013093905be0b7817318ad3bd627f856c989b023c8008f930035229e42988db06a2231a441c34f114d21e643c888292370a0462647d192361f42774c9d513320d4c4454ed98a963e7266fc18919bd25d62a989749d87071483e4ec18d464442758c63520d13a5e35a90a69cff17ec85242e5861a0b9273ac5791dd1264627a8ffc927b18ec86849078c6a424237cc60120a1105628e903a84d71524807412d825a10520a3c4a70df103b60a3868b0d0a241c4c88455097a19c40a3890701da1154228899107ee03942a085690ad639f487581470d1e098c7ce9051127a051c77a89070f9e1ff4486826a9323051c483893d01da18bc34586850d1e264433686710bb62b2c2468451083e38c403480a504d938c6026903c932303b40a3868513221152665ccd3042a326a627c5172091264648f8ed30cd2313c1698033132131f61e88fd6989f19a416c4c0784323322189cc0706260c3c4d5491f83b213223f2c1c9216909ae6838c8b1992313c67d4147828e09ac2f18ec28c5f004c00b806884d71a2c342866d0ad2051e34586850c5e19b416585df028e3cac076893d0d1e3de4193903500d2247c05290710fca441c1354a1b9436215a627c21912d5286e465834d11a51fa684b8cca8d2701347eb462f8a8224f4342868f0d2618bc2ef866915960b2c22881d909920fdc7958263064e3e74845462f9e5603b450d868b0d0a19bc25e81d91f861fa43498c7d0636112c0ec893d01da31347fc862f1cce23741648e73189d31f649e80ed189a1a3c19390710c5d286e49e87e91e562434180868b0d0a19bc23b8f2b04e51fa605d868b0d0a19bc34987e903b2286a444c03321651fa62c5873d0d161a143378477127a1a4c1808a5b1db2098c139828104aa1fa4444909698cf14541ea900c989b012c75c462fa18618bc1314c4b9b2a10ac63e4be79c8a3ae24d9c9b31c6231324d9c429086a312a4a9c9b312a639d25e2cbe71a2525464a88c67085e31624a8c4330862349a349c0ed127a1a5434986850d1e00c406e80e301ca01a400a80171c1a012c5e284c91da612341c590b30cd2059416b826120e20afc4a88e971b17313c46e4ccb992a34cc10c8cd097cf323410c8cca978b03b449e803100d2012c79583010d161a1456582610cde3a5c23b8273121b2f9c4ca87c3851e248a139c9951bd2270a076c27301da09b436cc5a101dd1b4e3c187c30ab103b607682730da607647308d8b120e43343478451121a42c42498ed31b6236a46d285410db23cdc224490d81da09cc36981d91cc2362c866890d17a203b449e82730da607647308d8b120e3cac34790cd121a114482887cf0d161a142b788571e5e0f9c25e86710aa62f9c5e2490d8a2e44f44864bc591a2239c0e0873681db09cc36981d91cc2362c86690f11e5624f43458685178a19b433885df097a09ac2a580ec9b1707641fb8d8a978b150413986d303b23984795893d0d2a1a2c34986850d1e16347368f2f21d6177c228832702662f12730c0bb01d5243634586850cda176c0a3893d0fca3ae44bb80531219249e838825e81db1a3c0768927178b2f1419349778a2e0822486c6950d261a1434782fd0b06145c486826a9273) (ReplayFast.packedGroup 6 0x19dc1eb4611894a27a4308889293cb0f54002861d097e115236bc4a3094a0c444d84611934643644f545bf8b7e170423845b382c6116e320834687ab0f5455443d786a6116a1eac5b307aa06a400285d10cf606740cb867707ce1b5c3b38f090896132424683d707ba110c7008a6a87af0f5c22e864d1392255c44390d7138d0c561bd83150c211b5e25086d70896270a36bc3d5000a0f640d481af0ba219f40cb81a10cee0f9c3b38f091d62271c44389c90236436436b899506020e121eac3d50ecd1e2647f88c3061a41521eac00514ba16cc1f38f090ba219ec0ce81970cee0f541ef843d056629aa1eac00514ba1e242d983e71e12174433d819d032e19dc1ea83e313ca29aa22dc48908b529ae4e4888712f612241a8845b88b636621eac0050ba219f40cb81a10cee0f9c1ea89c9110e046c86c86d7132a0c3445181db1886255a52ec789000a16cc22583e71e12174433e8197034219dc84b9047217e221a507c11b2195279622183d51c011e2622589c68f0f128c4f7478582ba006a3c1cefb06ed1e0679a83768ee339f40774005800a1d9a369c58307b90ace0b18ee680df06bc1ef4005955201bc3b880050566128c369848d13811dce31c84748ee3112c15989c70ba6272231cc6390c7a13923b3c4a113851d6e05e83e28da72eb4217843316de37fc54345b3894627022d2c44507ae06ea273c0bd1cb10fce00890da87e3128c25089ec876710f422e8ff109c61062002c3b309ce0fc4159800507e6128c25285a514ae1b4c5af8bb70f021e2c3ad8b670b66103c545842d01ee42b453c475b887a1dc2369c3b10ec61f042ab45a587660acc00283f30f122a82273c5a50da600140378e7d09ce28e2369c005056601bc3698bb908660e3c01d8a6e8da701bc15984331cfa0e3c01d8a148b4b0acc00283f316d60acc002864f0b26129c25086d287e30acc00283f30b26129c25083f10b4a2d6a1f8c0050b2601bc25384a11cfa0fc43c086c7072a28bc5dc8aa48b4b0e543b3878507e1139e5dc8ab487e7164c2a984eb07ce2edc54287810f061b1c3ad8395086a38f4717842f085200a457184e7085210bc71784a107e61dcc5d085a514691dce21e8b910ee3128c252845d13c90fce214878716f5001600283b380de0e22002c2b309d6128c252800507660fcc014875d08520e1c5ca8ba70eb210bc3638baf072a11745c2843d13c90fce00283b3056610a45358ba7085e2ebc21a8cdf15110ece15983b307e615143b8802f0052129c2508a93149216641f887830eb62e442148ad315611dc615984eb094e128421483870eb21d6c3638783072a0fc42cc84a5160a1dcc58943b389d6129c2508a0f04c20ecc1c387590eb61d8c3c183b907e2166457243b3894e128c2508003005e0ecc54987710b321e0c1f84a0f89d61d7425384a314ba0e1c7178435000610a41d98a610ee2283c3b2839494bb129c250875b0f060fc42cc8a4e8ebb00a43be876f070d0fce2758af314ba00a41f9875d070d2bce2178af287e70fcc5844af3812210a421a84e695c72984507caf314b2284c2708ac689cf29745c68b8b19be29f21f9c4a70942166406983f28773129c251807d0a7e0ee2002caa1000a28ac5088aa10462008c15984a50e0a1b1c1ca8b5b09ce2d9c3b9c43d137d139e38686d50e0a1e2c25184a50b66103c0048b8700bd0016550800516ce283c3b94005856613ac25184a50b6610b453c84e716b60e543b687690e1e1b2c207800502023c0c59282c91679139e02682b30b66128c25283e70066019c273840f01ee2b8a273c0cb094e12843c6878309cd2b8e019804d00ce3f9c10880050036263c7be8b4915c53df604e81d101e1283e0268a0f158e10f42708b47083210740ae8013021a019c22681d9095d2ee62c984a709422ee41f84a85894e12841d883f10f061dc2037ca8500dd38b600b8120950b2a141c54789894e12842c983f10f12319e3878ea8970f035458044e7970e0fca037c06f1542139c5b784a709422c042cc822b07e242940f045a59386271463384bf0b491b4e36983f0977342843c44b878b322c023b9cb5b0a160e5436387b70a222c02037c2b300de1dcc5c34bb7894e12842c983f0970f2e443ac86c7072a2e1a5c8c71b085e2ad25c3cb87154a41a42cc8b04970f2b3c8389069085216645894acf887a2aa625289be8ee701bc15984dd09ce2b3c3b9802908520e1c3ac86c70ec60e543be8ab1154a2aa422e843d08311dce1598429056601bc5678a4909ba136c27384a709462ac45698aa9170e2a941ca87670d8e1dcc3ac83b300060e1a5c3cfbd086a29ba5bbc7db02412b3e2738ace8efb129c25190e080df0acc037877c95e729845228fbd14b11df651e8b7709ce10a45d284dd0efa39c421a8a868efb129c251845d172238bc3ac876307620ecc5d9807700fa299c1308af280df0acc55c871b0eb21b1c3b0870f094e12943be8a8700de00fc0268397170501be2148ba50e361d643b1806f16ef10bc5d6406f89ba129c2518033021239c400d845d00de0ecc5c84b498f220792571c4a3094a103c07b80fb1efa29e255fc0e3095d2a2e0c4842d14f1290e042801a8f0f10bc21a8b7f19be29ea159c2b316922edc3c3823516411e1e8598b770f0e290c01a90d11516129c25083911772164c27483f10f12)) (q (ReplayFast.packedGroup 6 0x277e469829511611fee83c87fa93bb136450e49cf8b1e265c150880a932739442728547051522162a085471d75220e2f0850290f72214441887b06a6264a441c34d110526c67aa90e91361273614e829b1089265e416899711a51de63bc8e74939706a4342828a9363374c14445dd8b82107a2ebc5d70bba13924d2c1d901e120d67aa8dd2903b1adc0ce47ad8f5a20d440e4997853e26a248ec29b051e206241ac291051e20d240ec81d053624724c6cf5105a125f60168386856b16d415a494d89da143456f47938a3a1e4c6d74913921e320410f8ca4921f08ac66d49058b02053245dc26d01060992451c6830d1e16b23c9ce7f09c91dee33491288877049c3c9843a8ae302ec1464439955e0e2a1e4c5e9024e0fb42b880b307921dec21c48a18c02422a44fc45d1d2921b62a68463078121a61e69086877b2a3c72f83bc8c9319241e6838d001e00447f583aa90cf428c455486588ba107a42fc1f70519217618282970e6d05ee0a5835102f51fb611890568fbf3e5c0c547bb9d4600223cecba30b7912b62568f1e8f2b3c74163478789ba15b23c2c033219d1cfe0008a17043a2a42381c5fb0daf0aec17f467d8d7e0dfa33dc63b217119de0eb8e1a8cb71afc811461192ee16b22d8ce950c99050e0a18371838e3c92181c54507810aae0e3873e849b0a3c18142178d1211220f8c4ed190907be1b686bd0b021a5a095c36b025641740efc5f705f505b6796818a812739ec2d3400982da0a945918aff012616c4575800916e20da434a868706da2db42d3859512260cac5a5416d812600247154093953e2bfc0498a5502da0db41b4900116ba00245b885390e0605420b6caff0002084c54f415189ea1e3c4c8409380122dc41b6836920022d7429c809116962a7c03c809315fe0004109800916e213d40f087090f8a0da41b387b90ab60a5c3298b69031222041a8897281272bfc0008a9f04262d2c0048b7109ea078438487c506da0da48008b5d0a7228fc2ad400996962bfc1b4836d001216c42a3826104be29540a88a9f004e000410981df0e0a1c3436d81ef164605b4049816707e5024e54f802706da0da42d8900116ba01dc04980cb019e405c51441ed8a1a14aa0b6c36d06d216c48008b5d00ee00040d5836b06ce29dc671816d01f2024c362829503da21b20f7c36906d63f4416582c916ca22ec5ba415186d20db457f80090b62151c12f801904c229541b5901915fe000454f8213004e077c38686db06d20db42d8900116ba01dc04a8aff06d20db42d8854704be005406580cf1eb628a2004caff00022a7c1098b4b03d20da41b6836702a22bac800854704c22d7412f8a5500ee005401381ef00122cec1b8890f115a077c30887bb047907be013800104260da40d5836d06ce29dc671816d03be217c42e834f0c2221a4150856910cd002652a802715fe000410982c91646085c0ef81f10e0a00246dc81ee842f29540138aff0002084c0ef87051b7203d410b824d059e16d45ba42178002084c01381df0556085c51486110196405a308c7090e4e1c3436d82a3069a024a126c001056a00246e18b6c82a32bfc0008a9f04260da41b5836d0492098c04882a500f22c8c195890505ba2cec1678b7509f216d40f087050e2e03d40a8824c8b6300041388aea86070c0c0f58cc882df05bc61381711865169603a86c48b2f1a7c32d41f380ea07ca266c15d022907ce2cb84cd099607cc128459783c612bc38284d10e2e0942263c4ef04622844789872c895f28c40f1449f882a031c84343d782b20754247818c862b1e743ca42df86da162434b41a183a2029c0c7419d9cf616b2002c4a7000a0b7c25189ca832f3fbc72c4005833a0f5c18a82df000a0f9c0cb8ed31e1205642df868108e6179426d8e171b61065e0ce83d707ce0c5445182df000a174433e84a7032e068433b88911342283c4f043d7862a0b7c25384a5089627720cec315094e0b7c2478891062a12340ce8e490629067616f80050ba219ec253819d032e19dc4d083d713c50fc60b0878487ab00c45214315894e12844ef82df93ca0f5436086b3000a174433d819d032e19dc18a800507aa1a0434382df0d721af436084bf098e0f9c3f68aa90ba219f424f81970cee056423885a508823da42578837138e265482385b0862b221c4ca83d713910b7e1ea83f10d820b7c30884a30622265a16fc3f107aa1af425189cd07aa1b0435986110c0a0b7c00285d10cfa128c33b86130bca1f7c27e8755132e065c33b831506f616645d94315800a174433e81970cee164c2cb83148c2318441ea80050946128430e8a048c230f5435c878685bf0f54251861113ca1ae44f789e5000a17441ea85c30c221ae435986c105be128c36b83011bc20c44186894c8daf0f544f286b3000a184436086bd0946269425189cf0cfa19dc2e886130fbe1d540cb89b706f6128c85b834f0dae24f472788a104aa0a5c43246d7894625f216fc67d0946065c33b84a5140626c4500889f0dae0b7a44fc4a3094a0d4c1a7889f1b462632308c61113cb0f54002861d08a918461ea8681000a17044f284710d721af435986c1110e001430885c313d2378418089c914ba43244d54a5d800a174433e8197034219dc85f49e9800a17440cb867718ea27a44fe896902360c4486349e9800a174433d819d032e) (ReplayFast.packedGroup 6 0x2d6463d4bfd811606ea159cc9f1a8a08c45fe416382c60d241a38dd321520aca77dcca507552e8e27a81e080ab2e8c02a440b9746102a2decba30b792e1e5d18b8693c72e8c4f149df9746277a45bcba3116d24765d1891c8f2b2e8c3ca42df97460b7a095cba302553bbe5d1907c9dcf2e8c87145c5974617126cfcba31b3d2ba65d18ae894a72e8c5294ebf97463c72758cba31ee13a0e5d18f7e9cdb2e8c79f4e0d97463832142cba305091f865d187e09c6b2e8c7364675974619d2702cba31c6937465d18e049b832e8c6e84be39746370234bcba30d2d06ee5d181ba84670c047ae823317c51e060e0834d0f023a0a74dcba300aa0eaa5dacdef1bcd2dd67e58bb496c31c1c364839a93e3008c7f043c396c20f0a43ac875111d11e6241847913e122565ba847b9d36227423d88949d3711f424389f08be317cc2f8868f1dca3e9a73cc41f0b8218c433744a986d212a43598637081539d6899819c8dd71ac43754e59891a247a43ac87510fd28c67288f56870b0c5c518905b05f61a041c245e18bc21764272477f9f3a1dfc73d4e418602196c3e74e33847e01aa715cb2f058d3886310823e80ab01547ea4dcd9baa0f042a686709b93031400d4713a096097438984e49b8702a40508db49b47416473345c9882a373484345798c6a19b2298ce230a5f15e489a45158d1e1a1431244cb8a62132c297440b8a2a3fb207ecdb91b861b1413780fc829f053c20544218b92117c2104d9d8c9e1562380c0f90b6a1c026ccc8a1064d06ce0d881b299b7070c6cc4c75839631d218ac6a10629243e350890e97cb00043ce440d805e10325ceccdb17c91cfe7db873e90bf160442f41f189f607c220bc1cb209107be25481ee82bb057420b4a7f800a29fa587c005161d2d8e0028b62946700145194b9b800a2e6a5ccc00517312ca60028b28968300145a04aad800a2ab252fc00514bd2e5e0028b9c971300145c44b79800a2e5a184c00516f1026e184809a9b331a7c7194d71837e36623fac5fb0fe9358e1888eee99b708b475f415382a644ea665c3051f55329605e8dc8990b0fd47694c75852a0dea5b2c6a916c9310e19182d2986f40cc613c30d17661e9a1c2c1a707090c9619286ba83a7074c794459f838e0c3c2cf4bb781662eda603c8a108a10c561a78378829f0c540a74bb98c6a19ba5dbc6a713091ffe0e187fe94631a243418a31068d2ece2f581250dda1cc43ec814105ca184c08b8cc29723162c8744b8b887a22325c3c6170c3a1a5a5c2c1891703021477145bd8b42168c2de4b7593aa43b44454b7189f613b464d4b6d8be6147a0b7c16f186d20162bf8f9c8f5b1eb440249cd88ea11bc31a849c932f265c4e689ce8b3f1aac2cf4b69838e332c7d84b65839a0fbc37345ef8d6e3a420e7c6ad039d102e2f7840a96bb17dc33c4b4b8d6e18925a4d091089919e6357867896771a2c3374b23852a09ea57fc5f705f92bce2f583070c252bae6b184291ae12b8e344866e8b5703b42d541798d4e0c440bc440b88164222569c0ed0ae12abe358856901da169a45ac6b111692aa648285a6896f3a6c25b4a9f83a2029c730433584920aa419a4a8b856e0b42544c6bf1c412a161888de4925324a43d24a7792d633ea32ac6a10ca906ce0d9869694d713ec8274a5d894a128c2074a5589ea14e47d081e683e7009c0f94a4381da3aea35dc6bb06fd28fe866875889e713cc71748eb91d6301a516c44d145a1122518c1a5070928a618f8e568703074c1c048d78d76235a50ec6bf214d285e15b82d2941f0954131465986a21962502c1ad034e0632501c0c71b39280626c84e1012527be0a9811d03191cd60e487ff0e6a0b924f4c3170cf91f463e888ee8f2736bc7aa449f893e0a2a3a6c74d1bc90f2e1e5804d00d63fd405d89e9210e36bc88f8793063611523c9c3cb00d602ec81d804d13d236bc09990871cbe01a40198ff51b5e09643c98be909fa09b24e7c9cf11e127a67aa8fd70519277e34b8469116d247633386610d2d23fe27e899288cf119c0b243cb879601aa47cc91d122e0a4441648b78b8a107a459c9df101522a6459829511a910ee454818a87970f2c21d88ad89621152454c15701991f4642b907911e91e2615b82fe8877013403480331ef23fd41e5841500b60e4c45489ef08762d1c1d589e909b2138437c8789121a0fec35e819c8f1323fc46a88c30d4e071c2f5812514021e2221dd11f0fa223fc46a83f90622071c27390630876216448088f906a627a477786f9024a230a454ce4911de392445482931e622742454c8a91c9224ba454c04d00d200cc7bc8ff50796105402d89ef116622dc456911f0d4e0c440e38b4713d21be445485eb024a4154500c5d105b127be0268f791fea0f2c20a88eb13d22d1c88f845293d30c9c45082b701991e5e1fd8796921f0d3c32c43cb93d2243c1e54913890e070c720490f81d2386a1e5c3cb121923ae487904112250f2e4f480e91c3601344f48c7d07f20fec07280e101d20f9c35b85a71ef22d1c5c0805b072615a44f788d3116223ac47a88ef016a15e40e386a109060f2a4f7c39313de245c4d689a713420724241869f016a15e41e549ef851e111449a892f0d420c3c73c88631ee203324f4c9e90d6e27942d649e98cee24324f2c57f0d25278e2a085430d2d2786092830d1f09))) (q (q (ReplayFast.packedGroup 6 0xd8c2e8886f022e0b5c15482e310d621d432c894090d7243c83c886a90df42744378353128d14be243888688f7120c242889c88e71adc3e88269125215842b390510b420fe42978e1715d211dc23d84730d2e11ec70080a5013e12c422688fb1b6a23f448b90d095d309a44948f31146f0c0425891171ec2265248bcdaf041211242368e4c8da3000451b8bab162a1b44577452f8d6e1f4413489290ac2159c82885a10c42437434b852f08f61904574452f84c609243e883e704d224a479881c907f212c418084b50f46388c88b8f6111fa245c4d081e90a5d2ba6066801907e618623e1c9950f863fa2494cfef220509a63e880e504da09a43e8862f01c2039435b85a11f861884746892906da3b7430c49299d1a3de431784b1093a15842b390510d6e0abc7e589291dc90d8e34f836292533ebc066851f1c020f2c23d841f201d0d8e494836284d31f447bc80e501d21adc57485a71f723a44134857b2042097a574c61b09621f440728f7901d21adc2d08ae902e636fc74280cc82e705cc6c947d18fa23cc44ca47d18602336407780a70d6e12c4750861111fa1f423e1c7c311b93366402830119b13d863e18de899b3065c7bc86b70962228c2d48f6b0b5a15842b3857d1cf643a42f08f611d1a415c7fc85ed19b242da82bcff505ae42a47184f618962113266cc67b1ec91bde37b912694033a842d68cdb21bd1f8666c86b121123d3c50090570fc2175a4f0cf8b1ec227828abc2a9066d144e13885129c6b03a407081ba825f07a400086b70c2216a47b588a31f3e38d431285c3025d12b62568696a2ab1adc5004cdb83d200040258f3d18f132061a88cda97ab3c4c5354b9d973a322c5ea821d1901454e2e08114a2a30a3c0e7514f8b0225da8a6caf904262a628a5cc79041545262e082d681470274051801aa1d70564875514788be12528a2c353204941a683482d895d32ba472d513d8d1619c289dc11d2273047c00d50eb836206cc0ab90eaa26f2f5c56b8c08a26b1e2432151339c4a09ea7bfc02716e93a36019862f0241336674685f30cf1238e2bd857d1efd23860008e34829f232445e88e3029e2382601ccd9044a300a1e3c3c71a1941a608f9068a25f23a4472848710a911ce0d88472a1e332ac60682311ae518663ca82d6867f18648784161867e043c163415f82c2057c321512d86d636cc00d81bb021e0bfa893c01b152a0572892ce2b05ad448e1939121858e0b4288dc2d71ee60b1a729c69f1ca53e7e35b88a3103a13f431248c391aa0c14461490397c604820f5c1eb04f523ee2428856846708cc7cf42ab9206236c47d8311055511d62fe851e883b107423a4d63824e358a88bc7d111a53dd64e389c31eea255a126c92311ba09344ab51118bae19b229fc4ef004614fa887cdb3064d417e26c84e10bc914fe118905e866314fc03e83c706620e62884c31b21fd440646881cf11c943fe35b8a011e9e169c312857b0bc143f6477891911a543ee19e90a09f5701547d581baa1f315e424e4eb593862724443848713863ad44ca50f780b23cb22d5c6b10b5543ce27684e91a4942ce0168c469fd326540e789c2803b00747f44cc781c6331a7efc1251fbe3e2a504c6a50d362822663c0dd17c636b24bac4f709f625d4663434b869618ec8594feb850208f26e8c3690d2e37447f550f193c61782876ce8f0c4a17dc10750eb93c6190a871c6b10b4d43862e2841ca1bb06ac0dc80eaa1b731e410350d79c6a367a868c0e701be06ea867d0a30d2d2a8e00a8aa2a19717dc18d8678a18f0db434b828d2146146c10650bf8b020db435b90510d2d232e42b8741119542e65ac84351b0d150e2a18feb8c761392551c00f1fd512b62568aa296932d2422a49b5908e20b46658824929f253c18689b4888f11442628447037542de23d8756a16b175c28a50b38c7e1392208c639082142962e282ad9d06107200ec2ad003936062138d80a14717fc2fd84e49df31abc30c82df0bad15362a686968fcb1f9477c506d8c32187c34b4adb95b641b2850c61b0c461a5a4ebc95b1996275a84bce1d2081424604380c8a1171be42294df9875240342228df90375422634386950b4d42061d28452a0fb1adc2f09071a0a21892788c37d06fe06a47885069823a263a831c51f1c39417682086890cf1415e28a8fa6a09f06bc0d48df303153bb63588eed0b4d35e62178d7885eb07a40008ebf05ea278c2725049939a125a820c5df20471abc3364fed841a3cb46d981ba9fd7005c81c4fe1835e06a40c64fd78d121a043124fd5830e06040dd4ae995d2380424a4fcb8f3a3afc16b4fb780660b627b8cb8b1ab915962b286b10b7a19747b84adf8a162b7a607c22b0452303a702d0511c093b5e11d8ed69f5711141d44adf89da2b7a7d0c3191f693e1632e86630d2d3dfe2f085149efb38d41074f719c6a13927aec04721013d460d781b502293cfe1b482bd1dce006a79acdb508913ca60d581b901e13c9626f825e88e71a342394dfd9bfa400278fc02701fd065629c819488db11b40d94f1d8ca61562784c63908e53c0e1a0825e9b6f18d40b24d458b521dc67a084ff0ee131ee5978e94870b0adc1c24c25856608a41158c2498f3014c02781ba98e313ac6db449f989e127c20a4c6b82fa06ea5accb5918e231e42178c6a98e3108c2128c7096b3) (ReplayFast.packedGroup 6 0x430c451880f1c960bf41264123a06a44b2087c12308aa043c18d8de108990f1e6078bd7046e32b21b1cd0b078e343a162c9ad090e2202087c455021e44240914173802a082a097c8eb11b904ae6e98266821f0b141b181230ac21adc0b982611d6e027c0528db30ace428c08782fd20e204bc2e180e701be3b9409582050fed0d8e091831b058b05cc09185670ac2428c15c82bb0fee3b9473d82052102147a0b9c5670246158485185690aa6043c162865b08aa2d2c2e885c31dca39ec40e82b702e60d8c1198c6d10a2165c4e14363821e048c0708f79019a080c2ae42eb8456356a162c12305d23a1417583010ace15848518f310f120b2413180cd10de404c2b4810f1ef223f488b410f82460c6408741ffa186228c88c410f8246043c2b08567058a029404f87f51dca428c0ff8eea858b043c091836b20ea07fc7728e7f0576430c2de82d283fb07fc17a410f84da44c41368123014a027c6d9836b0b5209147a790d103fa0bec08787f682bf15544a7412388aa0b140b186b70be22d2c3f0812306da02ec74290951d2216f40fd88fe82470b140b18123048e1adc0b180e501c604fe500823e8247058c87f82c502c6091c3a682c500b6058c2f88b4b0ace15842a985d1128e1adc32d877f11c6176411f83e701d2038422681e9210e000434b89410c4e00640af81bb0246110413182491ba6096c32182c708de0b4423b811706c6269c09f8655060a25ba09fc7eb0dda04fa1b1c6ad039212d41b187a3135e14c449046ad8d5a1f922cbc47b0b2e26044cf8e1f111d1d3616281630be22d2c2b385610aa6251c32d877f20fa238c2ec823f07ce03a4070844d03d2421c0008a531282189c00c815f0376048c22082631ba6096c72682c708de0b4423b81171d3a26644ea897f038e1d32162caaf05891de608781ba8a271f4443c449d919623d207fc0ff1e42379a10dc26310b6033210ac001042a086c54843f1a29a00021c9ceef1dc90b161f882c507260fe4053849c87e3058c87f86b7058a0e4c1fc80a706d2058c32d85530ac2159c130905120e208cc1f883e70b421a5c31385d118da23bc47d836311d10fe60538ead02c6196c2c780cb226203947d7826111d60fc4720887f0a250fc645186b70c4a393c7cf439384da058c32d88a70f9e0b140b1865b1d5a0fc407783f90db208cc45382630b460da42b3856120a21a5c19e862720e21744700855307ce382c0b982d11f66230c636844d11f612d422483630f460e4c47b87791171229e22a83f102c608cc36c865b02e6445a43fc85511d20d4c468485b867a0b421f8c45502c60b147568faf0d6e0da4136826311c615842b385ad20fa0fe407480e116da102c1a08faa858b0fc416280a710b50b161f880a7058a058c32d858f019644c41308eb71f5e23ac42887cf0a2733ac66b8cf90a260f2c6ac43f187e224a442dc2c5093b058c24e43f187e216a41f382c500b63dd2126c24d13291f467b287d087e30b140b183f110b6127611981630cb61272428c87f10a1216e1f882c510b6058c32d86d090b7058c32d88eb09391b4673784e10c5e36f40199122893b1f3c88b43f18ac2058c0e8815304c6065c7f785a10b46440c7bc825f055e40e43ca803305a10b160b190ff0ac2058c35b856710b6098475b80a5013e029c32d80cb11c616b424e8f4101ce039406f8233089a0b146da847b07e21b4400443f1a0fa238c82886b70d2e06ec726891707e20e944fb485b92be058c11990dd114e16840b983e70ace15842a986b70cb631b482890710d2e174431382c511f60d8c467885b1c3e236a4afc8a702c616840b9895e93ef2db483e495f82c61adc2b0856720e217643178e8d224105ce2b3856120a241f47f7910302e637147f3804b0a3d229e35b81630b57238c2d642c59186257a0c9c5690b55058e557815d82ba064c7ca83fb058a029c3cb85a91ed615ec2be857f0ace058c24d415d83260b140ae86bd03b23e541fd80a5013e029c3cb85a91ed628042bf824104d3018451b415d83260fec2d485670f2e0b1473d880f013e15fc8748f6b0d7a18447ca80a5014e09a4310849b1a8a057409082d71fa2362a43fc8a706a60d34467485190b62144429428f90aa218443f8875051e2f120adc15b0fed195e35081c10cad0b160c983fb101e3d140778ff9016e1e5c2d48f6b0afa3b944fb8263058a03324fbc3fb0b52159c7a280b7101e09a44fb80cc946f39d4893849a8e9b0d3c3a649f79ff219ec40e495f9202235486488588327064c4e1488b934e27dc86488968f0725fc1a789d48e9b1a843c1457993aa222c4cc874d0af1251e1fc8804915b410c437457991163c044bf44738ce615e424b4193832622b21a3c47318190b1612d8347058a36b24a0c0631b5a36d47418448921f11ec3ab419386462abc0c9486f8116097a3e8c97311020d444d6452f9b0e42e46be8b588327064c134cf31064d064e798819304d224a43e883e70d6e12c41808e9110de14bc88b893522a226b2437c1930d6e3a441348929146d21ae6da843d00b111ce6b98cab098e35aa0dece83116d064e13489290fa20f9c2a985610ace11cc75b8ead01763a1485f826101d6064c0f48627037a11ec18084b50f4e1cc4435862110de045c16b82a905c6257a437d09d12bd21ae25a87a50f921e9c398869f1ca6)) (q (ReplayFast.packedGroup 6 0x4be097806900d6038c7fa8e0d02fa3a32097c0691dee01a403580e31fea383409780e50e9a1ae4264818108ee052402480311b7a024402d85ed1d5e2bfc4758c5102ee21522f6c74d00d601a4072812f0602038c7fa8e0d0d7213240c084770292024402d8177110d04be097874d00d601a40718e1b0bd904be3a6806b00d23fd402680e301ca00c46de812f014e0c043108793119e386c4ca48cf821e221c4e1807520f21d6c07689c88e9b213c2f680691dee01ac08786d10e99232e1b5810b05ed231e21b8e548b6316c422747798036042e0858778913f1a44343862490cb31642118c5e88db3fc42718864837b11b40de48858a1a333a2a6c5490781089e113896a8a9315242a647eb88ba106a11ac235044e32ea3f4c1d11ee51f965a38ac50b0e32923c9cd1d1a6e10d462e428585be40bc14242eb85d6328a1eec3df07ba3da40d481b50c551e2631b825e8a97153c2a5906c8f0f15ac838477f895a11423b0c6af20e11d06357866e8def0dac86746dd9ba61d6c7b4868b18991b664d885d88d9b1e4c7b4452f81da247219dc52f16b210c42198d8084970cec12582c68d771d04463465584b21bda317c6d11a0d189e64188dc8c3f0ff41f285d9951e16cc800406980d209b21f4c68f0d16173c2c140979a2e315c21a8d0880eb0fa44e1406980ea187c35d806900d6189c1318547012e24342b885150b12178204bc62f1ef201ac6de803305a20b642ec80968c3f01d419080690bdb189c210c8dd132a0a744e242699162234c4788269117d01a603480750c4e1b6204bc2631236025c7d78edf058d025e13182b70caa0332034c075012e1aec21080331f8636f4034804915fe187a210c2d9012f01d431386d91f862f3c4658075063601ac0658f790fca108407485ed1d1a059c36e8097191e1b3461a4097979e025a36ecbcf0f0e025e3f5838715ae1d8461486dd012d17b616b826312a631847e88e950b9a416444f84bd067a3dcc2f6442180ea188c0358f79119618bc3f282af06420c0406581971d1a0b5c210895318c21dfc44f844b119e2212210c2d7179e1fa43c3895318c2227c3c48ac7081610f421047e5855e03b42b887e52141233e77488d1225e37a2465c075063601ac31786271b7e39bc7d784e10a2e3b7c16386d905ad230e1a989709173185c30e89e3225122ce67d8c550856340a453c5472251223e0768f76910b34346898c8d186621e603b8f7e8f131fac3c4485d82263f4412d801a8db3177c356461f98a21b6219fc61f067d216e01990388f0f1e1c6914789870e1d643638ad70f1231fa03ac075109f392422a481d8b060f8a407ce5105191fae56b87ea8ffb32543facad71a391fae0148c288fcb18dc06647e185220a7c49846d191ba271c29289c482df221475d80ed0ad901d6131806b019605bc22a911f0fd61f3c03a8627121a1f8412a80ed0da215c203acc311916009c6838b7500ea1f9467247eb88aa05bc03587eb04c6151c313890d0176095c4d284c30fea003c01982d909fa44a43fe865d218d1fd63178db31b7a40b481c47eb80d6115488f816f0196098c3f2c3131ba630c46458cff004e01dc5ba8d068fc3098c2a386ad0ada243416982d909ba09543a346579ece3d320b7c2630a8e05bc193806b0c4e243405d82570cae03b42b585711ece428c1748203132638742ed884f0f0a173a32bc26302de189c486825700d602ec19386ad08aa447c4d28a5b0c5e195c1648d93138a265414e88f310ae436447a47d1913226a44f9907913f505be193806b0fa2098c2a38f7902de03b42b585712146249a0b7c3270fa205bc1648c0682df0c9c3e88f790c4e01ac35682d7056e033405d8f550662296c6c9816f110d1f46193836b00960bc4131891b0fa237147c28be88fa3098c2a383270096189c6e2912917d11e5e6468ad71a111e26648839919250cc64d2845482c7058c56b8d191a36333468e833119cd1e1e6668219191d1dfe16b8e7312a51d366918ad71935195610186548def080c27246d999f62b5c645465785ae00cc6df910f0cad1b5e44c89fb06a626a2356d1290a8e098a32dc4e30f0d195e81c868f05fd195613f88fe8c4f043c03545cb85d2165e75f81fe8aab069c0c54531846227c2147c69b051d09a60e3826886ab13d41aa44db8d4e2bca1f8c5c31c55085610a83f0896b1a8c50441c3838637aa24ec6b31cb105862e5816087f7117426d83c10032137420f43f983d22382161c51b0d2d0a3e18690d484d315cc42e424d821e377a0ffc5671dca39ec28f419391f222ca064c0c90375058e6488c9318fe32541988c8680cb0044032415d893a23ba09fc29b1329048e2e19152821f043c1fd8193021e3e541fd81d90d7a1e5c2d48f6b0d2a15fc2b381230db203cc86280a7014a02e40ce86f70935048e08783fb0b521e5c2bf8f6b1f2a1af409f80a7014a027c134810f07f616a409f8e49014e02443cb85530afa3e5423b880f03b23a7c091816307f223ac14788e911a2195c4644123821e203c0ec87970afa0fec74f85a90ace1af409f819d01ba027c05288a30576048a09fc10f07f6076435e815d03fe058c09f41ff821e3d1405b83fb0b52159c35e81ff058606720aec10f07f607643cb8f45008e2f9c2d490c30ace228c35e819d049a1b5c0ae424d821e0fec0ec879717ce) (ReplayFast.packedGroup 6 0x1ca64098d8f1b1a1ca4639447b884e4072037c47b060601bc1204579907627144ca8e47124501be0f4800104c61acc2b1856b06460c640c28cc10af203bc76988370f8619840378af308a11f0e33786370daf31bc3cb406f83d20004359848d0982198454790d700de16322bcc2630d6612f4262866f167618dc0669001010e0f94075840088f70c0c359836d0ac615ac120826303f633b41408e1d0efd1086012802d178d0c0e1818a750dae098421080ef07ce0c043e1430394ea1b5c130842101de0f9c86e824906022a7c12a825708aa0c0c0ae88750af23f1423d90f0860715ac1fe8f550b16428431a8fa30606280a676c1fb05023812297c52f0cce2aba210ca75060236842108fe899d7090418e8fb49117222c0c84c2b991e348c1188bf093671e5c89b89b3019e2b5c61549f19ce6301416b490f82fe2d2a445c11d023e3d323bcc2bd01991cde0f4800104fe07e412b87788daf0c041318737014e27c453a899511ba222c23d890f1e2e1b5a4f8c73719da3cf413180a70ad603b472e816f19d629d44868c951a662fd411889f099d733ac660875b00e933b61fe8e5f19d633b44ee8fbf08a933b6131873707fa397c67581e90002330406f80ed07ca375431a90a108a933ae1208ce591fa237239bc3010aa6098c048873703d2000463d8a75139e061419f49cf85ae2fa454d8cd714022f3411b89ce98f700dc4988b7696cb0a844ad433f93ba0cfc5554737848223f463d88d111ce239440481cb16ca0a8439b88af0ade0a2266cc0a10152006a66bc2d71536254a667c0a703d2000447041858cba198c2ed8184926307a4000893099833e8420a4cbf991a344c5f788671a1532f67348b4d09c23c22064cc7905de03223f8ce5f210e1fc481382868b9f412c70e85ce996720dc3c94cb1992a25ac68e4caf83ee09023c9cda10f25262e461898a995b06bc0d4818a994b07a40004ca384820c746cf4c9393ba082a643c9dd1b3d2fde8378c951a6608c45fa498b993225ac69048c3993234fc1188bf690eb21d44c588c306520d4443a4c83882a081c4bb804f07c931ee40488e707de23923d8c5730f61282e0a9911a896b12d434f86a9141516362c6869698ef03046e44c6f932a30bc4434c5f8b06312a59dc6851675315e085879495c71a0c5714c4b873e11d20c2c3f9209505fe0c2817f037516361fc858c82c308244bb81610a362472620c8cf05ad13e627c8fdb03cd0a3e4e389c910760a3c4ab4c3f859230de6038326986714342574c2f869a25ea616c56b1c3a19ba607c56b181d307e2008ed2983336cc17f4c0f8cde1a2c8314c0983e213e42778d8897fb427c2374bc5995e25ac6b34ae9978a2ba45fe4be798122f9c5df4c09983a2f141188bc0980b17147344bd79b2a2f5a244c857091223d25f3cbe717ae08c45feccb119712f9e56b8ae897af35fc2128d88979f35e46b2498b9316267a5e2ccc1197a32ca5e0cd971b0610a46c84aeb95d635d25dfcc1f1826109460c4bbb99ba39e25cecaef05ad2dd60e385730e6d2d662928e129697003c71641618412436c10389770a36058427090eb001e005c7c14af38d1e12b2577c2c915360cea0b0c20921b605841fc4ae9885e108c65f4aaf8d121a3c34884ac953731ec7e84a379d2a452420f428f838a0a3a504c7891d69281e10483f90c6e07a40008209040e436c1fc8015002e36da500cc4b1d0231dc2148c6e93ef238c7ce49f1943643f2320cfd10c823a524d9cc09019e31024d7c0550376021c00d499381a603545e0494f801225ac548481399da33bc67845ab810e2ff22cbc94f0d7a204c4c98561048a159c2cb907120a216ac1fa85a11c9631441b585190f3a07fa2d5c597129e1af42d545979326159c12285611026253c35e89af07ea168472587cf06d6428c17c85190b2d26be4c98567048a204c4a786bd1c96228c0ce90ab0f9d16de1d383a909be16da4c9c2451325266622583a8888f1a442234993a1fe253c72588130f9e1be42284981887e277a4b7c83b132a0a54491494f929e1adc4c085670ac241c435b810f11c617844b785ac9303253c35b810f12ff423c2d3496f96da25bc1ff497180022d4c6fb8a9a92df0e7c226496d86ce31424afc01b089a031609880c4929f08f433e881321161f3a425c1c9186d204e1228b9d11b92036087883a8db3023c36c480783123b8a3fdc807101a1fec40940c5818a212a476c5b31c21234e33e83128fc7266c105447d91de234c42b88ed08fa1f8a4a3c1dd1dce02aa3c7c4f50f1e079a32bc5810cad250612e83488e8f0b4c3a382d89263047433a49278b023d5a490cfcd03c523de00b88f692370fe48a54519a10e146248bc10f07fd23ee2bb81c2837b06f40dd48eba1460bf228cc6f9074e3f8c28c82fc844323ac5dd8239044230ba47cc6970816180a47bc01502ca31e2475cc3f177e089461648e982160b1a470cbe3215915266ad8c050462328a1ecc549077e11ac1ec81ba919f1e5476382c690ab25b41bd8ec1140d1e264e4899506a6221a2aac55507591e0e2a787888e9b261c4d4834f13f517b63c189a68b3726cc2cd45559c9a102a0bbc6630cba1bda097c1ad0aa901a6035812f06da0d9c087890d025e0dac1b3806918a22be2034c12f00d23bdc048800900f20b3c58f842f08522c540a4ccdf1621))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c17740818286158c2b5806f08aa1acc034823b0102031c76986430cc2114423a84ad20963ca40968466818f01bc0408455028603840728069047615c42b18263115a12f43598451088e11d460785db2095020603784551c92050c1808081018e3b4c4a5826304921e5c2bc8f0b18dd031e03786b300d208ec80b8401018e209c4a5804707ca37541eb82cf19b9031e2b1856b055e021c31b877e810301bc034823b08aa392435981430fc620dc785828d154602040d48067018e132400980330cd21862409c0690476084468e8cd11a5232545358705118e113a35cc7db07a9123e000800916322a4458f8bd518e1050e0378069064601bc247845500d2050c037823b102603b403185710d71204e108894e8287392403783010286204c0344143809a016c63e814290273924037805b0602204c0a1ced3138a271c4ca88870d46046c0a1481380de08ec02683010102209c72487fd84c609242bc47f188522c42394c2111961123e03785630ad60f2c11d84551c921fc4394848e8d73076402685630ad61ae432183f701ca03846fc8262891f1acc3f188370d720204247828c8fe30f2c3498f5502991f8e1b3836d106d1ca62b890f48d73198433384ad08162b12321c6b3123d0e0e8428e9c85033304120417787062082063c5630ad60dac85181770501030e81d80c3018e0ea22e7c26120420332297c3690e7e2142247c1a9099111fe06a80d31785119e04890ad00f1087610e821317b50f7680083dc810f3d5413180cd051e021a232c3190ffa206c40f88151d82212a1efc96b19290a3e41a9000810f021c1f2406f80de3924147434d984a33145388be08607367c12042ef9d120a1a14bc1f900350a3e037832108a90a163f884148503247460742038d4a184a0bfc88708fe27020b2c4bd067505864cf89d9052e24aa09ac23704562f62037c13500de339209ac24100df059409a806f0606080c0b0817f014e0a3a0bfc1d901d602e46494161826a080c037830302c20984142828082c304d4101806f06060d340ea81e90002098c2a38201097e05844ee82ef17d2082c027817e869b04d4101806f051f2774104820b16962fa2106ceb104bd080e09a806f060608340ec81e900020c64101826113ba367c1078f3d097a029c5a58b9c840707640f480010405083609a81e9000201bc1818319041a075414282610a8e08044ee865b041e282c0278053121d083609a831900de0c0c106813500de0c0c131831913ba083c00b8015106e07a40008b4b05ae318412584c118f10a16131893117d20832140c9dd0fc508364ee865b041e005c0278053133607544988eb11045080e80a8c868403063c72d886e826b04d40b2c1e9000201bc19f4135840204d40b2806f063608345ce82631262080a106c2010636186c0f4800106061ae44f1844b026a0594037826104aa0a0485089f1050a0cec101cb4b13ba0832100c165064e0bc41778be90402397c1318931006e1cac8439140840305941938201026a01bc1308203051e0d345e78797046e44da09ac303097a38640b284bf0982119c4cb861b08960c6c09a8465139d04d60f48001050209fc4f8895307be2f8c029813488cf0c9c17882ef17d20f7c232cc7b04c50f7e0f4800104aa095c140827f0d2e05fc0dd8be308cd0a166d8865b0c8505960f4800100de0cfc19181fb03ee07e4108806f06060a140ea816513de0f7c66c826287bf0984140888a82cb2a7c0ea826f03d2000425e848f0cb611440b2843704c224c40548dc30302375472f82d719ae3cfc74d8fd10e510a16142832303ee07e4108806f08a20d3472f826315de421c16b90ad0212040c224868f1d7631ea1a6c26104060a3c5e78bc5226e26cc2178425194e35843f68f70851f2bac6228d111ae632ac6068b8b019e1fb46b5428580de0c0c25e8e19064607dc14282630cb6126c3ed8c7b22490a1626084bf03ee07a40008255050209fc62b82d7022e12f470c828e8407098412a8281111621d20b7cd1f1a4e1094690416584c6282c0a98257227102067aa8571080101be037808119c902fe6e980be81030c0c0b78ed300de1acc2b1856b030a02044868165123e19bc31b899520ce25ec443834d17dd059620a81e900023b4c35984c10cc2281c48d90a3035e11941ef858c810307a4000818502de01bc18186b3010230b459d8203064e112c4f88be711b902060f48001030a3b4c359848d098219841fc904b1062020447b820c81030fe42b1856b21460ba437b82850b9e0a0408881650102098a0b7c06f0606154c18083e702de14bc47e890d11a2239c5ba88ae8a5f3d54569840082df131425e86b30ac607a40c28001185a19bc28e86370c6a14bc18d816f121a281c86d8c6102fa21bc131416f8ad61f0c200816f04c239823e1ce5f151e280a297c4bd0d6606143378635185a1474270832704062434228864d1ce23182037c30300de09043e1852e88f711ec807452f8d66158c2b58323063206144098ed30a5e19bc48f8637106e1b5a297c1e900021acc33084511efa14bc4cd4813830a0c6413084bd098a2bbc16b8c7b01be333a3e1c56b00de09040fd82611cbe11640fb87f104de084418186b3064606140b78c2d0802307c63d87db091a114451b843719ae1ca62cd8a01179a30240f087050d8e3f04394859920a5) (ReplayFast.packedGroup 6 0x3266d980c905fd20860df81c9112d04d609a9072903b2dc464784ef1a451dae3b5882114d61c1438386c70d9220746958dfb19a520864108c9a8ed734646668dfb0ed61ef41cd8d229043324463f8e7707352076295839b1109204e0fb8f54883b12545258a3b087a10723c3c42f084634f20f8c1f115d21194011878703c516365f880d118690bae4f1858c846b128425284a713fd08be117823505d508be6998c95045e34023fec5d720a20b7a3f8c3f9041d08161028f9883fb07a400085a30b4207f43ca47ef87f23b92161c20912ee393416147e98fde1d1a3cbcd110f2e30323d0cd39085235023cbc0cf18891e4e13f90908f0f1c1c36484cb0a932f5c5e04239931a0b62116c549045a306c1178bda845b08e41168cba8ef3022440e475b91722aaa2b2c5630cce1e1a2afc55f0ac91ae64cd86b88497022c12546dd821e223a19fc04f067d1ab62c38c4a896b12c425a469b8c7e2502349c0a70fd11a2618c80688ceb0c345d94643801e21aa315cf9f0b51187e0428dcc8c331abc888415982b21374734437f86fe272c1be45cf8fda30322bccf2d031d150e4ce882c8227044c4a9448d8d6612345dc454183ee1be2275cda51b5243dc0c744c183d2000433a443b99c610ea1ecc26101520f62238c683155d11965df8c1c852f095c14b42a1908e0a844fc444783f630b21f0c0130076208a1edc849135a0a844fd43d99eb20a2c7f080aa87ab36bc5018c8286c73b540064159969a056465e433f84fe081a19dc1f91e990a0e5fa8c951a52430469940e986c632fa040cc21001901be59d8f76801b01bc034800d059e0204074809100f20cfa074c00d01021ab2070c4c30d8502fe31583e4801b038400686950d161a1418c806f018e08ec04080e9032e405c19880bf029a1e8414182d70f26233c0ea85cf1ed90a0e0cb8331202e1a5434586850d1e08ec01982c900ce31dc0248f5d121e0eac6ea818307b211c205fc1970662196c34a868b0d0a1a3c05f883905063102198c01320990a0e0cb80331be6019c024890f1da239c40a9ce3108a103a6040865b01c2003434a868b0d0a0c64037823b06760b5c074815304c63db40539143119d054e130833103a2282a074c58b01d20a0c200826103a2054a19dc08100de08ec34a868b023a0a0c3d0833b04c602840be81831cd90cee03780c7222a0cc60379017080e07542e742838b1603a420082571b5907c660481f1197213ac65a41439076265415089c481d3406c81840e1801a1a5403780e11296018407182ef07b60b5a070c0e100de098c0068319018e050c04080e905ae0a0c3d0833100c601847fc86dd22250cc6124831f07c10a0e34a868504aa0a0c4678013002e0cc403340e98102038403780c70476050c01982c90756021c88983d481c301bc131800d0632031c040865b06760b5c223806300c203a4070910b04b620a2223c4070802162c0a68397897a318219dc08701d20384444408780662d2c033400d801a0c6403780c70476050c040865b06760b5c1448087032e0e5c41380170092011c1638eb103aa11521cbc31f0632282c0ea8da108c9021e16b8087080e131425e89ef1ea60b1a19dc00d00de031c11d839700c615c4030833b05ae11540ec83db134a02dc3bc898e87b702441ed433b80de0e5c11d800d0632050c04341bd888210fc0de408781c20394030857100c60b5c1318547115a21740438a5b0675021e131808707ca0cf46264397801a0c7c18c806f1296020432d82d704c609241cb83e1860215e21edc0dd0fee01e40854397954609540338013058d0036164806f0066031c11d8143010200341cb875b032e0f56395845508a204841f98db50892041454a86830d1243bc48f43978ae200cc07280e901c2098c2a388ad0c3e12f40d083d4801b0b240378033063e031c11d821102860c0480b806715460124023800d072e11540ea8eb1019a06240be84c90d0e38321cbc31f0602252c3fe400d8066019c0238aa3007e405c2038401098a0f141f2854507560f044cd81591c1a1144004800d086e29ac38286c7106e0e5c58143d582420fcc1578be2817f3d5405f428d86d2150c850428985120a341308cac84eb09d416343ab8db2098a0a1c081028615048948143088e01bc03483230d2601a403183db0d2a01341d58161013e038c88582d6875701a40b082ef813e331a0b0d11f08a9050e040844702c201bc27e804d028601bc07286ac82c301bc040844700d20bbc222843d063e08ec2b8804d13ba0eac05e84c103b20fdc88f83e1032e02441308dd507aa2cbc7a4800905c200bc0b0859d8fe22c7a0b0c87502c225c42e98b56898301bc53a806888cf049482a444780de01a4191806f009a02044ee806904760eac7aa8ac70cb6111c0338033104e016c356846706020c6418f8953103e20540bb833b0d3617ac09285d3098241545058ec288cf0c7c659444780de01340338033010227742038ac7075a12f42258aab067502fe05f8b9085df2774562414393ba3f3c77d412d971e3b345784081810201bc063c32300d102060a18081025a03b4130806f0d2a15ac4a58827018e3a940248047106e3f5459d913f080e3684409412d810203b418084551c921ff404084551c9215bc2a983010b16271441d8995137a0a841f6859c818f00c403488270476)) (q (ReplayFast.packedGroup 6 0x13422986ad0725035e09780d7018e3f0c043800d07fe16f477290650d5a114a0b2c5690019035e043812f1f861a2400683ff0b4616842b08567018e41947aa845301ae09d425640d780d608ec19882c900663d6c1d58c77009a0f92043c12f1f861a2402d83e7060200342b485a30b420fd472480c7010e02441309065098a1fe4198882712963834026817d02ae3f2c3ca8ee521d60b5c23a85e70ba2265406b819f108e24dc0b28ebc833f071c1ae40d781ae25144238937130a059635089da81af035c4238295122a0d3c49f40d786ea0dcc30987dd0dca059406b819f20a905961ba83731bae2102043c12f1f86003406385670ad2021c2de85e4810f04bc7e1800d0ace15842d085a3202e0cc425e84c5018e1a24131816504aa396c04382750efd07c60268f5a82cb1e54066885b05ad04be09784fd158600342b485bd0d9d04be0b28a7503e204bc16b816506323d0413084bd15dd059609781f11e8200342d185a11f960b5c130816517d2096c7d28aee84b70f5472f8dd5040e005c715416583e204bc7a0800d0b4616847e585610ace1394130816507fe317c2264165801a16842d182d7097a2bbc18d82ed0b96114421e8164842f280c1f281af035206d410b90d6825f07c41b185670ac216842d1812f04b60c64191828908a612b42b08fcb04ea07ec772428983e23b5412d803d06320d8c2d185a1025e13142b082d704c60e0c39b801704ea3df212dc1f106c6168c2d0812f03fe0a34144830307fe428418d856904b606440ee82be84b70f54231886d0f86096c161430383e20d8c2d08289025e131415fc31b05ae098c19f8302851b16842d1851d1f963b92144c12f03e22f740ffc321109d04be0f883630ace15842d085a30ad2090415f81ff0512064409784bd1f4a0a3418d90a104eb098c16b8fcb067a09d2146c32708de1bdc8518703226907fe0f88ed5057e0d8c1208301051a186c2b488fd222e16842d183f5089605942e290e103fe005c4cc428d8ace158412083272146168c2d0803d20fe115422884c5114204cc131828d0572172c43789ae88df0c9c22986f708931ab431c42bf857e0d8a1c1cfcb0fde098c16b8fcb17d20cf41634343864e43ec16342bf8ace16842d183211c923f2c22983ff18be3b92146c2d717d20ae449341f185920a347a0800d0ad2168c2d0856703e20ffc15f83830686235c22a4383806e047449880a112bd0d0e1ff80371702251c055899b0e5606b40da834308de0f94222855483e30a347a0800d0b42168c2c78e49097a0e0c498824111fa30fc302844b13e207c21c1c03716ed0d06352884a852f30a45de823118710a36753800d0ad2168c2d085610ace098c14b83ff057e0a3410888fd08aa0c6c85083d5151e11a45f342bf88aa29d4226849514a60c6c31c846307aa1ab2146cea7001a15a42d185a10ac2159c14b83ff04c6163c164811707ce1154302832106460c6c30d828d023a36946d4844d057e1b641f2843d03e10afe6d783d513021122146d0a1049200342b38569060207743fd82bf051a09542d9863b0682436c44a847d18be0e0c45442978b1e3a9c26284bd07ea0a5c2258c0517ce18140f842979c92098c14b83270a26047408f86570401144e19382630592301c8438b4b08a21e4c0de864c852f098c1208513023a047c14b82008a27090484382631ba639245a584510f2611c40de8bfd0a2621d40bf87970b9d144e131825502fe25bc4c542bf90a20afa181c62321f6315a15fcc6d057e240446688d50e2a216215fd02510a61aec46d41979dee09b2040c3230101029634b82f11ef902060528197021e0202052c26d0606083c181819704ca115479e80a705920c6415f8e1909be029480885b31cce126a181c197014e00dc06f80e71205029679e80a503b2386448f80f320221a047c9898e8503076405e83f701e5065e44280ef110a0b5c0cb8281021e0bfe7a0800c85030c641408a74857f076470c830285030764445810b017622bc132420f821e1dc4006419785ae2214456831f06460c64180810f04820a040778f3d032e098432d89dd09fe083c33d8ffe832f09040cb8ef1021e099445781d90d861a6c28982ff067a0fe415f84e50716140a34dc10f01961f4434d48afa18a03bc1208ef10606336c79f84df202122b6077824103f202ec08787f705823e3c27f85031dee03ba3e8cd770fa113fe27f800c912f32545fa8d330fda34a2442c885111f043c1b1488b8d663a2c336488584da039c06f8241110a07e43fb810b05ad2216120826d0632039c06f82d7021622141324889821e43d2442c24b00a61fda220c595054d0ab622082ac90d714340fa485d887e273241bd0f9092d20d6731852c86073cf418148338d0a1a2c336475b89ea3b244c8425b84b6098a334c6b30cd918762d98f250ee504568158114826b04d461545879a42360c2ca8d848acb187430b89e30fe61d6c2c3865d170d153e54783d4836719a42b2408b811606cc2a78f02876f01dc1db48318cba198c47c482d8cca197c0d9482992ea32da2e7cd6b1ae6173c655469b995235bc60587ed1ad111ae238844887871a1c7a14267801a099a046c111011903ae08780eb01dd0236046846b078503ae87380ea8cf719ec72e869b13ba1392125c1bb0216092a411c1c7038a20ca17fc25d04c9) (ReplayFast.packedGroup 6 0x1c466a827119d2034c0d9c0cf1aae35541538ca1019e355c27a807119aa084c0f040d589ea2ed420640cf994201c466a80d51a9610343828db9019e084c6aa819918020a0c130823f19d20f2c1388ab31a990666286840d0e0e1b243828db909f6084c6f890070fcd03567a080cf994230f40388cd50426033c76a8d4b09f610340cc870d19d21b6c36c83d481a71b646a7409580661caa038cd5519ee02542ca8d5700e2034c61e80cf819e11ba069ccf71aaa02542ca8d570b1e3d0400682d2812b328467b8d55045613bc04a8ac91a95025604a8d5700e233dc7e18c01019e0f0a04ac095194235540698d4d079e300401a804b144601c2069c09501a6353c06a83f11801035604a805700e2032c81f40d380ae01c40658cf70c92354406980d5187a300401c8066812b328467b8d55045625ac6a540719aaa33dc23e8d570546300402581e919422ce459a80690476351c17780710f3230f2038c595045613bc01384b9033206cc0a8870d0e12183c30485350a6e1b6c393867f012a1104390807104f90bbe6aa8cf708fa355c2ca82a3180232841158b371aa216a42498d4d0de20e9441f8c3d05de31a2249c2a3180208ec6aa8cf708fa355c2ca804b194208ac277851d075a37843928fb488fb0a8c237cc0108163f0c6a5440b9aaa33dc650822b12d50fc66508d5519ee2844153c7090f8a3cba151c05b054632846aa8cf70fda353450887070d921c243e2872704560a9c6ab8abd09a23f22153c247054e09bc66042a7854e163c1b142a39942355467b87ed1a9a2844384872700b608ac20a8c4f04de0a8c1b78809194233dc6aa822b153e3b7c50d8d4887ab30f46508f1f1a9d0f3e277823116c228421d2c4ef16c23f6200fc6db003d0a0e1d2806b194208ec6aa828319ee33543df870f081a12e46a583c39e8230f21d2c10f05290a0e1418cd506a308ec034428399ee143403285111aa106ce4c881510e0e134459941558c5a0d4448940d78116417406b408b82aa0a0c04585690872003411f804b030a06867db806682ab01bc2b48283011610e40068155034206cc22a43a187ce01d42738da0850701a4045c56908720034123806f0ad20e846d08439001a101c1c085630ad611543578761089a19743f987fd086e022c20587ad05050e8e21c800d0ac61dec3338b48874301bc0e880a701d50856728910683eb20cc871411f84fe099206bc06f08a9031668e8d3518ba34b40168de28117035c586406f9da6047c03780c5098a1acc24990b1031a3c8c0458264823f047c03786b31d21063e27a8920823f031424981911da6047c03780c5098a1acc249818f1c2a42c4054818d0ce2187c0d78f2d07ca0e8c2f18e1c831f01bc1d2411f9da6100424980c51b2501be7698493018a01bc6c98569080101be0c780c51da613143598493190a0644502818d1e8206bc0d8856b02ca158c0548f2d00de159408f910507c9047e02b83d1074223ac3ce883080df15ac037811e831f031476984c5092615146d3818c818b031476984b70a8a369c262849303ea11640c741f5818a3b4c25b85451b4e1314359849303ea13840c78c2d0b7e37520faced3018a0f3c1e683c5096e15146d38ea7098a1acc249847d0ad6412c0c7850501223754042803704c212ac31a848d021239a437b84ad07e2006c21b800100120854170803f14d61c143638db9073a07d459f82dd164d0e96249867282df05bc3c387a0823f30b41d183e4818b11bc4838ed3098a124c4f7811f07aa0f0c6d48579096e158c2b583a5018a061402b8ae322810e96026846b08a103162b585630ad2124c76984c5031e06c42bc86b309d611440628471074a10046168a9f1b8112de13683c39da6131424989ef023e11bc23e80a702fa0284498801b096e0f0c736859708a2031420044b7814e3b4c2b4840108a20314247c23f00d111be23e849308de19e223ec493059e19cc753816488eb4374040446f8c2e2b8a081c10321a10ffe2ef845087fb146432643d58d66124c7d98bba8757009c56a8ffc8727009c0118bbc870708441bdc06904650d7635f8e90867b1a1c346866e807b047c01e4321922e0ff2181c29d061e0dea176c06100d10b0e03480ee857f01a40794141839212dc0a042af806e09b214acfc300190a361b3836b0f9d0a260148ddb1e1d09d60e481c7134d096e2fa8f3483db018c4c78dad010626920cfc6852279064e1f982d682a7054c033412f897a245c52d412d938a20ec1f689bc825325ac6914087801a01940b28323010e115412081e911463dac18f83010d7a07bc34b857f139226f4491883b132a1a845918e2518e9021e006806502ca0c7c19183190602405c11d808708aa20744518f6b0b1e084435e81ef0d2e39d42bf89e5152a1dac0b189c9137a248c4ab89c7132a09243508b5502521c7a043c00d00ca3dac19189050b5a1af45294065810e01947a08091000207a41b5836700f20b3c096832700d2181447e80d7091d04b603280911e82021c03c800d00120b840b587070d921c1438b858f013225e400081e904220c8c1208f5b009a29d422883f5086e11643b5800103da04b40004065810e0194043800103d20da41b68241202e033206bc36d06ce064a032c00103d20abc0328ce4810f04bc04380d7080e0ffc2d185a1018e01ac413823b0092))) (q (q (ReplayFast.packedGroup 6 0x5267d3832311c5041e19085a881e315fc077c10f07d502de1e087790775018e05b816100c60764077826104aa398414a865b00d2420c3a340ef80c61acc0ec80b702c209847228e61052a12f40348447091d018e031856b02c2151c05c876108a902e62b583890019018e03180b704c2383c2a38ef5001a03bc05b825507ce02e4124814881df02dc12b816105b20b4c0838dad048d02de0b0826101de03c405b8553142e0e0c16183e71f2209a205bc0b701e2151c12f826100d2382c86e85ab03b2092405c80ef05860f9c0a4c38302b903c607780f102c20b4c0a4912b048d05262a3825f10de005412382d3091e0d7c17987e881e303bc05c8161137503be05b854709fe15b205bc26102c2151c078856b1e56018c05b8475001a30841c6801104be18dc3a081b2816f098403180ef07ce0584795855305a602dc15b8383048e09a205bc16104c2018c0788f2b0ad6151c800825f002a02dc07783e71c162cec5718553049a0f940a4823d05fa2f441344149882a22943f44063817205840348fc300c600344dc40f184c203c40d881b721ba3ca414a835e826311c40a440f18ad6151c078847120a21142078c6670cc2098476a83a3097a447c07782eb039902e604580b901760db40e882612206095c0348dad17c63e0205cc1610a8e02e42b684ff20d2440a05cc13104c207440b08547072202e410084bf097a15b44ee84ff039a01a421d911f1ff23ca40258d9f03da042487683fd08a102e6098839104c207440b0854708aa113405c81d302da006405b808f001a08040788fd70a2a196c190841d07c905b60988f2d00d209840e885471b5a097c0b6810708b504c62a3801100661a4c12f40b983a2005405c81310419074e13081d10a8e125410041618a8e13f42b684fd0a8e198c0ed84e50bae074c0f48be51db209840b041d383a613f473e81cc83b7198c32e81d307f23f0c0e641d3914e13f4331865d04c243742a386dd095a0ffa0e6c00d091d03ae07581cd0ad23c6435f89c903b6074c1f38e0307d5074e78c81db13861a7c33e830113861afc4f490a712ae419c38c41cd81d620ec2a989c506c6392c4e18da1039a1aa41f881d301220984373837f1245074e23b8e4b13860fcc443838103a611e21f9ce4b090a270a1f8ce4b13861aa40e690990f4a1ea43e487cd1ec6248c7828e570d6a25ec4438659139103ae08781d71c7e1b047c8800d09fe0a546cd80ea87ab0f5435586a113f50f564d4869d1359062e7ad818a867b38cc12242f5879a04ba170c21100d1065603b8991032a14e41d584810eb50ad63e087c70ec61c3c6e581e4856308c4021802303c637d426383cf038a1c14351871d2199054627785931b9e0542152c3cd08b107c62a2845d1fe21bec00c841f116e137433385a31f9d064e35e8aa882ef11242564153821e01940a9808682b3209c4a5804700923f520a9c68702a5014e0f480011336013c0298fd482a71a542d64149a0a2114a07bc5f9082103ce6f082f50df1028e1f483e480e30624339405981223a9c17080711d4e0f5400081e9036e06e434381ab006e028c07b80c7089603cc0c4811d09920524734815909c6021470b801b079a01620a4c0090002167423281990a9103ce7538009014603dc0638149064601c41ea836701e614bc25e833c829300045138b5303322bea079c0f707e6028c06381b9035603cc77140f786ce028c1b58327000207a412080a300e2105c34a81b90d0e06ac07b8cdf0992039403281f10802102c1f240f780e21a1c0d58691006e03dc26480e502a503de1ea8ea701220a940c481930312028c03880911d4e0a9420b83d50d1a06c41b6800d0a06099433490030c3a126a051c0911d4e0a941ea82d280e3028c66f8ea70012024417084fb005e028c0c482a507aa1a3434381b101ee10a40388b5705620cac0bb8af481ef00040a48ea700120244170840d0e0a03d45a780911d4e0a9459583d51752028c0c4868d0d0e06c401b812101ee0ad41958aed02ef25e4801866d093105260518ea700120f5458f84290291028e753800907aa028c58f842f1629028e1ea80a31762024475382e1086e00242148b9f08aa1134302843d07e1028e1b3836d082e3a9c00480910d0e0f54346866f02ee000415281e9037200dc211842f175204243958455089a0b4c04e80a3018e190a0bbc81b090605da21bc21100d21cfa20bc6950d0e16b42d3810f000207a4032840f891e165a205d00304c90f5620583d5059e2d1454c8001144a2be40cc87ba87ab0dac1ea896c881701a41eac2cf07a90f0e01b812107860cc21f8cb7d141a2eaa1ead09b00010f26804825e86bf0d7c71a43c381c60374470835f994a123a183c2250e2221ca177c8270096123a153c6bd1d410a8e040824685073ccc3ea427d8ad23bb2128cc2f1329084e355835f060e17ac3da841683c3177c2b585630ec106ce83f832681a701a4108896a819f1cb41cd88ab07923f02038c40b1a9601c466a8d550a1a328410c80cf1aa23a9c634802b19ee38dc28840cf99ee01c466a8ca10426033c6ab84f501a61c142068fd91a963a9c63440d38366353c0698ca1019e355c27a807119aa084c38b8db90f162acc6a68649151a0f346a58ce9005e14ec7f98251187a001c0058e29095e115c2db84d3086e103c21e8d5281a7) (ReplayFast.packedGroup 6 0x42f885ef0d6e1604312879d1dca07ec11f42638002428210ec21d1049087e02e809b063a07dc2fb85af1d8a091410f41a181361cf404d805d063e19f40d042538bb609462f184e482b702ec0ad424581763d2c0fb88cb04ae15c46d68fea844706cc10fc14300ba026c0d0ca291d2e429c6d58f1103f207ec123837d03524394136865b11fe068210ecb65129104fe123805c820f064c08340b986763d5a02ec069038604fc02e809b132e02ec03491030172181419388dd02820ba41418c6f00d20f1a0a0c1b911b9017646e813f01361cf418b814100d2392402e81e91eaa3684201821c80bb04fc05c805d053e14947b7884280bb21144f9805d13c105064b2829f104904fe09f867d027e1afc0a0809a83ff01a40e1c23311b904fe46e810f027d055672483268283160412840fd858a269a05cc09b017203f447989fd0282211c14f829b13f226ac2c08efd06ba39247828f1b07ce154c4fa898902aa226a0a0c0fd11e6026c08789f9053a1cf44d540fd81fa2374087809b138a0a7439e899481fb23740e1806901361adc2c0815d046502e605c82190172050407e81c391ae265a07ec0690bbe026c75d81c30176440c75d80630d5e03f423941c380c635b205cc09b0b0202e40a0c9f911e60a7414f89ab1e56211a05cc09b0b0a16042c490b501721a2c82040fd897a386204dc09b04fa03f204dc141013603f40878849126a0a4447a409b82c203f404d8a1d01fa043c0b08e49108623bc148892e8137058407e810f09621a7c0a08f1b13d2208446b81c303fe087c04d87a70ffe200c1488862843f03f408788250522242a0ffc69f10ae22fc61387fe838703f4087884711e60a44499414182c2287407ec16103fe03f442287e111e205044fd88d7214e392418f8a2913f21a643418681104227cc44c87ff0f4e15dc33a898720b625920a0c0fd03fe21143f088f11d2e058207ec1ff02c203f440c829f1162050474b8934828303f40ff8819053e22c40b088d7214e392418f8a2912661a0c497837d10c61ffc1f781a70f460d0439c890b070a0bec8ab891081fb07fc14c82931016050440181611c920c944218847214e3a5c18f868310920df407e87ff034e20943d182fb070a1ce4154833710550506514816081fb070c3d387d90ae61eac3d1848709421a8c18687350bd6049456d86151f5a36ec07e81410a1a1484314870083ff05840ff8f90843315a487141f59db63c020f9c6b112fd07961e685b6817f400405f41b9842201a447e413f827e20ea001c32b09ea194c29d83590e861d1438b870b04a6000c0f341b18002060c800828f04fe2f8c260415182a23c4c4c841ab81ca05b2082c0010209056e12a828b050e07e43458a0f02b60d2207fc56903e903f61b287b081ab14341834099917601e6872826c80b334cc2858d28808b13d42778d42801737fc26e8fbc80130dc47d8400186ce0db40b080011522002410c8b188013016458f80091f760114302800b15f200040f4836b06ce0904193404580022c642868a9109de0114539800b15f2016458f82cb15ee00ac0f287070d9214a43828db901f2002428081e9037206ac1b38fbb1f2e188450f824116a229340208df111b220442d28e4680b32a440228a73005600240008b190a1a01645888fd315ee16d42198b151daa2c7452a8011160d0166022842d14e50116753800880172c641808009000207a41b481ab03620d9c111800b15ee011402c823f15f61f7c42885df051901660058af7008a29cc7e98b11085a2c7a022c301000207a4166823f0721002e004800b1d46000416e8223060207a41b58b1f113e183411f88c480170aa4180800b008a0b52005c00b14e501167dd8008801704e450f40098016002456b8a90801701e412282630fc60db41b480452002092402c80090002032c03180990b2a002c52380d50a1d002e02c859506da0da48008001043e0024276802901fe2a9c2068f7f0f721c14003800b0a6603f204cca69157621e45c94045808a0c041224045808a099c573404580b2000410f81e904e2099c11f809914a22a641e581f3008a2cfa133c26704c71a543438251821e0572122c00103d2123c04cc00103d20db41b382450b2e43743d6405980b22bc403c8a6506da0da48008b8f16a60d9c21b8ab7013209441d5407981220e0202cc059049220bc03c4059849201641314391913e0a321c7c4ed1e8d0e36020802509da143441a438180b201e21bfc5c11f790bd625e844d025e0f4417a84bd087a1114221839f06fe412422a838120f62e1c203865f092a1dcc27e8fb887031a345658a3a86ff20b4525435f8cbe19941fc430b89fa39ec5c34303887a0cba00cc43d0fd600641d942fd80ea01bc44342f38f96388c397830a85d70c6c57f42c397da33ec67e8d07147e3fda14ac29518c50ade048805b07ce29b214ac211046201a45e4426989ca38744f1867080230fec1c78011002611b2044c08918ee0efa082c0e502b1040e856810502061f6a126c059198d065627a8194847b071c18141cd8d6607320e4c1c91045018e0878062841b060c02c8c6a8403328c12341ed9c1221520edcceb048d074e1868fde81ef138407b41d1a126091a0e6c6350cd506de191905c82db043c0b641b3821e029c0b6c26d00c6098a0b0c88912dd05762d680650b4d)) (q (ReplayFast.packedGroup 6 0xa4635e85a6851f0034136428d8caa0c9a145c5e30bb63e3a127c4f5049d0a0e791851f000109a61208cc1048d0006000826884e300041854267800223a20f8c00103e105de000817684970004481424580020a8a0acc00102b102060008080844700041a1421f80022382043c001010d085e0008216814b0004052421d80020ab2064c00101910866000824a837b00040de420580023012100c001121d07f6000820083f700047ea41f7800243820fac0010a99042e000810a83a700042a541c1800212b20dfc00121ad06ee000906c836f00042af41a380023fb202ac00100a9068600085bc833700045c341938002277a0c5c001157d05ee000879c82f3000475f417580023a0a0adc0011c19052e0008e26828b000434b413f800206ea083c0012149040e000817d2276060c02a4045988e316c6318bc9008a0ac207ec637208103be28d820480eb03bc03a40bb849a01a204dc001020501b605e82be80bb05e404d806d0b02086404d806d01fa02ec02e813f03ee1fe442f81a9035e16047b38813021e041c130818b195d04fe04d80bb02961a0441c8dab00da16040a2813f1546043c89d82d905a2170c19882c68297000404d806d0b02051409f8aa3021e01742d68e911eb60cf40fd8ee50b7a0b620a2c00100da051404d80bb0aba413c6f98fe100ba043c0ac8240828b026c02e81e903f208ec0a28301013601b42c0810f01fa02ec0d0815d136a1a6435e8dab03960ddc89d874f0e62052c0e583770ea61eac2c0810f09761d5c1f3899308ee0f642d4414b93ea3e2c4b1414586e60dd402e809b03f201b42c0810f01fa02ec0d0815d0d7a36ac78385ed2276052c0a28989069e27f20a2cc270289052e4b4834f128505168198e8707ce11dc2d481911fc20984735406d81fa02ec0d0805d0136088c18081b3038e0a84353814b063208747c581251996074c33a806d0e661cbc08b87a70dde1f5c0a284db00b61744120836305ae09b440b826501521cdc0ea81870ce61d342f6859920d5052e0f4805d034202ec07e822303660a8435381c706020c64120805b043a04942f5814520aa1ba437785d10ba61cbc3ee836307b6052c13686731176201a0a5c2e51986136a0a1c4ef186503f602e83230176017404d8267044502ee05d80fd043e255a07ec0bb02ea03f408781a102860f5404d817b02b60d840c981bf029606dc4a4896912ce3dec4b0862d150a12942f487530e96068c7d68739033506de0d080fd021e050c0ba80bb02f6056c0c981bf07aa017404d881303ee15c42b781b70e721cec3a581c113560ddc18085af048907061b081c1135a26844d1862d094e17a43d941c1862226da0dbc0fd013601740fb85710d1e406c124815b0342043c0a18175017605ec0c9814b06660aa418c82f883270f5402e809b1132220444e88711136224c0e38813062226dc25285e911223e243a5415b82f605d407e81a100ba026c0ad81f7203615c412a89731312260c6b1805b06323faa0adc0bb01fa017404d815b128505ee05d80fd00ba026c0bd815b00ba026c146894282f707040d0817b017605d407e810f02860f5402e809b032622040e3837710e21d2c0fb88a10e720cd480d4193838206840bd8175032606da0e0c0bb0286017404d828d12d106de05d81a100ba026c14689488327052c6f287530dea35c20bdc05d01360c042a0801c8177068405d899482f306844ca40bb813605e412c805d01fa0c1408781a102860f540e3817506ee1d3c39886ed01760494191817b0ae207a40fd82e30bc20aa416a81171f6105ee087858b1db208fa0bcc30501fa043c0d0814307aa071c0ba83770e9e1cc404d901b03d20b8c154805d1d7616142c480bb0bc2310a0bac0fd0342017404d815b18dd02ee18281c701fa043c0d0814307aa026c1bb874b0e7202ec7aa901b0ae2092412a856f02ea17ac4e4817910ee434c44841799e0225ea0bac89b13fa3c044c440bb860a03f408781a102860f540e383770e9e1cc43a986f503d2332c171889b13fa0aa404d80bb050626240a58d70828703f40d0805d0136056c637814314862b4c124806303d206dc0ba88811996226a0bac2db003a043c0df8125132a332c0bc8989029605d20bcd11d13ad05d63a7874b0e621ce419c82e68287068404d805d01fa056c6378a4315a605b403181f7012206dc00e894310e225244b3814b038226dc3a986f5023605d207ec0fd0342050a07ec05d013641dc07e86bd013616040ae800100ba09c407e817902f6026c1458193047e091c2b081f903f60cc42728f5b03fa16f416a41798ace064a07ec1a104e205e41458c6f013622d407e417983420a2c63781f5132a05e4443428d863215020fac271138d05ee0d0828b18de09c404d85810b1e01742d686eb0d321a0c35e828f052207d400e80fd051a05ec4d341f586323b120bdcc6f1d863aac0fa817b139107d644083110ead05ee3d7875502f62a144b9417b8f4a1bcc3d1873903ea05ea148c98913fa226c47d89f4851f017404d85810b5a1af437581a1051631bc138855320ee007407e828d110225cc4d68c81134d0a363ab89c281fb01747af80fd125a255a145c09b0b023b740d7828b1ed624e2145c05d0136205c2d182878ac2159c2c082551dba1fe40d781fb09ca37442e3834a84e3017404d832304cf) (ReplayFast.packedGroup 6 0xc0c5c58e7304862b3417b8b2505ba230200cc08d007e005c59e8139011a2dbc01f8aa114221c143c580e70489005e00880190c4202345b18027059e2dac53c8017084e2d9a00bc0270022170421e830300aa106400b81111d66417c1d64019807e00440808621020a29fc2158b790b8210c45cc801915822e2407d8b96820b0b3c008410180220b3c0138621028604042158423150504065408431174100fe01c801102020734086803f145e28cc01382cf147210c450a403f8022041401f81e516f218840a1c43d08a100fe082816b006200e40088309154a2dec072862105c200bc035906500ce11542288ad1007e011c26284c3160a06f40a6826f0285041601c816b0022062c1848105059e2dfc2138a7a831700440f282cf085629fa086c101007200440868a2f1466009c51c8423086228d41bf8a14821b05ac0188101007200440f88309009a083453f842b16f210f41818b47021a04440c58066841b05ac0348f5b0786027412641f182d6039417741e592ba05aa0e6c03902d62e0c5cd895d1479040601c816b002204047dd8b6312ba2d6a080c16b00223e5c51540fb89e61dbc1d840d3841a3d6a04ac10909823b8a01cc0950072085a04ac08d05460a7406984ed012a0e52069c0d30d8e1d6438d8ab881a70a6c0f880d3157102560b584a10d8e1d6438d8e2f12fa28645378ddd012a1e140be89c303aa056a01cc16b01f600e43ba801081f704045b1816b039a08d407d842716d604140f28a2b0eda1da4010870f0d96297426781e7154107965b1816b094a04141528a2a839b04045b1816b049e039c3c68765039a2b3415481e514550aa625282a59f822dba127c011059a2c92122c011046a0b347518b24846b05ac0088f9714f10406211842b046a039c3c68765020108d6122829b0eda1c3c1278235142229ba11ac16b046a004214fc2a90021093e0b58011150e08d612782350551093e00882cd1659091615282450e0a1b1c1ca824e848b0a940b58245053d0aa61668b28854b05ac5198a15046a28e2127c16b049e0a7e53f81051505093e00882cd166109160088069059a08445358a9682030e540e6810102d62a1c5cd8add03cb03941ad416b853a1d9c25e81e5048a10c42158ba1049e2dfc5d683950eda1c3c0b58ab509722c5a122c24503ca2a0c2118a81049e29ec14f8a86849f093c02a829c853f0794276816b00520a7c1c3424f849e09140f282a5171a10c453e42a582d61df43b18759048a07941528a8709da1d72152c24f03ca10c45d681e509da25f2127c24f0ecd0a8621f8144848b128c4e087671b621d9c12281e500220b3c72585b318de2b5c54e424f897a0a72122c2cd002107960088ac3054504061ca829b1479039e2dd810114b902365618010804f0bd4008c4a7048a004401380e7011a291479d8a4914ce284c50887050d8e22ac52c838b0712003c26c83ad085a10f4530416b80ba293a073cef7004d02367538027804e00440b58245011a039c12782a114ae2dcc5b58433084a29e45b38aa103ca1c1471d41e58d8e1d8c0f283b116bd07960848b8103ca13045ad81cd15990a86127808d004e05ac122842f08522ebc5d08ab51c761c14363876305360ec4152424f849e28ac0468b6b0022295c07382450866109453c82a916cd093e073808d048a093c2178429054228e45d082a99eb60254106c049008e0832127c245011a00442178a6281cf023412280e7049e10bc013801114c6039451c40e7811a0aa415680270022295c53c80df01ce016c881821e855b016c0138011048a10bc21482a114c62e8401b80df22061caa154c08d048a0aa42198b6a8553091408b82a0854b2e3402a8b7e849f009c0088a5701ca28aa11ac18901350236046802683e3017451040278022091452f8027046a2de40f88b63086a337c53f423588523bdc5b14027804e2e620f8c0111dee297a013c245085e10cc5b18ea714fd0046013824502d62e5c0088b99155a07c42198a7e83e310bc5b1824f16f207c4005830883e3093c5bc864f094e07c45cd886714650046013824502d62e5c556801115ae2d8a008c24f16f2004411a8b88849f10a421c8b62846b129c43e8c670eed085e02e8b12839b129c252893a804f009c10b808d897a1d9a013c245085e1094219802716ce3a9c5404027811a091432784f1094e009c0e68ea714f6192411a41cd82d612942508b5b14f210f45a689e7039a27aa013c2a514f22a843278027160207c45158f371e2a093a0f8c4a3094202540b3848b03e23aa2127c4a7094a010c114839d09a2093a152c4a71d4e3cec5378a8710ce285211ac3b514f902360b582a508722dca02ac43d079a0ea411a808d098a0152152c24509ee05ac25184a10eba10a42178b95174e2ebc22e84bd13d90a8e02e8b00842f017458b4177838205dc231863908be147410b416b80ba05aa0f2c43d03c90a7e6f6839482d70a7c0b5824483e31c3c3cf416b949e2a4c1518b171daa2c040b58b0f0e0a1d8c3be8b09085207c458942a3885e3b5458042a1885e10d4541429f84c2091414e805d15ca2c6c7a08a93160200bc6ec87050d8e1d8c1dc8b09054a0e54582429d80ba2c3a14dc4a7094a42ea122c05d1641082675d82450411085e326821682f305e416a42998d1609ac79c4293839640da05fca03017d)))) (q (q (q (ReplayFast.packedGroup 6 0x4e42048b0b1422225c3828707038a046409b86c70d921b1406780af00f601dc028400b9a6604e40c88bf5192a2fdc011807f1a02063468e803b001634a40cd860d20c101fe64a807f00761fd203fc2cf1a6e34cc64a84ef03222fdc09c810917ea2c2c16481211a1e33d400c8a110b6a1c2c3e98059087a067c2ea86510c96191c50887070d9214c426585070a1201fa0cfc6050ba6113c72482aa80b306445fa8d33192a284438386c90e0a1b1c2778bf7027210245858d2900b2225c39688ab0736135c06786070c1615d429c853d00fd066e3ba8d36827334c409c8d37033610b462e419b827234dc6988ea70852347209cc19b027231740c68ea31a3904e60c88bf50272066e69882cf18ba10ac0ccc4391a3904e609c8d0083233cec3948068831b08bc1ef411382260b5a0c5cdad01ba042a0bbc02f084105ae016802b205101c62f4807082cb01746994163848e070a0a8c05d11850536015832c82931c1c364852b09a21ee20a1cf6907b904be018826c824713d41d540d18462054200fc05d18a9001e06884f51ffa37d43868007003d041618081051512411a082c1050602137427184e120f9041609786b700320c0431585a1028613642f98145020a04bc09180110321050e772812e82470c04091810f00a904be18090fe82470c0409190ff0602048c35b85610ace41c40088a89003227dc471819b020a06446d482cd03be3142091c30115120c4a08ac65f0cca0512088c05d039d043602380490401041625e812f1fca125431e817681e300440a480f10203004487f40fb85320812078c0110bde45547df814081df043c8a783270d7e0572046c925011a20f2073c1450c7207d2069c0d31295035e02e8c588193008c74940c5898a0772052c3f90415024e4b58c9c811b02c4149408b847e091c02587f0800b0014109407f800a3c9a038c0051b8d014600286fc807300e48598c8e807300bc0158c588033035c01c807f0cbe1994248843902ca01c40d98ea504da22ec05481890302022c00c805109b2137c27080930f5a3be416f8a31221e0b2c2fe811480a3006403f843902ca09b40c081890152099445d80390cbe3a94046910f03f6014412c80a51d11014621c816500fe3a9400c81b300e200e4332806f12fe1eb200cc43902ca099401c807f0cbe199423b830100e217440d98ea500de014400c808d029a438c0a2881b103e179c1018ec10fba1eac2598e870a8502360e986188033014421c8165117609b4054807f0302061c045824102b6006c13284df0032097a028c08b048201fc21c816504da062405482650072197c332849104b2023426c84e10b120704165902b00a1023603f843902ca01bc01c826504b2197c77c88bb04da02a40c0818702b6006c0c4808d036a02960918250811b056c0a5844e811701fc21c816504da061c0c080a904ca22ec01c865f0cca01c40d9835f00a6022c13f828b007d022e1058ed7014a07f40a6407f887205940cf90e31e460c0403880390ba206cc752806f0bb6177c2f182cf059609b445d8fe1015201fc60c880f102a1eb440d881f0bd6090435281c900b6119a03fc43902ca00e41678fe104ca067c871807103663a9403785df00fe1eb440d881f063220546d0834080ff178c2ef85db00fd01c601c8ea50116035c03882651f0e2a3c0cf86350b7e06ec2f182cf05963f842ec86d900ff0a2c146407181ae00e4167808b036601bc0f981b300de101c322806f0872022c1d080c4807300e406b4055847e0d6c123403980de1154191803880a33e3c7a880b8807f09fc0d1403981ae00e4136856906c609b401cc0a90071005e2be8016807303fc02882d700aa061c01f80391d4a0d8c21c82651c0e01c404690230c6e01fc133408d9d4a00e401f805506c60994050910f03f601fe19f814080e3138484b832680ab00fc339856906c501460458070807f00e403782d9031204741698e8b0e82115201cc039007e014416c807f031244ec571804f1dd5014601f803900fe06a40d781b300a2062408e82c91be62b8c63b80c880a30c6c01f803900fe06a40d7806f05ae063415c8491003601442d8403f807206d4037803717d20bac22a40398116028405486731b6607ea013c47b10ca403a00cc2bd215d005e10581408023004400b89f68023188400840178022188400b801109fa1814130838300d2165c0db867d050a00647e2887f09120d1a00cc011002e01a42cb85610032068413884fd20a209841428ee5036e168435b80a1015243ac16880ef0c82096c7f2844d098a063200cc9310135005e008810f0c420742008c6b70ac2159c8288625002209847a086b706023e7402e88051d4215f40758017074e403484381db089606e40789100802f11647df81628023043c2b385610d6e01948384005807205ac0088005002e3e5c5ad4017807200145c1803f12aa2a92002c019007e02345b18aad002e2d0402d8005045a00440138b7906fe04e453f4027885629fc14f8a6b0f22039a00ccacf0032009c02a8bad08462e9202ac055004e2b3c00c8017007e016c0b584a7046204140808b8d01f62ebc1308247162e127c0cc8ad88203108c0808b42820b0f34434824311bd04061138b1280ab009c56780191562108c55a4019802e00fc02d8011094a02345b78aa1167a08c400c8b67087a) (ReplayFast.packedGroup 6 0x3ca042ccfd1a0e2b7c67d405f810a0c0406a805d1a46346428580130c0a207464783830a5a1edc3de86c70daa02745f88247008622ac01188f107da017a04ec05d0c0a02146918d190a1602d462c8301091e012c7ad8085060201746918605103a346428583830a5a1efc38780b518b2323c04e8ffd1869027605d80e301ba027410f408580ba348c68c850b0026181467d806521e634942c985270f6e1b1c64780d3019614fc5f8806906a2037c1088ccd18b21bc41cc8c351a36021405d40d380ba348c03290f31a32142c30280131a4a164c29387bf0e1e323c0698c5901be28445f840df991e0194692859300d208441d240d380ba348c03290f31a32142c30280131a4a164c29387b70d8e037c0348dbf042233343788399186a346c04280d281bf004c69180651a4a164c68c83cf17e1035635b85ad0b52019447140b5822e00e47ee8c8e814f22340dc40818516061408f407d8b463b940d0817880f71a0c21f81f680c7004c004c00908aa018c0d589290cee00241f3819880c703b40318ad3017a0194131826511761e0a031c6af01da177c0d590cb00f601940318e8f041101ee00486af0bbe19cc00c8836808b0284611400981020114004807b07ee06ac1f3810f02c2248c4de8995138a02d40e380df11ba029c313819f0a4a148c368874f0ea61d2c22580e50dda1d2471189bf1d9e09ec5aa81eb024e07a406a807d1f8e300c110813d02d20a2206fc0810311029e0b0810f11ba248c4ca89c50ae6167a040c065001209b2022c00903b206ac730400980ba029c44381ab0102002477b809b00ca0c041cb811b0ba20112040c3f70102421c0a0400980ba037c0838ef70c0a020403d83f70356032c3138bed19f600240d19087199100260d5807b0102189c67d810f097a34141618995138a049c35584310011041e040807b00ba189c68340df810201ec02e810f062618ba040c1ab04820fdc087818900ca06ac04082651db20b3c26184bd1f2e037c0ec8107004f017401341898356091a0bec4e91b9e063a030c0a700c105ae032824682a73a4443741338dfe39cc169411d8192079a081c06504d902c60588c750526040c3a5410b82d6312207bc403023903be6f781e681d3042c0a240bd83c24172032c36300ca3b540a9406586c60164447806480b323741bd8069017a03a42d686bd11ba01645fb8f6900e903a62c0805911b902f60a085a90ace10546d78285111a172415382570caa04cc1de82bb1cfe338407b40598372016430886b701dd016618d80590d7a115202cc05903720c5c03484150b5a02f40b080e880b30c6c18b81b90b52159c2b48f6b08aa1af40ce80a500b224f43c44059802a043c066887500a63bfa027c6cd040e013c02c411d9b42004a086cd2f17f1040e7118edb04f103ee0868f5a8037029c00d40e780ba1b5a069c00d1dc5028e8a382a081433e6c11b822b17bd00be6fe8a8e801b00bc00680f108a100360178451014e003204ac3d308010036310800d1dee140c050861b0c4600dc164802f0312060c05184c908020474498810318ee025407d841a814700bc226409587d2028c5b680e6801b00bc7a0800d00221142017c0a701a6060c0be8dc3027e028401b81a702120254164802f089639241208c36805f115453a88d70c4600bc008897e834f069c05380d3089639240d48327126209020d4c2c9126222820d3c0a1006e1154081825a805f3a2463b87ad026d0096012802f17a5068e112838c82cb059403441218c7e0482064c02f0191067e355823c82e706d40b940f789ba03da0cdc05d04e5066602e8a08832301747f4418d86de07b20c5c47f0b19041e0de810682e7069c10e408780aa01a47e1808680ff05cc242807e82e7120c4e441479cbe153c7aa410b909a17fc2fd871281cb2b0c75382d880c301a403080e5013e0932030c0e300c2037408587f681cb290400dc069028e021435c80e5003608ec10789b102ca1764132416581c6062a00dc0e300c203740428031003609340ba805d1dee22ca0a3c94b1dee03940b287e501c603740a3803100ba10f41258d3a82cb051c072911302ca017423089bc828f252c77b80690422051c02e8a77021e01a410882ff02bb25ac692414781ca043c8028012802f00dc00b826c826f10140a3403b993e349c159896a802f00ec09b800d021e005c00784550d7a0b2403281531c9230dc0ae8ea11d71005e09b82af0076003435b810f001e0194043815d1d42005a0a3cda1001504e6203800a826f00cc0b1412184ba0d1202ac05500d10466285838e817b16042be857f02e643a2057c05d17d901ce039814680ff0064443407b9c9601b6036831f11b901b603683e703ae084415f80bd1c9201d2036c07b00fe1a7403688d71c92274c18f83170e7a23944ac892505e62d6203fc06d1e5639244ea407b80da043c72489d080db3cac08788d7096a12c40eb831f062e1cf44e3807b07ce01b403a407ba0660d043d488bd12b624243e68b5880ef0fe43014059882a25dc1f14051809608fa010c05d1a25004e02e800b8026002c09c819104822e2c0104013801604e40c8824704820b3c1648b8b1a6e33d42da80588017002c62e8051002634dc21a81988027064409c8bf70606004c3ba8cb080a3002c010cc5d1a663254277819117ee2fd469480430042)) (q (ReplayFast.packedGroup 6 0x84479d815c803f007c02d80451d4e021200fcd43032e349464e801f014225aa00fc069042231946a18c9d00563fec0cb8d2518ca00b46a190f3070d005e4a98bcd0452166a008c413087e064a007c01f00ba0044010809d17f6005c5f98539001e163c5e983930f1d005e035857f0132005c35f86b700d640f41f38029003a0642035c00f002204aa00fc02100d1003e010806901e2115400b800f01e20f9c010802902a900564ca888706a61562007c1011dee0054007827d1f8a003c00a809b00ba007c01088d2803f33ec00f84311a09005608280af00420272007c59700423dac45184550d7a07bc052800f002a01ac0298efe801b003401b80c28107020c02e8cfa814f14e411582b51f91020e79d80ae80eb091c1198074809f02f419180bd009e02dc2ef844b091a432c07f805d00ca408c33980fd0c6218cc23b80a9014e053a027c0b72196177c07f805d010602fc84b844d0d5a018402740b7817a137486585df00ca03f444183e1071502a625e800b016e1b4c05c403d815200f2055c0eb04d9027e032908280f71a3c03d40998022169a01fc03f0415024e05d813e8107004404c40818b16437a03cc23114223c4c0be40018bbe114400c800080a305dc064810a8003019413280ab00f2177c2ed85e304fa019404182150002197c33281150382180412c85510126055424b80511c86069442e4051921a0022000c083013e02ac16585df0bb6178c13e8065018a1a04786863500023924028865501020c9a028c2411b31000679180830bc6176c10a827d0002014432a8081028d031603286710d660262055c2cb0bb6178c13e8e670c6e368c3ea8121035a11ac1298cc10d5a12a4028409981560184009400182f609f408a828300020e7c0284093813222ec13283c9048102160498d248013002404240c380123ea2060c00901f502560048094810f002404340bf801204da05dc0090189026600480988173002409640538012014a058c009066102ae0048da0813f0024872409d8012419a046c009170901fe0048ee280f300244cd406f8012209a036c009202d01ae00480aa80cf002441d40638012100202ac0091091014600480f6803703bc1aa40098012043c4e24009803600244e4401b8036014418081b32192221a00dc05100da2652004c05500360a040048055093a01bc0bf86b300ba0144036830100c6043c17e89950d56046c5b48781024a25ec07689570c6e03a202ac9c300a201b4180807f033501460ff801b048d012e00d8054808f006c177403580360562019c01b129500be019826d006a00cc25e801b066201ac018804704d602e40178264808f00cc262879902b6011c024895d0986006c4a58eb104ca02fc20082910af6054a01ac01b00d600d411f82cf06621774019901707ae01e201ac01b00660d44028403380ca123c0088027030a2aaa013c01b08960cc419784bd009600d401980268097006c035806700963882045c88d047d01f6004879a80eb005c478405980ba2fba014c9e9132a01644e180750636008403a830100260fd403e805d00c6419c01489bc80fb018c41d407580c620ec03e802111ba01741878c5280b301740e7805906de00841808b5d062501664e484b1004201740888301123211341a7908d061e2322010c0111dda27240088f4f1f72027408786a1013e008435e829103de15bc132826d1176441c03a90bd02ae407c0ea805905923d4c0df8159048101d600885a907ce022c04e836f208e043c02e880101622182010c09d0d4200442d483e701160dbc823810f00ba01d40488021102e073c02e808c80430274010834f12f5008600882110b1e017468a8021191a13a40a48ba2813f027400885a907ce022c1b79047228a270c04e80110b520f9c7a78fb9021e07bc04f809104d9027e1a986a110763b84491409d943a2652045c323002243fa042cda1027101860048406803705b404f816500c2006c05d82d480373bdc02e830100360194034823b0422027c0318085017600e2030c16d013e3e5c17680dd01c601740308c8f0fee02ec0ba8c470856325a042cc9b18fe327464785931299017e302803900be25ac64d811919210146035812f00a2019a03ec10f05de01d6008826c80b300447488fb9011500a65db89c6802f16a4008c01107ce005c03a857f1f3a115200bc01107ce016401480651c9601f476a805d0ad2163c10880850f12041400b408580ca043c0e8402980ca392c061903d00220f9c153805d0ad2043c11f81e9139220ec4ca8923137a1a848998378802f30c467d80290109004604e857f00fa032c1f281b500260fd4008801718ee04245164011813a15fc00985a307ea15842b38131028a0044032807d01960f940608a030435004604e801307ea004422a40cb81860194123809d0026159c76a854507ea168c2bf810f010e405c1e08131028a21b42348026818701a403281c2813b027405ac06502c5027602e801300ca01a411f81e90642392c2d1805b0ad220344de89c9132a02cc0e580db0dbe1b8c711875116460c54491828712f501f6032807d210e103a03ec57f013a01f47ce810f009a3d6c2b480650ace08e203ec09d016a15fc28e810f009a3d6c032807c816b02740348065047d02760b58065013a10542cb409d8afe01940618f55073e36bc02c85a30ace) (ReplayFast.packedGroup 5 0x904281803700ba0c8c18f831905920b2c012895112a6044c1cb8a9b0b9a05cc7e8864120b201ec1248329006a006403083210b06051201ac27503d2248c05d8093037e02b434c803b04ee191401a8356806f017404b40358e46388c3d5874b1d56057c02a4033805e00c600d8246805f006c0e140239c7a007a00dc007003500860328196803702c401082e111ba08ec3448065003600ac01b84c51eaa00bc136803100de099463b804904320b5a00dc06500ba0024005801b020601bc1328033006a0134011814280433cec010402784da033404f9018804301ac72582e1004e00844ca402785b2009c22588dd0116017402f402185c2016c4b590450105003602e801e800f0174003804b02c6001e1678065003e001c0068e990ce62722003c0c10042002425e802500e208cc0034021801212f40058071005a003a003cc9b000e3bdc010404184aa0102016c599005901d63f681c520c222ac7e0839b016617a46dd86e101b101ce123824105e201da038c087016901ae02e8008804301c405a801f004a002c03585930042326a038c247004b0194038801f0016003c2c98d23193600947798e3c80e3019400f800b001e3bdc2c9810d056e30e2007c00f138901ae00788f080d3003c04a4063801e0a3a030c00f01c10156007818c808b003c3a64043801e1b42020c00f10f500ee00786c2806f003c031402d8b26007a015c00f00c1008e0ea8f528013003c0044021801601d42c981288037003c05c400d80ca006c007800d1e760a3a006c0650019006e0068007803600840038ea70075001e1678ea3001e08cc12388f1003e008c00580070219008e119802312d62fc2011c00f0466091c478839312d6007c4c887070d921c243e287050ec613d469185910046346c29c8123032a0edc2ad81670b0e115c322900a8047348c67d8afd07ce36e41d780231a3221a466682cd008221ac16e8cf280471b1c0218fc111561fb4093813b016601cc06740218726007c27a8bbd18760a5c0f1870d0ebe3a8c7178c3480373a9c00f8ad717e2008c0108d210c9e006c5708d1a803700ac00f8ad7004234843278bf1004613c42e8801b19ce00b461a8ea91d961c1438484d109aa14dc29a86c70f8a13e46ce86a307ce2bf46e98a8d078a3464455804300e20e72016c02d02dd00ae00f8ad7004234843278bf1004613c42e8800b0036339c01584251a3e00b608480370aa2023c006807f011204cc0c18dc31d6206c2015c18b0ce60152010c0210053003c03e4021803e2b5c5f88021186a002c0688d228043008c00f84f1011a346c29c81e70e121f1471c8d08803f327400f8bfb00d2))) (q (q (ReplayFast.packedGroup 4 0x4e00c81030422006c01080511cca1c243e2831f0026008c60b85930aae3044000801b00b2005c78e8015008a30540c088ec8047005c16b40198032084400d802100a23994386875f00ca017401140198042006400d803b0482005c16b810306320c8c18f802b097a0c84227800100a602040308fc5092a028c66c8dc3099900ae03280210422006c0288e650e0e1b2408182410076099402488bb063e005c16b80370b2a4434000804b1af609a402b851d00d201041d6802b007a07540a5404b8b2a194c03c403787ce005c16b85d1006e040c0488211003600840288e650e0e1b2438286c709ea0c04690814d1a362a3403a8d18809334248868d5d210e2a341e280a71abd00ee00d805d004900de01080d6803301746914017802e3bdc00c801b0206070a01ac0290049006600b8ef70036040c1234017803200dc01d8065042200d400b88171fa1005e00d803700760b2c16480168077006c119403791ba006c12380650032205c00d8019048e0b2c0328503048207e418f806304ca3e341608cd901cd0066019801900ba019400f801b05920b2c414811d0e161d1404b8953022600d454d8fd1065200dc1b7835711ba19441a640378b9a00d446e8327044606e428b8fbe806b0ba40a040198066006c1648065059620a408e870b0e8a) (ReplayFast.packedGroup 3 0xc8c0724009800e017401c801b00460844302800902320032004c32300ba022c22580088007000c74c40238006326a00dc003191d00660018c46802f000c64c401580063222009c003191500460018c9e801b3244001c00d00060194017400d806601740068003002e006c003826d04ca22ec16b8ef7000218840dc8295004a04d4218815100a63f1482f803d030e00fa006c8dd000700c4032800d000e084400d802100a23994386875f0e36006400d80210026000c0148c148007008400d81030032004c0118bcb00b2000400b8bff06460c7c0a681711822109c001826b18262fac2e08a8f08d201840a2801100e5)) (q (ReplayFast.packedGroup 2 0x547cb80f9003625f43ac80f50002271c0338957139226542dc800480170024008802300ca003c016800b0042006c014842f002d002612380130006011c058806d01560074545802680070024001862103fd000e027805d1392003403280c7003e00d4001400d8012235c4ca805d11ba0c3c00940098012) (ReplayFast.packedGroup 1 0x5d0046000400180428003001c02e80230032000c004806506320c7c00f84e9001e164400582cb0206))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27297 : (runProg 6 (evenMask 217) (s27297,get4 s27297 0) p27297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h38 h76 h82 h86 h88 h90 h94 h100 h102 h106 h108 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4553 u36 36) u38 38) u100 100) u102 102)
  have u81 := (R (R (R (R Z4554 u36 36) u38 38) u100 100) u102 102)
  have u33 := (R (R (R (R Z4555 u36 36) u38 38) u100 100) u102 102)
  have u97 := (R (R (R (R Z4556 u36 36) u38 38) u100 100) u102 102)
  have u12 := (R (R (R (R (R Z5012 u36 36) u38 38) u76 76) u100 100) u102 102)
  have u42 := (R (R (R (R (R Z5754 u36 36) u38 38) u100 100) u102 102) u106 106)
  have good : Claims4 f s27297 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4758 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,Z5855,Z960,Z960⟩,⟨(R (R Z2079 u100 100) u102 102),Z6817,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z225 65),(R (R Z5139 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1168,Z6147,Z1168,Z1168⟩,⟨Z2358,(R Z7176 u82 82),Z2358,Z2358⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z426 1),Z5309,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,(R Z6363 u88 88),Z1394,Z1394⟩,⟨(R u113 Z2575 113),(R Z7505 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3465⟩,⟨⟨Z706,(R (R Z5671 u36 36) u100 100),Z706,Z706⟩,⟨(R Z1655 u94 94),(R Z6590 u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u127 Z2841 127),Z7758,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4812,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z978,(R Z5975 u88 88),Z978,Z978⟩,⟨(R Z2135 u97 97),Z6880,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u108 Z3113 108)⟩,⟨⟨(R u86 Z281 86),Z5184,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1202,(R Z6195 u82 82),Z1202,Z1202⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7226 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5463,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u90 Z1433 90),(R Z6399 u88 88),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2658,(R Z7527 u88 88),Z2658,Z2658⟩,Z3540⟩,⟨⟨(R u15 Z737 15),(R (R Z5717 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1809,Z6659,Z1809,Z1809⟩,Z2888,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4870 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z6026,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2219 108),(R Z6982 u94 94),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z341 79),Z5241,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1271 90),Z6234,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 Z2493 108),(R Z7289 u82 82),(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R u127 Z3300 127)⟩,⟨⟨(R (R u12 Z588 12) u44 44),Z5587,(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨Z1493,Z6467,Z1493,Z1493⟩,⟨(R u113 Z2727 113),(R Z7563 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3596⟩,⟨⟨(R u15 Z761 15),(R (R (R (R Z5756 u36 36) u38 38) u100 100) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6720 u94 94),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u113 Z2946 113),Z3810⟩⟩,⟨⟨⟨Z173,(R (R Z5092 u36 36) u100 100),Z173,Z173⟩,⟨(R u86 Z1112 86),Z6079,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2328,(R Z7091 u88 88),Z2328,Z2328⟩,Z3211⟩,⟨⟨Z386,(R (R Z5271 u36 36) u100 100),Z386,Z386⟩,⟨Z1356,Z6290,Z1356,Z1356⟩,⟨(R u113 Z2531 113),(R Z7380 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3394⟩,⟨⟨(R u79 Z659 79),(R (R Z5619 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6542,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u86 Z2783 86),(R Z7691 u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3641⟩,⟨⟨(R (R (R Z886 u17 17) u22 22) u26 26),(R (R Z5794 u38 38) u102 102),(R (R (R Z886 u17 17) u22 22) u26 26),(R (R (R Z886 u17 17) u22 22) u26 26)⟩,⟨Z2027,(R Z6763 u82 82),Z2027,Z2027⟩,(R u90 Z3006 90),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4774 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z965 u81 81),Z5870,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2083,(R Z6829 u94 94),Z2083,Z2083⟩,Z3080⟩,⟨⟨(R u65 Z233 65),(R (R Z5149 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1177 u88 88),Z6163,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2367 42),(R (R Z7202 u82 82) u88 88),(R u42 Z2367 42),(R u42 Z2367 42)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5433 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1402 12),(R Z6371 u88 88),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u49 Z2596 49),(R (R Z7512 u88 88) u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3491⟩,⟨⟨Z715,(R (R Z5678 u38 38) u102 102),Z715,Z715⟩,⟨(R (R (R (R Z1759 u97 97) u100 100) u102 102) u106 106),Z6603,(R (R (R (R Z1759 u97 97) u100 100) u102 102) u106 106),(R (R (R (R Z1759 u97 97) u100 100) u102 102) u106 106)⟩,⟨(R u127 Z2850 127),(R Z7767 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4838,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,Z5990,Z982,Z982⟩,⟨(R u42 Z2144 42),(R (R Z6903 u82 82) u88 88),(R u42 Z2144 42),(R u42 Z2144 42)⟩,(R u63 Z3126 63)⟩,⟨⟨(R u86 Z290 86),Z5209,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1235,(R Z6203 u82 82),Z1235,Z1235⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7241 u82 82) u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z5471 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,Z6423,Z1447,Z1447⟩,⟨Z2669,(R Z7532 u88 88),Z2669,Z2669⟩,Z3553⟩,⟨⟨(R u79 Z744 79),(R (R Z5722 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6670,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R (R Z2908 u88 88) u116 116),Z3761⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4875 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,(R Z6035 u82 82),Z1023,Z1023⟩,⟨Z2241,(R Z7043 u82 82),Z2241,Z2241⟩,Z3186⟩,⟨⟨Z349,(R (R Z5248 u36 36) u100 100),Z349,Z349⟩,⟨(R u90 Z1317 90),(R Z6250 u94 94),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2504,(R Z7308 u88 88),Z2504,Z2504⟩,Z3320⟩,⟨⟨Z618,(R (R Z5599 u38 38) u102 102),Z618,Z618⟩,⟨(R Z1497 u94 94),Z6491,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2738 113),(R Z7587 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3613⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R (R (R Z5760 u36 36) u38 38) u100 100) u102 102),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2001,(R Z6734 u88 88),Z2001,Z2001⟩,(R u113 Z2955 113),Z3823⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5101,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z6094,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2338,Z7106,Z2338,Z2338⟩,Z3220⟩,⟨⟨Z397,(R (R Z5276 u36 36) u100 100),Z397,Z397⟩,⟨Z1369,(R Z6306 u94 94),Z1369,Z1369⟩,⟨(R u49 Z2542 49),Z7422,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3432⟩,⟨⟨Z676,(R (R Z5624 u38 38) u102 102),Z676,Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6554,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u86 Z2794 86),(R Z7698 u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3647⟩,⟨⟨Z917,(R (R Z5805 u38 38) u102 102),Z917,Z917⟩,⟨Z2038,(R Z6776 u116 116),Z2038,Z2038⟩,(R u63 Z3024 63),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4782,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R Z5943 u116 116),Z970,Z970⟩,⟨Z2121,Z6840,Z2121,Z2121⟩,Z3093⟩,⟨⟨Z247,(R (R Z5157 u38 38) u102 102),Z247,Z247⟩,⟨Z1188,(R (R Z6178 u82 82) u88 88),Z1188,Z1188⟩,⟨Z2384,(R (R Z7206 u82 82) u88 88),Z2384,Z2384⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5445 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u12 Z1413 12),(R Z6378 u88 88),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u49 Z2608 49),(R (R Z7518 u88 88) u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3498⟩,⟨⟨(R Z722 u94 94),Z5704,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),(R Z6619 u116 116),(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,⟨Z2860,(R Z7837 u116 116),Z2860,Z2860⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,Z5998,Z986,Z986⟩,⟨(R u42 Z2154 42),(R Z6947 u88 88),(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z5213 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z6211 u82 82),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2454,(R Z7251 u82 82),Z2454,Z2454⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5478 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1456,(R Z6439 u116 116),Z1456,Z1456⟩,⟨(R Z2673 u36 36),(R Z7546 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3575⟩,⟨⟨(R u79 Z749 79),Z5738,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6698,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,Z2912,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5061,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z6054,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),Z7062,(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108)⟩,Z3195⟩,⟨⟨Z366,(R (R Z5258 u36 36) u100 100),Z366,Z366⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z6259,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u49 Z2514 49),(R Z7313 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3351⟩,⟨⟨Z643,Z5605,Z643,Z643⟩,⟨Z1510,(R Z6518 u94 94),Z1510,Z1510⟩,⟨(R u113 Z2745 113),Z7617,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3617⟩,⟨⟨(R u79 Z786 79),(R (R Z5783 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2009,(R Z6748 u82 82),Z2009,Z2009⟩,Z2965,Z3832⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5118 u38 38) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1130,Z6106,Z1130,Z1130⟩,⟨Z2344,Z7136,Z2344,Z2344⟩,(R Z3227 u94 94)⟩,⟨⟨(R Z403 u88 88),(R (R Z5282 u38 38) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1376,(R Z6338 u116 116),Z1376,Z1376⟩,⟨(R u49 Z2546 49),Z7473,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3446⟩,⟨⟨Z690,(R (R Z5653 u36 36) u100 100),Z690,Z690⟩,⟨Z1617,Z6562,Z1617,Z1617⟩,⟨(R u63 Z2814 63),(R Z7719 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3663⟩,⟨⟨(R Z939 u17 17),(R (R Z5810 u38 38) u102 102),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6796 u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u127 Z3045 127),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4804 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z974,(R Z5963 u82 82),Z974,Z974⟩,⟨(R (R Z2130 u97 97) u106 106),Z6847,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3101⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5162 u38 38) u102 102),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1192,(R Z6186 u82 82),Z1192,Z1192⟩,⟨(R Z2397 u106 106),(R (R Z7211 u82 82) u88 88),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3264⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z5456,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨(R u90 Z1422 90),(R (R Z6390 u88 88) u116 116),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2634 113),(R Z7522 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3519⟩,⟨⟨(R u15 Z731 15),(R (R Z5713 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6639,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2878,Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z990,Z6015,Z990,Z990⟩,⟨(R Z2212 u44 44),(R (R Z6956 u88 88) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z331 79),Z5221,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1264 90),(R (R Z6223 u82 82) u116 116),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2478,(R Z7256 u82 82),Z2478,Z2478⟩,(R u127 Z3296 127)⟩,⟨⟨(R u12 Z579 12),Z5503,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1471,Z6447,Z1471,Z1471⟩,⟨(R u49 Z2706 49),(R Z7553 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3589⟩,⟨⟨(R u79 Z754 79),Z5750,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1897 u33 33),Z6711,(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u49 Z2930 49),Z3794⟩⟩,⟨⟨⟨Z139,Z5069,Z139,Z139⟩,⟨(R u86 Z1053 86),Z6067,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2300,(R Z7085 u88 88),Z2300,Z2300⟩,Z3201⟩,⟨⟨Z377,Z5266,Z377,Z377⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z6279,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u113 Z2525 113),Z7333,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3375⟩,⟨⟨(R u79 Z648 79),(R (R Z5613 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6534,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7634 u94 94),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3632⟩,⟨⟨(R u79 Z793 79),(R (R Z5787 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2019,(R Z6754 u82 82),Z2019,Z2019⟩,(R u90 Z2995 90),Z3860⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5134,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1153,Z6131,Z1153,Z1153⟩,⟨(R u42 Z2349 42),Z7162,(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z414 1),Z5299,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,(R Z6354 u88 88),Z1389,Z1389⟩,⟨(R u49 Z2550 49),(R (R Z7501 u88 88) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3460⟩,⟨⟨Z694,Z5661,Z694,Z694⟩,⟨Z1630,Z6575,Z1630,Z1630⟩,⟨(R u63 Z2826 63),(R (R Z7731 u94 94) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3680⟩,⟨⟨Z949,(R (R Z5814 u38 38) u102 102),Z949,Z949⟩,⟨Z2066,(R (R Z6803 u88 88) u116 116),Z2066,Z2066⟩,(R u127 Z3056 127),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4759 u38 38) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,Z5856,Z961,Z961⟩,⟨(R Z2080 u102 102),Z6819,(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3068⟩,⟨⟨(R u65 Z226 65),Z5144,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1171,Z6155,Z1171,Z1171⟩,⟨(R u42 Z2360 42),(R Z7181 u82 82),(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z434 65),Z5312,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1399,(R Z6366 u88 88),Z1399,Z1399⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7506 u88 88),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3467⟩,⟨⟨Z708,(R (R Z5674 u38 38) u102 102),Z708,Z708⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z6591 u116 116),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u127 Z2846 127),(R Z7763 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z979,Z5978,Z979,Z979⟩,⟨(R u42 Z2141 42),(R Z6881 u116 116),(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u108 Z3116 108)⟩,⟨⟨Z284,Z5187,Z284,Z284⟩,⟨(R Z1203 u22 22),(R Z6198 u82 82),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7231 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨Z512,(R (R (R (R Z5464 u36 36) u38 38) u100 100) u102 102),Z512,Z512⟩,⟨(R u90 Z1435 90),Z6410,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2660,(R (R Z7528 u88 88) u116 116),Z2660,Z2660⟩,Z3542⟩,⟨⟨(R u15 Z741 15),(R (R Z5719 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1810,(R Z6662 u116 116),Z1810,Z1810⟩,Z2899,Z3758⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4872 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1020 u82 82) u116 116),Z6027,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R u108 Z2223 108),(R Z6985 u94 94),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3175⟩,⟨⟨(R u79 Z343 79),Z5243,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1277,(R Z6238 u88 88),Z1277,Z1277⟩,⟨(R u108 Z2497 108),(R (R Z7290 u82 82) u116 116),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3316⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R (R Z5589 u38 38) u102 102),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R Z1494 u94 94),Z6471,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2731 113),(R (R Z7564 u88 88) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3598⟩,⟨⟨(R u15 Z762 15),(R (R (R (R Z5757 u36 36) u38 38) u100 100) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1923 u97 97),Z6721,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u113 Z2947 113),Z3811⟩⟩,⟨⟨⟨Z179,(R (R Z5093 u38 38) u102 102),Z179,Z179⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),Z6087,(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2329,(R (R Z7092 u88 88) u116 116),Z2329,Z2329⟩,Z3214⟩,⟨⟨Z390,(R (R Z5272 u36 36) u100 100),Z390,Z390⟩,⟨Z1362,Z6291,Z1362,Z1362⟩,⟨(R u113 Z2534 113),Z7387,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3395⟩,⟨⟨(R u79 Z660 79),(R (R Z5621 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6543,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u86 Z2788 86),(R Z7693 u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3642⟩,⟨⟨(R (R Z887 u17 17) u22 22),(R (R Z5795 u38 38) u102 102),(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨Z2028,(R Z6765 u88 88),Z2028,Z2028⟩,(R u90 Z3009 90),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4775 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u81 81),Z5872,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u42 Z2084 42),(R Z6832 u94 94),(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3082⟩,⟨⟨(R u65 Z237 65),(R (R Z5153 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),Z6167,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2372 u38 38),(R (R Z7203 u82 82) u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5434 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R Z6373 u88 88),Z1403,Z1403⟩,⟨(R u49 Z2597 49),(R (R Z7513 u88 88) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3493⟩,⟨⟨(R Z718 u94 94),(R (R Z5679 u38 38) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R (R (R Z1760 u97 97) u100 100) u102 102) u106 106),Z6607,(R (R (R (R Z1760 u97 97) u100 100) u102 102) u106 106),(R (R (R (R Z1760 u97 97) u100 100) u102 102) u106 106)⟩,⟨(R u127 Z2852 127),Z7768,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4840 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,Z5991,Z983,Z983⟩,⟨(R u42 Z2145 42),(R (R Z6906 u82 82) u94 94),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z295 u102 102),Z5210,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1247,(R Z6206 u82 82),Z1247,Z1247⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7244 u82 82) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z550 79),(R (R Z5472 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1452,Z6426,Z1452,Z1452⟩,⟨(R Z2670 u36 36),(R (R Z7536 u88 88) u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3555⟩,⟨⟨(R u79 Z745 79),(R (R Z5723 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6690 u116 116),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R Z2909 u88 88),Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4898,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1037,Z6042,Z1037,Z1037⟩,⟨(R u108 Z2274 108),(R Z7047 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3190⟩,⟨⟨Z353,(R (R Z5249 u38 38) u102 102),Z353,Z353⟩,⟨(R u90 Z1318 90),Z6254,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2509 49),(R (R Z7309 u88 88) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3324⟩,⟨⟨(R u15 Z621 15),Z5602,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,(R Z6494 u94 94),Z1499,Z1499⟩,⟨(R u113 Z2739 113),Z7596,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3614⟩,⟨⟨(R u15 Z766 15),(R (R Z5763 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2002,Z6738,Z2002,Z2002⟩,(R u113 Z2956 113),Z3826⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5115,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z6095,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2339,Z7131,Z2339,Z2339⟩,Z3224⟩,⟨⟨(R Z400 u88 88),(R (R Z5277 u38 38) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1370,Z6310,Z1370,Z1370⟩,⟨(R u49 Z2543 49),(R Z7423 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3433⟩,⟨⟨Z683,Z5647,Z683,Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6555,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u86 Z2797 86),(R Z7701 u94 94),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3649⟩,⟨⟨Z922,(R (R Z5806 u38 38) u102 102),Z922,Z922⟩,⟨Z2039,Z6783,Z2039,Z2039⟩,(R u63 Z3025 63),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,Z5955,Z971,Z971⟩,⟨Z2122,Z6842,Z2122,Z2122⟩,(R Z3094 u44 44)⟩,⟨⟨(R Z268 u22 22),(R (R Z5159 u38 38) u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1189,(R (R Z6179 u82 82) u88 88),Z1189,Z1189⟩,⟨Z2390,(R (R Z7207 u82 82) u88 88),Z2390,Z2390⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z452 65),Z5451,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u12 Z1414 12),(R Z6379 u88 88),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u49 Z2610 49),(R (R (R Z7519 u88 88) u94 94) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3500⟩,⟨⟨(R Z723 u94 94),Z5706,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1765,Z6622,Z1765,Z1765⟩,⟨Z2871,Z7839,Z2871,Z2871⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4855,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z987,Z6003,Z987,Z987⟩,⟨(R u42 Z2155 42),(R (R Z6948 u88 88) u94 94),(R u42 Z2155 42),(R u42 Z2155 42)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z309 15),Z5218,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z6218 u82 82),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R Z2475 u44 44),(R Z7253 u82 82),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5479 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1468,Z6442,Z1468,Z1468⟩,⟨Z2700,(R (R Z7549 u88 88) u116 116),Z2700,Z2700⟩,Z3578⟩,⟨⟨(R u79 Z750 79),Z5747,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6703 u116 116),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R u49 Z2920 49),Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5062,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z6058 u94 94),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z7067,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3197⟩,⟨⟨Z369,(R (R Z5259 u38 38) u102 102),Z369,Z369⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z6262,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u49 Z2515 49),(R (R Z7317 u88 88) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3352⟩,⟨⟨(R u79 Z645 79),Z5606,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,(R (R Z6522 u94 94) u116 116),Z1516,Z1516⟩,⟨Z2753,Z7622,Z2753,Z2753⟩,Z3618⟩,⟨⟨(R u79 Z787 79),(R (R Z5784 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2010,(R (R Z6750 u82 82) u88 88),Z2010,Z2010⟩,(R u42 Z2977 42),Z3847⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5127,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1141,(R Z6114 u88 88),Z1141,Z1141⟩,⟨Z2345,Z7138,Z2345,Z2345⟩,(R Z3228 u94 94)⟩,⟨⟨(R Z404 u88 88),(R (R Z5283 u38 38) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1381,(R Z6339 u116 116),Z1381,Z1381⟩,⟨(R u49 Z2547 49),(R Z7491 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3452⟩,⟨⟨Z691,(R (R Z5654 u38 38) u102 102),Z691,Z691⟩,⟨Z1620,Z6563,Z1620,Z1620⟩,⟨(R u63 Z2815 63),(R (R Z7727 u94 94) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3665⟩,⟨⟨(R Z940 u17 17),(R (R Z5811 u38 38) u102 102),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z2055 u36 36),(R Z6798 u88 88),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u127 Z3049 127),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4809,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z975,Z5966,Z975,Z975⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6866 u116 116),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u108 Z3107 108)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5163 u38 38) u102 102),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1199,(R (R Z6190 u82 82) u94 94),Z1199,Z1199⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R (R Z7212 u82 82) u88 88) u116 116),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z5460,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u90 Z1424 90),(R (R Z6391 u88 88) u116 116),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2635 113),(R Z7523 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3524⟩,⟨⟨(R u15 Z732 15),(R (R Z5714 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6643 u116 116),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2881,Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z4859 u36 36) u38 38) u100 100) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,(R Z6018 u116 116),Z1004,Z1004⟩,⟨(R Z2214 u44 44),(R Z6958 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z334 79),Z5236,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1265 90),(R Z6226 u82 82),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2479 u44 44),(R (R Z7275 u82 82) u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u12 Z582 12),Z5506,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨Z1490,Z6454,Z1490,Z1490⟩,⟨(R u49 Z2707 49),(R (R Z7554 u88 88) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3591⟩,⟨⟨(R u79 Z757 79),Z5751,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6715,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u49 Z2932 49),Z3795⟩⟩,⟨⟨⟨Z141,Z5072,Z141,Z141⟩,⟨(R u86 Z1057 86),Z6070,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2318,(R Z7086 u88 88),Z2318,Z2318⟩,Z3203⟩,⟨⟨Z378,Z5267,Z378,Z378⟩,⟨Z1341,(R Z6282 u116 116),Z1341,Z1341⟩,⟨(R u113 Z2526 113),(R Z7340 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3378⟩,⟨⟨(R u79 Z656 79),(R (R Z5614 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6535,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7670 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3633⟩,⟨⟨(R u79 Z794 79),(R (R Z5788 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2022,(R Z6757 u82 82),Z2022,Z2022⟩,(R u90 Z2998 90),Z3861⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5135,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1154,Z6135,Z1154,Z1154⟩,⟨Z2351,Z7169,Z2351,Z2351⟩,(R u63 Z3239 63)⟩,⟨⟨(R u1 Z415 1),Z5302,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,(R (R Z6358 u88 88) u94 94),Z1390,Z1390⟩,⟨(R u49 Z2551 49),(R Z7502 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3462⟩,⟨⟨Z695,(R (R (R (R Z5663 u36 36) u38 38) u100 100) u102 102),Z695,Z695⟩,⟨Z1631,Z6579,Z1631,Z1631⟩,⟨(R u127 Z2834 127),Z7737,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3684⟩,⟨⟨Z950,(R (R Z5815 u38 38) u102 102),Z950,Z950⟩,⟨Z2076,(R Z6804 u88 88),Z2076,Z2076⟩,(R u127 Z3057 127),Z4751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4769,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z963,Z5864,Z963,Z963⟩,⟨(R Z2081 u100 100),Z6822,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3071⟩,⟨⟨(R u65 Z227 65),Z5145,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1174,(R Z6158 u116 116),Z1174,Z1174⟩,⟨(R u42 Z2361 42),(R (R Z7185 u82 82) u116 116),(R u42 Z2361 42),(R u42 Z2361 42)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z437 65),Z5431,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u12 Z1400 12),(R Z6367 u88 88),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2594,(R Z7508 u88 88),Z2594,Z2594⟩,Z3488⟩,⟨⟨Z710,(R (R Z5676 u38 38) u102 102),Z710,Z710⟩,⟨(R Z1657 u88 88),Z6595,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2847 127),Z7764,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4829 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,Z5982,Z980,Z980⟩,⟨(R u42 Z2142 42),(R Z6882 u116 116),(R u42 Z2142 42),(R u42 Z2142 42)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u86 Z285 86),Z5189,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1204 u22 22),(R Z6199 u82 82),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7235 u82 82) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5469 u36 36) u100 100),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1438,Z6411,Z1438,Z1438⟩,⟨Z2665,(R Z7529 u88 88),Z2665,Z2665⟩,Z3546⟩,⟨⟨(R u79 Z742 79),(R (R Z5720 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1811,(R Z6663 u116 116),Z1811,Z1811⟩,(R Z2906 u116 116),Z3759⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4873 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z6031,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u108 Z2224 108),(R Z6988 u94 94),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3177⟩,⟨⟨(R u79 Z344 79),Z5245,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,Z6242,Z1280,Z1280⟩,⟨(R u108 Z2498 108),(R (R Z7291 u82 82) u116 116),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3317⟩,⟨⟨(R (R u12 Z590 12) u44 44),Z5597,(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨(R Z1495 u94 94),(R Z6482 u116 116),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2732 113),(R (R Z7565 u88 88) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3602⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R (R (R Z5758 u36 36) u38 38) u100 100) u102 102),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1977,(R Z6728 u116 116),Z1977,Z1977⟩,(R u113 Z2952 113),Z3813⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5097,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R Z6090 u116 116),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2330,(R Z7093 u88 88),Z2330,Z2330⟩,Z3215⟩,⟨⟨Z392,(R (R Z5273 u36 36) u100 100),Z392,Z392⟩,⟨Z1364,(R Z6295 u88 88),Z1364,Z1364⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7399 u88 88),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3397⟩,⟨⟨Z669,(R (R Z5622 u38 38) u102 102),Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6546,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2790,(R (R Z7694 u94 94) u116 116),Z2790,Z2790⟩,Z3644⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R (R Z5802 u38 38) u102 102),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z2029,Z6767,Z2029,Z2029⟩,(R Z3012 u106 106),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4780,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z967 u81 81),(R Z5887 u82 82),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u42 Z2087 42),(R Z6835 u94 94),(R u42 Z2087 42),(R u42 Z2087 42)⟩,Z3086⟩,⟨⟨(R u65 Z238 65),(R (R Z5154 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),(R Z6170 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2377,(R (R (R Z7204 u82 82) u88 88) u94 94),Z2377,Z2377⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z447 65),Z5440,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1404 12),(R Z6374 u88 88),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u49 Z2598 49),(R (R Z7514 u88 88) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3495⟩,⟨⟨(R Z720 u94 94),Z5693,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6615,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨Z2855,Z7769,Z2855,Z2855⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4850 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z984,Z5994,Z984,Z984⟩,⟨(R u42 Z2146 42),Z6920,(R u42 Z2146 42),(R u42 Z2146 42)⟩,(R u63 Z3128 63)⟩,⟨⟨Z300,Z5211,Z300,Z300⟩,⟨Z1251,(R Z6207 u82 82),Z1251,Z1251⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7245 u82 82) u94 94) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z5473 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1453,Z6435,Z1453,Z1453⟩,⟨(R Z2671 u36 36),(R Z7539 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3561⟩,⟨⟨(R u79 Z747 79),(R (R Z5724 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6691 u116 116),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R (R Z2910 u88 88) u116 116),Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4901,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z6046 u88 88),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R Z7052 u82 82),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108)⟩,Z3192⟩,⟨⟨Z359,Z5254,Z359,Z359⟩,⟨(R u90 Z1324 90),Z6255,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2510 49),(R Z7310 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3325⟩,⟨⟨(R u15 Z622 15),Z5603,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,(R Z6502 u94 94),Z1503,Z1503⟩,⟨(R u113 Z2743 113),Z7604,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3615⟩,⟨⟨(R u15 Z767 15),(R (R Z5780 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2004,Z6742,Z2004,Z2004⟩,(R u113 Z2958 113),Z3829⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z5116,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R Z6102 u82 82),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2340,Z7133,Z2340,Z2340⟩,(R Z3225 u94 94)⟩,⟨⟨Z401,(R (R Z5280 u38 38) u102 102),Z401,Z401⟩,⟨Z1371,Z6326,Z1371,Z1371⟩,⟨(R u49 Z2544 49),Z7446,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3434⟩,⟨⟨Z688,Z5648,Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6558 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2800 u102 102),(R Z7705 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3651⟩,⟨⟨Z934,(R (R Z5807 u38 38) u102 102),Z934,Z934⟩,⟨Z2040,(R Z6794 u88 88),Z2040,Z2040⟩,(R u63 Z3036 63),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z972,Z5959,Z972,Z972⟩,⟨Z2125,Z6844,Z2125,Z2125⟩,(R Z3096 u44 44)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5160 u38 38) u102 102),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1190,(R Z6182 u82 82),Z1190,Z1190⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z7208 u82 82) u88 88),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R u127 Z3261 127)⟩,⟨⟨Z455,Z5452,Z455,Z455⟩,⟨(R Z1416 u26 26),(R Z6386 u88 88),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2632 113),(R (R Z7520 u88 88) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3501⟩,⟨⟨(R u15 Z727 15),(R (R (R (R Z5708 u36 36) u38 38) u100 100) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6623,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2872,(R Z7841 u116 116),Z2872,Z2872⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4856,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z988,Z6007,Z988,Z988⟩,⟨(R u42 Z2156 42),(R Z6949 u88 88),(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z320 15),Z5219,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z6219 u82 82),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R Z2476 u44 44),(R (R Z7254 u82 82) u116 116),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z562 u76 76),(R (R Z5480 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1469,Z6445,Z1469,Z1469⟩,⟨(R u49 Z2701 49),(R Z7550 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3579⟩,⟨⟨(R u79 Z751 79),Z5748,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6706 u116 116),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u49 Z2921 49),Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5063 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1051 86),Z6062,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R Z7083 u88 88),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108)⟩,Z3198⟩,⟨⟨Z372,Z5264,Z372,Z372⟩,⟨(R u90 (R Z1338 u82 82) 90),Z6270,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u49 Z2518 49),Z7331,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3357⟩,⟨⟨(R u79 Z646 79),Z5607,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z6526 u94 94),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R Z2775 u22 22),(R Z7631 u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3619⟩,⟨⟨(R u79 Z788 79),(R (R Z5785 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2015,(R Z6752 u82 82),Z2015,Z2015⟩,(R Z2987 u26 26),Z3854⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5128 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1142,(R Z6126 u94 94),Z1142,Z1142⟩,⟨Z2347,Z7159,Z2347,Z2347⟩,(R Z3229 u94 94)⟩,⟨⟨(R Z405 u88 88),(R (R Z5284 u38 38) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1382,Z6346,Z1382,Z1382⟩,⟨(R u49 Z2548 49),(R Z7494 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3456⟩,⟨⟨Z692,Z5659,Z692,Z692⟩,⟨Z1621,Z6566,Z1621,Z1621⟩,⟨(R u63 Z2820 63),(R Z7729 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3668⟩,⟨⟨(R Z941 u17 17),(R (R Z5812 u38 38) u102 102),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2064,(R Z6799 u88 88),Z2064,Z2064⟩,(R u127 Z3050 127),Z3884⟩⟩⟩,⟨⟨⟨⟨Z35,Z4810,Z35,Z35⟩,⟨Z976,Z5970,Z976,Z976⟩,⟨(R (R Z2133 u97 97) u106 106),Z6870,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u108 Z3109 108)⟩,⟨⟨Z275,(R (R Z5164 u38 38) u102 102),Z275,Z275⟩,⟨Z1200,(R (R Z6191 u82 82) u94 94),Z1200,Z1200⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z7213 u82 82) u88 88),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u90 Z491 90),Z5461,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1429,(R Z6394 u88 88),Z1429,Z1429⟩,⟨(R u113 Z2636 113),(R Z7524 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3536⟩,⟨⟨(R u15 Z734 15),(R (R Z5715 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1791 u33 33),Z6647,(R Z1791 u33 33),(R Z1791 u33 33)⟩,Z2883,Z3735⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4864 u36 36) u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z6019 u116 116),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u108 Z2217 108),Z6970,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z335 79),(R (R Z5237 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1267 90),(R Z6230 u82 82),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2491 108),(R Z7279 u82 82),(R u108 Z2491 108),(R u108 Z2491 108)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u12 Z586 12),Z5507,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1491,Z6455,Z1491,Z1491⟩,⟨(R u49 Z2717 49),(R Z7556 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3593⟩,⟨⟨Z758,(R (R (R (R Z5753 u36 36) u38 38) u100 100) u102 102),Z758,Z758⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6717 u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u113 Z2940 113),Z3799⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5090,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u86 Z1058 86),Z6071,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2326,(R Z7088 u88 88),Z2326,Z2326⟩,Z3208⟩,⟨⟨Z380,(R (R (R (R Z5268 u36 36) u38 38) u100 100) u102 102),Z380,Z380⟩,⟨Z1343,(R Z6283 u116 116),Z1343,Z1343⟩,⟨(R u113 Z2527 113),Z7356,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3380⟩,⟨⟨(R u79 Z657 79),(R (R Z5615 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1553,Z6538,Z1553,Z1553⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7688 u94 94),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3635⟩,⟨⟨(R Z810 u76 76),(R (R Z5790 u38 38) u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2024,(R (R Z6761 u82 82) u116 116),Z2024,Z2024⟩,Z3002,Z3863⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5136,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1155,Z6139,Z1155,Z1155⟩,⟨Z2352,(R Z7171 u116 116),Z2352,Z2352⟩,(R u63 Z3242 63)⟩,⟨⟨(R u1 Z423 1),Z5307,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1392,(R Z6361 u88 88),Z1392,Z1392⟩,⟨(R u113 Z2572 113),(R Z7503 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3463⟩,⟨⟨Z702,(R (R Z5667 u36 36) u100 100),Z702,Z702⟩,⟨(R (R Z1653 u88 88) u94 94),Z6586,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u127 Z2837 127),Z7755,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3686⟩,⟨⟨Z951,(R (R Z5816 u38 38) u102 102),Z951,Z951⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6805 u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u127 Z3061 127),Z4756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z964 u81 81),Z5869,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6826 u116 116),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,Z3073⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z5148 u36 36) u38 38) u100 100) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),(R Z6159 u116 116),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2364,(R (R Z7188 u82 82) u88 88),Z2364,Z2364⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z440 65),Z5432,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R Z6370 u88 88),Z1401,Z1401⟩,⟨(R u49 Z2595 49),(R (R Z7509 u88 88) u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3489⟩,⟨⟨Z712,(R (R Z5677 u38 38) u102 102),Z712,Z712⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6599,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u127 Z2849 127),Z7765,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4835,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z981,(R Z5986 u94 94),Z981,Z981⟩,⟨(R u42 Z2143 42),(R Z6887 u88 88),(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z3124⟩,⟨⟨(R u86 Z287 86),Z5191,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1205 u22 22),(R Z6202 u82 82),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7238 u82 82) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5470 u36 36) u100 100),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z1445 u76 76),Z6414,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R Z2668 u36 36),(R Z7530 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3547⟩,⟨⟨(R u79 Z743 79),(R (R Z5721 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6667,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R (R Z2907 u88 88) u116 116),Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4874 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z6034 u82 82),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2225 108),(R (R Z7039 u82 82) u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3184⟩,⟨⟨(R u79 Z346 79),Z5247,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1287 u81 81),Z6246,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2499 108),(R Z7292 u82 82),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3318⟩,⟨⟨(R (R u12 Z591 12) u44 44),(R (R Z5598 u36 36) u100 100),(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨(R Z1496 u94 94),Z6486,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2733 113),Z7577,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3604⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R (R (R Z5759 u36 36) u38 38) u100 100) u102 102),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1978,(R Z6731 u82 82),Z1978,Z1978⟩,(R u113 Z2953 113),Z3817⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5099,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z6091 u116 116),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2331,(R Z7094 u88 88),Z2331,Z2331⟩,Z3217⟩,⟨⟨Z394,(R (R Z5274 u36 36) u100 100),Z394,Z394⟩,⟨Z1366,Z6302,Z1366,Z1366⟩,⟨Z2541,(R Z7401 u88 88),Z2541,Z2541⟩,Z3399⟩,⟨⟨Z671,(R (R Z5623 u38 38) u102 102),Z671,Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6547,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u86 Z2792 86),(R Z7696 u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3645⟩,⟨⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R (R Z5803 u38 38) u102 102),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨Z2030,Z6772,Z2030,Z2030⟩,Z3018,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4781,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z969 u81 81),Z5915,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2109 u33 33),(R (R Z6836 u94 94) u116 116),(R Z2109 u33 33),(R Z2109 u33 33)⟩,Z3089⟩,⟨⟨(R u65 Z239 65),(R (R Z5156 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1187,(R Z6174 u82 82),Z1187,Z1187⟩,⟨Z2378,(R (R Z7205 u82 82) u88 88),Z2378,Z2378⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z449 65),Z5443,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u12 Z1411 12),(R Z6375 u88 88),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u49 Z2606 49),(R (R Z7515 u88 88) u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3496⟩,⟨⟨(R Z721 u94 94),Z5702,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R (R Z1762 u97 97) u100 100) u106 106),(R Z6618 u116 116),(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106)⟩,⟨Z2859,Z7781,Z2859,Z2859⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4851,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z985,Z5995,Z985,Z985⟩,⟨(R u42 Z2153 42),(R Z6929 u116 116),(R u42 Z2153 42),(R u42 Z2153 42)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u15 Z302 15),(R (R Z5212 u36 36) u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1254,(R Z6210 u82 82),Z1254,Z1254⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7247 u82 82) u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5477 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1455,(R Z6438 u116 116),Z1455,Z1455⟩,⟨(R Z2672 u36 36),(R (R Z7543 u88 88) u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3572⟩,⟨⟨(R u79 Z748 79),Z5731,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z6695,Z1871,Z1871⟩,(R (R Z2911 u88 88) u116 116),Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4902,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z6047 u88 88),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),Z7058,(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,Z3194⟩,⟨⟨Z365,Z5257,Z365,Z365⟩,⟨(R u90 Z1330 90),Z6258,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u49 Z2511 49),(R Z7311 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3326⟩,⟨⟨(R u15 Z634 15),Z5604,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,(R Z6510 u94 94),Z1504,Z1504⟩,⟨(R u113 Z2744 113),Z7611,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3616⟩,⟨⟨(R u15 Z768 15),(R (R Z5782 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2006,Z6747,Z2006,Z2006⟩,Z2961,Z3830⟩⟩,⟨⟨⟨Z194,(R (R Z5117 u36 36) u100 100),Z194,Z194⟩,⟨Z1129,(R Z6103 u82 82),Z1129,Z1129⟩,⟨Z2343,(R Z7134 u116 116),Z2343,Z2343⟩,(R Z3226 u94 94)⟩,⟨⟨(R Z402 u88 88),(R (R Z5281 u38 38) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1375,Z6334,Z1375,Z1375⟩,⟨(R u49 Z2545 49),Z7468,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3437⟩,⟨⟨Z689,Z5649,Z689,Z689⟩,⟨Z1606,(R Z6559 u116 116),Z1606,Z1606⟩,⟨Z2806,(R (R Z7715 u94 94) u116 116),Z2806,Z2806⟩,Z3661⟩,⟨⟨(R Z938 u17 17),(R (R Z5809 u38 38) u102 102),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2050,(R (R Z6795 u88 88) u94 94),Z2050,Z2050⟩,(R u63 Z3037 63),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4802,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R Z5962 u82 82),Z973,Z973⟩,⟨Z2128,(R Z6845 u116 116),Z2128,Z2128⟩,(R u108 Z3100 108)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5161 u38 38) u102 102),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1191,(R Z6183 u82 82),Z1191,Z1191⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z7209 u82 82) u88 88),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,(R u127 Z3263 127)⟩,⟨⟨Z459,(R (R Z5455 u38 38) u102 102),Z459,Z459⟩,⟨(R u90 Z1421 90),(R Z6387 u88 88),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2633 113),(R (R Z7521 u88 88) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3517⟩,⟨⟨(R u15 Z730 15),(R (R Z5712 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6631,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2875,(R Z7850 u116 116),Z2875,Z2875⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4857,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,Z6014,Z989,Z989⟩,⟨Z2189,(R Z6955 u88 88),Z2189,Z2189⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z328 79),Z5220,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1262 90),(R (R Z6222 u82 82) u116 116),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2477 u44 44),(R Z7255 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u12 Z567 12),Z5486,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1470,Z6446,Z1470,Z1470⟩,⟨(R u49 Z2705 49),(R Z7551 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3582⟩,⟨⟨(R u79 Z752 79),Z5749,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6707 u116 116),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u49 Z2927 49),Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5064 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1052 86),Z6063,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2295,(R (R Z7084 u88 88) u94 94),Z2295,Z2295⟩,Z3200⟩,⟨⟨Z375,Z5265,Z375,Z375⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z6278,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7332 u94 94),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3359⟩,⟨⟨(R u79 Z647 79),(R (R (R (R Z5608 u36 36) u38 38) u100 100) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z6530 u94 94),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7632,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3620⟩,⟨⟨(R u79 Z792 79),(R (R Z5786 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2016,(R (R Z6753 u82 82) u94 94),Z2016,Z2016⟩,Z2992,Z3858⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5129 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1150,Z6130,Z1150,Z1150⟩,⟨Z2348,(R Z7160 u116 116),Z2348,Z2348⟩,(R u63 Z3235 63)⟩,⟨⟨Z406,Z5291,Z406,Z406⟩,⟨Z1388,(R Z6350 u88 88),Z1388,Z1388⟩,⟨(R u49 Z2549 49),(R Z7500 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3458⟩,⟨⟨Z693,Z5660,Z693,Z693⟩,⟨Z1629,Z6567,Z1629,Z1629⟩,⟨(R u63 Z2824 63),(R (R Z7730 u94 94) u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3670⟩,⟨⟨Z948,(R (R Z5813 u38 38) u102 102),Z948,Z948⟩,⟨Z2065,(R Z6802 u88 88),Z2065,Z2065⟩,(R u127 Z3051 127),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z977,(R Z5974 u88 88),Z977,Z977⟩,⟨(R (R Z2134 u97 97) u106 106),Z6873,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3110⟩,⟨⟨(R u86 Z276 86),Z5178,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1201,(R Z6194 u82 82),Z1201,Z1201⟩,⟨Z2401,(R (R Z7214 u82 82) u88 88),Z2401,Z2401⟩,(R u63 Z3267 63)⟩,⟨⟨(R u90 Z502 90),Z5462,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1431 90),(R Z6398 u88 88),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2645 u116 116),(R Z7525 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3539⟩,⟨⟨(R u15 Z735 15),(R (R Z5716 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,Z6658,Z1808,Z1808⟩,Z2884,Z3749⟩⟩,⟨⟨⟨Z88,(R (R Z4865 u36 36) u100 100),Z88,Z88⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z6022,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2218 108),(R Z6979 u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z5238 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1268 90),(R Z6231 u82 82),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2492 108),(R Z7282 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z5508,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨Z1492,Z6458,Z1492,Z1492⟩,⟨(R u49 Z2719 49),(R (R Z7561 u88 88) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3595⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R (R (R Z5755 u36 36) u38 38) u100 100) u102 102),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6719,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R u113 Z2943 113),Z3800⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5091,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1075 u81 81),Z6075,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2327,(R Z7089 u88 88),Z2327,Z2327⟩,Z3209⟩,⟨⟨Z383,(R (R Z5269 u36 36) u100 100),Z383,Z383⟩,⟨Z1355,Z6286,Z1355,Z1355⟩,⟨(R u113 Z2530 113),Z7361,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3392⟩,⟨⟨(R u79 Z658 79),(R (R Z5616 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6539,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2781,(R Z7689 u94 94),Z2781,Z2781⟩,Z3639⟩,⟨⟨(R (R (R Z885 u17 17) u22 22) u26 26),(R (R Z5792 u38 38) u102 102),(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,⟨Z2025,(R Z6762 u82 82),Z2025,Z2025⟩,(R u90 Z3004 90),Z3864⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5138 u36 36) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,Z6143,Z1167,Z1167⟩,⟨(R u42 Z2355 42),(R (R Z7174 u82 82) u88 88),(R u42 Z2355 42),(R u42 Z2355 42)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z424 1),Z5308,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1393,(R Z6362 u88 88),Z1393,Z1393⟩,⟨(R u113 Z2573 113),(R Z7504 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3464⟩,⟨⟨Z704,(R (R Z5668 u36 36) u100 100),Z704,Z704⟩,⟨(R (R Z1654 u88 88) u94 94),Z6587,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u127 Z2840 127),(R Z7756 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3688⟩,⟨⟨Z952,Z5824,Z952,Z952⟩,⟨(R (R Z2078 u100 100) u102 102),Z6808,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u127 Z3062 127),Z4757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27297 ok27297)
