import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s26590 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080144408) (lf 57349) (lf 57349)) (node (lf 95119232770189) (lf 113261777895452) (lf 95119232770189) (lf 95119232770189)) (node (lf 104576584825608357357895706) (lf 630578718649188360) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 909834888277475370) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624254603) (lf 1080958479508570156) (lf 13624254603) (lf 13624254603)) (node (lf 135252212596902) (lf 136350717116512) (lf 135252212596902) (lf 135252212596902)) (node (lf 7852597349) (lf 1098953083654602760) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 1044942877635706930) (lf 3326217) (lf 3326217))) (node (node (lf 1677910023) (lf 117660831187030) (lf 1677910023) (lf 1677910023)) (node (lf 1630345) (lf 102266661765178) (lf 1630345) (lf 1630345)) (node (lf 7584194661) (lf 8560226075896518934540) (lf 7584194661) (lf 7584194661)) (node (lf 3522875) (lf 1098999268511744092) (lf 3522875) (lf 3522875))) (node (node (lf 10846928735012479320070) (lf 1080977167783411728) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12396716473473078771728) (lf 1098955282677751820) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 66528306159701) (lf 1098959680724369428) (lf 66528306159701) (lf 66528306159701)) (lf 3285391))) (node (node (node (lf 1204359) (lf 12079882268) (lf 1204359) (lf 1204359)) (node (lf 11745444006) (lf 819749701456150572) (lf 11745444006) (lf 11745444006)) (node (lf 6241869853) (lf 8117233999950018412552) (lf 6241869853) (lf 6241869853)) (node (lf 68726792364093) (lf 1098971775352274986) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11543879812) (lf 1135014320159031342) (lf 11543879812) (lf 11543879812)) (node (lf 94905178124558541550665754) (lf 1135006073687605292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274535) (lf 7305649320498383061004) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 990889781804892210) (lf 3391773) (lf 3391773))) (node (node (lf 85232590957988797898440714) (lf 12079792144) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 50033081278475) (lf 1117012566435889242) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194319) (lf 765693304540315668) (lf 16175194319) (lf 16175194319)) (node (lf 3457357) (lf 990906274479308880) (lf 3457357) (lf 3457357))) (node (node (lf 15637749927) (lf 138549740404760) (lf 15637749927) (lf 15637749927)) (node (lf 133605361377491) (lf 120952655151152) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664330421) (lf 107763145867300) (lf 139104664330421) (lf 139104664330421)) (lf 3424633))) (node (node (node (lf 13221568645) (lf 138551552344092) (lf 13221568645) (lf 13221568645)) (node (lf 102816619602099) (lf 95668786692142) (lf 102816619602099) (lf 102816619602099)) (node (lf 138553297944788) (lf 74774038839304) (lf 138553297944788) (lf 138553297944788)) (node (lf 974959) (lf 115461874925616) (lf 974959) (lf 974959))) (node (node (lf 44533509398537) (lf 138550546030716) (lf 44533509398537) (lf 44533509398537)) (node (lf 1597507) (lf 1080958476085887020) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 891789696731316236) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 1044949469739221052) (lf 3162407) (lf 3162407))) (node (node (lf 778263) (lf 117659019165712) (lf 778263) (lf 778263)) (node (lf 7315628113) (lf 1135020364117311566) (lf 7315628113) (lf 7315628113)) (node (lf 62129722499121) (lf 7453286327881157722132) (lf 62129722499121) (lf 62129722499121)) (lf 3359063)) (node (node (lf 102816082665643) (lf 116560312827928) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443416787) (lf 127556503011391) (lf 16443416787) (lf 16443416787)) (node (lf 16712130791) (lf 1044925280752042020) (lf 16712130791) (lf 16712130791)) (lf 13086515228))) (node (node (node (lf 13745036271623) (lf 131954482937968) (lf 13745036271623) (lf 13745036271623)) (node (lf 134702322573461) (lf 1116992774421282870) (lf 134702322573461) (lf 134702322573461)) (node (lf 106994141370981130044981282) (lf 909834885995773960) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 1098992666072973360) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 954876383787122766) (lf 1220629) (lf 1220629)) (node (lf 12027736550504384708614) (lf 837765194645454894) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 891820487754694668) (lf 7449976939) (lf 7449976939)) (node (lf 3211569) (lf 945866985576218698) (lf 3211569) (lf 3211569))) (node (node (lf 10773348923200854310916) (lf 95663954444304) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1071971074416656582) (lf 107761267105800) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7852679219) (lf 945863683820109844) (lf 7852679219) (lf 7852679219)) (lf 3195235)) (node (node (lf 24741897609229) (lf 100066832859164) (lf 24741897609229) (lf 24741897609229)) (node (lf 65426781003847) (lf 114356457701439) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130805) (lf 8117504232420335550502) (lf 16712130805) (lf 16712130805)) (lf 102258473984016)))) (node (node (node (node (lf 548869) (lf 113262784528408) (lf 548869) (lf 548869)) (node (lf 11611226252) (lf 131953475846172) (lf 11611226252) (lf 11611226252)) (node (lf 1126020867820241098) (lf 7674476113383164837896) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16846315739) (lf 1044942877098836010) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140957195) (lf 98967724777518) (lf 1140957195) (lf 1140957195)) (node (lf 2039991) (lf 1135043456814514296) (lf 2039991) (lf 2039991)) (node (lf 7852564517) (lf 666609714691473420) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 7674737345251296985138) (lf 3375377) (lf 3375377))) (node (node (lf 13745439023113) (lf 1080983770423492698) (lf 13745439023113) (lf 13745439023113)) (node (lf 1908933) (lf 113261778042958) (lf 1908933) (lf 1908933)) (node (lf 8389500973) (lf 8560280119092047478796) (lf 8389500973) (lf 8389500973)) (node (lf 3309885) (lf 8117504250012521594950) (lf 3309885) (lf 3309885))) (node (node (lf 96218610196615) (lf 138546787385360) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033618231379) (lf 81371108990996) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724918087124272316500) (lf 765702100633337892) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3482023))) (node (node (node (lf 1597579) (lf 107214597963804) (lf 1597579) (lf 1597579)) (node (lf 26941189365777) (lf 963864889532268588) (lf 26941189365777) (lf 26941189365777)) (node (lf 53332555767837) (lf 8560027915313891016712) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245789) (lf 1044932977064558640) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5301739535) (lf 107214867431482) (lf 5301739535) (lf 5301739535)) (node (lf 16778748082) (lf 9297978762848117375020) (lf 16778748082) (lf 16778748082)) (node (lf 16577798375) (lf 9002749775282748817420) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 108864805060668) (lf 3522845) (lf 3522845))) (node (node (lf 51129237020685) (lf 12079824912) (lf 51129237020685) (lf 51129237020685)) (node (lf 129207314800843) (lf 138550545711200) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 8560054943508725055508) (lf 16040911055) (lf 16040911055)) (node (lf 3457359) (lf 1098992666073202768) (lf 3457359) (lf 3457359))) (node (node (lf 15637749897) (lf 963864884028997656) (lf 15637749897) (lf 15637749897)) (node (lf 8929206032956583854226) (lf 107764085678130) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618382004) (lf 90167201726500) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 107213927809068) (lf 11074183301) (lf 11074183301)) (node (lf 133603213631667) (lf 100067639099446) (lf 133603213631667) (lf 133603213631667)) (node (lf 778327) (lf 7674647250169005228040) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 134153572876336) (lf 2056431) (lf 2056431))) (node (node (lf 10035389090457605734408) (lf 954870335600754742) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1614019) (lf 9298239971626505338924) (lf 1614019) (lf 1614019)) (node (lf 1621361844068098148) (lf 1044912086343614476) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3309863) (lf 120953527566396) (lf 3309863) (lf 3309863))) (node (node (lf 319523) (lf 136350717116432) (lf 319523) (lf 319523)) (node (lf 1495245659191197708) (lf 1117009263874277460) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 111225898279995991998988336) (lf 8560090972305744085012) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3539287)) (node (node (lf 129205167038635) (lf 131953475846168) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510330785941) (lf 134153572876383) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 936839987327270950) (lf 16577781943) (lf 16577781943)) (lf 13086457872))) (node (node (node (lf 1188959098322862084) (lf 783720904101576748) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 134702322458773) (lf 1116994973444538426) (lf 134702322458773) (lf 134702322458773)) (node (lf 1876163) (lf 1044942874817134600) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 1098999263142838320) (lf 3285391) (lf 3285391))) (node (node (lf 10182728842672787832836) (lf 1080977173353726030) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 13893165191) (lf 837769598329110582) (lf 13893165191) (lf 13893165191)) (node (lf 7449960491) (lf 990899679557025804) (lf 7449960491) (lf 7449960491)) (node (lf 3162419) (lf 1098989372907094090) (lf 3162419) (lf 3162419))) (node (node (lf 125906229469349) (lf 116560312827920) (lf 125906229469349) (lf 125906229469349)) (node (lf 130855776895174) (lf 74774039224328) (lf 130855776895174) (lf 130855776895174)) (node (lf 16577896691) (lf 1098986071150985236) (lf 16577896691) (lf 16577896691)) (lf 3342691)) (node (node (lf 59926403964941) (lf 11275075612) (lf 59926403964941) (lf 59926403964941)) (node (lf 16577650899) (lf 1044950569250971730) (lf 16577650899) (lf 16577650899)) (node (lf 2040053) (lf 107763548422186) (lf 2040053) (lf 2040053)) (lf 113262784528400)))) (node (node (node (node (lf 548875) (lf 13087014936) (lf 548875) (lf 548875)) (node (lf 26941189349415) (lf 116554675683356) (lf 26941189349415) (lf 26941189349415)) (node (lf 137453652033738) (lf 630578721870413832) (lf 137453652033738) (lf 137453652033738)) (node (lf 16846119099) (lf 8117504234619358806058) (lf 16846119099) (lf 16846119099))) (node (node (lf 3020038157) (lf 878304193596047406) (lf 3020038157) (lf 3020038157)) (node (lf 2039977) (lf 837768498280611884) (lf 2039977) (lf 2039977)) (node (lf 16443547845) (lf 7674512144379207122956) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 8560199075189475590194) (lf 3178773) (lf 3178773))) (node (node (lf 153933305774088) (lf 131954482479200) (lf 153933305774088) (lf 153933305774088)) (node (lf 15638077577) (lf 116560312926292) (lf 15638077577) (lf 15638077577)) (node (lf 7584211047) (lf 9003056020057410568204) (lf 7584211047) (lf 7584211047)) (node (lf 3162439) (lf 990900776921169990) (lf 3162439) (lf 3162439))) (node (node (lf 8486322024707362447522) (lf 94569274638360) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438020456222141603906) (lf 891802892548751396) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664576213) (lf 107763145768996) (lf 139104664576213) (lf 139104664576213)) (lf 3195253))) (node (node (node (lf 872488965) (lf 116561319460892) (lf 872488965) (lf 872488965)) (node (lf 1369121227842879504) (lf 1116987276863143980) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8389369941) (lf 882798994580127752) (lf 8389369941) (lf 8389369941)) (node (lf 16980590812) (lf 114354578489392) (lf 16980590812) (lf 16980590812))) (node (node (lf 9346855575561) (lf 13087703136) (lf 9346855575561) (lf 9346855575561)) (node (lf 68723570860061) (lf 8855364991469339918380) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 765688905688498188) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 127556503011388) (lf 3490079) (lf 3490079))) (node (node (lf 10478164980977407000588) (lf 138546786828304) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1053955576127045770) (lf 927841585239539766) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 891794094777827348) (lf 1974385) (lf 1974385)) (node (lf 3244369) (lf 1044956067077619804) (lf 3244369) (lf 3244369))) (node (node (lf 58827831877675) (lf 1116987273641295896) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132995624981) (lf 115455096930364) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 1044942876696182820) (lf 2023543) (lf 2023543)) (lf 3506557))) (node (node (node (lf 1006706695) (lf 12080971843) (lf 1006706695) (lf 1006706695)) (node (lf 8929043885775664726162) (lf 117659825143894) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1585337444088922204) (lf 801715507710803976) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658067569) (lf 936859778536783920) (lf 8658067569) (lf 8658067569))) (node (node (lf 3422724115) (lf 1080971125167358006) (lf 3422724115) (lf 3422724115)) (node (lf 15369674949) (lf 927840490962403374) (lf 15369674949) (lf 15369674949)) (node (lf 16175145189) (lf 7674647252368028483596) (lf 16175145189) (lf 16175145189)) (node (lf 3260715) (lf 909835989533933638) (lf 3260715) (lf 3260715))) (node (node (lf 1368227) (lf 819749693805658128) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 1117010363385905238) (lf 1695823) (lf 1695823)) (node (lf 16175186152) (lf 909808493555843092) (lf 16175186152) (lf 16175186152)) (lf 3375457)) (node (node (lf 8633913990596238000266) (lf 113256140750872) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16443416773) (lf 1044943972181205062) (lf 16443416773) (lf 16443416773)) (node (lf 66528440393833) (lf 891803990382575654) (lf 66528440393833) (lf 66528440393833)) (lf 13087604752))) (node (node (node (lf 1812045835) (lf 107214464712748) (lf 1812045835) (lf 1812045835)) (node (lf 65424633258023) (lf 1135020367070330958) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892515) (lf 8560226073697495678984) (lf 1892515) (lf 1892515)) (node (lf 3416479) (lf 936846584397135922) (lf 3416479) (lf 3416479))) (node (node (lf 10182981046451145187332) (lf 981901280086278228) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 14027382981) (lf 981884786405228598) (lf 14027382981) (lf 14027382981)) (node (lf 16040943787) (lf 7674737324360576057356) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 114362363510864) (lf 3309875) (lf 3309875))) (node (node (lf 6641602578041397330052) (lf 131953475846160) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436465169) (lf 738667311078342668) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 8117504222524730900500) (lf 16577880275) (lf 16577880275)) (lf 3260777)) (node (node (lf 33538393350157) (lf 98967589584924) (lf 33538393350157) (lf 33538393350157)) (node (lf 1761493) (lf 120953527591004) (lf 1761493) (lf 1761493)) (node (lf 8389615723) (lf 93465736511530) (lf 8389615723) (lf 8389615723)) (lf 10939531280)))) (node (node (node (node (lf 1204357) (lf 11274838044) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122169870) (lf 1135026961187029020) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725987057755) (lf 6567707497755597504520) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558077) (lf 945849387484594218) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 9463480452) (lf 981891932828155950) (lf 9463480452) (lf 9463480452)) (node (lf 33539064487963) (lf 981883686356729900) (lf 33539064487963) (lf 33539064487963)) (node (lf 1892455) (lf 6272631652368769122316) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 9002947954557074407474) (lf 3424537) (lf 3424537))) (node (node (lf 6107144219) (lf 1135039060579942512) (lf 6107144219) (lf 6107144219)) (node (lf 6107553867) (lf 117659824554070) (lf 6107553867) (lf 6107553867)) (node (lf 7449960495) (lf 8560027921910960783380) (lf 7449960495) (lf 7449960495)) (node (lf 3342663) (lf 1098989367538319434) (lf 3342663) (lf 3342663))) (node (node (lf 11342766245) (lf 116559507521560) (lf 11342766245) (lf 11342766245)) (node (lf 102158438020456222074355730) (lf 90167202013220) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028021) (lf 7453286336677250744356) (lf 139104933028021) (lf 139104933028021)) (lf 3342709))) (node (node (node (lf 2483134469) (lf 13087014940) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 837765199477293102) (lf 1466419) (lf 1466419)) (node (lf 139103053766869) (lf 765686710691774472) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056863) (lf 134148203708464) (lf 1056863) (lf 1056863))) (node (node (lf 44531361898505) (lf 136351522422819) (lf 44531361898505) (lf 44531361898505)) (node (lf 1423205656064000028) (lf 963864884700430380) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 9076870068535266164902) (lf 765688909715030028) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 990900775847247932) (lf 3227941) (lf 3227941))) (node (node (lf 221207) (lf 100066832859152) (lf 221207) (lf 221207)) (node (lf 5436432397) (lf 963883576398102606) (lf 5436432397) (lf 5436432397)) (node (lf 70926084186217) (lf 81371108605972) (lf 70926084186217) (lf 70926084186217)) (lf 3293523)) (node (node (lf 90068884532267570048622626) (lf 95663954444312) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12544308438262509879316) (lf 111063828521034) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147447) (lf 936838889694953508) (lf 8121147447) (lf 8121147447)) (lf 3408255))) (node (node (node (lf 4765048839) (lf 113262785265742) (lf 4765048839) (lf 4765048839)) (node (lf 12148170901) (lf 136351522816120) (lf 12148170901) (lf 12148170901)) (node (lf 876645) (lf 990866690986704904) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 945870276460675120) (lf 8657969249) (lf 8657969249))) (node (node (lf 12013707411) (lf 981891933633462330) (lf 12013707411) (lf 12013707411)) (node (lf 47834057990151) (lf 1080962878293278766) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803241) (lf 936825693676208140) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359023) (lf 1044943978355294278) (lf 3359023) (lf 3359023))) (node (node (lf 1315075282931302404) (lf 1080958476085461008) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 114912858300615) (lf 1135039055815114848) (lf 114912858300615) (lf 114912858300615)) (node (lf 1990771) (lf 81371108704276) (lf 1990771) (lf 1990771)) (lf 3490145)) (node (node (lf 33538393350187) (lf 131948912312344) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510330671253) (lf 1098989367538212938) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988264583272) (lf 107763280478246) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 12080930832))) (node (node (node (lf 2885902347) (lf 954870334929666092) (lf 2885902347) (lf 2885902347)) (node (lf 12282388647) (lf 1080981569588297814) (lf 12282388647) (lf 12282388647)) (node (lf 1597603) (lf 990866692060708872) (lf 1597603) (lf 1597603)) (node (lf 3211529) (lf 909834888814346290) (lf 3211529) (lf 3211529))) (node (node (lf 954862087049461892) (lf 1117009268907638868) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1712327) (lf 1135007173736103990) (lf 1712327) (lf 1712327)) (node (lf 1126030764498567338) (lf 8560199054298754662412) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3506487) (lf 115461875138642) (lf 3506487) (lf 3506487))) (node (node (lf 8412526040113556504708) (lf 963870381587218448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7584096337) (lf 936825694683004940) (lf 7584096337) (lf 7584096337)) (node (lf 16309182643) (lf 8560280123490093989908) (lf 16309182643) (lf 16309182643)) (lf 3195245)) (node (node (lf 59927477723173) (lf 1135001672419213340) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794139) (lf 134148204101727) (lf 1794139) (lf 1794139)) (node (lf 8255332411) (lf 936842186350624810) (lf 8255332411) (lf 8255332411)) (lf 138551552344080))))) (node (node (node (node (node (lf 90117) (lf 13087703064) (lf 90117) (lf 90117)) (node (lf 95119165653132) (lf 116560312827932) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510733439179) (lf 882782501905465352) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 936856486041747498) (lf 16980599019) (lf 16980599019))) (node (node (lf 13624500363) (lf 1080971124496269356) (lf 13624500363) (lf 13624500363)) (node (lf 1499317) (lf 138549740404832) (lf 1499317) (lf 1499317)) (node (lf 7047258149) (lf 6272559594774731063308) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 107764085784626) (lf 3178765) (lf 3178765))) (node (node (lf 3691192343) (lf 1080981571400237142) (lf 3691192343) (lf 3691192343)) (node (lf 1712325) (lf 1080966177230815290) (lf 1712325) (lf 1712325)) (node (lf 8389533805) (lf 936825695555420172) (lf 8389533805) (lf 8389533805)) (node (lf 3178813) (lf 127556503044200) (lf 3178813) (lf 3178813))) (node (node (lf 10847144907794593103878) (lf 116554675683344) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16174948559) (lf 107762072412180) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867109) (lf 747687702123823140) (lf 68727597867109) (lf 68727597867109)) (lf 3375473))) (node (node (node (lf 1597575) (lf 12080930844) (lf 1597575) (lf 1597575)) (node (lf 130853629149350) (lf 837764099965665324) (lf 130853629149350) (lf 130853629149350)) (node (lf 68725718605853) (lf 666607518889443336) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 107764085309488) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1140973579) (lf 100067638272054) (lf 1140973579) (lf 1140973579)) (node (lf 94905178124558541550600218) (lf 819749696624312364) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7986798631) (lf 7674584201973245181964) (lf 7986798631) (lf 7986798631)) (node (lf 3440925) (lf 1044932977333436466) (lf 3440925) (lf 3440925))) (node (node (lf 15944730714125) (lf 100059182202896) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829174300683) (lf 1135026964945403994) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194287) (lf 882798995385434132) (lf 16175194287) (lf 16175194287)) (node (lf 3359055) (lf 9003002014245277368400) (lf 3359055) (lf 3359055))) (node (node (lf 11342749833) (lf 98967589584920) (lf 11342749833) (lf 11342749833)) (node (lf 8929206034056162730178) (lf 7248273456) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 134705544077493) (lf 891802890870947876) (lf 134705544077493) (lf 134705544077493)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 94569274638371) (lf 10000375941) (lf 10000375941)) (node (lf 102816485367955) (lf 1080959579355742254) (lf 102816485367955) (lf 102816485367955)) (node (lf 16913244372) (lf 1098953083654111240) (lf 16913244372) (lf 16913244372)) (node (lf 974943) (lf 120959433146416) (lf 974943) (lf 974943))) (node (node (lf 10035389073414974177288) (lf 138551552802940) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 581699) (lf 1116987273641721900) (lf 581699) (lf 581699)) (node (lf 1621357445551800420) (lf 909804095509233676) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3211559) (lf 114356457701436) (lf 3211559) (lf 3211559))) (node (node (lf 516111) (lf 119858042454032) (lf 516111) (lf 516111)) (node (lf 6241787917) (lf 963886874932985940) (lf 6241787917) (lf 6241787917)) (node (lf 70926084153393) (lf 7674647256766074994708) (lf 70926084153393) (lf 70926084153393)) (lf 3424599)) (node (node (lf 96218878664843) (lf 117659824472088) (lf 96218878664843) (lf 96218878664843)) (node (lf 14295916693) (lf 127556503011423) (lf 14295916693) (lf 14295916693)) (node (lf 16712130775) (lf 9003056033251550101540) (lf 16712130775) (lf 16712130775)) (lf 13087703075))) (node (node (node (lf 13745036271621) (lf 136350717468792) (lf 13745036271621) (lf 13745036271621)) (node (lf 12148056213) (lf 1135007172930797622) (lf 12148056213) (lf 12148056213)) (node (lf 1892581) (lf 936856483760046088) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 115455969345584) (lf 3227907) (lf 3227907))) (node (node (lf 15944596496403) (lf 963883583041880142) (lf 15944596496403) (lf 15944596496403)) (node (lf 98531217821735768159698950) (lf 927837187193028654) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255283307) (lf 909834886264209420) (lf 8255283307) (lf 8255283307)) (node (lf 3244337) (lf 990902981850005578) (lf 3244337) (lf 3244337))) (node (node (lf 99517413531813) (lf 100067638165520) (lf 99517413531813) (lf 99517413531813)) (node (lf 114363102478534) (lf 891787499385962504) (lf 114363102478534) (lf 114363102478534)) (node (lf 7986896979) (lf 990899680093896724) (lf 7986896979) (lf 7986896979)) (lf 3228003)) (node (node (lf 59926403964965) (lf 102265856147484) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104422856248672278) (lf 114356457824336) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130793) (lf 8560226090190170095654) (lf 16712130793) (lf 16712130793)) (lf 102265520603152)))) (node (node (node (node (lf 90119) (lf 117658683621400) (lf 90119) (lf 90119)) (node (lf 95119165653132) (lf 136351522422812) (lf 95119165653132) (lf 95119165653132)) (node (lf 120960977617098) (lf 7748263089678137262088) (lf 120960977617098) (lf 120960977617098)) (node (lf 16846315707) (lf 107763548913706) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944059559941) (lf 98967723991086) (lf 15944059559941) (lf 15944059559941)) (node (lf 1482921) (lf 810743601981407276) (lf 1482921) (lf 1482921)) (node (lf 16443580645) (lf 882786900220477452) (lf 16443580645) (lf 16443580645)) (node (lf 3440913) (lf 8117459203021131530290) (lf 3440913) (lf 3440913))) (node (node (lf 1261021641035644936) (lf 1117012567442522202) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1613961) (lf 1080977172347093070) (lf 1613961) (lf 1613961)) (node (lf 110016824881924623630630956) (lf 990868891083964428) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3326269) (lf 8560226107782356140102) (lf 3326269) (lf 3326269))) (node (node (lf 127005338443943) (lf 1135039055815114768) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834460741651) (lf 1098959680724262932) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724936101522781798484) (lf 8560054952304818077732) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3506545))) (node (node (node (lf 1597587) (lf 102265520603164) (lf 1597587) (lf 1597587)) (node (lf 62125695688749) (lf 981879288041783340) (lf 62125695688749) (lf 62125695688749)) (node (lf 8389402717) (lf 738665112927502344) (lf 8389402717) (lf 8389402717)) (node (lf 139105000128732) (lf 97863783039024) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 5301723147) (lf 113262785364046) (lf 5301723147) (lf 5301723147)) (node (lf 16778748074) (lf 837764095133827116) (lf 16778748074) (lf 16778748074)) (node (lf 15638257863) (lf 882796795825274892) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 111063828348988) (lf 3359007) (lf 3359007))) (node (node (lf 51131384569877) (lf 116553869918224) (lf 51131384569877) (lf 51131384569877)) (node (lf 120410416439435) (lf 1117024661063794800) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 801722100888240148) (lf 16040911023) (lf 16040911023)) (node (lf 3490127) (lf 8560280157574954451026) (lf 3490127) (lf 3490127))) (node (node (lf 1044928033423917192) (lf 981879282806915096) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8929206034056095482002) (lf 13154115644) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150688575524852891828) (lf 909834887874822180) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 95668787241006) (lf 13221666949) (lf 13221666949)) (node (lf 133603213598867) (lf 102266662355002) (lf 133603213598867) (lf 133603213598867)) (node (lf 778319) (lf 7748434226463977652232) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 936857579513495600) (lf 2023663) (lf 2023663))) (node (node (lf 1204243) (lf 963877534855512118) (lf 1204243) (lf 1204243)) (node (lf 1630403) (lf 9298276000423524368428) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 76973062094860) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162411) (lf 127550597431356) (lf 3162411) (lf 3162411))) (node (node (lf 352291) (lf 138549740404752) (lf 352291) (lf 352291)) (node (lf 1495254455284219916) (lf 1135023662652194900) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 111225898279995991730552880) (lf 9002812830075578630164) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3359067)) (node (node (lf 6862972516324592599178) (lf 136351522422808) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832804037) (lf 909835982755938374) (lf 14832804037) (lf 14832804037)) (node (lf 16577650871) (lf 91266713255974) (lf 16577650871) (lf 16577650871)) (lf 11274575888))) (node (node (node (lf 1188963496369373188) (lf 98967589584931) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1098977826827436180) (lf 113260972736590) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1925351) (lf 107761267212296) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 127550597431344) (lf 3293443) (lf 3293443))) (node (node (lf 10182981046451145187346) (lf 1117005970372755534) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15503909063) (lf 927841590876684342) (lf 15503909063) (lf 15503909063)) (node (lf 8255266891) (lf 1044942875085570060) (lf 8255266891) (lf 8255266891)) (node (lf 3195187) (lf 945870284111102032) (lf 3195187) (lf 3195187))) (node (node (lf 125905424130181) (lf 117659824472080) (lf 125905424130181) (lf 125905424130181)) (node (lf 1712209) (lf 1098953083654234120) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 8117459186528457113620) (lf 16846332147) (lf 16846332147)) (lf 3178857)) (node (node (lf 33538393350181) (lf 131952670539804) (lf 33538393350181) (lf 33538393350181)) (node (lf 16577650887) (lf 115455969452114) (lf 16577650887) (lf 16577650887)) (node (lf 2040041) (lf 891806189405732906) (lf 2040041) (lf 2040041)) (lf 116561319460880)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131954482479128) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189349391) (lf 1135023662652096540) (lf 26941189349391) (lf 26941189349391)) (node (lf 1810525) (lf 9002641686692668473352) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 8560226092389193351210) (lf 2072701) (lf 2072701))) (node (node (lf 3020136461) (lf 927848737299611694) (lf 3020136461) (lf 3020136461)) (node (lf 136351657132200) (lf 927840490828185644) (lf 136351657132200) (lf 136351657132200)) (node (lf 16443547813) (lf 8117234002149041668108) (lf 16443547813) (lf 16443547813)) (node (lf 3195157) (lf 7748569357542543196210) (lf 3195157) (lf 3195157))) (node (node (lf 1946378259) (lf 136352529055840) (lf 1946378259) (lf 1946378259)) (node (lf 1908873) (lf 1080980470881976404) (lf 1908873) (lf 1908873)) (node (lf 7584211023) (lf 1098955282677858316) (lf 7584211023) (lf 7584211023)) (node (lf 3211591) (lf 8117504252211544850506) (lf 3211591) (lf 3211591))) (node (node (lf 8486285992611741450374) (lf 95668786282520) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102157552558725185994768402) (lf 936838888822538276) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664576181) (lf 936838887815643172) (lf 139104664576181) (lf 139104664576181)) (lf 3228021))) (node (node (node (lf 1409359877) (lf 117660831105052) (lf 1409359877) (lf 1409359877)) (node (lf 1369155862660497452) (lf 1135001675372658732) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 6241820701) (lf 7674611221371986198536) (lf 6241820701) (lf 6241820701)) (node (lf 16980541660) (lf 120952453562416) (lf 16980541660) (lf 16980541660))) (node (node (lf 26939175854093) (lf 131953475846179) (lf 26939175854093) (lf 26939175854093)) (node (lf 68723570745373) (lf 9150512896649229615148) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781959) (lf 765688906493804556) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 13154222140) (lf 3522847) (lf 3522847))) (node (node (lf 10478164998020038606868) (lf 94569274638352) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1053962173196812426) (lf 954863183003811894) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 936830091722620948) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162451) (lf 9003056064037875679324) (lf 3162451) (lf 3162451))) (node (node (lf 32438747488267) (lf 98967723819032) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135158293) (lf 120952655151164) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147507) (lf 107763146260516) (lf 8121147507) (lf 8121147507)) (lf 3539325))) (node (node (node (lf 2617319431) (lf 13087703208) (lf 2617319431) (lf 2617319431)) (node (lf 8929061900174174208146) (lf 119858848399450) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12987084341976450695248) (lf 9002812823478508863496) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067553) (lf 990902974870536240) (lf 8658067553) (lf 8658067553))) (node (node (lf 5570207763) (lf 1135014320695902262) (lf 5570207763) (lf 5570207763)) (node (lf 1026937276495052932) (lf 954862088726675502) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789388457) (lf 8560090967907697573900) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309867) (lf 936857587298205766) (lf 3309867) (lf 3309867))) (node (node (lf 1400995) (lf 927836086473162768) (lf 1400995) (lf 1400995)) (node (lf 44535523106831) (lf 1135024762163822678) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175186128) (lf 936830091722719252) (lf 16175186128) (lf 16175186128)) (lf 3408225)) (node (node (lf 8633913991695749628042) (lf 116554675683352) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295802005) (lf 108858899685446) (lf 14295802005) (lf 14295802005)) (node (lf 70926621122665) (lf 909834888009039910) (lf 70926621122665) (lf 70926621122665)) (lf 94568939094032))) (node (node (node (lf 2885787659) (lf 878301994438541356) (lf 2885787659) (lf 2885787659)) (node (lf 11437260579116744491030) (lf 1080980470076670036) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1990891) (lf 936823496532164616) (lf 1990891) (lf 1990891)) (node (lf 3482023) (lf 990889780730888242) (lf 3482023) (lf 3482023))) (node (node (lf 98966046916740) (lf 116559172075604) (lf 98966046916740) (lf 98966046916740)) (node (lf 1630405) (lf 100067638509622) (lf 1630405) (lf 1630405)) (node (lf 16846250187) (lf 8117459182130410602508) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 1098992671441977424) (lf 3326259) (lf 3326259))) (node (node (lf 8412526040113757855906) (lf 136351522422800) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 62128917192783) (lf 107761535279116) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 8560226080294565445652) (lf 16577880243) (lf 16577880243)) (lf 3309929)) (node (node (lf 59927477755949) (lf 94564442800156) (lf 59927477755949) (lf 59927477755949)) (node (lf 2040023) (lf 1098999263142862940) (lf 2040023) (lf 2040023)) (node (lf 8389615707) (lf 882803394908405802) (lf 8389615707) (lf 8389615707)) (lf 13087014928)))) (node (node (node (node (lf 1335429) (lf 13087604764) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122137102) (lf 138546787385372) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332555816989) (lf 666607515668217864) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 8560280135584721895466) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 94567463469188) (lf 107214061436974) (lf 94567463469188) (lf 94567463469188)) (node (lf 67624059232307) (lf 98967590010924) (lf 67624059232307) (lf 67624059232307)) (node (lf 7449944167) (lf 738667307924226060) (lf 7449944167) (lf 7449944167)) (node (lf 3490073) (lf 8560235103986494619698) (lf 3490073) (lf 3490073))) (node (node (lf 3959644179) (lf 1135043458626453624) (lf 3959644179) (lf 3959644179)) (node (lf 7181295691) (lf 1135024765922148438) (lf 7181295691) (lf 7181295691)) (node (lf 7449731119) (lf 738671709997269012) (lf 7449731119) (lf 7449731119)) (node (lf 3162443) (lf 8560235120479169036368) (lf 3162443) (lf 3162443))) (node (node (lf 92919941079177) (lf 11275075608) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410953392339) (lf 1098968476817285156) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205941) (lf 7674647265562168016932) (lf 136905641205941) (lf 136905641205941)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 131954482479132) (lf 2483200005) (lf 2483200005)) (node (lf 63225878470707) (lf 927837192024866862) (lf 63225878470707) (lf 63225878470707)) (node (lf 138553297944788) (lf 9002776794681489833992) (lf 138553297944788) (lf 138553297944788)) (node (lf 1056831) (lf 108864805060656) (lf 1056831) (lf 1056831))) (node (node (lf 26939175837705) (lf 136351522775160) (lf 26939175837705) (lf 26939175837705)) (node (lf 516155) (lf 8855401020266358947884) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 801717702841729036) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 108858899480636) (lf 3260709) (lf 3260709))) (node (node (lf 221199) (lf 102265856147472) (lf 221199) (lf 221199)) (node (lf 7315628107) (lf 981897974907617358) (lf 7315628107) (lf 7315628107)) (node (lf 62129722695761) (lf 1098959680723877908) (lf 62129722695761) (lf 62129722695761)) (lf 3342675)) (node (node (lf 90068884478223274941366282) (lf 100067638165528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531287651155091476) (lf 114362363404368) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 7986798647) (lf 9002947946860493013028) (lf 7986798647) (lf 7986798647)) (lf 3473791))) (node (node (node (lf 11208302727) (lf 117660831776854) (lf 11208302727) (lf 11208302727)) (node (lf 16443154611) (lf 138550546071676) (lf 16443154611) (lf 16443154611)) (node (lf 876647) (lf 1044909887320457224) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 990906273405468720) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 107214866743354) (lf 14161191059) (lf 14161191059)) (node (lf 12027736550504854511682) (lf 1116991675312308270) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145129) (lf 990868890009960460) (lf 16175145129) (lf 16175145129)) (node (lf 3457327) (lf 108864805371974) (lf 3457327) (lf 3457327))) (node (node (lf 1315106069726666786) (lf 1116987273641295888) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 131405666967755) (lf 630578720997998600) (lf 131405666967755) (lf 131405666967755)) (node (lf 7986913395) (lf 891820488291565588) (lf 7986913395) (lf 7986913395)) (lf 3514795)) (node (node (lf 26941055131661) (lf 94569274638364) (lf 26941055131661) (lf 26941055131661)) (node (lf 134704470204565) (lf 945870277333106768) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693423836756623464) (lf 7674737338654227218470) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 12080144400))) (node (node (node (lf 5033385995) (lf 981891932693938220) (lf 5033385995) (lf 5033385995)) (node (lf 16577388723) (lf 119858042503258) (lf 16577388723) (lf 16577388723)) (node (lf 8929278100447367282850) (lf 9003001974662858768392) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227913) (lf 936856486578618418) (lf 3227913) (lf 3227913))) (node (node (lf 954862087049461892) (lf 1135023667417153620) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 15638077639) (lf 927843789899939898) (lf 15638077639) (lf 15638077639)) (node (lf 68727060930667) (lf 909804097791148044) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522871) (lf 1098993770953605202) (lf 3522871) (lf 3522871))) (node (node (lf 1368103) (lf 927843783054671888) (lf 1368103) (lf 1368103)) (node (lf 6510223377) (lf 990868890211549196) (lf 6510223377) (lf 6510223377)) (node (lf 9224480056519836713138) (lf 990873289130475540) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3244397)) (node (node (lf 59926403915789) (lf 98967723819036) (lf 59926403915789) (lf 59926403915789)) (node (lf 51133398278219) (lf 5460866824533992112136) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255266907) (lf 1044928579018129450) (lf 8255266907) (lf 8255266907)) (lf 13086457880))))) (node (node (node (node (node (lf 155653) (lf 107214597963800) (lf 155653) (lf 155653)) (node (lf 11611226276) (lf 119858847760412) (lf 11611226276) (lf 11611226276)) (node (lf 138003542139091) (lf 7305541231908302716936) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 945863685296504874) (lf 16980599003) (lf 16980599003))) (node (node (lf 1155085) (lf 1135014320024813612) (lf 1155085) (lf 1155085)) (node (lf 12282405033) (lf 1117024660258488432) (lf 12282405033) (lf 12282405033)) (node (lf 7852630117) (lf 666609713886167052) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 1098986073164251186) (lf 3244301) (lf 3244301))) (node (node (lf 5838675991) (lf 1135024766928781398) (lf 5838675991) (lf 5838675991)) (node (lf 15638077637) (lf 1116994974249844794) (lf 15638077637) (lf 15638077637)) (node (lf 68727060930605) (lf 9002947933666353479692) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244349) (lf 1099005865581510760) (lf 3244349) (lf 3244349))) (node (node (lf 10847144912192639614982) (lf 1135023662652096528) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16107839694) (lf 936830092729516052) (lf 16107839694) (lf 16107839694)) (node (lf 68727597867093) (lf 747687705345048612) (lf 68727597867093) (lf 68727597867093)) (lf 3408241))) (node (node (node (lf 1204363) (lf 12080144412) (lf 1204363) (lf 1204363)) (node (lf 15973343402) (lf 927836092513239084) (lf 15973343402) (lf 15973343402)) (node (lf 6510321749) (lf 9002677715489687502856) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672658288700) (lf 936846584397054000) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1140973575) (lf 107214598996022) (lf 1140973575) (lf 1140973575)) (node (lf 12550815914) (lf 8855256905078282829868) (lf 12550815914) (lf 12550815914)) (node (lf 6912794663) (lf 8560027917512914272268) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 9003056040948131495986) (lf 3473693) (lf 3473693))) (node (node (lf 33537051025429) (lf 6442647568) (lf 33537051025429) (lf 33537051025429)) (node (lf 58829979607051) (lf 131953475846240) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040943823) (lf 7453250299084138692628) (lf 16040943823) (lf 16040943823)) (node (lf 3408207) (lf 1044949470007853136) (lf 3408207) (lf 3408207))) (node (node (lf 15637749925) (lf 819749693805658136) (lf 15637749925) (lf 15637749925)) (node (lf 8043744303020015894674) (lf 7248535600) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040563618513108) (lf 936838887815741476) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3506553))) (node (node (node (lf 11074117765) (lf 94569275613228) (lf 11074117765) (lf 11074117765)) (node (lf 133603213615283) (lf 1116988376374771758) (lf 133603213615283) (lf 133603213615283)) (node (lf 794719) (lf 801715504489578504) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 127556503011376) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10035389090457605750796) (lf 878304194132918326) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 614467) (lf 1135001672419639340) (lf 614467) (lf 614467)) (node (lf 1621361843598311524) (lf 936825693676109836) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3227943) (lf 1098992666072973372) (lf 3227943) (lf 3227943))) (node (node (lf 10551960982613441822734) (lf 11275075600) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 7315529741) (lf 981901273442500692) (lf 7315529741) (lf 7315529741)) (node (lf 62129454063665) (lf 7748434233061047418900) (lf 62129454063665) (lf 62129454063665)) (lf 3473751)) (node (node (lf 129204361732267) (lf 119858847760408) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510330785989) (lf 13154222143) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880279) (lf 1098968476817391652) (lf 16577880279) (lf 16577880279)) (lf 13086425104))) (node (node (node (lf 9739988966106397196292) (lf 136352529449080) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16443154597) (lf 102265856458810) (lf 16443154597) (lf 16443154597)) (node (lf 1925349) (lf 945863683014803464) (lf 1925349) (lf 1925349)) (node (lf 3252619) (lf 1044956066809086000) (lf 3252619) (lf 3252619))) (node (node (lf 46730922074131) (lf 981897981551394894) (lf 46730922074131) (lf 46730922074131)) (node (lf 14430101703) (lf 954858784957300782) (lf 14430101703) (lf 14430101703)) (node (lf 7315742795) (lf 936856484028481548) (lf 7315742795) (lf 7315742795)) (node (lf 3309873) (lf 1044946177378549834) (lf 3309873) (lf 3309873))) (node (node (lf 95119098552453) (lf 102266661453840) (lf 95119098552453) (lf 95119098552453)) (node (lf 130855844045002) (lf 936823495659749384) (lf 130855844045002) (lf 130855844045002)) (node (lf 8255332403) (lf 1044942875622440980) (lf 8255332403) (lf 8255332403)) (lf 3260771)) (node (node (lf 33538124898317) (lf 117659019165724) (lf 33538124898317) (lf 33538124898317)) (node (lf 12618104422856248573974) (lf 1098992666073096272) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114409) (lf 936839989206581286) (lf 16712114409) (lf 16712114409)) (lf 102259078152208)))) (node (node (node (node (lf 155655) (lf 117660831105048) (lf 155655) (lf 155655)) (node (lf 11611177100) (lf 138550545711132) (lf 11611177100) (lf 11611177100)) (node (lf 137453719216338) (lf 8117197971152999383048) (lf 137453719216338) (lf 137453719216338)) (node (lf 16846250203) (lf 1098986072627380266) (lf 16846250203) (lf 16846250203))) (node (node (lf 24740957921293) (lf 107214464729134) (lf 24740957921293) (lf 24740957921293)) (node (lf 2039989) (lf 9297942734051098345516) (lf 2039989) (lf 2039989)) (node (lf 15638241477) (lf 7305577262904345001996) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 9002902918560800620594) (lf 3457297) (lf 3457297))) (node (node (lf 153933305790484) (lf 1135026965952036954) (lf 153933305790484) (lf 153933305790484)) (node (lf 1908945) (lf 1117005969366122574) (lf 1908945) (lf 1908945)) (node (lf 1957999) (lf 9003001976861882023948) (lf 1957999) (lf 1957999)) (node (lf 3350935) (lf 936857581392625734) (lf 3350935) (lf 3350935))) (node (node (lf 127005875364007) (lf 11274518552) (lf 127005875364007) (lf 127005875364007)) (node (lf 63228026216531) (lf 90166329212964) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028083) (lf 765702103854563364) (lf 139104933028083) (lf 139104933028083)) (lf 3539313))) (node (node (node (lf 7158066364012550996100) (lf 107214866432028) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62125695688721) (lf 94569275064364) (lf 62125695688721) (lf 62125695688721)) (node (lf 6510321693) (lf 9002749773083725561864) (lf 6510321693) (lf 6510321693)) (node (lf 16980590836) (lf 1098976173398310960) (lf 16980590836) (lf 16980590836))) (node (node (lf 5301723143) (lf 117660831875158) (lf 5301723143) (lf 5301723143)) (node (lf 33539064438813) (lf 8855274919476792344620) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638257831) (lf 8560036924712169029644) (lf 15638257831) (lf 15638257831)) (node (lf 3440927) (lf 114362363281468) (lf 3440927) (lf 3440927))) (node (node (lf 51131384569869) (lf 131948911755280) (lf 51131384569869) (lf 51131384569869)) (node (lf 1053962173398212802) (lf 1135039059573309552) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 81367887380500) (lf 16040714415) (lf 16040714415)) (node (lf 3539279) (lf 1044950569519480914) (lf 3539279) (lf 3539279))) (node (node (lf 1400875) (lf 94564442800152) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 111057050353724) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 936856485639094308) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3391869))) (node (node (node (lf 13221798021) (lf 107214062026798) (lf 13221798021) (lf 13221798021)) (node (lf 6863008549520194945170) (lf 113261778632782) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12987084341976450695248) (lf 8117369107938839773192) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 16779231470) (lf 1044943972181000240) (lf 16779231470) (lf 16779231470))) (node (node (lf 1543675923) (lf 981891933365026870) (lf 1543675923) (lf 1543675923)) (node (lf 1663171) (lf 819754099905314862) (lf 1663171) (lf 1663171)) (node (lf 16175145191) (lf 1098955282677366796) (lf 16175145191) (lf 16175145191)) (node (lf 3195179) (lf 1099005860212703292) (lf 3195179) (lf 3195179))) (node (node (lf 417827) (lf 783720896249823248) (lf 417827) (lf 417827)) (node (lf 12249124504285802479628) (lf 981902372954128470) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 132507192074449) (lf 107762072125460) (lf 132507192074449) (lf 132507192074449)) (lf 3391835)) (node (node (lf 8633913991695816810658) (lf 138550545711128) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16443482325) (lf 936857580520210502) (lf 16443482325) (lf 16443482325)) (node (lf 9150697582724241866934) (lf 882803394639970342) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 11275624464))) (node (node (node (lf 92368171745412) (lf 98967590559788) (lf 92368171745412) (lf 92368171745412)) (node (lf 1499191) (lf 1080977171541786702) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 1098986070345678856) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 134148204101680) (lf 3318163) (lf 3318163))) (node (node (lf 10182981044251920580612) (lf 1135020368882270286) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 127008023109831) (lf 954863188640956470) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 107761535647756) (lf 7181262891) (lf 7181262891)) (node (lf 3227955) (lf 990906280384888912) (lf 3227955) (lf 3227955))) (node (node (lf 99517413499013) (lf 119858847760400) (lf 99517413499013) (lf 99517413499013)) (node (lf 6510223439) (lf 1098953083654496264) (lf 6510223439) (lf 6510223439)) (node (lf 16443662547) (lf 9002902902068126203924) (lf 16443662547) (lf 16443662547)) (lf 3211625)) (node (node (lf 26941055082509) (lf 136350717116444) (lf 26941055082509) (lf 26941055082509)) (node (lf 135804116164807) (lf 1098993765584724050) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 936842186350526506) (lf 2056315) (lf 2056315)) (lf 117660831105040)))) (node (node (node (node (lf 1106053) (lf 136352529055768) (lf 1106053) (lf 1106053)) (node (lf 61026184060971) (lf 117654187327516) (lf 61026184060971) (lf 61026184060971)) (node (lf 53332555817045) (lf 6272559592575707807752) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732084845) (lf 936842188229836842) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 80999653353768227677749252) (lf 954870335063883822) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1531963) (lf 954862088592457772) (lf 1531963) (lf 1531963)) (node (lf 15369543845) (lf 8559955859918876213260) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 8117504239017405317170) (lf 3277077) (lf 3277077))) (node (node (lf 1946378251) (lf 138551552344160) (lf 1946378251) (lf 1946378251)) (node (lf 1044949476048404616) (lf 1117009267901005908) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7584210991) (lf 738671705970737172) (lf 7584210991) (lf 7584210991)) (node (lf 3260743) (lf 8560226109981379395658) (lf 3260743) (lf 3260743))) (node (node (lf 8486322021408760414342) (lf 12080971800) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438002440724053245970) (lf 1044925280483532836) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 134706483601589) (lf 1044925280483147812) (lf 134706483601589) (lf 134706483601589)) (lf 3277173))) (node (node (node (lf 2483101701) (lf 119859854393372) (lf 2483101701) (lf 2483101701)) (node (lf 11216124826914795126800) (lf 98967724818478) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 68725718556701) (lf 8117333079141820743688) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 127550328635440) (lf 1056891) (lf 1056891))) (node (node (lf 44531361898509) (lf 131953475846211) (lf 44531361898509) (lf 44531361898509)) (node (lf 1423205656064114732) (lf 8855392013067104190508) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 16577781927) (lf 882798994848563212) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 134153572876348) (lf 3178789) (lf 3178789))) (node (node (lf 10478164998020038606860) (lf 95668786282512) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8634058124478159274122) (lf 963872581281824826) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946257) (lf 990873288056373268) (lf 62129856946257) (lf 62129856946257)) (node (lf 3195219) (lf 1098999263142969436) (lf 3195219) (lf 3195219))) (node (node (lf 58827026554891) (lf 819750793317302296) (lf 58827026554891) (lf 58827026554891)) (node (lf 64327672045589) (lf 108864805265478) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147495) (lf 909817291930681380) (lf 8121147495) (lf 8121147495)) (lf 3359103))) (node (node (node (lf 4764803079) (lf 107214598897718) (lf 4764803079) (lf 4764803079)) (node (lf 8929061901273685835922) (lf 12080971872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1585337444088922192) (lf 107761266819080) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 8658034801) (lf 1044946171204288560) (lf 8658034801) (lf 8658034801))) (node (node (lf 3422773267) (lf 927848738104918074) (lf 3422773267) (lf 3422773267)) (node (lf 1630279) (lf 981883686490947630) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 9002812825677532119052) (lf 15638241449) (lf 15638241449)) (node (lf 3326251) (lf 945864786552963142) (lf 3326251) (lf 3326251))) (node (node (lf 1466531) (lf 954857684640038928) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 1117012562409160794) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507124957392) (lf 990873288056471572) (lf 132507124957392) (lf 132507124957392)) (lf 3440993)) (node (node (lf 1417261) (lf 117654187327512) (lf 1417261) (lf 1417261)) (node (lf 16443416725) (lf 1098987168514957382) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710259515496) (lf 936856485773312038) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107213926793232))) (node (node (node (lf 5033271307) (lf 878304193461829676) (lf 5033271307) (lf 5033271307)) (node (lf 11437512784544503578646) (lf 1117009267095699540) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1925315) (lf 9002947931467330224136) (lf 1925315) (lf 1925315)) (node (lf 3383707) (lf 97863783120946) (lf 3383707) (lf 3383707))) (node (node (lf 116558232961156) (lf 116561319559252) (lf 116558232961156) (lf 116558232961156)) (node (lf 15637995717) (lf 1080963978207559734) (lf 15637995717) (lf 15637995717)) (node (lf 16846250155) (lf 8560181039900245147660) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 990907379896516690) (lf 3359031) (lf 3359031))) (node (node (lf 8412490009117514285188) (lf 138550545711120) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 53331750412305) (lf 107761535541260) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315731) (lf 936830093601931284) (lf 16846315731) (lf 16846315731)) (lf 3342697)) (node (node (lf 59926672416781) (lf 1080958476085461020) (lf 59926672416781) (lf 59926672416781)) (node (lf 2040021) (lf 127550597431391) (lf 2040021) (lf 2040021)) (node (lf 8389615675) (lf 9002812842170206535722) (lf 8389615675) (lf 8389615675)) (lf 131954482479120)))) (node (node (node (node (lf 1597573) (lf 94568939094044) (lf 1597573) (lf 1597573)) (node (lf 91277957943849737030778894) (lf 783720904437121068) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6241869909) (lf 882786899952041992) (lf 6241869909) (lf 6241869909)) (node (lf 68727329366077) (lf 990885383758381098) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11543879818) (lf 1080971124630487086) (lf 11543879818) (lf 11543879818)) (node (lf 33539064422427) (lf 1080962878159061036) (lf 33539064422427) (lf 33539064422427)) (node (lf 7986815079) (lf 738667308729532428) (lf 7986815079) (lf 7986815079)) (node (lf 3326235) (lf 945853785531105330) (lf 3326235) (lf 3326235))) (node (node (lf 3959644171) (lf 11274485776) (lf 3959644171) (lf 3959644171)) (node (lf 5302214667) (lf 119858847809626) (lf 5302214667) (lf 5302214667)) (node (lf 16175194347) (lf 882796796362145812) (lf 16175194347) (lf 16175194347)) (node (lf 3375437) (lf 9002956978249003581520) (lf 3375437) (lf 3375437))) (node (node (lf 128104447402149) (lf 131952670539800) (lf 128104447402149) (lf 128104447402149)) (node (lf 133605361361107) (lf 13154115632) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461525) (lf 8117369123332002562084) (lf 139104664461525) (lf 139104664461525)) (lf 3375481))) (node (node (node (lf 9463472261) (lf 136350381572124) (lf 9463472261) (lf 9463472261)) (node (lf 11289920813158002606098) (lf 954858789789138990) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14832845012) (lf 74770817613832) (lf 14832845012) (lf 14832845012)) (node (lf 1007727) (lf 111063828348976) (lf 1007727) (lf 1007727))) (node (node (lf 44531361882121) (lf 136351522422851) (lf 44531361882121) (lf 44531361882121)) (node (lf 516151) (lf 9150548925446248644652) (lf 516151) (lf 516151)) (node (lf 66528037642343) (lf 76969840869388) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309861) (lf 1098987168514752572) (lf 3309861) (lf 3309861))) (node (node (lf 778267) (lf 113260972589072) (lf 778267) (lf 778267)) (node (lf 6241738765) (lf 1080977167783559246) (lf 6241738765) (lf 6241738765)) (node (lf 62129722695729) (lf 801722101559345172) (lf 62129722695729) (lf 62129722695729)) (lf 3391829)) (node (node (lf 90068884532266470469812234) (lf 102266661453848) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832804051) (lf 115461875032146) (lf 14832804051) (lf 14832804051)) (node (lf 7986667575) (lf 8560280132286187012132) (lf 7986667575) (lf 7986667575)) (lf 3506559))) (node (node (node (lf 13356032135) (lf 119859855032410) (lf 13356032135) (lf 13356032135)) (node (lf 99517816152213) (lf 837769597523804214) (lf 99517816152213) (lf 99517816152213)) (node (lf 942183) (lf 74774038937608) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 1044949469739221040) (lf 3187075) (lf 3187075))) (node (node (lf 14161436819) (lf 1080971125435793466) (lf 14161436819) (lf 14161436819)) (node (lf 12027664488512300269574) (lf 1135006073821823022) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9150666052579048063144) (lf 1044912086343712780) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3506479) (lf 1098987173883838534) (lf 3506479) (lf 3506479))) (node (node (lf 10773348923200854310916) (lf 1135001672419213328) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 131405666967751) (lf 738665112055087112) (lf 131405666967751) (lf 131405666967751)) (node (lf 8255348851) (lf 909834886801080340) (lf 8255348851) (lf 8255348851)) (lf 3539297)) (node (node (lf 59926672416811) (lf 95668786282524) (lf 59926672416811) (lf 59926672416811)) (node (lf 9003002017000365523092) (lf 990906273606893648) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693423836756607080) (lf 891803992932794406) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 13087703056))) (node (node (node (lf 5033517067) (lf 94568939520044) (lf 5033517067) (lf 5033517067)) (node (lf 16577388711) (lf 1117012565630582874) (lf 16577388711) (lf 16577388711)) (node (lf 1876069) (lf 1044909887589253128) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 945863685833375794) (lf 3260681) (lf 3260681))) (node (node (lf 116560313360516) (lf 981902379597906006) (lf 116560313360516) (lf 116560313360516)) (node (lf 14027382921) (lf 963872586918969402) (lf 14027382921) (lf 14027382921)) (node (lf 7584194667) (lf 7748569336651822268428) (lf 7584194667) (lf 7584194667)) (node (lf 3359035) (lf 1044956072983199836) (lf 3359035) (lf 3359035))) (node (node (lf 30239724199943) (lf 1080966172666970128) (lf 30239724199943) (lf 30239724199943)) (node (lf 7583965201) (lf 1044912086343999500) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 1044916484659019796) (lf 2007157) (lf 2007157)) (lf 3260781)) (node (node (lf 59927477723149) (lf 100067638165532) (lf 59927477723149) (lf 59927477723149)) (node (lf 67626072629275) (lf 6272523563778688778248) (lf 67626072629275) (lf 67626072629275)) (node (lf 8255266875) (lf 93465736609834) (lf 8255266875) (lf 8255266875)) (lf 13087604760))))) (node (node (node (node (node (lf 286725) (lf 107214866432024) (lf 286725) (lf 286725)) (node (lf 95119165653132) (lf 12080381980) (lf 95119165653132) (lf 95119165653132)) (node (lf 138003542139083) (lf 7453115184498247565320) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 990899681570291754) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944059559947) (lf 98967723819043) (lf 15944059559947) (lf 15944059559947)) (node (lf 1499305) (lf 1135039058768003184) (lf 1499305) (lf 1499305)) (node (lf 7315693605) (lf 6567707499954620760076) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 7453376416366379712562) (lf 3293453) (lf 3293453))) (node (node (lf 5838921751) (lf 119859854442586) (lf 5838921751) (lf 5838921751)) (node (lf 14027366537) (lf 1135009372759359546) (lf 14027366537) (lf 14027366537)) (node (lf 7584194605) (lf 8560235083095773691916) (lf 7584194605) (lf 7584194605)) (node (lf 3277117) (lf 134153572876396) (lf 3277117) (lf 3277117))) (node (node (lf 100617059377319) (lf 131948912312336) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 1044916484390510612) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 765702099828031524) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3457393))) (node (node (node (lf 1335435) (lf 13087703068) (lf 1335435) (lf 1335435)) (node (lf 15973343398) (lf 954857690277511212) (lf 15973343398) (lf 15973343398)) (node (lf 68725987057749) (lf 738665109706276872) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672121417788) (lf 990889780730806320) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3154255887) (lf 102266662314042) (lf 3154255887) (lf 3154255887)) (node (lf 137451504287914) (lf 9150404810258172526636) (lf 137451504287914) (lf 137451504287914)) (node (lf 16040927463) (lf 738667311950757900) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 1098976173398786098) (lf 3490077) (lf 3490077))) (node (node (lf 33537050976269) (lf 11274518544) (lf 33537050976269) (lf 33537050976269)) (node (lf 99740291233317385788735498) (lf 136351522422880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 7674611227969055965204) (lf 16040943791) (lf 16040943791)) (node (lf 3440975) (lf 9003056057440805912656) (lf 3440975) (lf 3440975))) (node (node (lf 128104447385737) (lf 927836086473162776) (lf 128104447385737) (lf 128104447385737)) (node (lf 8929188018558074372242) (lf 134148203995184) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513076) (lf 1044925280483246116) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3539321))) (node (node (node (lf 13221601413) (lf 94569274826796) (lf 13221601413) (lf 13221601413)) (node (lf 102816619585683) (lf 1135002774884286510) (lf 102816619585683) (lf 102816619585683)) (node (lf 778331) (lf 882803392626704392) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 13154222128) (lf 2056439) (lf 2056439))) (node (node (lf 10035389090457605750792) (lf 927848737836482614) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 680003) (lf 9150666019036560490540) (lf 680003) (lf 680003)) (node (lf 1621361844068098150) (lf 990868890009862156) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3260711) (lf 1044956066809086012) (lf 3260711) (lf 3260711))) (node (node (lf 303139) (lf 131952670539792) (lf 303139) (lf 303139)) (node (lf 7315628045) (lf 1080980466318442580) (lf 7315628045) (lf 7315628045)) (node (lf 111225898279995991999184976) (lf 8117369114535909539860) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3490135)) (node (node (lf 102815948431499) (lf 12080381976) (lf 102815948431499) (lf 102815948431499)) (node (lf 134705007206611) (lf 13154222175) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781975) (lf 107763279986726) (lf 16577781975) (lf 16577781975)) (lf 10938974224))) (node (node (node (lf 9739988966106397196292) (lf 138551552704636) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16443154581) (lf 1080966176425508922) (lf 16443154581) (lf 16443154581)) (node (lf 1990885) (lf 990899679288590344) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 120953527566384) (lf 3260675) (lf 3260675))) (node (node (lf 46731190542357) (lf 113262784675918) (lf 46731190542357) (lf 46731190542357)) (node (lf 15503843527) (lf 1135002771931267118) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 945863683283238924) (lf 7315742763) (lf 7315742763)) (node (lf 3326257) (lf 111063828627530) (lf 3326257) (lf 3326257))) (node (node (lf 125905692598437) (lf 113261777895440) (lf 125905692598437) (lf 125905692598437)) (node (lf 130855844044998) (lf 1044909887320743944) (lf 130855844044998) (lf 130855844044998)) (node (lf 7718199347) (lf 107762072518676) (lf 7718199347) (lf 7718199347)) (lf 3309923)) (node (node (lf 59927477723179) (lf 119858042454044) (lf 59927477723179) (lf 59927477723179)) (node (lf 14430134471) (lf 990907373118521426) (lf 14430134471) (lf 14430134471)) (node (lf 16712114409) (lf 93462515286058) (lf 16712114409) (lf 16712114409)) (lf 107214866432016)))) (node (node (node (node (lf 155659) (lf 119859854393368) (lf 155659) (lf 155659)) (node (lf 1433647) (lf 113256140750876) (lf 1433647) (lf 1433647)) (node (lf 137453719216330) (lf 8559919828922833928200) (lf 137453719216330) (lf 137453719216330)) (node (lf 16846250171) (lf 8117459198623085019178) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946296333) (lf 878301994572759086) (lf 1946296333) (lf 1946296333)) (node (lf 16711590057) (lf 819754099771097132) (lf 16711590057) (lf 16711590057)) (node (lf 15638241445) (lf 7453151215494289850380) (lf 15638241445) (lf 15638241445)) (node (lf 3522833) (lf 7674755359649806499890) (lf 3522833) (lf 3522833))) (node (node (lf 153933305790472) (lf 131952334995552) (lf 153933305790472) (lf 153933305790472)) (node (lf 1712265) (lf 1135020367875637326) (lf 1712265) (lf 1712265)) (node (lf 7584211051) (lf 1044912086612508684) (lf 7584211051) (lf 7584211051)) (node (lf 3547567) (lf 9002947965552190685254) (lf 3547567) (lf 3547567))) (node (node (lf 6715398561535624495238) (lf 12079824920) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 50033618214931) (lf 107763146154020) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641320629) (lf 90163980402724) (lf 136905641320629) (lf 136905641320629)) (lf 3178869))) (node (node (node (lf 1089541) (lf 113262784528412) (lf 1089541) (lf 1089541)) (node (lf 62125695672337) (lf 1080958479844114476) (lf 62125695672337) (lf 62125695672337)) (node (lf 68725987057693) (lf 765686707470549000) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105000128732) (lf 13153828912) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 5301985295) (lf 119859855130714) (lf 5301985295) (lf 5301985295)) (node (lf 68723570860077) (lf 927836087681400876) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040911047) (lf 747674511205515276) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 120959433146428) (lf 3473695) (lf 3473695))) (node (node (lf 10478020865789331144716) (lf 136347495137296) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 981897982089117834) (lf 1135043457619820664) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 107762072027156) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178833) (lf 1098993765584830546) (lf 3178833) (lf 3178833))) (node (node (lf 32438747504683) (lf 1080958476085461016) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045651) (lf 114355585286204) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298276040562678857908) (lf 990899681167638564) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 12080971811) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8929061901273753084066) (lf 116560313516116) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1585320401457348688) (lf 8560090965708674318344) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8658067577) (lf 108858899480624) (lf 8658067577) (lf 8658067577))) (node (node (lf 1812111379) (lf 107214598307894) (lf 1812111379) (lf 1812111379)) (node (lf 1728707) (lf 837768498414829614) (lf 1728707) (lf 1728707)) (node (lf 15638257833) (lf 882803392895139852) (lf 15638257833) (lf 15638257833)) (node (lf 3244331) (lf 134148204101692) (lf 3244331) (lf 3244331))) (node (node (lf 1351843) (lf 98967589584912) (lf 1351843) (lf 1351843)) (node (lf 1495254456089575436) (lf 1080981565830070358) (lf 1495254456089575436) (lf 1495254456089575436)) (node (lf 132507124957392) (lf 891794094777925652) (lf 132507124957392) (lf 132507124957392)) (lf 3318163)) (node (node (lf 8633859947400709554314) (lf 1080963973643681816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832803989) (lf 990900776048754758) (lf 14832803989) (lf 14832803989)) (node (lf 2039929) (lf 9002812839971183280166) (lf 2039929) (lf 2039929)) (lf 11274838032))) (node (node (node (lf 1138699) (lf 98967589773356) (lf 1138699) (lf 1138699)) (node (lf 30239992635415) (lf 1117005968560816206) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892547) (lf 9002920909869565952008) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 107764085391410) (lf 3326211) (lf 3326211))) (node (node (lf 10182981046450943836164) (lf 963886881576763476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8486466157489704943750) (lf 963870387895713846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 1098986070614114316) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 1044949475913433168) (lf 3277107) (lf 3277107))) (node (node (lf 125906229502117) (lf 12080381968) (lf 125906229502117) (lf 125906229502117)) (node (lf 7583965263) (lf 666609717040283660) (lf 7583965263) (lf 7583965263)) (node (lf 16443662515) (lf 8117477200926966628372) (lf 16443662515) (lf 16443662515)) (lf 3228009)) (node (node (lf 59926672416805) (lf 138549740404764) (lf 59926672416805) (lf 59926672416805)) (node (lf 135254360342726) (lf 1044956066809110620) (lf 135254360342726) (lf 135254360342726)) (node (lf 8389615731) (lf 1044928579018031146) (lf 8389615731) (lf 8389615731)) (lf 119859854393360)))) (node (node (node (node (lf 1138821) (lf 138551552344088) (lf 1138821) (lf 1138821)) (node (lf 61026049777679) (lf 119853210615836) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510321755) (lf 666607514862911496) (lf 6510321755) (lf 6510321755)) (node (lf 68727732084797) (lf 9002947950159027896362) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 94567463469188) (lf 963877534318641198) (lf 94567463469188) (lf 94567463469188)) (node (lf 33539064487979) (lf 963869287847215148) (lf 33539064487979) (lf 33539064487979)) (node (lf 1099005867796758692) (lf 666609717912698892) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3293461) (lf 8560226096787239862322) (lf 3293461) (lf 3293461))) (node (node (lf 3959660571) (lf 1117024662070427760) (lf 3959660571) (lf 3959660571)) (node (lf 1663051) (lf 1135023666410520660) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 882795696850501652) (lf 7449960527) (lf 7449960527)) (node (lf 3293511) (lf 8560280153176907939914) (lf 3293511) (lf 3293511))) (node (node (lf 8486322024707295297670) (lf 102265856147480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020455122562727954) (lf 90167201751076) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 90167201628196) (lf 139104933028069) (lf 139104933028069)) (lf 3309941))) (node (node (node (lf 1409392645) (lf 10939531292) (lf 1409392645) (lf 1409392645)) (node (lf 1369155862660481040) (lf 819750800967778350) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 8389369885) (lf 8560054936911655288840) (lf 8389369885) (lf 8389369885)) (node (lf 1056887) (lf 7248248880) (lf 1056887) (lf 1056887))) (node (node (lf 26939175854089) (lf 131954483036272) (lf 26939175854089) (lf 26939175854089)) (node (lf 11658900734477227884572) (lf 9150539918246993887276) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15503777959) (lf 8560054939110678544396) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 936857579513495612) (lf 3195173) (lf 3195173))) (node (node (lf 10478164998020038557708) (lf 12080971792) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 7315529803) (lf 954876377143345230) (lf 7315529803) (lf 7315529803)) (node (lf 62129856913457) (lf 1044916484390125588) (lf 62129856913457) (lf 62129856913457)) (node (lf 3277139) (lf 1099005860212736104) (lf 3277139) (lf 3277139))) (node (node (lf 90067113590792198824411146) (lf 927837185984806936) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1531274456545771540) (lf 111063828348991) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 8121147479) (lf 8560226089090658467876) (lf 8121147479) (lf 8121147479)) (lf 3383707))) (node (node (node (lf 4764852231) (lf 107214867333178) (lf 4764852231) (lf 4764852231)) (node (lf 12148170917) (lf 131953476305008) (lf 12148170917) (lf 12148170917)) (node (lf 843877) (lf 936823494652952584) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 111057922768944) (lf 8658034785) (lf 8658034785))) (node (node (lf 5570453523) (lf 954870335869190202) (lf 5570453523) (lf 5570453523)) (node (lf 56630687948871) (lf 98967724228654) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712081641) (lf 107761535254540) (lf 16712081641) (lf 16712081641)) (node (lf 3457325) (lf 990900782826750022) (lf 3457325) (lf 3457325))) (node (node (lf 1351717) (lf 94564442800144) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929432590) (lf 1135026961187078234) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175136976) (lf 1044916484390223892) (lf 16175136976) (lf 16175136976)) (lf 3473761)) (node (node (lf 26941055131685) (lf 119853210615832) (lf 26941055131685) (lf 26941055131685)) (node (lf 134705007206597) (lf 1044946171204460618) (lf 134705007206597) (lf 134705007206597)) (node (lf 1693423836756623476) (lf 1044942876830400550) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 12079882256))) (node (node (node (lf 2885804043) (lf 927848737165393964) (lf 2885804043) (lf 2885804043)) (node (lf 11437512784544503480342) (lf 1135023665605214292) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1990851) (lf 9002956938666584981512) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 891820490304831538) (lf 3178761) (lf 3178761))) (node (node (lf 116560313360530) (lf 1080980471888609364) (lf 116560313360530) (lf 116560313360530)) (node (lf 13356277897) (lf 1116992775226589238) (lf 13356277897) (lf 13356277897)) (node (lf 15772246187) (lf 9002902897670079692812) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 1044950575425060946) (lf 3424567) (lf 3424567))) (node (node (lf 8412526037914533249156) (lf 837769590141796368) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 62127843434513) (lf 891789698409218060) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 9002947938064399990804) (lf 16846315699) (lf 16846315699)) (lf 3178861)) (node (node (lf 33538124849165) (lf 1116987273641295900) (lf 33538124849165) (lf 33538124849165)) (node (lf 16644751572) (lf 1099005860212703327) (lf 16644751572) (lf 16644751572)) (node (lf 8255332443) (lf 107763548520490) (lf 8255332443) (lf 8255332443)) (lf 136352529055760)))) (node (node (node (node (lf 1138823) (lf 107214061027356) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 98967590600748) (lf 131403384971431) (lf 131403384971431)) (node (lf 8389369947) (lf 7674512142180183867400) (lf 8389369947) (lf 8389369947)) (node (lf 68727329235005) (lf 1044928579286925354) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 94567463469188) (lf 1116999921649516590) (lf 94567463469188) (lf 94567463469188)) (node (lf 67623924949019) (lf 1116991675178090540) (lf 67623924949019) (lf 67623924949019)) (node (lf 7047274567) (lf 882795696313630732) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 8560280139982768406578) (lf 3375389) (lf 3375389))) (node (node (lf 6107389979) (lf 94560952975376) (lf 6107389979) (lf 6107389979)) (node (lf 58829979639883) (lf 1080983769416859738) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194343) (lf 765693303735009300) (lf 16175194343) (lf 16175194343)) (node (lf 3391821) (lf 8560280156475442823248) (lf 3391821) (lf 3391821))) (node (node (lf 11342766217) (lf 136350717116440) (lf 11342766217) (lf 11342766217)) (node (lf 120410819158163) (lf 114354578513968) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664461493) (lf 9002812838871671652388) (lf 139104664461493) (lf 139104664461493)) (lf 3408249))) (node (node (node (lf 11074084997) (lf 136352529055772) (lf 11074084997) (lf 11074084997)) (node (lf 11289920815357025861650) (lf 981880387553411118) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16913244378) (lf 936823494652854280) (lf 16913244378) (lf 16913244378)) (node (lf 1007711) (lf 114362363281456) (lf 1007711) (lf 1007711))) (node (node (lf 44533509398541) (lf 136352529547384) (lf 44533509398541) (lf 44533509398541)) (node (lf 516143) (lf 9150566939844758159404) (lf 516143) (lf 516143)) (node (lf 66528037642341) (lf 107761535156236) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326245) (lf 990906273405468732) (lf 3326245) (lf 3326245))) (node (node (lf 188431) (lf 116559507521552) (lf 188431) (lf 188431)) (node (lf 7315480589) (lf 1117005965339394126) (lf 7315480589) (lf 7315480589)) (node (lf 70926084186161) (lf 882803393432010772) (lf 70926084186161) (lf 70926084186161)) (lf 3424597)) (node (node (lf 90068884532267569981440010) (lf 113261777895448) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916741) (lf 120959433171036) (lf 14295916741) (lf 14295916741)) (node (lf 16712130803) (lf 990882085223497764) (lf 16712130803) (lf 16712130803)) (lf 3539327))) (node (node (node (lf 1122313) (lf 13087604832) (lf 1122313) (lf 1122313)) (node (lf 134702322573477) (lf 1080963977402253366) (lf 134702322573477) (lf 134702322573477)) (node (lf 942187) (lf 1098953083654209544) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 114356457701424) (lf 3195139) (lf 3195139))) (node (node (lf 115460667506835) (lf 1135014320964337722) (lf 115460667506835) (lf 115460667506835)) (node (lf 12027736546106338197510) (lf 819750796135940142) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 76973062193164) (lf 1925227) (lf 1925227)) (node (lf 3178801) (lf 936859786321461322) (lf 3178801) (lf 3178801))) (node (node (lf 1315106069256880132) (lf 98967723819024) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532717255) (lf 74773166424072) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 936856484565352468) (lf 7852679251) (lf 7852679251)) (lf 3162467)) (node (node (lf 33538124898341) (lf 12080971804) (lf 33538124898341) (lf 33538124898341)) (node (lf 1761367) (lf 1044949469739343952) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 9002902911963730853926) (lf 136905775554793) (lf 136905775554793)) (lf 107214597963792))) (node (node (node (lf 11476770955) (lf 107213927219244) (lf 11476770955) (lf 11476770955)) (node (lf 135801968418983) (lf 131952670539872) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315726437) (lf 9003056017858387312648) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 990899682107162674) (lf 3293449) (lf 3293449))) (node (node (lf 1677910035) (lf 117658683703382) (lf 1677910035) (lf 1677910035)) (node (lf 1908935) (lf 981886985428484154) (lf 1908935) (lf 1908935)) (node (lf 68727060930661) (lf 8117504218126684389388) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506491) (lf 120959433277532) (lf 3506491) (lf 3506491))) (node (node (lf 56628540203047) (lf 113256140750864) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192721) (lf 76973062479884) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867123) (lf 9003056024455457079316) (lf 68727597867123) (lf 68727597867123)) (lf 3309933)) (node (node (lf 90673421238059478307602444) (lf 102266661453852) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 104576584825608357357961242) (lf 630578717843881992) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 891820489767960618) (lf 8255135803) (lf 8255135803)) (lf 107213926793240))))))
set_option maxRecDepth 524288 in
private def p26590 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3de62798331065a009c304847a9eef122c2f384dc9eeb04ec0624f73823210027b8c33f19c93dbe04083329edb18241ce840c9ed33bc41a38ce48eb31d6c3ac4f678c1e3d9628e864c9ccb18443264e558af203741284e4d8ad211ec2e085aa9c77120c0af4e35894a01641704deb82ba37260348dc78d6e19e63d586789b2b148c2a94161828e07e40b04d918c360ed42c54d87828e00e40fd81608ef71e6c3bd4cbb8c3a162a334c6690f2a162a64fc47708ce0b4a3c2c5770c22094a3b7c3b301a603ba39bc48902c11c860a284510d561edc3a8471781de1c4e35d86958f021a522efc5df0c991bbe08285b7021e176c367c69b0eb61e92361c3d501ed1b0629085528ceb148c1134673857a040c2dc82770bb61bd43db879c81fb123c0b940f781fa006407b466580fe025a2f1c5e30c99198616684f701060cc21aec60f054d02e629e847f03e6187411a86e10dc6198433287790ede142c22d84c2800f02e405b80071c8e0c0c72f42fb8dd21ea43c7412f8e421b02003c12f016e029c05c8063015219d400386cf0ce506c62968364801314b41b440078066001c0048737060634ca004cf6903aa08046f487130d9a19843618ca106b9001e17d8495006600bc0d880070f0a39746e4819d1319001e0048007000212940c182df09d31b2417ac74f0e2d06c617a81b085f73da4003800103aa080472284e91bd21bbc38986cd0cc21b0c0c184a505f51c6e5388e3c8ceb02e433a80350062328c01a80310606327a388c7a90e35197632e87109943001c00084a103051a9600380050d491e7e38887218f521daa0dfc7890e41050e16481be825f050c09780b701721b3e01a83031b251b2e3d486ca828704bc05b8672825f050c09780b7014e02e405480330012000433a835d1ed2075410087371a6634e468f87130d9a0bc433086cf1a611c4e003800309ce06ea367c7130ce10d76019802f000e000c71f8d2f1b8e3da40ea82011c8e37a427381bb0d9a198438986cf1c760d743cf4a718676390a3cfc14f0332098c0bb435d896e01747178e47029e059c24981931c92089430e864906ba18b4538476d89ce13947004675816e00c40198675190a1cde24a82c9005e0f4c16946d78cd21cda367c009000219c624f82de83ff19843b64143825e02dc05380b9006a050c33881ff1b2919c605c80a7016e04bc3398143806600bc00380050006053c0a186711ed207547b384e90dde1e1472e8d331cbe3724273819d037605dc367826904ba199473086d71c491e16164830501320b4c69b8e6b01020f6472a833b1cc91bbe7b3814f006600bc00380050006391c7228d2f1b8e139c0ce81bb02ee1b3c134825d0cca392471186d78dda1a9614b8561047d19b633486ee87b71984389412f816e029c05c80a9006a00bc0048007000204bc1ed84a103061b24336871705be1a947b2809900fe361a352c3db09420024000800703061b24336871705be1a947b482011bd237b41788dea8d4b12840048001000e060c364866d0e2e0b7c0188cbf198a0bc46604675806232fa1edc03507b600bc0a18671814208046f48def060a37b20a1c031199232fc1828cc4825f02dc05380b90062001c0018001025e19c425081830d821b0c32e86610ed61b340a181ba8ce700d46c84671825e02dc05380b9000e000c33886c30cc21b340dd84e71c8e39ac1828e5e8ce3001c0008183094a06c417d82f5860a0bd472542fb9c7e0bec71d41b183623912274ce2f1c620c1471a44598f561b0a1edcd951b2207fe1828d92837f12441ed82d2836339341788e5c825f02dc05380b90062001c00081b10f3e12840c186c10d861974330876b0d9a1d84097814388b2139c27484ed0986131432a85490f0a19c438f834a825f02dc0538143027600d401880330012001c00181bf055a04bc34f86a50cea19cc37e86d7054207fc2fc847f08c11e7e0d881d5014e02e4054802f0012001c0008ca103061b24336871705be1e7c0508f648f3f075405b879e994306c40ea80b7017200d4018802f094a1e7c0508ca08f3f00c4019802f0f3e3da465d825d19093da601780a09ecb00d40188ca1993e328c1788ca09ec31b0c3d586cc8f3f3d9c7ad41b1816e029c09d8035006200cc004800700023d840c186c10d861974330876b0ec23da414b81b1025e3d9435086a50ce219cc3cf86d703fe11fc23084c3098a16cc2b08f6b8caa175a7b4c6eb0d9a001c0028003047e117c0df4f6583aa02dc01a8031005e3d927b0c1d5016e02e47b04f6581423d927b3c48f092a39127b2cf57193a053c0ba81a519913d5e7ab8c9f091a32927b1c7a90d813d8625284a1006200bc0508cbf0612340417c8cf49ebf1bb47aec79b0d9d3d6e0a781789eb312842624f57891e12546754f5581923d4e3ab868d8f121a327a8c05d03293d3e28a83790cb2111c05384530ea21d5c33a86730e961a343c38401018a0cfc2a445af84b2036412841c3838608922d4c5af08ce16a27a6cf4b196207ec6f84f4b83de07b40eb8cb89e93326c6cb81e91b0d3d1e0fa81db1bf93d1616682c91d560cfc759415d828e05727a1c15108da09240cb4f419e82150429d8e349e8338dc2a28eca9c5338a471585451d4538a62a0853b1c513cfe0cc820c9e7b011c1694f3b83fa07cc0f38cb09e73079c0f981f91b0d) (q (ReplayFast.packedGroup 6 0x405608f84009f4b3e942264f759eea04d2809c51306a940462f98400a01f1844207500d85ca0d8a099c0e70265402e22990099f0204d2803c11702694016040809ea00704d47c0844c9feb00fc7bc478b8eb21e2a7eac52304493f3629682249f8717cc1ff4fa58c4e3e463ca87528dab1b543584f79891e05da7b9c66b0d5d3d561bf8f5508a51e360a287648d1f03142a4868f0f193dc600f806c9ed31e042304f658be61d6a7a7c5210aa938ee3298def885e3f3a6f5ccc91cd607a46f74d918e021d7265cc625090a189a3dfc1511fa91ef60a58fcc8e43111439047bb882e3d3a3dcc1511fe91ede01a8dea8f6b07c465c44518cae11423d7c4851b211eb62448cba8f573da477647a9867e3e923d1c6031ec90b4e16682d28f3707e47e1421b857e086a3c4c4ed1f211d6e2238f728ce30b0c338473780761cda3a7c1471c751cae19b8f708e1f0b347bc4159828e056210cc2bf043106e60a581b8837b052c0de41bb829606ea193c2c5064d0b6e16182da85c30b0c1704277857a09da0c2c1490309060e0a48182830305240c04273857a09ca10ec2bf0439057e0a3815e82b7051c0ad41b7829606da11fc14d047d0e56163839485bb0b0c16e42df85860b7a171c2c305c50e46163839087330b1c1cc4393858e0e4a200c44708010d5622583548d571c3c35547018e1e1c0237dc70f0df51a3e387868e828b1d6c0a246a78eb61a9a386c75b0e551a6e3ad869a82431c3409040138e1a004a385c70d0e151b9e38686e68d7f1c3435f46818e1a1a02379c70d0de519ae3a7866a8d0f1d3c34347398e9e1ce23c3c7890f0d1ca63c487288db71e2436d473f8f461cfa3a1c7a30e851e563d787ac8e9b1ebc3a6473d8f5e1cf238fc7af0e3d1d8e3db87628cdf1edc337474b8f6e1d2a3a0c7b70e811c8e3db87228dfb1edc37e46f58f6e1bd23c0c7810f291c1e3c087068e631e6c39847058f361c12371c79b0dc51a163cd86848dc31eac37046b38f521aca32dc7a90cb51cce3d487328c8b1eec32247698f7e19123b3c7b90c891d963de86448ec71ed432244618eca11823b0c76308c11d7e3b084608d671d7c23046b18ed21182357c76708c1051635881448d5b1abc0a246ab8d66051234ec6ad028919be355814482431a7409040138cde004a335c66b0025199e33380128cc7198c009465f8cbe004a32dc65b0025400602583d91fd90a8615d82a085470aec15143ff888e0ffa1f1c44907c50f9622483e486af112c1ab4397858e0e5a7e7c44508a11136222844c889f11142274f8b833a3e2a0cdc19b1f9d3f160a88fc49e7b0b2479e4fcb85923f2a7e9c1531fa53f261678fc882f3053c0bc4f9b829e3e6a7d0c4ed1f413e161668f84875715e41d54f6f859a3dba7ffc4871b0d1e160aa878481fb053c07e4f7d859a3df271ac2c31c69327e0238c9e82ef053c0bb4171829e05c20b9c14f02e5072e0a981ca839f054c0e741cd82a607327fec2cd1e793fb616482d2866b0b3419a432f859a0cba196c2cd065916be0aa85ae87470b3c1d1419582a206520c8c1510321065e0a8819683a3054c0e8424d82aa0932128c15504a10e9616783a4831f05440c7425582aa0952127c155049d094e0aa825283a7054c0e942ef85960bba198c2cd06610cce166833287530b3c1d44fd185963fb27dac1531f6911e623c8fd09f1b124c7c64f9f829e3e7a72ac1551ca9050e02581429ff7034411e8f9301dd3fe60868ff78eaa1a663d186989feb063c0ca84b104491d1e3ad87468def1e8c37b4ff38a4615427f8c12718213fbe34b87969fdb017425b82ee9fd7007423480a0874f0b3c1d34f8b829e12b47c5801503293fa608b81329deb0ecc77a4fe787663bda7f1c65708923f8c3a587b70ea211427f2c65708523f6c3ae81330d531c3c3544fe3823e17fc1c483fe9fc3181c1534455888a11527efc51f0a3a11ea7eec7550f431e8c3d04fdb888a10a42284fd79fae3f6c095812d17f53f6e610812718193f6625684dc9faf306c600812918b13e5e24a8f96874f15e406e83a69fab3d9425a847a9fa70b3427b847a9fa311bc01181949f9f00fc02d806c9f9b139c039846103761da436ac70d0da93f2e02682d29f93036c1d44fc7804201b27e2c05b032912d625a84b10c9908f60a6823c9f8707cc0fe8c9a9f83181c1544fbf859e0e9a7dec49f00aa13147ddc06b1f731dcc33fc74f0cfd086e053821a9f6f181c1554fb589ee020c0e84fb39f6632e465981dd19bd32e679d81d919713ece6588cbd03ce332a7a3c1f11e8d3ec61118faf8a56149c23d4fad829601cc0de4fab99d233b419d8ce29f5301240794fa78ca218927d2c33d1dfd3e8e2b5856f054d3e860a5807d03793e7e24a804d02ed3e7624985a68d2f1d3c34b4f9b808a05c20bcc04502f13e661e685a89f2f01340504f51896e3d427cac515057e08b4053821888a7111432c837f08a53e360a782691f190586242803502c13e4e37486909f2301f40dd46e98f521ba27c7c14f04c63e360248176875703741d54275857a09d27c5c48f01413e2624782011f0f01140504f8581020cba36cc7b70db13e0e222845302623e063a986a18f5e1a827bfc6030c0211ea0bac4ef0a5d02860a78174813b027400b80a0832705440c94f7d81020cc27a8c1511ea13dee7788f711dbd) (ReplayFast.packedGroup 6 0x1ba435a510f81ae159c1cb510da1a21d92007c00f047d442e2f485aa8efb1e043be5109847e1bcc35851078dd21c0a882c3cf01ed440e1fd8396a203196c34850ff8032009404c4cbb8766157c65d50fd842208ca87dc49f00aa130c034837705bd43de24f90f6a1f301a47dc84c2a1ef151426150bb852e42ea87ac49f098543ce2b68fbe8dab0bd435746698cd21c52276c4ed0daa3e82878c67f21d143be37b869ca1db1ca43a250eb820a4204367c6cf021943a602a806aa1cf11cc2d3424f849e093423690e58042065a871c07f03a543861a88670a1bf11ac0cb50dd89ee020c0e950db8a7a130a86cc0350e9d435e27386b2a1ab0e54869c6d70e29411624190450e9d1eee08f85ff0f75371e6e3815ca1a3112c0578144a19f0f6c32f50cd8cd61af2865c4b700ba065a864c01f0131431e2469000a18b0d6433042db893e0b6a861c4031edd42fe24890bea1831aec3c08586a17f0f5c79e50bd81ba15e412a50bb800600140de8f5f047d42e62b7824ea16f0a5c2738faca16b122c2d550b3893e0b8602a82e0a16300ec076871302bd42be2b380d7072942b624883d1215142ae3c086baa15301047f650a78ac21622852c49302ed418e28a9062a1470aec2fa87628aef054c0a8822289b313642a845738aee15ca313c5f50c4d070e0e1802c8f7708b43dd50a18b2216747d7509f844a089c0e2818b08f5411e0579046a13b192c2a8509b8b6e04141f2505f8152417c22a50998c221032150c1170bea0a822e4c5c90501425e20b831906da3c4a4e5c375139542562de810704ed40fe15981af207d2ab615982b11559424e2178134a12304142db83e2a11f10dc3d9508d8d7e1ac2845c2390afa09aa3d9c2b10f65422622a90850df71bec3ae50098232106c8048fcea10f2a94842c1030b7209da841c3c7082142062db85d6a0ff040c83d507d9f561ea47714a19885610b420b8a18942710ac2168425142541ee32b903aa0f314b41b350779b1e32f40f08de6a083041c82050758bfe4052839c56f0b5541463b19050a0e3023c1bd906ca0df02a41ba906da0863d4e7a980c4a0d71be413a5053a0a60312834c03d012d06160298184a0cf14b411350619caa4184127506585f20da2831c22d0a911e1612987850af21032830c5770819417e1aa905d8e521d5a82dc22f14611da637d87689f4b194c7d25059859e0b3420550418b7a09d27fbc02101e52cbe597810e9f231aac3964f75820e16f43c647b3822e17d43d98134965f1a6434e4b2b80a612847b946a98d521892593c1ff0ebd2c8634b86d2961b19ac3694b059f223f3a4b9c0e71fee3f6a320c9730c820dec5934af788ca11cc2d54adb8e861d5252cc0e70261282e3a68752939702a406248bb892616aa45cce5f03f2364a320c973141622e459589cb164e111445d8b2f0eaa1d4437b86411b2a2b6a320c723057e029c52c828715ee040c3378119022e2c845828611055208e472a8275082216c432083170c9a0d542908b0c965f410c5979041089d2a7e02481769173282c4b988bb11722a7c046822f013a331245ccb2714163dd456d8a5920562c1421684530ea2416405488b9161940ae0e0902aa0b32c9c22282bb022e19bc4e58103050e2bda82bc19904413dd659388bb014e08b47ba8085018a1a343ab8453208641045974f75845a38c46628f75025a114a3a0c7410ea21152080c1c11f6d03fe08080ff047a415633686668547045c15882a2a0a71a3435647258e9a1c92828c7830a913fde7fb8110a09f12442d5504d8c8e18c2825c5c50c99412618c90478a360d522b9c5730c994116262901983fe1ada805c4f503a53dd63a886d91f2a06b4104468f814e14543474f55a0862c561589022917b1a343ab844e9177296459388bb141625cc45e8adb117f19d40d08ff2917b272c1438af702060af421680a7117a2cbc45f8119022e2c8458286051f823edc31686311caa15bc21c84110b5619841ad84d30aa122fe222866f0ea2113a45ec0a715ee040c15e844520861d44391866f0706046408b8b0d16422c1428d83550c220c5c81e48bb94162c9c4b98b2b070a22e67ba8b2f085a114c3aa86f70cb2023c45f88bb13960a1c57b8103117208bc1168a9f15b614b4113901902f6062c0d08199160a09dc08b85b11f0619340738f7f162a167416884969173040c21684530eae1e1c34687550dee196404788bd11723d54062806300c204ec05180a71f062b6c071852d0cb6089c3b5817b04ee19042dd85490a9614042624f75885a114c3ab87870d1a1d4c35087510dfa1b6432c808f0a063dd4117822d153e2b6c2969019160a0ac48054f759eea03142a482b30562029c2868a9f160a406456d5043885e194c22650418826106c3188605164140ae80c86490555402e2178117201602148158a9f041206b47ca8adb03822c1481fc117054717d4151503d88223954154503b88aa3fdc087503980be05ec0d55037822e04d481ac6a10ea6113a819c0c51f2a1b6434450318bfe0c64200502f838a13e2816c0af06ad40ae2179026a0531844208455589b61552813c37f045e0234229900b0eae04ec34680c4a04b1044207839b0885408e08b842f0ea61a84810c08f0269407e00c8250a03b010c04c501b8152030a80cc1c104491ece31386a98d521eca80bc4db0aad))) (q (ReplayFast.packedGroup 6 0x12540b58d1b03e607d488d8cd69a3707740f981f508ca37dc8d28cd685a314f48f3428f855e12ec232828f05a2124c6d491e103b23634615c07f039e087c83481aa85a30a3c15784bb05a236a48f0849703b2011c55ac6651b190b4624a816b05a247bc759868383e233b2168c49508ca47b40f881d91c164694676428f855e47948f482af23ca12ec24b82d103563714324862d1b521a0c564828f0c3e2ad41e58dbe8d0715141838db88b5f440407742d1a3ca19243168da908ce11941688683239e475413c85af194e346c5cbc12713e11a0e38e8da885a3479425d84970c9218b46e2819f18560b446dc8da908ca118c14291cd052a473c12c8d1b00662e5c6da91d5194e02ec0938075012a1a0c36591e31f42065c8e88d8ca3ab19248ea82aa85a31514564828f05a22ad28e6c6490c5a12ec24b8da9239a15141818db8a3ef0c0c24b51e582d212548f285451de2253c1168a8b23eb14b41c251ef8c92446a8e2c0bb129d446e33282aa8e3b2a8454882b113e10abe157871d0a7a19248e28a2f0c5a07cc2488da08e3b0abc324871d0a8a446c517471d855e192438e911ba23618b48f4c4911b65476e029916f23b345f4034511b855e47842328da903b236348d2911b23ba47a412d91cea2370abc6d481d91b1a478403f84bb092e3616023809e8e3b192438e862d0b3e287a5cbc64906b6446c198471d855e36a43248a3323de288c154871d04b6287a38ec2af1b52192451991ef14460aac1548a2f0a8612ec24b8dc51b0a1c7461591db0082199238eca331b52187c30b864923de288c155871d172d474e05d89329b0b096450f4b97994e47646d4471da3a63614250884710862e645cb846508fa1434042807f069e073c38e820f0a5a1d8c8b78a250cc2156c22c8db506361d7a8e2d1f5145d0abe157853d0c92124c31691c523eb14245434a6786b63df2157c649092618b48fa91ed055e47748e7825723d10abe8ee8a87055e299a8fac649092618b48f891eca3e7041481d51f18c9228cc8f78a230552095c50f51ef8562276a8f6c4951d650a3e2c28a9d051e2b1a8f5c56101a208fa8f4cb2d056628228f3c28b153947960b48a9ca3c7083c10f87891b1947868f081f303e2329a8f0cc9d03ea36a28e9c46508c6474a8efca87056627aa8eec22f12960acc49351db994e476668d812713b5475e068919aa3ab087c8bc51d3843e064c8e8c01f039d473e32482a8a39b27d45568ac8a253119c23182792252008412a50738ace41ca276c2c509d9070e2bb81c2a13f3ebc84f468f845a1a3a3dec1e90f7945961d89164884f193c2134797890a1e5a86dc47f21b5417e1ba905e8f9b471c3e651a1883646828e5c03b02bd440e1d89102a27b00dc89e50d1857e434285bc1e7216d41260579048a063047c8184451888a11428e4c6570ce5470e0f491c2a35b172c8d65143806a44e27fac52122850a8615882a08f13052c3c44737828e1cda0d3c1a71fe9471e1148844a00b011c80251c58a7a28ba8e1c07309ce06ea8e0c403066544c616280752262196a8dfc4a7095219328dec56f04b616aa8ddc5b904e946e603f8224a36f113482e8356a36b192c324857b1fbd46ce2508182a363253c5498375153546be2b98252a35b0f041f7480d88363f3a405c80b101a11ea757ceaf06763aaa5a8c44508922d428d5c52508f546a611680a706fe3d4c22951a781520ddc2898356a34b01fc0e851a38c9218aa8d0c1190269467e505844ea33b195c840519b8ac208f23a0c6570e824242881c0d32205466612d8250a32f15bc2d3471780761c5c0af5195879a10f28c9c49304ca05ca8c8c49304ca06640bb50098cae40228c7c36f14d5442e249826522154636895918b85ea1af207dc0d901f546262488f3ca30f09e42d75185807a460e03f8098a2cb04ac30f9164a30306647cf50aba156057a7e2c19f1f8945fe0c1917d9ec619da8bdc14b03b208443c4517980fe073a8bbc6810e31435e0a5847f21ad45d601280f28f6f014c3db51738072120c0f6815c9f9712547e5517181ae08fa8b7c4a100a6060a7c8cf9106a945b61c782d90cb51e2e3c58548a2d70fec8875169892600fc7ad516780b2129416f51658abe3fbc3b751638cae3f3c8b0cfdd0bb5457e08286531ff23f3a8aec0530cb527e609689f8a2b7020c27b8334a2b315bc12951578c2610fa056c3cd0c5902ae05580ad0cb545563d085daa2a7124c0bc40f980960f4c07c515181da3fbe7f7858a87570eac1ee514f8cb20dfc229914d8f16152a8a5c211030545263c087709f5303647d443ab859e0eaa8a3c6110555451621585d71fba3f3a8a1c38306cd109e22284270b0a11447ee85d69f273e4c11f4f4384f23d0c128514180b2060a39cc7390de144fe8698390a27b049c3b7513b8c0a102289cc48302b944de1818556a26b073c2358192a26713dc199513180c20252897c0bb1a6509de3b4827689fb13f4261512d8c261102895c49f00aa0b7a3cbccbb024e1e5c34b876e9f5b139c0f48faca25309e40ca51278c0e18b2892c4a10309448e24f84c4a243116432f511f84f2094288ec59f0c59446e04182aaa223172c1f741c7838e0a92839c0d7047e44440ae426184c241ca88cc4590d6d3f262018fc8a22f0ac42c551158ec61e742ed5113891215840af823d2223) (q (ReplayFast.packedGroup 6 0x1042906c937045228d2905ca470452252a904c991045e2472903ca0901ce2c4a80fc9f101ce2a525cbc28b1851151e32c90872406151c421822f1272040c5cb9089203e2ab2421c65908aa1d4439184451266210c4238a2120be02a48d382bd02062e5c844866f228201645568063019e01ec890520586ea29b281cd03920fd08ae157822b045e257a0b5c16b12b1480e49e822f144948064a2822f1459421e8438aa8a3ff3e047e751fd8cae2a128fdca9b21122a3a8fcc055216645de8bb8068916722cc4b851f1964a41fc57a4d199a32450284ac1030caa41fc08785450d361e9463f4769857a16f43b49094a3df1a34061454786e6151a120c2411f8147b609c8f82a3d3040c8dd51e580d2197e33c865ea3c708e48dd5007855a401a8e9c6572111446632c84549ed3040c0864de58cb211326d7cf690b15361e21c862e99eb127c82246e38dc643d2656c055194f27d487a45478cb2151c22a45a38b46125a61bc2e50a5d2e5e1b9907e8c2b18543b14231806a450c02a8dc882d305a404e91d523a605a404e823123cd1b8e3b583119ec6450217ec15d04671ae4371823284634754118852d05160aba118c4d508ca118c297820f062208c42a0853d033e11f45cb8d870d6a1b2c7b191c3186e0bf41838dd722823b6261bcde31c2645043308f0b1e2a0bdc3954b9788fa340465682fd060e33d48f29119228108c6188846508c614bc10784d508fa067c8f4803902ba1ae43718231017e2e5c17e91ec972f11f40ae86b51ec6083c7928de5194e3c3417b82210cc23dea188c46508c614bc10784d502ae11f40d5821f062214f48f186b50d721b2c3718c37196e139c5cb431188ca118c297820f08fa477c6d7815d0d721b8c1188385062130de107821f0462470c05d8c36a3db057435a8f6323da47bc1878f24a3df329c1878de4a3db0c3c78651e99a1e15141878d02a3cb361c67551e382ba361c01a8c0e972f470c3c481bb172e33e28efc035007230428eec6490c6136be2a28daf18f945062529140a3b700ec0ae511d8c9244728e9c169013a474c8ea8a2ea3a7476c24891d303de07b467651d3a3b647142cf917f185214b423e91d2a3b711f48ed51c5a38a295a8edcc290a5a192431691d5145e276c8e9ca1f051a0a0c8e951d583d607bc0f68cdea3a7051c4998a25108e473451689911466056c5188a210152196421786bd057a040c83f872100c6018408991d1822a19aa8e7c6f7237504de21790431f0204da8e6c93306ee28928e2ca1f045e24da8bfc927045e276a614ca43185228ba8aacfd10441446e585897106ea2c92843c949045e2a126c6c64112de25b48048928930f29b41b68a7e930326044c34ca780b246ca521ca43045e08ac49a4c999b7207d4651438987121d02616cc2d1b652b2602e8192930f36340ed8ca6825f12848b7812f098526060fa81dd193122d64c0836d130d22ce28688b50c8222cc5928b0b050e111432b80a913922bd482f8455210e0af408185b90eaa1d4437b866f0ec642148dd80d509d62b22213c5b9084d421e3208b251616195c1ba835720ba1152521c9470452290a834c97104522b6282dc963124225bc32081030b7241fc32c84550eaa1a6437b87a1021a42142ed901f8066476a7dcc67700d13d8629e8ef09b8735f46e14dfba2fe01a26bec5450a8235f26e1cd750a7a35ca6dfc5b902061e326dec65708a936be060836f12a5369e7b081829a331b2417a8e34985324cc1168a1c972f01bc1984ac98aca129414f9108958b0e1c3a04aad9ff21152554d05b12b527e60bd8187210d27d67dc80688623340c05d8c72855f2a2c116894e851f1d0454b4169851e05a415742d1a2c211520b4c64902d2122c2498da703e60b444fa83111592167c54e4311955a0aa412d8a9c85a305a4249848b1b4e07cc18882d105220a2c04e8ca513f23e642ce80f7172e34624fccda70c9218c44fc8dbc92bb0d6c33042d185a205a2188c48b0926369c30986211b7a0b44148828b1f310b46249848b1b4e15046db81f3013a32948e9830f185105a6324862d02d20b440f98311155225745644aa98c9218b40b482d1062207cc2a0853f05220a1c4ae8acb158a2aa4654cc2b08a9257630e895c98ff16e42ed4c2d9b5e0cec6d54c2b8eaa16e48aa495d89aa370a188c1f3145e07cc2a08a330c3a370c6dd809d062232a48e98c2c85a305a46d3848d1b4105ae1ba8ab082d31924316846708ca123c168816903ea07cc0ee8cdd1bf601fc6df91a482d3192431682d102d205ac4ae861d15412a367ee845492bb0b440d1848f18fe05a404e91c51a2105ae168816902d6068c0cc848f18b62a74281895d045a02ec5468cdd044211948f791a485a3123c24a82d103e63ac2168ca2f0a0628ca157c28f055e122c2498dc0855f0a3c15782d1185613546e04dbf8c920a2c1438097203e0aa26dac5b9222930ae324862d091e05ac61581f103b2343c3328e1e9857123c0d18c7d02d205ac6158665238a343a615c64905561c72168c6490c5a0a3c15782d123ba477a168c6490c5a0a3c15782d11b8a30ac5174d1b863228aa615c2af0a1a28cc51689330c32187c229837f0a8f1d5c3c3854685a3192431691f0855f3b2c2478da8851f12ec23282af051e0b440f981dd1a3647846158d889a370a3c15782d10c92) (ReplayFast.packedGroup 6 0x3ebc14588b7045e1f72552c1370a4605ac5528aa782a605441104aa59f5e2a8e3e8822f10c12a5e8bf89ea93f3421c542416b82d60a440b589f7851a287a4d8c37508a925462eb84810225220622590310bfe2202089c5b902060afc32786f50cde1d8c84291bb02264752434c1030b721b3a3dfd107056d1c9e324864b1fbe1efc0aa82808d3b473c34e4595870e1c9a1fed143231642ca0b5c16b15aa28c20b5c16b1e9628b20b5c95107fa04dc2ca816b13b5165632b828705162a3c54e887110da14847ef91b11b7a1d542ee8a9682d724cc09b816b1852287c4d685210cae19244348849135e3f7c51985950c5e10b421c8fcf24421d4450e8723244526be32b842f1f9e288c1589023144521a68e38868935b147432482a90556055412281cf00523f7a4d5c2f90aad25ce17c83ee92a32544143828b153619044d18a9513e22a3c32b81031a35254651889db145a195c4c88a2708523f6c07389731a361d4c09c81030d4204c405d895113530a0c50f49a781c204c24d2c3872121247e07386ce8bdf11142dc8103057a19542178fcf0eaa1d4434c86f721461d8c08691bb210a17bc0718033047e014c034867f0de1220e02180f291031d343b34843894e1372295c52923550ff60b5822b8a6230a4145822a82d70ff409b884302d614aa43fc4550e5b17743aa416b8a462b041fa85230a5a05ac44088831f5e2b1c32b8dbd0eaa0fc455d82870bba2a92394c24505510d5e68c83568a5704dc42183fd0a5614b42918ab1158205ac4ac80a90a1a2b1c32b84550ea21c8c1ab87550dee22044418faf0c9626bc16a8ac7041e27e41fb83df1a3242145528729222117763d085dd0afa4202394c57905011c9e2be857a8b7b192431643fd90860a441fe452b8522210a1fec8431e961c9c29688430e520a1c28684450cb214ac55e89b115662a9c08282bd0b7a11543aa87510e861d8c1f1838712b61114324850d0152417c337831707fa104455f452b8cb21c9c29688430e520a1c107872d0a56407a396c4450c9214344d389a5123e26a415e81070b7202a422a905f0eaa1d4418b87430ec619bc1f183fd070e10444d5452b8a5a1ca432c84550eaa1e8442182870a4e14ac107813705162a3c2dc90890bae3464438886d0afa177423d472787e61c9c421828713622b0c553865907e2040c55b8d1b13ed1c9e29687290b9e1c9a394c729155e0ddc4ab472986e60dfc4a9472790860a1c296887f234626b45578aa312ae16e408182bd08961954324850d0152469c393872d0e521bdc355864523760a7c11c8aaaa03f195422a87510e46407a8d1c8430caa11543a8872310fe0a1c296820f203f0a2c54991a720b53d2e1458a9a90ff0f7c1078d1910860a1c14589a30caa47ea43ec87d10fe11ea2eec5bd020e192432587430dee177268dc0e71ff23f6a554c1050e8242041d98aac85b336f43aa87430d3216dc08283e520f6043416c803300d118de80f89a28bbb0f8c8208387047215ea2ecc5dd0c6e1762421cf4b07ea3d2c51685230a5a14345548657108a28bc90189331092210c82f90a1234610e468d4a298b6e176a421c523245214b48e68aa91b7a1d4432b84450a4e14ac10781370a1a21145179203109228cc23d83f1145216dc8518a230e820e1c6de87550f421924286864b233a210c2be82490af53d2e7a58523051a47127a5c523245228b4296820f07ee2aa48e68dbd0ea21c8c32b83df145e480c49991a71a3242247a551cda39a05aa914d209135d2aa65548ac6a44f194c215844ca44b29141148948a44728948248a2aa4430dec6c64725a0621c94824521f81ce27ea90ec1032429401e3a980930d42401a90dc585149d47de1f88fd0960b2c1431351d58be205fc8844f5781a61c5a555c2a915553d2e50f8283144136fe08b8dbe952f0fc454b4b27822e040c3904981892a124c78344d39e9626020b4cb2721e904de0b491f709a6486409b4d8d92a60db44ab4137a3ee0a4409b8ad58516190209bd21b1eae2b548fb8169013a0a2c49082910a42192409b897523aa18b424991e0826f259c4b789292086024c15987511b1a04dc39180e7208e25a418b8411070e0e6c3a0896a8d9f1b3c2eb521ba3ee2b54145894ea03716e48514f57a3ee0a2c56a81690a46257a56ad1f705163d5c114816915aa148c290837b06e22b8a56acf57045205a429189b315aa3d5c11481690a462b5a56ad1f7242e3d5c11481690a42148c6de87570d1a2b544fd8ad1011a406a56ac0b71b7a1d4439186571eae08a40b491f70a42148c324850d15a2417c1ab831706322b5420883870e823464844828715993d5e8fb828b02d247dc2698f5724330dac2ab520b8c8241fc5474f57934647dc905809d13e22a6c05381690a4214c4549886f10d63d5c90bc2910c813d5e216808f0a1a195c22791b720be1d5c18e868d0186018c030903508fa038c009865b0eea1ad487a815d1ead40d690a8139206a04c290acff9089d482e8fb81690516148c54551f782d2148c8fb920d223a02749059215124e1424159809319bd485611489dd012214241598cdea3ef05a426885570a42148c8fb8a1ea427484420751f7a23a02744998a1d144a28cc4ed808f145a0dac324861320861d44391904720920c5c5159213092212548fb52139f564846221920f877a)))) (q (q (ReplayFast.packedGroup 6 0x214145892912ca25d4158892293b30a1c56a824b06ae0a2c4ec8962939f27ec7aa8ace877310941dc49b781862aac05480a7136d0b460b282d1139d2aae32b845520f61d5c09f91ee91172aac143888b05162492570d01f157d222e089828b15aa092c324837b1b7a1d5437b8751088a221c56c8af514120afc053810313b247a433782010472045c1538b02910f36f43aa87a10dee1d4432b8445045a222c44389fb159a0af40819095211247a463f8aad016e0184031916f01a219bc8e886c895572b541458aab157b0de44b84aab850e0a2c0428aaa8bdf17bc2be85bd12e92aae6de87530e3e1d543d086571252258c4b88c7f085a14f41a749d98cae40e484449cf8a3a299c32481670c5a18c47ef81af0ada104421e49798c922af488e8fde8a5f195c2978b2d16062b9c504452f845a0dfc4fd8acf0a5e2b72492c9b3045a2722491c6571252259457389749107195c55546efa1fe220a06ec0dd075114be21790368497136c12544a78ca646da168c0290131092e143828b09aa069432086ef06120bfc18684a70976044c102897900fe13c487183f70a5e2b841b182391caa3f4c2b7824b11060f7420982d1124a0dec49142d185a226d656b822d16490b4632b82d11f9e1d5437b91e915dd1bbe0d284d505160a1c320830905fe0c3408986ef12f3192c102807f15c239541f746ef82260fdc25384bb040a01fc27890e30a5e2b841b18e551fa615bc125888307ba104c4b786571f9e3f744bc42d18cae1bbc2db80c105a1248e32b892308aa1d543d08c7f139e08b44da49238cae32a449149b99b8e01aa4bcc5db18fe16dc4bc4925937227641168924a0d3081482dc07f15c140fe00d80270131408e2a291c8a03f005486450078ac245c2801c12d12613f9632484109f3b40640ad42538556094a582c42f16093d1e5038ad716522c245798f4716013d2e0b1820c9e8f0afc08b85f50b72112c88640db81b603d2139c10304e536fe2818f349b5f3b0c29e8ec0985719243168a390b552e5e5918b0f160e10848184b278a063e9257fc56f04a12b9e08b8ac295c319241548ad095bf127c86d4ad189e2074a563c119022e2bfa55fc977035506be32481ae957b164c31645958cae165255dc167092d2ace0a9814f040d28e632489ad887218c24bdc2090552074a4bbc6490fc125b6277833092c315bc7ce495186f60db449e487f89e2073a3f2c65710fd1f8625a81968f9f13bc7be40f381b603ca3e5c5a10c5d17f601280f48bbb0f341de91b483e30db4227411382d6044c0f882290a8f24741abc28b124107c62a3811303e108ae324862d043b15bc7e041f193260a2c4d941138a8e05ac0898ad5244906be2c8862c82ff10a490a411382d60d5c11487e1043a044c1ab854702d608a40bf85dd125105fe55d8657088a1484309816b045204dc28681f1045606bc145893d0f961f3c49c817f127506be3eb87db12ce25944b1817f835e045c081817e8457148428e82bf0c9226b41558fc112ce258c0e780831caa02bc08184110fb225b210ec22b0a8e1f920bfc5b9057e02bc86886dd0f4a1d9410e8c7f0bae17e42fe817f090236ba3f2cc29051641a40b5411386ae044c0b582290fc325142b2c28b12dd044e0b583570452044c2b285dd8516249a2b2c357022605ac114892882270d5c2a385dd172e04dc4d6852102d608a4286828302260a2c4a541138cae111415f842f1f9e1d543a886f70f421bf481f87e10fca25dc4bd85b923d202bc3b185d70aca160c08945dd8bba0d5a3ecc41b02321c822eec16b0456151c83485210cae11140b58229026e14344ba920d0fb21f744b387d70fb610bc7ef80af1f9e15643aa87510f421bf481f828712c616e44a88c7e86af151c0b5813712c20d5c1458a4313ba26b451c8a410c92195c0f88a3d0b4218bc20990071f9d0d5e2a38ad7157a151c559851f0a42147432b81370a1a257c444888d15a22b341ba89b108f602a484487550ea217741ab4abd8a8e08ac56c4a3b885a400a4b0c22b0a8e25844fd828b13b9258655d816b026e143455e8521157e26b451d896115ce2b8c56f8ae10c9e17d422580a9057a36fa51dc28b14752b0e21791ff212528ee32b8935148e28ec51b8a39085e02a415e8b26957f2b5c4af8add0cae1484286842f159a22244468ad11f9e3f7c1ba80a90eaa17748448d19236d2af6614828b20d12aee1418ab382d60a1c90641f18cae07c2459c4f1039908ae2a3822a83e310a445980e71fb6346c0f8875302721a8409845479566151c2918a7f05162c9255bc0e7149d2ace559828b0a8e05ac117896e9567151c9004ab18206478a552c0450cc929b67a38fb2916f10b47c148b39a3604e445945959b7a1d543d086490c961d042ca90809167039c7f2472d885e1c822a3c54715aa151c45b872d0516148c296911b0516195c291852d1b7a1d543d08af50b7231fc2eb8481116522de0b5872d0a8e0a2c117852d116e0dcc4b348b7845e083c82d472d850e151e45b852313f22a942a3899d0a5a148c53689470cae148c296820f0a1a26c4558872d14bd2ac632b9205136202a452f875121120d5e39183568a8f05ac29189f90cae14b4107850d045e480c904893906e6151c6de853d18552a962918283238922de45b8aa4955736f42db9160916f148c0b58137154e) (q (ReplayFast.packedGroup 6 0x37061a28bf89b2302045e4804b01311cc61c087310d71046e3658079037a046c32d423d8ace08f2687c03100d132a635a8ca899771c6432e86bf19531dac8a1850721e92b6e02684951eb50f9688c8adb07c9329e30e84850a151a7606780cd01a21a7264cc08322653196632894f012624a2632c08f012227c2625c5850c8130de33082248aeb399c729833f198d15c62ba85710c9908ce0f6823322e515a62b585690c9930ae159808d0269170624985ac8b7f17042df847a972f144c1bb85488e2719641bf84548aef12cc326405b8aee00b402d822682bf00ec0af871301d12ac65588e42964719242a84b1b899a13447bf4b0fa1c6081257ec08504112bee7a08e3081e319242a940eb81e200140754159a19a0562578c0550a7a11fc6534aef81a6034473e4aeb890a32ea3cbc0370f2d134e20a8fe283c3134c0f0496184be258212ec25d1f512b2628d902c896f12dc5644a6789de299a573c03122612b8e2258f9095c30b0c8b64ad5829a4422567c64f228903fe08180fe958f3dec5638345066e338a4ecc3130aad07867a489d91e9a0784665495f9b82257c6874ac799da0ce47734ac58766339a4d2c9a51a5d2af61a18e3e930f261c1bc918e956334bc1da8e48896312c40c845658cb21592555c3c51f9528ee88883f694030efc7f649ff8906015449249d99e92078c7a6417f81ce05fa4e7c483090e3c0a4e1c4b10325036e1e180da936f157c2b08c4a936b307463683b318c90f2602183c901b5269672483b31c8125de2af858a92cf44742c98fde92bf078470f4925806a37240af417586be05d206ec57901b9221e01d8c1c90d3121c0af482580aa014c6ed478b993207bc68181ed19311b963c586e49043167c24b47a9866e38f23c5cf391be2077c6cb470d9bce07a471b46f983ca3cec6f846e59bce38dc0f18d8e8d631924316911d0b2614aa345d05d208d17c607388688acb1e2c22741c183820812297c6490c5a44742c98fae894f410c6c882a285b312bc61b424b87963f2a115c657151a46720f8c4ef06b60cb20b2cfab20fa1ea41a38ee682430db43f44113a09241740f840d58a5e035408981650412048432486311566148428f851d0cc208ac56882d9005210f40d7847a84570a1c7a5822b04963f04015825086af023c51d424b9566147c28e8649024218b4125847a85b3044c0b28f4b0c9204843168c2b05a315b4208424b8c9215bc154412182ce083206ac28b01aa271c06a828b0a5e1484090824b06e22c22125c0d505a214bc06a812105b214841258ad506ae193c145828715ae0afc22586490a1a2bcc0818f47055208e472a91e90df21c340a2835502320c5c2088b1c86af0a2c58442d985162ca2090c56501ab14bc06a835702420dec29082d90516263a16cd0430eaa1bdc217865305161924286864b137e2c5405491b7137a0b5414389bb055208e472a904107de270a090c28b1399035616c8ad5094e0dec29785210d16195c145850d13f6280415f80a720be0a1c41288211b7a1d543d086f70ea2195c22289fd13fe16e4081908923d231fc14a87630bae19bc250856101aa17cc2f8858300f60484358468b9b7a195c145852f0a1a1a2c054905f058a1b94143850d0cae417c18b8649162a0c64574903d15e11b966de87550f421bdc3a88657088a0af42dc810320fe42248f490a30bae19bc03080630292158406a823f022a4152345c7550dee0a2c2908649162a2bec1438aeb15620aa2253c2d906f62b5416c852f0a1a195c290828b161e417c18b864906322c8c8128411158a2c6a16ccad50d160b64145892885b314bc298811303aa08dc372867f0dbe1974145852112be259c1b680af0cae10bc145850d094e0b6471a9089050e258a345c28b12e914be143852e826710d409945ef8c9e37ba297c5ef02261a2c0b189b50bde044c3458163124a17bc56a81130d16058c1bd8dbd0eaa1e8437b87510cae1114324888715ea282456c82bd0b72040c83f91e9014e175c55680bb047219bc2be82a9024a16f429745ef82261a2c0b1896f02261a2c0b18abd0bdd248e17283ee8bdf044c3458163124624844b88dbd0eaa1e8432b850d12c624a42dc907f0bde175a491c1130d16058c320468b82260594106424b8152029c57141658496059414589c68d1300f404c42d18516281a126c07f0409092e126824b02260594290851d1efa0b4456a8649010a0a2c4b7901f15ae2c2405383711246017c061868b0d121d0c3919049163a409420889a51631248e143828b1652193c324850d15e625dc08181ab1e8e080415542d1a03e40fc2ab82d1050e08144bb91850355220620e888091170dc459e47e58a8a150479b4595936a25ba126c165049a0a2c4da424d8aca0596125888b2432044c4ec82010c920aac445814f0496155c168851d14ce059c0b2828712460a2c290851f15aa195c04284550eae1a344db80b7010a43fc04c824d005211ec32b84550eae1a344db87510e96111428687e5139e0afc4ff8595162a26f22cac65708aa1d443248595155527fe4fe901b13fd2aae222842f206a04243378ac7022e409457e47e58c92283457c8b970fca409458d49d9850e248c445852115aa195c125808508aa1d5c34689b700be2b82491c88b04964864089888b15aa092c32489d9029e08042ab82d10556) (ReplayFast.packedGroup 6 0x11141c0800516a22854224844511fe24042238b4d0afa18fc09e86391632166c2cc858f16a614ac09982b105662cd455c9147039216fc73243a18916153a1c0c38106d6111417283631fea0d9c1d082cd000a17142b684030a56116e2488d0e880f25141be8a7e87932fcc1e44133886a1aa409943c98c9a101c5df42ed8a520bb41b34381800a15f43218447028218e422283f313ae2d5436780e7142d05860258fec817f0f9c1b1400586d600142258447088a02fc59d816106c502fe002838106d602fc22d83628743243c1be87f08727181420840bf817e0e4c2258449088a2ce41d08b410b0a0fcc59f43a1800a1814208844b088a001405f83a1141e0eb430489d101ce2ee45c1833907922dd21d0c605081d02fe00280bf06d61a042258447088a0fc459b88f3168a23d41b28fe5074214aa340c005017e112c2238449088a24045a68b3911fe2d0c34086490a560e742084681889211142258b39000a0dac1b2460d8d7e21a2304c005070202fc79e830916fa0ce45eb45fd9fca0d822c0c6090c1a11ea0bec50317e100161c08581178616040be8381017e00145be83f11ff9001600283810b020d0c5f745818b020d043984581861200145df417d800a05f42c083091a1d16061c080bf17de0d0c5e18ffd16f905f60be8447088a11245a6832911fe001416680bf06d63db4295839988f60b9c1b3417d889611242228b38800b0dac1c980bf070205f4201858106122ef41b58393070205f4201845b017e16041898309088e11242af8bb50bfa1c6438a86810dae0e64002800d16c2390403445fd8896112416e805516c116062c0830b178516065f4845b17a2112c224831516ce274c02a839121a60b7222dc2f305fe2f0a0bec58102fa116a2e2c64b06be0fba277c0170bf905f63518925072602fc1c0840302fa274c27782cd0b89274e800830917d20ecc5c345c585ca0e0405f83930896111c2248bc3177a2ed4189855f16c2015416e87150dae0e6406b8ba902aa17141f749258896111459e837d12fd1a8e0be83ad09de1a8c1728ff48d4702fc198801705a63df434d8b7482fb100c1f8817c8d370d145e345c58952171423d417d87e6112c2228b37070202fc1c981410c720dac5a482e513a6444483c8b3315ca19cc63f817d0f4a1a6c08786a31e7a3f2c1848b9516fa122405e89248d4711245de8bb50722434c71a44ef89e613bc22d83290d46112c22283f1166d1a8e5ae834508260fcc1c0844b027a18e42228b3f141e274452c86a30f4231fc59885cb0c992d761c08bf50e630c245e3445b87e210f21c0c3810a76116c19b834517721cc45ba473589e613bc32647318102027404c8bab03aa01145b08b8f0e622e722c0c447089211145a644c187ce0ef420191c108e60e8a22dc2f3070213046e08381098202fc22d8341068a16047f6445b89820e0405f8393075a0d041a2845b0b03011c5bd44c1870202fc2608bb507960d1439a44c1870214ec19b8393090202fc161849f05b61c5432e83db0dae1dac26083450b022d741e5873496bb2ef45dc8b7501022e022c0c481077a1cd45dc8b750806430c06e8bd909be2ea42c0814d0ebd1cd68548f3d1f961cd25adc04717351cd65ad8b7716e21cbe5f690d888b73fb417983cb077e2f3c5f382db21a60e421c0cbc7017e0e4c1c08bf10e5e116c39a83db05b62e42397c3ad076a3fb40258b8888b702fc1c9839117d60efc7f6804706862dfa1c0cbc7017e0f2c7e58f3d21522e645e98b7f017a2da20b0c44b088e11242228b4d05ca2cea05fcde7092a11f41c98f39174a0e043978b8d08fa125405f8ba507022d7419b845b228605840ea90051759116e5d2853b066e02fc023847d0d6a1ae435b865d0e661dec0ff82db0992130c22d8b5f05e62f2a5afc46508fa0204861809b03aa142c653858507222ec25aec34117411cbe6f38f3908fa12545d2838106162d7a1c0c53b089611141858b6316ba0304397838096c714ec0f7873102b61ad432e82db05e62d8a398c44b088a03043989142974b1254225844517322e942a2830b16d2030439890d897a7112418582f316d22f4c01a91f8817f125405f4b9185e62f4a05fc0bf068a3cec5b840bf97322dfc05f8ba48e5f1cbc32e82db05e62e4279dc30b16b600d443486b50cba0b6c1798b769e73379c2468f3916fa12341a28bf49e73379c023848d17ea0264040833717ad379e23283931a1e2f1c1a2833716ea2ee404090c3177a2e0439d86bf1e722f0c2478de7171d3ce65e3834516ea0cdc5dc80810976125c79bc045013102fe22584450a8a45cc05f87309c8303045ce4de788fa020404c809d005e07540ae4dc186822efa6c8c1d50139343e5df8bf386822f1a5f6d18b05b52f66223844516890e4622384490abe0e425d5c03d1737020404c4b8b95d62eaa5c0c55f088e11241cc80d3203a2e0a1c9cbc906120c2c5b68bf71b222e2c5ec8bed05e6379c5ea87190e2a2e6c02a86810dae0e4c1d68fed008e2e0405e8d0e973711f424a8b9b19762fe25eccdc108ca2fe41a28341066e2e045f990c317b137066e08b81008e28026f7c08106c90b6e225844905b50e4e223844901a60e4a6f3c44906160bcc5b690b317a9376e32e90b29b93015416e4d919b9236445ec4dc9866e2fe26c8cdc11b222e026e3c6bf2285))) (q (q (ReplayFast.packedGroup 6 0xb2c16785f70fce0aec48787650b7216dc5b7c7df22221fb2487c2cd059e17b42ff84110fdd17de32c84130f922d043f48373089a1d64289844b0bee1f44143890f0fbd17de16782cd20521fbc14a84130be617ec2fb87f90fba09043ef8659089a1d543d086f705821f1490e908918fe47a407184a1097e2b525b4c65708992d9e5b389130cb2245a5b3c6550cae24425b1c2cd11da243484b891495472a8c0b54b5f8052007404c88ee96a72d4c48a4b5d86ea0dfc4744b55905244444194b53883624321fdcc0d18160fec6034b51805211d4324860703a208925a7c2cd059e44ea5a6c37b06e2239a41ac835084610bc48348359072106441a4b49811e1eca5a3cd95061a3fca313c2b10c4d2d1634687570e252d0629682cb059a0da259fc2c9059a41f259ec52106c12cee218841d121923be16482cd02c92326464911111dd132e231846d09960e8259cc3790a06159237dc5ef0df647a259acf5120cd15c62b883a896632cc453f4b33885e3e92598c945045a290258cc103021d2bf64c9822d12392ae6833896d15712b9623290e6957319841114a6b838a081250ac0990419273e2b683a88b2f273c6d9847f1b6116362c6859708f5283e592837b12e1151650785451ec1283e77785411e05282e833866093af3d046d745c3948a08b44a442678b86172c14941bb84ce03da005c1dd0422139c8d9800b0375275619b8ee48e731ce411f49d386e229aa4e8c561047d270629180d4849b09341064983840245e248fc125019e03ba109c2130f19003e14b800f03790ffe08c83fe86ef16dc08283770a2602a41aa90ed07c5243e15e85b90ec91ed61be90628df33ecc3da86f891e723cc0f591e091e71e6c6cb81f7199520860b585508d5f172c140438b80aa127c163803108fe052c03984e70ebe1abc1ed866b071642ca370d13f216513f61868e7a811302241a28e7b061a02247118e81068a022473d82f9061e39dc1cc8c46846b1b34370823489d344ac274916e873300c41cc447d99323f34197408990420b0c0448345067e0d1c1818e951a863a3c80083d90286431c23e8467092a3a6474b8fc91b36127c749814703f6157c1858c49228632a435b86b303fe13f2410c303068a0bcc7444089860602241a2834707963a52044c345067e0d1c4108019004a3fb42328089070e0c0c48f4821921e20841a2833f068e260c044c8211f9600dc1a288f306060bcc6cd8e931d12051c0fd9143058e034c02a82310d6a022432d49839f963efc1f38983138221a41848e9093830c0c74a498388fe3efc1ef898310d227046ce498388fe36644c18e8693833a2c4c1ccbb2165249687886bc921f20847e5847308ce3fb400b890e923f3a5474791c11d25243e1a2833f11e60c0c6cd8e8f03f6450c19882f30d6a0d4474488ff8cba44aa479c30306123a5a410c34506162082434c403075120861818c488fe3040c87791e88d1f023c34747b3822e0ac409a43ff8836379450583fe8f6308448b7473d835a2bf2398c57304a91ca618c85ff023e1002367c3d70d6312447f646a980aa1294034917d0309188e15e81030d5513fe2c184ff0c451a8e7e783bb0e7a1d4a34dc417063210062268a0b08011a061148643814e031231fc375208518e630587288c13266414589c08bfb181c318435786f60d5a2e2c22d0a2a1964389837f229916fe90d8a5a886b10d4677446b86860d04676423d81ae08f222dc48302b510d678383451de50fce32383ee879311ac23284dc87433f7c2a8439ba242060a1ccc0bb15e10e0624490ab12ed0bb61bc8de482fb034c1d981418abe0e5a09ecda7037504ce24191432032448a05fc4370a121eca002c0bf089611142248b3907e6111422580bf141e001432181410c722cfc0998b370afa247c4e84133817e112c222844907e22ce205fc005017e0f34002813d026611142b48521073104f605f813d02660014222836b02fa0e041e688f3073614ac1b2832905da11ea1cdc4450266001405f83cd06d6122c7a78399968e0df44c14381859e0b3416585fc82fb02fc0998005088e11141e68b44817f111c22280bf027a04cc1f88b44817f04f41b5817d017e102a0bec13d06d605f432482e506cd05f6002813d07020dac1768329059a05f422d847a82fb04cc222817d11e50e062b6840c82fb04f41cd840c827b04cc0028447089211141b58b4d120223fc5a1813d02fa2d4c2c886050b3a14ac2078329073105f62228449142a11142248005088e2d340be813d086e2eca09ec133088a11245a18447169a001421c8b53142a04f40bec2b116322cd4308825b055104f60028133088a11245a18447169a10e450a8b5307ae104c2be863f027a18e431287b10d4e1a6c09a41338266173c1c08005089211141b583c90b7e2854224844516a60eb421a817d0a4215a41d085a482fb11242228b5302fa2d3a2dfc3ad08860f261c0836b07920d94224844511fe24043588b18879311242228381000a0f2424884930916208458c43c9888a11241c080050b7e18242e281431632111c2228449169a0ca447f8901000a164c35883c908f5182622284490702285407389d48793111c2228449169a0dac1e484b306cd17160028b89068a2dbc85f8b828b7f111c2228449169a166e30286308b1f18441544133888a0e0422489d50892) (ReplayFast.packedGroup 6 0x10fc81487c18052008c23a81d3045f08240cac029003a0262058c029003a026459f405185920b3416780b1045e01443e08807205210fc1ee80e1032a1fea403c22f00a210bc3298fcf0ea61a84403880f8516215a403c2b11e8a1eca3fdc42f0ca63f3c3aa869905960b3c086915f020620d23fcc2b11fd11f7e16582cf118e444447147c585960b3c5b74195885e194c7e7802302321d5434c87c505063da40ca888f014e1c8408288668f8b194c7e787550d320a0c7b487de8f8308bc02880b1085e194c7e787530d420b2416682cf0f8a2d2404788072052203c21f8119134e0f72028c7fb00a220fa2b1c3610706245a10bc023113d0146117865300a21a643aa8fcf0826206a028c22f01620b2c16780512222085a1cac0330936034c3b786910cba1ccc35983950a2e44ac84d42178ca60eb416082c905960b3c3e0886110660414087810d00be038401983dd08263f3c3aa87510e861e84391909b2122085c2eb85db093e015406985830ede12ec34883150cba1ccc359865b06d619c40a083250156145c1aa40518ca60b24167856307ba104c7e787550f42014458c88288ac70384086810310510146329844505820b2416786f700a2085c41481030b7247a463f9085021a175c0a680d10902128402980e100661dbc1ee869108263d8c37486b31f9e46cc40b87510a32428a10bc5630afe175a028c6f70e864244028810d0206219a028c653088a0eb416482cf01c200cc1ee84131f9e1d443ae8051019e03bc34886e9042e1fe408f8867102f16e48f489d10bad085e16082cd059e40a441687c1105204748ae908480a31d2c2098033075a0b341678fc30ff240a441688611052428c2ed91e90c46421410b849b01a201440c180ef0d2e1b223fcc3f111f908be42082cd059e08bc08c8117121a40a446f422f9236195c43884131f9e1d4440b822f088a1fe401188a08ff30afc33780a70ff121c640b822f123602c416482cf07ba03844208ff910e908be16582cf020a040c11740b18162246c2be8841079a21cc3d2887090eb195c2168fce90e7195c3ac880d20b22432438c65705960b3c2eb919d0b7208ba058c3cd0161219e1f888ca90b70b2c167888f2222225a058d0590162216a3fec28b0ff9216e42d828b10c9216e329857d1f9e1d543d085d70b6e16e4145885585960b3c42d911110a9218616582cf0b6e16e45aa48598046207a424c51b221920d647e91111199206e82c88349023144c28a88e71682226a402c023112d1ffe814843c8d1f0df434747e7811e46a23cdc3191ec91cf615f802311191c0614b823f1ebe3e8237fc147090e1394846815c8d3f02a423c88ab1682223231fc6530fb111e605387dc8727145428988eb1682227a1b9c4130856105c48d8b4f12150a8e323862c845f234c8888904832b0af415f888e826b105c3924121859a0b3c1c940b38a420b3416580b2816b0b2c1668b3c81670e0c1b040b1906a2d4c42040238046209c145881a80472d7c090841306e604d401180b1114a0a1c42940b181620a0c46940b1968202c4463828710b102c605880b3119e0a1c42f40b386ea410c2538753035a1a8410480850f6502c681588c5050e215a011c22f026a40ac0908b41004611bc16682cf04da0af408184790c7e02c446a88db089602a41ba90430ea219bc08c88d9082219241458195044d02c608182bd08262d0408b82b10546239c3298721158602cc05880b51c620c3c61e42a3822e040c15e844b015219bc0a2869f0dfe1ecc39e82a28c7f23b446f8915089602a408b83750c461d746de828d123511e646188a902060af42098117056222ac22580a90cde1a7c810422f82422d0411780a9101108be09a8121045e20141418802845f2d0423c902b045e045c4034479888a112c473422f968208bc3ae8809102e18fc408422f857a09b48158477004611a423a846f05960b3c38086ab020e08bc0ca8817100e202c15183ef035a192c111422f8516200a09ac121168211dc234847508de04d443b8885089602a4117828710e621f41ba90430eba11e431187fe88f30b341678119022e21ec8148874845f212409ac121168204d442f841310b202341ba82cd059e219c15990430ea61a843d991a110ae40a442e4135917e04d20e8c80f2052201a09ac121011a00a400e809708262d040e88287026a08bc2838cca826b023416682cf11d224644688371056604d4484902911ba24442fa906f166607742534135857a02a42258119026a1a7c337810310250746014801d012e3fac23a8029059a0b3c0f081d1205210fa1b9cb5f005200741b9809710e2285442f8b41024211e45ae8029003a025c2098871142a3fac011846f16a20a0c3f381950f36089c2868aa30aca21825a8c853142b11dc0158469005211d400e8287051609447ad8fc103a20782438c849051621c23f3d02710c111e623b802b005211d423c8287051609447e087e688f3148c5a886750c9a09f423c437388d200a400e83730cea3fcc0d08479050605dc50a43738052007404c8372921f233c888890086e72d0416482cd070a2b1a090c7f3004611bc16582cf06e61fd40908ff3097619d40d0819522220a243f688830fed04865a081208fcf07447ea45f79f8210fa1b9c3730fee0a343ee43738cb2104c5a087e906e611343ac85130896)) (q (ReplayFast.packedGroup 6 0x11343aa87a10056014416582cf087a0fdc2eb83ef0afa191c31740238046226c11687f285af109420e8906832b00ac32a80b100a211dc23482cd059e169408f9029167610ec0ca891506f211343aa87a105ae14f42ed42d785923bfa0cac5851b7d047e23b846900a2169401580b1018e0b2446f85850a063c1a058c051016223ec06388d70c0e00ac01188950fd6065408f8879048223d208fc4770c5a442c10640b180a2031c46b802b0c9e0b3c166902911e2107c2f98447023e0b2c47a838d01621d443a5879b11c22d0444a82bf05ae1d8a1c6c05110610e2e7838ee9067e33ba1b9c44b10910d4e2c28f00818f00a400e8099018d0b0621b843311f508be7578eb2818f0144063844311dd085e32f806a818f048406341d185920b34771411f8056014416582cf03a1031e14a802b018e241c08f87c110f5047e3f7824100462262063c2170056031c0118029052a11d40e9822f023e17fc1b982c106a50dce028847708d20b2c167828b087a16ac31783f307ed0d4e32b87d506f61a6c0598876858321343e8824186f636f404887570d1a1a0210bc0c700a223d420e80231136085c05a88e70e4a201c3f942178046226c20e836b0e4a0e0c47341d18b6e16e446440c78056014416582cf0482085c5a080c711ee2444484889d0fea134c222811f014e0dec4818dbd22221d7446886231025031e120821716822d9c15d802b00a2031c22385ff0582074447a889b10221fcc3228767083a029c116837d0d1a1e1c3a68549202a0cfc06242c18bfe111c5a08b67057600ac16582cd082e0de4226875905821d9416bc50d06d10b062db85b910b61eec3e240c7857600ac02882c905960b3416788f1120e226416087ef084a11141bc844d014e08b42e2851523521d443ab85650db21d8c346833f043217e40638ed107163b82120cb6700a20b241a8838500460b5c289836f048223c448388990fde1094116905f23521594042872a85af2444484889d026b0db409a42c185960b3c2db85b910690906120841706da1ca2120c2bb005601440e8888111e9085e5b382bb0056014447088e711d2239422284d306f210542ff87df089a16e43ac87650a2a008c4494057811e33a2015c7f7071a015c02888f9005600a400e883f0132205407a80e7192d015e3fb80570482085c44f424192260dec02888f9084a113c3ab868d05920b3405380c5067e38f202bc7f700ae245c432810f9382043c2a842178fee015c5a3891682270b3416784430811015e02b822d042d015e489865907260dec02888f9084a113c3ab868d00ae227c5a088eb20be0cfc4e54057a29e140432c837b089e1d5c34682c905960b348d480a7067e031c82f8ed122561e7c891405180ae244c02b87f7048223ac1ba8023113e0144160890b06e6044a120c24101662d9a120c0570fee0b5c22a89b10e260dac12088ea85af015c3fb87570d1a0b5c475837306f60d4c1c6c08f107d0d4e02b87f70046227c05382cb059a03148d4886501aa158a16bc7510e46015c011889f0fee0144160890b06ea4122120c0b5122d042e16b838f1ee5015e1f8810b00ae014416088fd0482240c1c6839505920de416682cb062a12ec237835311c511be5a088970b8a1fb21cac903058223f41b58dbd0ea21c8c20b8833072a2d0444b87e70fd90e561b588e3209220121c6c30f00be015c1208903021611d4237846908ee202c02882c111fa0b2c166837920fe0e341b187de871b0de46de87510e460c64809813f20f50906085805700a20b0447e82c9059a090418780b511c60db41a9c3191dbd0906085805700a20b0447e86570482104c7e788330eaa1d4408c87a10e460d4c1b583830fda238c05483190d3618f41aa43538cae0b2416583150976136c63f885484830b0447e82cd048202d484b88e284830b24166838311c6105c18c8ee282171fec02bc0570ffa200a058c6571019015e0288057072a0b04145885c80af015c1ca828b10bd015e1ca80510cae041402b80e1155a042c05887c88217195c0828119101a106c3aa87530d321a840858131017a11e202bc6570b42041422482c9059e0f7420984510eaa1d743a1909b0482046402b858306d60b2c166835306c60dec3f442418eaa1bdc3a887c9071a090433780a9014e20bc5a0881e8483047c4168fc1048208e48f48828871b0afc42c40578592168416783dd082611443aa874321220e343ae8657020a112408c80570b071f6431182bf00460a0c44740578592168416783dd08260eb402b847985161f4202bc4510eaa1d0c84d80570c2602a41158883083312043348670872b041402882c10e7a209c45787dd1162195c34f87d8858310e45a7410f861a154a058c36b06fe0dd4058883a80a3014446180510046223440182c10c82193c3e1873d075a22c41f888ad020a11e41ca88af08321f647e787550eb21a643a187a1021d0e5639e82cd059e40a44548827022e1cb2160c2cd059e17d42f988a9205222ba087c4450c9e0b042db8105233a457c8488a290eca043c2c1857f072902c605a882e80a301440588838900f0dac05a8b4c8ff70fc448041d185960b3c2db85b9121d02c6028891500a202c205fc2cd059e0742058c9130c9e0b3c1668437016210fc81488db08ee11a423a846f0ff621f404980be8ff70b3c16684370162) (ReplayFast.packedGroup 6 0x7be21f84430b02483a0f6c023087907ae0fa8cd6831f06640c99135031e118c00b82831eb5075e0f581d703aa07b402381ef1b5207743328d8883df07ac02381d703aa07640f98ab483db075c6d081d703e636ca0f5d1e103af07bc0f581d71bfa07b466f807f03aa361475947df8ad211a23eec03322c91f6602984a121f11f5606c802c8fa7186c3108e388fa325a449080e71251146e28d905e8f17399c72b833d199507de3c58d93198a07dc71847cd8c96154a3e4c6210c3e3ca222fc48923950e5e22f84df072e0fe419a475f89be1d7a2b9c57304a11f1e12b820c8f8b38fc3e1c7a91c8d1a2e34590428f830ca41b447bb8402454a279c4811eb110362f48292875f358c6b083af1ad10cbe198832f09e610323dac21f15a11e7e1e98fca8247033c09180ee8f37129435947698d6e07fc87a476788ce13723a6c03520891cf6100917908ca05e2396c2011f351cae13290a48e5311b42d547278cba05248b3832115c11c9600a8ff6859b0a5c16646eb820a2ab236ac5630aa508d624782348d3f1584242861d09ce162c3c786cb0dd2003a34dc1a51f2d179e24585e7232d184630891470552073c72a90288d03023483644c78a2a131a334c3471c8d155629083830aa9197e32885030f69152e32c854a8c8b10dc5a4462f885a1f9a2fcc6a1185516b624585ac839f020c27b81ce8803046420045f380aa03044fa90f6846b06947c741db83b608d48e145dd8daa0b7a2edc0d3072d1636302862c8993095c0cc912902ed05660a38158898f10ac59c44578992115c2634577895e15da00ec01d0b19132e00e84ca8a5f00742974581803a16021d0c01d0741016e00e805a8b8b007458d4583803a259a2b1c01d12f114ae00e852a8a9300743934501803a177227dc01d236913b600e90a0838700740e144d3803a427a23dc01d1f5d11e600e8fde88ef00747d84475803a3932237c01d1efd00b600e802c88d3007423d443b867e374a20ec0d10ac22b52204c6051b0d00160028b8487e700145dd43bb800a2d921cac00517bd0e4e0028bdc871f00145c9438d800a2de21b6c00517c50b2e0028bda859300145f242c1800a2f32120c653160903fe0a680fe845311243b441d1829613b208fcfcd22a9044e0448cce812f041459740299b7a009e05a8754803700a400d82291089006e089811f029e009c00d82c103be079404b8c9a8227047c08981d903ae0db2089c2410225047e08980270036047c01487d3012e0744120c7cd04530a2c43641d1903a054c0478cb0823f047c0ea815502a60b247f08113004e006c04b87e3059608a4658411f83aa05540a982c91fc2044c013801b012e047c41b87c7071a0744146824110790e360a980911965047e156811e871313ec359436d8226053c0a881531b1e36241088d8286a700145d742d789b606aa167c33b18cd0b362b390bb20e50b2616682cf051600a4411886d05660b22167c2cd05162302166c0290226053c0a987cd0dca2112165c82b011a1f8a164c1d50583009c00d8097023d097e2d0863283a321b445382ad1045048671282971bd9044e5538112823f053c0a9811f024232740ed8d888243075c0f68cb2823f053c0a9907682272224145884a818f195c63f40b58b72040c34c86f70f4204348f485d701c2422a059c52d12d902c6040901c80af26dc629856718ed014678e85671d3100ae66c8ebf0252354a014d03f1565008e208840b0c0a110a00ec01d00460a444294023851a007602880b10052047c23b84690b4a0074011836b016a031c01582c9059a0b3c02b902908760d4c5b14029803a008c1b580b5018e014416682cf00521ffc02bc8db06da2352014c023059200a402b83371dfd015e0e880298162104c212841d169e241a011c0b100a202cc01480510046110c0e84023818e014423b8469004616ac89388a88047031c00e80290226008c015912711b6015c5b488d50ea20c343918ff3208e2242011c02905920b34771857d0c2600a405880c700560b2416682cf1dc23b9c75581210596338c1608b690eaa1cfc1dd80d3024e00dc15b87030e121c1c37486970d7603a47ff80231b5608f412f80888583031c02882cd059e0b02165c029018e00ac02882cd059e02141a481bf0eae2da4160c7ff11b5048616482cd03e638f2089c02905920b3476f40bf83f241ca014c0b100a200a4059c41305ae2d3c08f40298052048401580c7059e0b340149029003a02c4028847708d20b242d2811311be19242c28ef3061a154202bc0b3003900a600e80c7016600a44048319017d00a6015801d016600a4058802300ae0c641c487de80af014416582cf14762332014c9070632239a011c02b0b72007429880b1018e0b2416582cf0cae113490e875501ca1bdc3d0881718fe175c3758481076607fc87a8ed4803b008c16782cd018e23748148909107602c420e805100520b2400e843d0132015c3fa411f858210c442040238162031c0118393023e0e3c5a788d9083a0e3208fc393023d0e3e090838e8727008c1c982cf059a40a41c7439381620e3416782cd20520b5a1c7c05108790e3616482cd032b399c5388e52804700ac01182cf0b6e16e42d882cb032a0fbc465419580a20b2c1678a3a8047031c16682cf004640a445480c7101d008e0158655032a008c1bc80b105ae))))) (q (q (q (ReplayFast.packedGroup 6 0x93a2f0c5e111150a1614290ca91db41941c248eb9c862af465f48b584ba0a02258d147038e0cca1b4c4b709620da2445c88b12fe0dbc45a435f86be0c52406c98906fa2d62405c80d10150eae1d5826a91d323a449346e18abe1b82324c1271a110bae32482ea886710cc21889ee81bb451c06e82a491d3252c158893a8193023c06448e78e0e0ae2472c6470c9612e2471ca09165a0ac458141dd83ba283a2dfc5bf0c8123866458ac519dd237e1f4864c91bb007c4b644c380a6128426148db92ae023c4f948d987063d3a46bc08f206d175632b8a8d0cae1752284c5090b152356194843c91a711bc31648d187d61732467c30d1079233623c8552919738e471b861b1c65232639a8f6e9123020c44848c7842204ba461c8c321e9076e05d81da89873eec26148c58b22167423448c39b8e1dd2460c16f092d22fe0228f78916325444e98944915f024c048892a915b2c5471d48aba37e11a2454c0930122249a2e6c64d0aee1732453c0fd114b391c71781fd197d06c60d88fd083bb0df40ee48a1879a110a3d5ca8106fe2522235c46b0f55222e1be888a88d711ac77f834519d1227e86b8e16913b0de41b78b08907f20fc674812b191520fe09681271ac520a67188e611c4a37b434f8e5e85d70bac237405b80b601b601e901f00d90ebe41483af076a20fa44dca9b2416268a44ccc8b1ace0cfc6ae488981fa287a440c735065921a68e0847310d1016e187805a90931cd41994669997e19a4721419b910238f202dc30b107a2124444805b10ba22640cd8ab909e1226641e885d113208346144899907a0c0407e805b031e081c50f458d8b1a110a44bcafd133921964328d64912b24dc52b837f14a9224e4498ab08e1f25b4387404180821b3a449c40313490e9620183a491130c2c56344f58bd23e62203c40706f60de44a344f194ae24dc1168a3483e713d427881f290f321e40e743399112224c19c8cca91270d1419b8cc291133314728833f1cbd0ce619c8e5680b70c2c02d4877887632aa42fcebf19fe049c6b8418fa0f2063a02dc8851112095c01f830110ba212442f819b00b608244488ac702ca0e142fb800910ed224655c887291132214141885d061e0834563816b1852222461b488f8b1e3262440c8811c8d17de2c785f6911b1984104470f8e1e1932444cb3520f12216187883c91030cfc65f4861838a218243ecfcd1f6a002202dc16b00b630a243dd0dd10f341e4330487795a20da243ac3ad1f9521c643890dc90e732642c790dc90e3163c8ad476788da1d9a436c22d146d170e2e18a8490cf14ac1b348659e0a0ed477e4861831a11a242fc0191f8d217618789d888371ccc88744018836100242dc0fd21f920de07e8dea824700dc091452f803614ba410c0fd10411b9607e86e489a7006c2694477803611da11bc0fd046d182e305883690b3080455241d78402075a3e0c5250f81215e2b7919890ab195c7ed45e784b6179a233c403078a1194199802508ce0ea2429c01b08d121362248f74873705241cd4373857e0dca3f8c2bd0fe1046e0a5811a8d3b0af434e42fd81fa0bf2425c657155113fe32a84fe836306c425b416b81fa05aa41aca13106a2842424c0171ee12116102863921c52106208840f078a110a3bec77d0a1520fe1d88efa907b32fc71f83451c8d20ee0e48204907320d450d8431142120de12282a6840719841014835886610dc5a54833904e1fb480541db8422076a418c6330b1b163421e482f8b3a11e23fac7f504d520b686e86391fa520ae86581aa90533c0477a83ae904f484421f4823841225740b2481f89ae155a25cc4b90c9909061588240903b006c23747eb8fd6095240dc4d108d1205e30e8c74851f2a6c320828f134520562b490b4902718143264811868a335a129c46704a60a0237fc561058a1bfa407c4810fb1203620b842d13cd171e21585c6901729ec21089e88b8f10dc4f441359496293452a8a35026a294a175c5c705d5202600d801d0c59201e19b8cf883c7078c0fd8cb69007120c40148058cda2742401c0351959028615480a08b4b118c23685a48e1b079c65a41e980aa014c6e841cb803600b20b9cca503d2362a0b8c17302e2119400b8330814307340e58465002e028237cc6f901fa1c347d947ff81fa23cc6c78cbd03f638da3fed1bf1eed1fee2478f868fef487c4d947eb8c9a3d9c3f547399b023cd47978f191d4e03448b585670e711fd685e83dc8fe715a42d584630b99094687282508fdf0efc7e5415f8906057a3f6c443087e0ef481447eb8c1611a225cd04b0b8e11a2175c2eb09711fa63208aed23a62c423f3c641139a421457c411f823e0c520b4c49f02d11a0e1e0910a8bc30de41bd88b483e7178432641eb876a3bfa0eec37912dd076681191d283af260c2328f86833b00cc8fc41379fde03ba07ec1d503ae077407e8f9703b103f60ee81d703aa3e5c7c3846501fa04dc4c1819c826f04dc11341dd9b220a2c0ea81d715b6076634181ea833b06740ec81f31c1506766fb81dd1d65063e3308ac681fb075c0ea818f033a3e2c14180fc8fc7006c2e2862c831f36440eb81d50fc61f9c5218a6d0aa2063c00f887e8fcf1f8c6c88ff303aa2a5c3f381d703aa3e5c0498cd68fcf075c0ea8f970d0707cc34147e38332075a0fac01b0ac615420f5c1eb1d65) (q (ReplayFast.packedGroup 6 0x1d543d0893920fe031c0ce921c8c7f18fc3e6894a8c7f184c31f855088e31f4c2a8851d08e22c8c40447d3924e1544290893d1fe624d42ab836b1646252c4a2868b062e0fd42218319081e250a31fc55716462474082863e8f9b247459185570aa20414493851d0a3e0dac00d894502fe24fc462862c8c7f249c4a28523126a0afc290893d015e0dac4a5863f0d16250c18b92128f0b00d44dc40298cae00a23b3c97307ed1b9e1fa80f6895f193413e87e0846f1dd4373823682eb12bc0ba47299cba364c61f89ff1c951c761e5831486931d4c38f83488c57187c3e98e6c8c2b399c30e8e688c23049c676413d858601548f240598422016409e402387d2008a305c5e50ece42d22d6c9d715f515ee2d686290bbd125e00d849711a515d60cc82010441054664c812c80bb3cac68383471e5900b60a8805d005914367868c731b7227fc79244fb8fe6193221bc4630e5102b632380ad209910861ee8f05090a3c0a1eec47f09023c1a0f1c35d03c50e7621b839c8787120c240847f1b890e76506842d16510cbe44e911a8387070c19741df89ce077a0f1c60b08d105ce4af817303c6257a197ca0708422c72177c5330c29094e4a38503129508be519842f1459073672f8e311bda079c41440a1839a006c1e780a10c5606562e28b22814308bc26d8557032a07341c1822f09b60f0c1e780a1065e20847214195845e136c0ca422f839a0f0c1e783f5014208bc00d85570aa6134427d82930036154c2ab84d108f2092406c86c10f0a094a117c0a107ea07341e7830d0aa208bc0b5809d0cd108be18685511fe6427414986ef0e4a08344e188b4839b073411785bd0aa508be11781cd0aae136c360825386d210fc4588eec845f006c0e6855709a202841fa80f10f9a193423c839d07ba208c2ab84db05261f3400d84d101e2193423c857b049214746ca822f117e2c3a117c55709b61b0407887cd0c9a08bc330896d040e005c7bc422f8aae13442668900839b073418681ef964618b20e6c1ef013a0c347f9909d03de20841fa8383014208bc14381cd0c220da421f88810ae90736050836b03de0c3441082531fe6154428e81cd07ba104c37c89f10e3a2a4454d88d7129d08be410822f04a70ef4334422f87ba08bc3f6843f0cc2451a117cff30aa214740e6850d16461be43ea882683e312cc1774177808a05da0f7c30d032b0c3c1fa801b164615447f985bd0a3e07c44e0822f14ce407c47b816703de103c1b48194845f15444e085bd164619a4104895d104d07c618685510a3a3fcc84e83f50142006c14981f1092e0e84106901f13862c3c124828083e302841fa8293061a3fcc2a8909d164607c410090ff203e01144e1825302ed07c618685510b7a08bc0f8843f02c908be18685510b7a2c8c104895d2425028611780a1104520464088eb2904702742a9816b10791c363868cec81430a2c18680a1092e0fd4117801b10460f0c12c84fb0aa1208e24b826b003607d41d085511fe6091404e88b303c2276c5168a31126626bc51940a1845e0274145830d1646095c1fa8383045e1544286816b0a46028437c819b0fab0c5c5188933144a28b432b905e8a03244c7584169858605a2117c28b045e0c3400d84d11046006c117830d0daa13441fa83f104ae0eb400d8d950aa6148428084fb116211ac1c3905b0faa0eaa411cd95041a154c28e884508f10eae75f8f231e423a542658e10845f155c1c183f1045e0814330820d049a40741028b230c5a1544141852310660eaa117c01b122a098c1ee825702de2c8c3168557075a154448b8479104608bc1ce8f84845f059411782011e0239fc77f84cb1c0d245612b816f0036245248bc55106d20e7423c49158a021542489cf051d0238242658f02859f31ac1678c60922331ac630833f1805237e20288de865f217c1b4832f0815241e32089a31536474c5474901803607ba34fcc751a0a02ec73045c787a23f2a20fc5c70d3e27ba1b4c3691432286c20f8a1690fb0f4418a42039efa080a21bc42b086e281a3eac7f51202171c34fc42d150510c634f8b1108622ca234fc42508562c5a340c4ef20390b9e1738866801b19fc006806a859b03f434041df83be0b321b4c42d06d1132e0f3869e88e311c4265415582aa1f52085c2c70215177616185dc909b0af4426450f8a1e144435942e985d20d9a42fc01722e900ae015885e855f03f41578a9c906b023c4aa44b7896e163c43e452985f2002223bca0b039d0df61be837906f625621bec95706fa2b02219c47b044904860908e30882f10cc41a439f9fb21d9c23b4369886e241a1b0c2e70a520d820e1c417085a281206fc02501be0e7c199412d9ea200241b4402b825a00aa07dc25901f506260c481c287fb30fc6c98e4b07fa3972406c80d06f20dec4c5490f8ac22436860815a92172724490822d136524265238a87045a252a483c42116ad09064b78975125209044b24905a1ba0d8a096c12b025a3242481c9fd131e474c5034901931a27a43a089e491df23bc69a47f595122a0421789ec87571fd480783aa91fb2ba44de91d316011fa63f4860890570a1c41548fb811e277247ccf53089921b64368a5e91ef0a1c55f48f58cae175a479c62f148923c64f6808f129123be61080bb1925222e14b81b6896f3f3464c8008850b0a1425b424f84f2) (ReplayFast.packedGroup 6 0xf1c704807d08b10f1e243815d0d7a1a5c74083cd0d721dec35a86e902ae0f1c7588e81053239140688c690fa202dc1f68ef7047a10143158995056206ac28587b50a6223b2202c57d1786188c3d385e90bb219021f6c9cf21e610141f6888103560be43da86d7095d0fb60748995056206ac4e687b5095e204c1f686d6878f055c525907303563bdc3da83c7139e237c87944a39d020a5411f85671dee0f1c2c789ce830303d400c857d0ade2bfc065854f01ea00bc03284870032057435a826d0d721dec7b1803d18d2055c19f833b09ca447c6eb8053030a0604251820f035620a452a85310512142c567864081eb153c06583371dde0c7418780f4863b03f472240f580ca121c2a780cb18d200d40ae86b90ef61ad438880f51e0a0cdc77780cf079a0264037845884ab3b6402a865b063a0b7207ac09d0a9e032c07a8d6500ca075439b86bb0f02033c19b8eef04aa121c27783bd1dee14244bb83f922ad13be39b86b5013201bc35c877b0e22121c22cc4e5088610f430983f90a160c9c29888d684ab121c27283ad088610f430983f9013a075439b86b50d721c443bd850b0a620e1404c835100de0c9a07ac0f5019d032e06780650a9e0cdc85f804706063c9c1e5830b193e0bcc0658d73038f13bc04c40cb88b231c47858055006a051c16281c70d6a1b2c32e91831c2601f431f865b052a032c068890d1d2e0f7c12a8e3504f2378a22cc1f91d81071e39b80fd1cb9003601d845f2162003435e414b8132093404e40cf8a9e0cdc19d80ce80cb153c19b833b00ca033e78f83031df90336068856122a101962a7833f100e36c4675806511863592032c54f067e33ac19b8eef00ca31a40d1806c80cb2164704807d02963ac40228bc317820b1401981c70a5246446eb80531c8a45ec10886d30d9a19fc335845900ca033406780d10306060405b8145094641aa294c1c71d62216470481e71e0a18742808e8104ae39144e681ef070a14a4485450181a214020e3c09d1d62216470481e700fa13940e345018ac21c020e3ce4510b2382475880450132407c17c8ed900b2375c0cc91910f7209e42808e81038e039c14b89e2900f153c19b8303049636da2a7c54f1dc903d687f80f48a9f153c1818f148a9f27541b5871506823c5c2a783cb08851426242855f076605f439d87330d7e1e3c28487368a9f0cdc4ea83411e2e42fc2de836b0a9e011c1b580991bde178238ac715068a201a38ac7151a0111ee0a9847a8ae7192c2b94433803610ca258c489121d0d761ae84b090c3054c430485f91521f540478932865b219c196415590be0552486c0cb01a63efc78d4907819e440409149019b5a120c77743a9a186100c23990ff0751232e4658d6891af0d441c248cb8612232c1858c24919734ec46b80c11195235e6bf8d8111ae14f423f823721e9235e1798d6c91970c0c6bb413380aa00d43c2815d026622ac35a865521d6376a463c055219e42ca38ac33f1e290f3e1e786808c572bbc0744615919618ac30a45278a4e1c52461c2630ddd22ee436893881eb0f3c07a47738ed61dcc365867f037a000c03548b5a1be074a05fcca519a6337405f8d06916736341b8837b155d227677c8f070766359a308c6111acd220655b89de9023204475648458c3a1fca414c93714aa295c8d48a348ae709ec2b94827833e016a1bbc1270fa90bde89190f5225642cc1bb90e8846338b444e8ea5110220a46cf8e2d113a3a9424180fd04623a3417b8e991f3a43da17bce851052367c44e8ea51c5a03f41188e8d11562112118ce85046238b41788e9901820bdc62942319d0a08c41858c52846320a46cf8e2d113a3a9407e8231104d22ae24188c28ed3120c3b491da913b0c2474248818a7a3a9a422c30718a520a6414882318a63a9c422804510963a9423f8e8523022b6c7168dcf040214f44638df4909706947bc484599aa0224753483388063262414ce8510520c2475248299c5a208c62982631a9600cc753847f1d0a0c0c74c85f3104f0bcc74648238346016a404c5f505622cca3f9d0b7052e1b4438382b68fdb15a445d47158c0640ba23dc47b15a11b5e0048ff3070911be267846f0c6115561f88af6864b18a42cc91bf09b90c86314856911550a3e3198631086e124c23741159ace358c19d8d5c807300e401a8bfe821717a48de405f9346195c2e7886f10d60f7c2db810500be2a741bc8dbd051e0f9411591f311062ab43a8849f09020ecc2af80550066034c391874b06aa19dc348878f00d21dbc4bb842f021644ac2ee87190e2a004c36b81150bb60c94808410b870e1114435851320be428c18b8a9120522a64190831f02150d560698033093e1974399850f0d6644ac2ed831f01560d5202fca1f0cae268c2e787ed129e1554549837513621d543d08287045647cc42589070afa017c54a817b01422b6c0d547ed89b6287a3f0ce552132418209bc56101a204da3eac9db051627c23e9c6570ca62b2a3e6c7cd0cb247f23e6ca7f0caa2a0231fc4e70379177e244890c80b3129402c44719de23b7c19d8eec88ab12f42c343b78a9a177c40a419d833a11c44a4419d833a24fc31f83f11281067648e855705f20e0c49e863f0aae0dac0ce8ff3126906764a284250cae11543a887230eaa1cfc4a08ac9033a44441c383b701ce249a0cec657089a))) (q (q (ReplayFast.packedGroup 6 0x261407389308ccb0154252914a8c930bfc05c445d8172095c1848e828173095c22e864908ba092c12b8e8104ae099411886650c3a121422e80b901121a94711853d0dae39f408983bd0a7a21641d4876d0a161de40ff82f921ea39da36bc6a50c3a0ecc2af8797080a333c27388591be51a960f381fd1be62164667466588ba095c1258e6e88bb02e412b845d060639ba22ec25704ca08c422e861f0c3a3a8222ec0b904ae02244118265046219941818e8306061a941da833b022639e41f68e231be603f429e84e7194e10143bc845d03fe436a352c3031cfd199674f8ea3189e121401991651d361fbc74040b984ca095c0448823017208c433286a51ce20d0473946a584ca095c0448823017208c433286a50fde121436b8e9f189e1f7474d46d784ca095c0448823017208c433286a50fde0bcc24286d7189a3a5474580330be6389a36bc25704ca08c4044882301721994242834118921f7474946a59cfe0d0473d46659d4639d46288ea1090200cc8b28e9d0fde3a0a05cc257017219261258e828173095c1328231104602241258e811cde02e418a44c1877a0e9401284c0850b14f429d8e5a8173120473d8c471c4638a401980c101721f6410782851b9918ae09384811fae33fc01982f319e617cc66345d98f7e47aa0d8c1990361153e0cc8f508a5317cc71c44ef925a1a7c05e80c119990bee6288c5d1872158409b858b05f61a9203ec1e7052e01f431f44558c361152251c4a30256049c68544a399be04a4764446798b2311461e861b0ac2115607e840488333aa41cc8e2e878f186c09b43a7874e04ac0948cdc874f192476342b98ac23fea12acedb1bfe211467041df8256049c68641d1824e00dc0688561052e3e4c077417381a200dc09390b7164203ba04fc5011dcd022613180891ace022413181731aea208c611809f1a72155c6e180c10496098c0448d5904ca232c6bd86330c3e262a0b9c30304c602246b340df8c66187c801409f8112098c1848d66811302241d3817304ca098c46582550c3a095c04f8c8b190e074464180df05e20c1c3308fcb191a2fec1a88305075a015420c8c9481bf027c131817319160994465825504ae321c0e883c71905027e2338303074e119c026849503be02240b9826504c6232c12a861d013e121406f83ad0b161e6438583450c3a00ac15c40df874e119c026849503be098c85482f30612115406f80bd225d037e22a82650c66098c46582550c3a400c06f446784c6119c1a28d5e88cf098c2338d6510463074697839905f2356a233c263068a0c346af445584c60994465825504ae30640e88c15078f00b41d340df9ad635e41cc8d34805b13dc7e5804d04ae098c041866110e6224483c80df005902260b9826504c6232c12b856101110e9e0b98263113205cc13183a7066e0cfc1818c90874f098c0b98c8f068e3f2c1e58d6e83a321d426540898112321a0b9c26504c6232c12a861d013e095c18e83c703a212545558f3d10b20eb40b983a71a823514272855f0809074613282631196095404f825703a2116469f8d2309ce0a5c30e800f0e060ad20e8c31d008a099413188cb04aa027c12b80151a7e0744100866483a3158430e84851aba348c3b68297001e07443bb878f08aa329a007c6cb0dd2003a22cc1a51f11003e2b0800e878f099418e82631196095404f8257022a3f2c1d6885902e60e9c6a0833b1a8d0e9e30e8561099610142728d2482e705cc29e8541074e132c6a183051a910e9e69383051a510c760408f3682e705cc6954255813e099413188cb04ae34f42b08255063a35441d38d571a9a12547fe83ad078e34b429e84050c360f2c6aa4405890a1df42c543ed840213dc44791a4878f137c2738f6f1a42163c10091a4874f098c1848d4c863b098c6a68303066e354a171c2c30f3509561318d4d04c632240268495067e35440ef83471aa9077e1e582d2813f098c07e8d2d04c607f40ef80fd190a011403f81d5013d077e07e82631a5a079c68f419798aa079c618418182721d4c3508a5882e7132c68f40cf84f2215a032c065194a3f2c1e58d0906820c0c6804065802a0c0c68083411a12019468380bf88ce0f147f68017003221a2032c181192a0c0c68083411a1200540328d1109220f5c1c3803b090e055c17985e919ba46f466980bf019e0a5443d8cb680cb060464a83031a020d04684848702ae005428483b307f232640b987370d7601943c0912d12ed06061818d010682342400a804b07b240042338d0701f6334c66e80cf196e21cc33080f585e641e2067c48703bd032e35a86bb0cba1e04171845d0f5d019635d87810abe1ebc1e58d08802b153c19f800919d60c0c38a400981ea00bc03284870a9e033c06583371dde010c6b2831d02ba1ae43bd86bb0f021ad4374865d03023c1401e8c69002a13947588aeb194e3bdc29883bd070a0be41a88ed9001201548b382dd05be375c1ef8499074e065c740826d23ad06060658065078e060406783cd03d906062a78065019e032c07a80431aca00f46348019005e121c0ae818107da0f3435a865d028e0b1487983df07ce09521f6c0d104b63a020c0c0cb00ca06041e3c1f91d6106062a78065019e032c19b8eef01ea006401780431aca00f400b8015090e13940ae86b50d721ba4388877b03023a0406884a3079a) (ReplayFast.packedGroup 6 0x2cac33184e50d0a38f405d809480fb058c3ea40778112000c09388e70d8d0146001802b04ca00b421080b90ac20224000814d04c601441da88e119d220cc67182c509ca01dc3b0877b114e329c29e8cbe80ef127c2508ce1195601761f382f90361014630e8561006603440a68137019a162c41f81090f1e1e4c5ba8b730dd21dec8eb91eb05360ab40288ce71066338c16284e5194e1acc29c850f093a128413b40518e6615840a682c7028242bc1fc8c9919c6139465386b30a72143c2508228805b00ac0018089000200cc05c882304c63f2c1d6802d090a187409b812b04960c0c31583a6805b3f2c1d68495009a00ac0018089000200cc05c80d104ca092c5008633094603bc3488733005a187c1b4813707f212040be805c805b000c05c808900563f2c1d680010066034412584a301de1a4437491eb052e0bcc1818f311c3a3c847888481005a17cc3c5402b80060224000803301720344132802b00a2344c0938f07009a12547e5824b14020eb43198f351e5e03bc1b4869107f2106a02bc88f1f690146015826500a20c0c783405184ca00ac028824b1e0d014602882650056011400180b904ae098c4c08f0710b23f2c5008e21075a0a5c39c405184ca00ac00180b904ae02041f68e21052e3c1c1848d8506ba09940158f29000239b406085570fca25f2015c0510056099472440518056099412583031cd20d04730402b84ca02e40a6808901a20004019802b00a2069417f80570612123c0018257029e0c343f184cd086a21640f188e880af0c2418680fd128e24cc2a0816d086a3c3c04c806f02790146015800304ca014412583030c66155c02b8f331e4e1884406405781fa14f4129816312b101460288045005603f404480010066099421080570a7a2bc43ec807702c606644ac89ab1bbd01de0ce894680af2e6c00a40518056000c00088230112099402b805104ca0be421a405784960c0c31981df0aae24c428184ee80a300cc0288f0507323b72028cd1115e233da015c00104ca02ec0158cef00a200ac00080c104ca0c34779405180560994782800104ca00ac42c8003011202e470684210182014476e82f91de5014627382970a7a02dc06080fd00660b0c02a90f50ed61dcc365865d0236042403e81b922560afc10a8ae280570004060882304ae0994026849506120c0c50082f31e4e00ac78e80511e1e11fc29e90f510b20b1c24f889f0ed500ae060869e800709940018eb504ca000c76782f3005611fc1848ecc805709940018ebd00020994001808900660c241818ecd0a523b12001c001000600ac02b8085102201dc75882f9083101de001802b010a0c3440840579d6600ae001802b04960c0c76483431d8500ae18184851f960eb400180850112000401980b904c6015c125802b078e3afa02bc34500070004044800300ae38dc03b83091d9501de019848106060bcc76185f31d75015e759800380060c34001830902d2335a001c00300ae092c179807702e633641a08cda82e709947e583ad0172158404480010066095c42c85ad02e637e41d581cd09ce11520b9c48506823ae42f98e3280ef3b041a08ec680af0c0c001c4850172158466b8003008a01dc273805682d3011403bcead066e2e6c75540579d6202e40a68e2f0a7a0be40b48ea88007335c42c8df68003208c0008c6b0496208c0008c5d04ca320405c808918f20ed4095861f18d6000c42c8c11022612041a18c7d060a31ca001c82318ba099464080b90112095c61c82fb052e12042ec8c7d03aa1a6a000c0b91046022412b826504c6000462f848500063f2c1d6805718b2186c03b8859185e30f427384670a8214f462b830518b501de6008fd7006e04da02bc24b0007208c62a80018172208c044826300ae000c242861d00ee0004601812703fa044c3f983b51862319c41989108003187424285611f962aac1d68fd70996162c08981370f1e2ff4606800106820cec32e8c09180e0c141788661181e438460240778112000c05c8057104601dc095885902e63f2c55583ad099630d20b9c8591862065c280831d18c101de001861d0172208c044807710b230c40cb8097852e176203bc7ef00ad000e02b808901720344411826500ee13f46368fcb155621641d68c4318f630ec07e812b0c420adc38187090d961a5c31f800301dd01de03b8aab18d901de609834718f5015e04480b901a2208c12b826504c6015c1fd823118ee01dc6098037024e05cc0778c3b0d221ccc88783f918da32641258c6f067a31ea03bc82304ca2dac5b680890172034427e823f0de61cec857845d01a208fc3768f5d0de21a5c0f384e7217618fc076891f00ee025a27ec0b91046099414b845d90b230ea118c26304ca208c1fd80b90112121430e811304610fee1d68fcb136908c630e848504ca208c12b80570172132c2c5878f0e6608c46018c0b17fa092c181910f005a0fea118c82310b230c41258303186a0d046194113806e049c09b40b99046095c05c81130612311a089c0b90612095c71186a50c92095c73b82650462117473780b9091e069408984591be6139c07e8665194e150427e46658eee3d8c3328dcd0bd63f62352c25708ba044c12b808904ca08c4737845d0a621a9405080b90fc6187432484591be6139c653877f0cfe0c347118e7700aa00cc73d80c100ce)) (q (ReplayFast.packedGroup 6 0x15cc2b785e710ae18a432685490ff9000601283090056022405c80030002003c01281a504c60042000c00f004a000402e80768003000418680248003000402a82d5000600ac01686190c2e003c0128089006602e40338109013e0c2477880c10bd601f46ec86a904e2129403486770cba3d8c3749167030647ac14c837280fb00b40158089000200cc05c80d100fa1bc434b80ef0b0a24ba03ec025095a003c0d2802b000602e404491d723d609b414b807d0322063c705409f8612391a033c00f004a00ac0018089000200cc05c80d101d21a4434986e90cf247ac0338297013e397c6f880bd08b2332a04fc00f004a000405d80c11c2a1164681402d80ba00b40078e4701fa00ac00180b90112098c308807d23d61bb438282b4805b003c7238025034a00ac0018089000202e4016845919da02ec4934097861a2b1a03bc2ff1db500b670582970bb207540f287fb0e19004630880451f121fec04c8e0b03aa020404f400f80ba02e40018089005600443c786e923d60a648eb82bd0cba00940d2848f005a14c40078001006603440a6807705fe17ac18684dd1fb2126404b80cd19ca20947698dd5067e0b7c161826f01562b8a066c541068a32fa04bcf891c0615046f4407780221e3c04480b9000600ac01281a5091e00b4298800f0002121401981410ac2053428782c705fe01da008c0890172000c0158025034a123c0168531001e0004242861d0066050425d856101a20534575858b0b0e0eb42e786551f9613741e48fd9093212ac03b8113061a025c00884e10a6a144c41285dd1da5025e242829b09c61072008c077090a15840a68097233619b423084e5019a0042089c30d07e5033602a814d012e466c37882f50cd60b7c170806f06a216dc1988bb72229025e15e8db480ef0b0c162801180ee37fa007c61d090a15840f3829709ce47ac00786ed0f1e3d742c3863f0b9e004426e8499083900b60158003017200b40f384e7001e046a016c02d00bb0c24012402d80ba00b203bced71da220cc76a405d804a116412b82ff061a2b1c0c78872805b022405c80010066000c01581410c3a1214703802d196a1e5c19f81131c0a38041d680cc805b022405c8001004a03440a682ff1bfe01541618de900660c3470180c100d2011433b813d0cb5009605c802b0ac2000c04480010066009401684850c3a01740a0807702d2025c09b858b0f1e216437487331c0e47ac156816d080a137c3b68f6f010247041fc817d1c0905b629e8de882d31874242856103ce0a5c27391eb001e1bb43bb878f1eba142c2c3863f097a004420e40978112025c073816900ba00ac001802d0c3a01dc132816d02c637a429e899d03de26820b6c09d0049025e0b480890056017405c8003005a187403b8265012e05b43ea80fd1bd105b60b18de90a7a27ac0f789ee812f18740f3809682d3216401241418c3a12141da812b026d01de02e8003005600b405c808900ee39148f586ed0e0a187407e82b480ef0174012800301720a5c42c8e0880bb000c015802d0c3a121401280b90ac2022400080331f9621641d684cb026e04ac02e824b1c35017630e84851f960eb42c5879103fe092c18182f3050a43d4707402d804a011401580030112000401980b9005a125442c805d052e387c2408a0100ee459470c405d805a3f2c1d680b90056000c0448001006603448f586f10d2e03bc095805d090201de125830305e6399c79085f31e2101761258f30805b09942108025017200ac2b0814d0112098c781807d23d61bc4336802d03d622740a0805d010201dc8e08edb09be127c161846080bb02240008033017203440a68ee7058a19ac02980551bb2017476d414180de3cda016c089005602e4012807d23d61ba47818265084201140018001005a04f6037809880fb000c05c829700a32164705402d978e2f142b0803301a21a443c780ef01da247c88b858b214e04248f586170c320acc2e888590dda382c7ae888b037a14641098e46804b02e4015856100060224000803301a20534132802d0842009467681271e0601f40e880ef1c161a4432e80511db60b0c02a849f225616bc35983510646198477340518112000c0938001006602e406880ef0d2619e401582b904da01442a78ef11bb202f4029806880fb0094044802b005a09941d6858d03d501460448003024e00ac0008033017203440a681d1057203bc705826d0d2a43142a78ee71bb20b1403a80530ccd0096001802b0c3a0994016842101720224131802519d6049c0fe81130fe60cfc7f388651c1220cc7724025800600ac132802d084202e4000808904c601440128cb500fa132c67183ad076a238467480cd880610f203eccb50e1a1402012c61d0066034409381fd0f2e044c3f983ad076a38147038025067e3802012c561029a100c03b825500fa0f7c1d283a3004a11cc199407d893e0b0c46390b300de0f6c3af833280ef0f9c2604051800600ac30e8265005a108400080b90112098c028812703fa044c2ec829500ee3ed464c816300fa224a03bc02d00a2000c0448127000201dc43b8199033601f629e80bb033a27aa03bc02d04ca1084001802b0c3a01440fe8077011202e409385d9052a1584000803301a2053402984a12366083c03e8819019a01bc03a81d31c7a137c29e86b302371ddc65340cd80a6) (ReplayFast.packedGroup 6 0x1af434b86b50e660e040be84230edd05e60ea86e502f21be215bc28700b504a60948d32832712d40c942ad803611e20cac1950c61001600282ee854b00143c6429d800a414214cc0050fe10a5e0028622850b001434e4277800a428a138c00520a50516002814484df0014337426b800a1aaa132c0050ec9098e002876284bb03f445c42578b26167c295419186d6064212ace471c7e0d0472142538fc607ba11bcd931cba392c4558c3e8463253c1458932842b19648f6817e83f7340429e8d028163122c3ef4005800a02c412983f2838f11fc0974005816200140e38b6104622f1c32e876b173a2b7c12b41c7861e0012065c3d10d6102c6181800587e6001485683bb07a23f2c18482f3071e0e5439782c0800b001418180cb03f608545ba8bc7177e0cec5dc8081038e1ad40588099013a2e0c02281d5046d071e32e8005038e08c4129c2f91769071e5b0830f0009032e00280cb079e2e0c10a8bc7090a111c0e38045171e094c221861304aa1ad435c87330ef605f45de83a9177213945ce80fd0a1614f412bc30d1785095622f821484a7032c1e78b83042a01145c78bc7088e0ef42848bbc838f032c1e78b83178e085422381c7077a2ef40be87330f1e2e2a11bc737171d071e00284430c26032c10a8bc7090a112c22381c71772139411b806f064e1c443bb809d03aa142c29885bd11d908de04c80ca838f2e6c065c1fb16e900161f9821503f60e340658237000a0b2c1d68f3d155612341c7839508960c2c17983bb0582463486c4005875a0ecc1f98005008e071a11bc0cb06da08541f9825305960e44399878f04aa0f6411b800484ab0e44399878f0abe3f2c1c787ad06a5094e06583f30896112422280bf078a2cdc8068b42846f2bac1a940cb87e60e4c129836d042a07ec1c6844b0892011c11b800504aa3f2c7f6838f091a0e5418582f307760b0486c805501950956184830b072a111c22483bb077e0bcc16586e1058108de1b683d3046d094e1b683ad07e608de7e5838f046e0c2c1dd423786120e5401a82f305820b6c306871883f708dc1b683f3068e0e4c184830b04960e541dd838f05e607ec5f682c0846f0c0c18682f9061e2f1c5da8bc316c20e645ce41fb83f6450a10acbf9059208541788bc8842b2f5410a844b0892015416e865d0ed60b245e4830517ee127c86d8ba68463112c2248dc8844703f40ae421596da0b241838bc88427058c1024211947a0a2c56941eb8b3e164c26941e78ca2423a0f2c0fd0a0a1592082c1050b6e195488c83e520761d543a880550f421c8c08285b707ca1d0432a908111061bac81d855f097e00cc1aa8fb883c744ac02a917683bf18dc09941d1831a17220e6d0d9006a24920dfc57d0c6506f611c857d01c205da0dcc42f20863e043d941339a2a34c469b8c17026e04ca0dbc5930b3e11a20c4c189044d009e01385ee836305ec33941a789b642720cbc3031c8906462ab85e0831f00047cf41858ada1a0a0bbc00104d505ce83c81cf06c503066a68177018205cc6a940c19a5a356429e847f1a9a061460d80c105e6353c11b90f6830b0c2c6a6400b8d963d8c00541778612355a0b9c3031a9905b6000918082d322bc41a87d482830934344820c827b397424f8e4a826f121c2418e6a82370bcc7274113862a21f482740e9845a190a06fc52323e9033622b87750d7e450c16740bd892a3cf205cc5b911e902ae86a82e0812b18a425a40898af2461a03ec9c10aa101ae66580bd1cbd0146000872b00324562016c07d00023acc01680511c1601ac6b3800f13be18440958127008a292c158829714b63a0c264872b03de16f4111882880fb0004016805100d601f42be9127228e359c75989df025610fc77f407d80a2000478389811f4617a488585a7079a17f203bc177041101ae0288e0b005a3acc0008a9f1f1a260412e8e83052e0a948828eb31dfe18cc30f8b0680a300b4000872d19da01446358e4700bb02ec49b405180b600b60078f030332068c6ec8c6b00a6128402e803300a200b41078dfa805b00b47058051034631ac02e803301c2003c78181991bb212840298e4701fa3acc000873d19da184403486770cfa19ec7b186950d0a061404a826d00ea3b9c23b88911932059c72a87e11df244f47838067879a042a016c051034631ac02e8033001e3c0c0cc8dd900a600b4723405180ba003c78181991bb212840d18c6b00a6391c7598001017603046768ef100ce3c1c21080510e7a382c3d88f630cee01aa028cdd9041e060c3628f5d00a2083c72380fd035a1e241118a671dcd01ae029803300d6042405d8ced016e2f1439e8e0b042201dc097812b024a150c3908ad680ef0304778803301fa08443d886c90d8a3d8c17c869705ea3d743b58edb0ede1e2417b4067834631ac72380bb19da030405b805d0332376402980fd1d662f1c5e2800f1e0600043dd8e0b04221ec436486c50cfe3d743c48067053a01e40db4067806601ac08486ad037e0d2a02ecd6700ba0004361405d9ace068c6358e471d66000478388c319da02ec88280df1dfd00b68ec87b0805718cc30f8a0c801f00040d2800f13bd00461868d94801f08d40078001034a3e7c6b3400f801e00040d288bf00220c3449b802581760304681400f8002069445f81a7001d004671b81271995003e7f88c5c8007)))) (q (q (ReplayFast.packedGroup 6 0x4e62de8591105d04ae4a4836b06ea1b045374129933e27b453a88f101f5048e30284390f9504862158b26821b0dec4a4410b8eaa1d4c34c86a1021a04e409840fb885205fc0c0844e81eb1c94024815481e70acc217850503ca18f459940eb86060032072c50303cd012602480430419032e0638291021e013602680c7017f0a2c1574089899a206a03dc35b057101d60e482a6809b031c145804c80cf03dc18788ee809b031c1488287009a05ec0b581a10aa203f44d18a8f0c822a6c0ec8a9c809b05ac113401d83e60072025c36b019500ee07e800c8057075443c81e0801b019c07a804b001a00ac01d8305035606ec0448e61009a3892006cd330056003471f80bf00ea398485f833880eb012c6c98305187e00cc0158387173e122422f86b50d6e19740ff83091cba0bcc72580f300f60732025ce3f0fde00aa006c02b001a1fbc12a400d9c7e0034730802b0782012c6998e5b0922042c7128e3101a204ac1848d931a66397424182f300ea1c5a006ce3f009634cc6c9845f0d6e07fc35a865d0912396c1da8305187e00cc0158387173e03d472583091cba03cc006807b99ea42cc89590f50aba156c2e990910a260992025c03b00560c1402580eb035606ec0448e611c4a158407a80f2809b1584079404b8612095201dc06701ea012c026803b00eb34cc72e8d930906051c1828c3f1c960154161803300560e1c5cf90d90e52073435a86bd0d6e0394084865d0cfe07fc32d82f7014601ec03a8270809703ec0258e3e81f706ec7308e5d01d6364c2418305005601341d68c3f173e03ec7188e2521b2158435d878101e60f9c09085870c3a186430b90d90d6e07fc3a684570936127414e4121875a173c1fb40f3860a30fc72e8d9321b21adc0ff86bd0cfe1ad432e8483006a051c0158387173e392c09e87290586448c89590f50d660bdc2e885d30a2e1394275829c81d700ac02480f2809b01346998e3f0096036c015404d80ce0c1461f80eb021200ac1c38b9f1cba00ec6c9804d01ea1a54725813d21b21ca43a686b50cba42cc895909101521d143a4868d04d6048c06240f585e638fa075c0f50d2a03ac4cc802b077a0b4c72d40f58076013635d8305187e364c71f90d9064500ee0c78e3e805701340158e6107a20bc2015c04d007638fc1e983cb00b2396c6998129005500ee2be804d075a38fc1e983cb0075013672c8305187e0134730855f01ea364c01a8489024234cc06983b3029a1ad435e86bb0e661a5c3c085db01de25dc1fc84230c26110472d414d824234cc07a8d93009a117c7304121860a30fc07a8d9300ce397486c86b51c7e1ba472c804d01ea019c0908e610abe0b1c06c8e25047a401c06c8e25060a39746c98489028e397c718825d0c3a0a6c25885d305e60ff411b850f045104861828e5d187e38fc02580fb00a612847308d93091200d40a3855f058e389486c80d70d6a196c7b186e90d6601bc8d9900709be06d4107829503a637b207acfcb1c7d019e1848e3e809b0c7472c8305187e06ec699803301a60ec471f8e5b09220c2479e80671cba3314026825903ee38946c99143029a057c24186b50d7a41cc343829502422b9c728866101ea4372026c25900990c7618e8d33028638fa18ece591c7e0c74191c3091cb90c7671f8fcb1b2617a424891bd1c4a159c1828c3f21b2120c35a8f570e66096485f8ffd1cb6440c728403b8076396a182c30b1c7d06ee1ea81ba85e30f3412a42d3825638c2079c00101e500ae0268e610002396c0158e30809b061472c8cc5009a396c1d8800114060f44475404d89260f3472f8e3f009a0b4c19f8e5084b333140938e3084331b6c10c424b811e02443ea412982523312060d20701ee030207cc0a904dd036606c825901f101961a280648197032c0c8c3090aad032e1e583bf05e6178483c80cb05e232641b140cb8196016410440cb85e6178402c81730df20df201dce591cc2364c01d8d3280b3011c065830905e60c1412582ef092a0c0c0cc87ef000221647ad81d50c662d6c04c840b06c601bc1b481911e123c4c7088e5b1e4201646f0424b808e092c0a54307802a3cc2182c18f05dd0bee894817684cb1d1c13242f582922caa178d09921ba102a177c04702950b8683c890485bf186c75f405989ca016201fc001109500f601e803f04190b76000820c853f272428189cc850b14f400a422f887e2c8c42040c781fa287c1468889050608bc07e8933145a1c4c3aa87a10dee1d743a8837f0a6227e432a8c29041e288415e85b91322031c7b5907f210a47a40818537097a018405b8183155a098c142826b0d8e0a7c402422f81fa27dc07e8a2d13220b7c51081031462195c1178a330faa346c513829301fa28bc0b585a10fc61542117c0fd145a28bc51882df144216e40b586130faa08bc16e916285bf03f44d442dd8976154210ac0e70852085216dcf210c3a3c8a16ac6290c990b3e1e680a085970e0c36042c98e36391a027c0f7009d0036240800c8557122c466400985220022066c881132900262f484d71fe60a342a885210f9e2c8c1fa800910b2163420782ab0269002626b855107ea0c0c2f4809d00da14843e781d50b9e14c42de8443082e30b406680091e610b1612281768583006c23c87ea857319342c0884880d700d44434025804a01aa01dc03b08be) (q (ReplayFast.packedGroup 6 0x318a02ec00d00ba036e2ab815280bb0124000800d117e01746724049809236b41078ed3001a3bc424380db104e06a46ea8eef0a8a1b8a06dced318c60c540a781a10d6a0c446ea4049817e03846af8049041e3b4c0068dad00b6318c7788487029e1ad47b191410d6e07fc56f8eef0d7a19fc37480352056365417e853f0bd63bbc6ea8dad18c600d4769808d1fb244a487480db1cf619cc0ba40e180b6318c7788ed3001a36b4243814f0d6e07fc56f8eef00063bcc10786b51ec645046ea86e9017e03842f581c103ce065414941e784da09e48eb8e7a832b000c6ca82fb1fb105d611e8eea82a7151408540bf82a6003406381a1001a05ac113800d018e054c26d80be82a73bc40068eef0aae076209ac28b154104ae87a8cad0ed60dc447f412998ae307c6398153181101de03b8204824703dc0f340f1816605d2058c9c701ce281a04dcd5b1c6a3472001c5e5061a0bfc00d8123079a000c83c88a1087a18a43e091bf016206dc29082650c15000e04d8003024604d424585e505160652001c123079a000c221409b8246026c09a8661061a04a407882088253048c11181348137048c330809b1efa1f3c04e84730251026e186812304e2198400d820904e604ac0b5809a84e7048c1e685e505162bda138c8a102470c24186846b013a0c24186812304e611ac2f282ff04ea026c147825d04e2084e1098ae4851f41e406a836684eb0c241868273080e0324776427386120c3426d846b0aa60b2c3e788b108e1048e00d81230b8a18c2091c309061a179424582731eee210c091846b095211c440988c884e7006c245846e84e317847be847084cb035404d412380360c347bb81230bc10976330815f870a057a017c4d5061a0974247820d049a00bc80e8176805f123c10685bd0aa6093431982a3091a184c40980990c5a163401785ed075a07747798dad13be042c52a8a5307020ffa12ed127225109661468291149d095626281ff0d990926114810a846f10b447c422985162c4a0fec18b20cd079e2df80cd119507261068222833b0b247be86688113006c044415f8bc211c2033c5e90bd607bc1fa85eb019a057c20b8557033a110c033410b94ae0a3404689eb039229cc53f8429133a039c4a38451011e042a0e4c99d14fe072454389eb1c761d543d0869907ea02343298a570506297c2dc86fb1ed206f42eb41c987ea267404684070c2629fc6de87550e860eb41f88a7904561d04441909b090225dc8a490f4804f193c0134195879a16a40b9c5ab0ada15ac0f68630826b0f34245860b064a079a04dc30905fe04d400686c101360654203409b907a00343e1808102e6026c02286e506f9065617f8309026a00343e184d5099e1b0483c8195105a07720cac21303b904a61e68213025104d600685e1001a0c243e1883d01e31f3c2a94075840a088a008c30d00ea088c102824d041a004400d84db0526154c56881c920b501d600884db000200fc24788bf002e0c3411184d709b603c410482930aa6147456882ad049225ea001c223003613343f18075040a000c29181c50161000e1118075041a43fc102824d003606543f184d109b60c342a986d515a2000c7e040758036088c0ca85c50fc6134426684db000200fc45f80190412000c0fe854d07060edc05886610872149c03a813484470c2426d80c7013a233a10ec30d0a3a154a0fec03f002e006c2a98d950556087456841d98a7a03f40ec41f380022b6a0f3c5e50b4a3dda0f2ca9d051628ba0ecd1e7018d04b6509883881cb023c07241198fee0842064c41f0826166c4054007945a001c1bd8932800f04643ea8a2d018e104c49980070872181442f8a27025a22f406289cb0276029c51288b7143a14b432b8659011a28bc2f18550800f287c3ea8a2d1466410c3ab868d0ea61a843aa86f70ca624cc08c8847018e217c8388645019204ec09f80a5014e028c0038a23116e0a0c2c78a2104722644071827504e616ec1cd4119823224ca096c0e7132104663ea8a2b145a104c42f837b03b218d431d86570cb202345178119233e1d6a08cc119018e0c5c18c8a250512288409681e504e2040c4c841e5814e19d450e41d9945a0dec0638413089a1d5c34680c51396029c5128a1d0a5a00340ec831720c907661a4844c8393092441d80888303016418a415f8012155a0aad017031d054e0fe83768273006c09c401d82a60072074c37f01d105460a482e28247118c09140758c1e01d20a7c035044505360388906827b053c14740058a720012095c48b064104a62bd90b4824711b417340938496256c049892e821b3f340a89066811b2a040918a31011a1fd454489ed129204341669043027617e43a941218bea0ac4090412393da048c5348117011a2a24158865306ae2522091d02b133e29140468a890ca627b443189490c5e2a14320828300022984106883b02060bbc31c8d1b011229d42d183a0811b2524091808d146204a454289ed205623ca046c9ed085a03f40918129150a27b44a487ab011a114c3a987570c821a8434680c5133e04ec52c8a750b42449a091c9ed024629d42148a69022e04a454282ed0ea61a844788a59133d048e5348129150a1eac4a489ed0c5e10b45228de50ea219043a58283024629f483a9031062e29bc0969066825304ac43181290272154432085a10fc5) (ReplayFast.packedGroup 6 0x164c23d809d0b424624035813104ba21840f5810c80bb00f412d8fc0807b017401e87bb1f6d02c60e18eec807b017430380030296407c87f809d007a070405881ab033e0aa2058c06b00ba02740e080b123ba20ec0ea814b007a1bbc87f85f710ae13c4001857d05b246b40668132816343fc02e85fd0bee0b5413d885680bb02c404e90ff22b2407c001806b00ba0a441438113008a1cf40cc8167013202040a0864b0aaa0b640c283ee828304c432384f902b504c60ae864c822705041268205116a06aa02ec1a704ce0934102906900b902c60c3809d21fe000c20685750282081453581ab043e062c0ac80b107d2204c4e740b1813a061c2068575000605040d582ef040a087c03580b105aa248c12e40b18aea29ac00181410356062c0ac8205043e15a40bd82910afa01ac04285b10c8e4134468841302260dac32088fd0fd2240c08b81a90f4a1d643538855016204c20d4cf6b11ea2c920c3c09d21fe456403585cb0d5e061c0c681a70512051c12682ef038a087c0ac82d51026097423e85710ece0d920d3c0450e55069654d91a91515067e7a1824e832b0e1418a4115985a04543b48ed6830306041c18195059e110a0cacb5b045e0e1200dc01b10cd064600d83a0831f006c0db41838036234a03dc01b00f505d600d825682c3006c196415d80360baa0adc01b11c9056600d88c482af006c25c4155803614aa09cc01b09d9033e00d8474813714ec0324077a106103a036cc550606315462e8c5700b20d14600401d84a601ac00d80031fe601b45918551041a082431885210a3e147409c8493003a11a48de856d10e207b2036c25300da01dc8c9806b0ffd01de036825300063fcc035828b0aa21ffc2498f5b002e21fc37c406d80da094c001882100d6006c11885510a3e147446280f70c6e092c642406d84a6000c00d85830aa101ae036800300d501b63f1806b83de027403590170aa2299c28f81a70f4643fc5918ff302aa006c462843d00da059c16883a080db0504126820505ae074c067858e80d70164036806b013a3fcc0eb85510b7a07d4249807680d7055404e8ff30aae002480f83cf05f207542cb815700d6057435a865d03ea0b3c59183f7019a064c1ef809a82af05541e7801b0aa2158c16780cd1a2d055631991dd000615420a9c48308fe36a2097cd3923d638aa08ec3eb03e1036e179800a81b3036402c8c9c81b30bcc184830b184e035c6d18da90732363a06bceb11d96016403283031d8101560c8800a8077339406b803b19461e7c02a40d780aa050c6724055992201540018d0101ae04bc65140d799ca32442e3805599ca341401d8ca306120bcc06b805519f9035e672803b0fde328a02acd0119e2127c185855f0766063c0aa8d03001a436c0fd877104521e0438e87af19fd00ee67283091a020364682815319fa157c163848902ae339466880d701b6324401d8cd903ee0c2c1798d0302b6177c6048cf10d6a174c01a805513fe22ac32e911320e6056429990b3023a0a6c051884c82a73414244815719ca0e1c0a98d0105e607dc1858cf11a06056c604849f0d6a1af435b803513fe036432e867f03fe0bdc37f8cd081b3340467280db01b232420a9c30919c9036e67281530e9e1adc0ff84830976058467880db21e905861798ce4825f12ec0ab812f1a05054e019830b1811053e28887bc828f08241028225008a46442de40b181622c4200ac0151e0502fe0c7807380b2083201dc00b007601cc05f8ec280e700ec039800a817f050c05f82df1d8901ce0a180be8077002c0a1800b07b20584005803b028e18741848f2705e63c3c1858073092a36ec0fc85031155051e01d82f306160c2462b8ec11d6e11fc161849f02863b1480084951b4a01640a3803521b233d40fb86b50afe0e24455403b9d8600ec1798f0d05860c2c63983091e4a2f843cf814300b214346dc8f290786340c05d814702b6477c67a88ab0c2e18642bf85d10d6a143c14e412f801a155c10681d881b707ec00640bf8f920b6a039cc73102e315a02ed00b0c9900a60398b0d2385002e01482ff0aae00342a2800b1dde02fc672805d1dde11fc778405d8216083c00680db00ba36b206dc20f046502fe005820f1dde02fc00680fd1de2151408580db040236b4097819f1baa128486d876b0eea3d8c35f8ca1227104be05f80db040236b40058eef001a1514778847f041e318c01a82fc81b73bbc00680bf001615140858ef108fe083c102805d83460664631812f1ba901265818a09165a06e4592400b8052002c024882b060200a2005c00d0a8a3bc40248eef017e058c0d1819918c637540058e030402339405d89708017216c00586de8093054c0064029801a017406d8ef100ba012405f800d0052000c77985eb079213c4756861d12120b748938001161d00a60018ef31de201742f585530b7a053c1498ead000218744d08a63150600a4046414f8bd60a0c00840e18142048a02ec05d1da6003407e81a3035215146d68eef120243d43ba86bf08b5017618a81a51de236b4243800d01fa318c01a815d0d721dec35d87070d6a3d8c18a8ed300aa012405f8ead040a09340d080031baa3bcc25281830c3a01740e982950569017624380fd09be142c11687b68093003410780491de201740d281a303323bbc2a28c63038e375202ec05d00b6))) (q (q (ReplayFast.packedGroup 6 0x241249057042208b44b440278402004403380010442051c09140258012009414881630402009c06a8fcd065d009e004802502c60dac022807f065d0096100800900223f344c3401d82c60a4409e85a880270c0c1a2800c801f003c00e8c40801f003c009879f1c8d004e00980590026365c01a809f1cd60c0c179800d004a393c0f1836f1005004e0048d97006a027c7358013199620f417c83851c9e0d4489581e30e3202446e340138142003e7238027001e1fbc731400f803a3104013800f1cd60bcc72782c302da372c25080530292171c73684811a7200cc5d180d30abe0ecc05583e100aa0bd432d80130736146433b876b0e321cec27990f521f605f42e985fb0539015601385c71cda157c00e8c411a720154084800f1cd60bcc727816d1b96014c24081f300662e8c037806b0cee1dac03484f321ea174c03a807100f2332c1008df080eb028c2508053029209bc0a287830dba2e5c27485dd036a3e52035c55f0902197439981510ce205f426f831f06a20fe419a8e5680ab00746208027001e39ac1798e4f058605b46e580530292171c7368481000234e401990e90cee19747b187330ce242cc892835104da015410b806f00d6398c2af83b302fa054439383971cad01ae00e8c4105e6393c1618027001e39ac0b68dcb0292014c69c8033000243a433b8f63224a09b402a82170cba42cc083916f0ce202bc2e38e6d0902130c28986e91f7a17441c38e5507c604bc3a281b30431015606980d11cc639547154027803a365c18481371cd634e462080330e9e0c0c35a86bd0d6e003432e867f03fe43ec08d401d8616391a00ac5690fda05342e04009803a00540048075012d00262ab8303003a005400480270335007616580150cc201ac103810d00ee0c340048055062e00741468ff3046228b45128a1d0fa6146a03bc0090cc201ac00a820700aa287a035c00900021984035817080eb0c2489b406b802a082202ac055002a1be202ac2cb0cc1005600a830f0aae0c4c00ac015061a01d400a40318e620a0c8d7401580123fcc008855705f20b2c02c806b0aa2060428e819c801301dc80b8031001201ac26d8b23002a01147e58b9b00aa01f4164401590ba00c4050807700d6405c00a84db0a620b2c17c812d013a0bbc0c081d5040a198408a40a18086230c0a540778062016407a8077202e00c4004806b013a0b2c050819d059213dc1094077a02e00c4004810e8063136c7f9901706060b2c01880a50cc20a2c26d855112da082400b801d1eb6124c0508076814b217426d855111ba23da018c031033501de0188fcb088604b47214031821e02942e7818710ba405c00a84db0a6201dc2f483dd157606442ac818505f2115c3b58911071619740188ce1225604d46578cfb0636054209ac18710ba244408785cf0a62005422b876b0cba44ac26d81910ab2338c18d815110ed00c600a8531017600c44078cad0876377203bc10f09b2148444680a480ab110c21f80770141005626d85310596015480b81350012061c0c281930346065c00a866119d63c0c6eb8c6903b638220c9c055026a061c80b80090596136c10386610029061680b80091e7d04d626d807d202e136c0cb4055813a136c90c813500aa136c1818014826b136c7f982cb0cc206143ea83170326023c46d894d12a6007434581348327136c4108cc8830f0c0c80b418589b620da0bfcfcd002103fe29284f8810f05343204029885e114c3a987950d421d4437e875d06fe194c15d86270542045c3d985f5094e021c312856101fe044c014826e82bb0df416588b2814b031c26d882080530294014414d8bd20fd4418413b91f624d207ac3cb059d00be245802e81ab0354008407b80f61c3a01bc037029903161bf8b45018903861ad835e817f3e0c09d88f8816b2cb450488ad16050226180830f20f1009e7f98010803f026402282048023031c0138089003e03d400885510a3a236400e8531017e019c06480b512c2080c4d580fd09ea045418340b5803a038200fc011004e154428e80c700ce0224149909d16460a0400f81928113004401380bf018e0004106824d040a42742a882830a3e41a4568825b0486091446082c0804f13c408588971662019c2e1828311760de40ad4011802213c4008800300ce0f240638001040a09340e9912712120a0c2e180b502162cc444b88bb045a009c493401180ce031c0088001049a083480e800300ce004400080c7041a081410e90e3058a022205fc0bf018d007e00f901f12f502d6033808d148202d42788a41126a019c04680b502160dfc44b815b050621b20adcdbd0eaa1e8437b8657020647a405c81bd155902d632b801d1326291c4ee85ef146a1d541418001016a28da033c28d0dce019c08585eb05120a344ef8a49132a040c1fa8259019a35f40bf8a548283292c52d89df03722952033c067028217a4063881f00121f1c0bb4141818e207c00483f505ba03da098d1f11391044e15f80a704d5043603a855680ff37bc04c40758bd6004400084d100fe000c08681770aa614741568075048a148c871410d8002072203fc003061208d405086810391017601e85a10b320fda01ec03d00020274102802380ba00f42d085930b3e01fc23d810d0c520b540ab84f7004610f2086c07f00ba00f4001863120161814826807f0b3e) (ReplayFast.packedGroup 6 0x1b415b8078801b114c04887530e3e0d3a001c00312de023c503400380022a6c52a802700b6003c024801d002600cc330800d050a135400184cf0305004e0008a9b001e012400e81ad140e25bc013805b005a004c0208ad7014e40ca020c0011536295400e80270522190432a828715e6271c0e2906703fa06840cc84970afa05642f88b10805b003c0138a550522190432a828715e6271c016853d0362419a007ca0714aa0a1c57982910c8216e44e380011536009c02d896f001e00b48158b01022e039459480411612419c0fe817b03420664106908505de1bd424b879d0afa01ea020c103057a16e432a83510a2602a401982a505320a6c761403580ea003a015c20d1f96059200ec01d0411007e2d48c4b1e6900060ea8001013a03f418188a4800303f400681d5013a016c00087fe80130024013401b802619a200bc07113d20dfc49340158a06003a005c0170006002c85f8bab062a01f400584390bd2020403b82d507d60fda005c00300fa10e42f4800b15ee005c31480350662006c00a804105aa15a406784910056007c0ae82e905ca07842e681cf1f6a015c12381cb0112013a015c02b02ba007a020c07702d600ac0ae800c802b3f2c00a916901c1006e2f48629002e01f421c800b006a2bdc1068493002a16ac2b7801a806b0cac04180550412007e632803a803702cc06a887312f6003437c815c801718a42cf859300160274040801b237e3f4c00f401b80fa002c5d5901f010242fc00b8629062a15dc03b818f05aa0ca408e400b8b26167c03e8439002e002c01a805502ea0ca416a818f0966006a005c5e90c52005c03e84390b3e164c03f820d010a078403787d502ba00ec0b4809311b6036c04b818f012a002c3ea803b02d217a4049800300de1954209857d00821a8c094812701ce07a406c80d702a61e1204bc655002e104c2be87350b621754351800b024e039c02080d91d6e07340364085810a21e203fc26104d2163c03f820b0cc20b84042c5771fa501fe134814300ae0784042407d80fa168421e407d993201fc03e820880ff17a403f8af707ae119464c801702f202160ae800a80ff01fc2ce843c80ff005c314843d0b2205642bb816080fb020400f4009801202d203dc009035101e6004813080ef0024078407580120a7a038c009021501be00481e480d70024060406980121f32032c0091215016e00481dc80b30024471405580121782029c009080d01360048a088097002457a404780122c0a021c00915b100e60048b0a806300244b8402f80122722013c0091649008e0048b2c8043002458f40178042005c011809d00061ffc00381ab01960104442402380120e1400b9067004200bc16a820d040a43fc439805d0ae500860048385004217a41e68001086d0086249802f0ad2214c1949194802f18a425a80170b42063c00488d50709005e01782d5015a005a00fc01f0411005e01782d504fa002401786290bd20e141ac80390fda13ec00b80570046083200bc009070a0d6401786290bd20b542b484b515ee005c01c80310fda42e457f90ff02021ffc010830f009a009a018c03110e500e62f488150fda18a425a82d50afa1b9410281bb04fa3f1406581de806309fc128402f80120d6c1c2401789221b3c067801700f5009e00481bb000615f41c2835901c204cc1e684af0c6e096c25b4013801e004c1848059005e11fc013830305e60c2c64d800d19822ffc01c809b025500be184806501d5009e7e5804b01d500660138019008600bc2d085bd02ee18b43038030803b0074102402f8012009c00b8045015a212402381dd005e0f348ee88ed016100be00e8027029a0a4c02380530c5a18042de8227040a0634430802f092d014e3168603224e007458740458c0a26b2013c14b003b007402d80010012042c4ef893714aa18bc51a401d8012011400e802700a6059c5cd8069001a178402a836480d300240228b9b070a23b402ac1af02a9014e0048053004e053402d80d5008a2e6c4764053804e43fc02d8011008a08045cd801d00aa014a02dc027003a080411281390b79014e0a6816700a610cc0d7818880a703540298591030501560228b9b06c2016400485e10015014e40e84f910a500fe00488ec804f00fc02c802702c60804148905701aa00240228b9b0132014c19780330015014e00488ed1bdd00fe02c8e2f007e003c02c802702c60804022808517360b240048413070a10fc0248fcd228e238c281897523522b72024c0091652140c592403f808a2e6c006800f00b21ea2016c0090b29009e02c8027003a080401688bf00223f3401983f100b6047a016c009040200447e68067005a0072019c009070900b60b78221073e016c8fb8194804f01640d38e49001e009c30e800114b5009e02c8e2e804b002444a8140803b009c01284930402011404c8b9b003a0534016816302e500b60138025008a0044852852f237100760048fcb088600740bf815e804f01145cd8027017a0094249820105920024221843d0c520e1487f841101fe43cc2b6815502ad009e05e87c4804b00241008025004e20c412480850b1a18544c28b4b018a029c53b90570421009e4188fcb118600942218ab0804b20c410080270066058c012800911860114042803f1f96110c1d7886501ba00b429e8048806b3f2c005403382c6)) (q (ReplayFast.packedGroup 6 0x234002800305062972006c0710a0625140798809126624ec815800f0022131a003c0030036006400380011459001e029885f00e2001c49387d501920032003c001018e053403480071266097c00e8a26802f27a400b815b13c1006e038854713360dfc00d898d00022644815899702422684001801985ba017400c88308037003c00d899b00e2151c317898c803b10a407380be801b141c006400586fe109c002400f801e006e145800280270dec047842f244e1d4c38f8503069d003e5208003001e004c10889dd00e2196449a837f003a291c00c80450b4228fc09d85bd0c5a00ec2f6801b08010076009821107ea02344ee893500e20dfc2178283146e00144c94013932624d4038837f0cb22774214801101ce04ec05f400f80022872005c2830005002600a80708007003c00986410006002c4b487db0fae002402d8921020a0fc44b540138042003e00780130012000c00e81ad1f2a007c36e4013804a004c02d800315ba053432089b31b7a28d43aa82870f422b3401180b9082606fa012c009002600940088014804b009490b401f8eb2007c22940258c26004c143802500ca00d2012c05b000636f43ab8787004a10ac01140258cbe0022011c0130016002402d8003000a2b32009c013003f104c1ce859b0385004e007902b0026007c4ca8a5b1496213c42880030012114c3a986a1004a277c04587f90562038c0144013803e002c527800f003e0064009902b041a00747cf81c5004610242de8c99007e2b1a011c15900a2074200fc2870027003c005801315da007c57c814d0526008c2de8227031606640d08f3f05de125a011c59d0b22134a00fc0030012114c00988a30ea61e543508751041e003c32c805b003e19048158ae90bea13fc4fe80270f66189c25385b50b661ef200fc01305222922009c013003e296c0a68292803f004c4ef8013001e40ac0018009041e002c02d8a4b08a61d4c3ca86a10ea21bf432c85f50f66189c3fc84a705420ac465c8fa7011603448e1823b0da61b4434b878101da1624002c00523a5004e001800908a61d4c3ca86a10eaa1bdc3a8800b003e004c011805b000616e48e988010012016c00585cf0fd2003c81588fd0316083c0018903004e1f9c0a38199034207140ac8073092d009e37e86590f6617d4150862704ee0ac425384ff1f4e15840a74013803e000c00484530ea2002c009802380461902009c2bd00b6000c2dc91d30025007e005801f00470fd412c401f82f60af4001800908a61d44107800b00b619042dc80050027003c833902b0016000c0048659137a18244df851304ee098c4e685ff044e28e44e240058b720af422987530f2a1d543d086f70d321d4432c91e91632487405c8c7f0ac2034403184bf22de1b2436386970f0219b4077858b047e0014313400f8012016c0008003129e003c22987510e46268c009864100be008c54791d302f6007c1078d1920ce469c549401f8012016c00089a3001e000c0118a8f243a040c4a7801f00c2114c3ae886b10de002c54581a5006e044a011c001050e287a00fc0010026287c02d82871135004e0008012801f000400780028027002c1fa8a94801f10b43ea400b8016277c90b80030016004c004892908a61d543d0800f13f6016c4ef828713fa240c21380b902f628342be85bd044d004e2128002801f002c001800f0826105400986310c0a2812009c00f075a10c2007c00b00021f54004805b000637943a886d9001624a40078f948017002c320814d0026000c004862f003e000c214800900b637943a986a1075a25d44b287d10ff1007e0058641003e00861488936803f0a5400184290016004c004851500b637943ab87870d1a1d4436c8659045a3e54074821b20c6152c7d684a108fe0952009c00308520eb400480f7003e110c009811915ba140c6bd401f8016021a009c013075a000c004805b085237943a9871f0d420004221808f003e2a844e6902b14b2045c583401f811e140c790834d01be006e18b803e8027002c32080090002253c0a6902b12ea140c120400f835a0072005c013001e000c004805b085237943aa873f075a007c00d83ad087a1814418857d001610441c380cd0771006e001805b003618c400e88310c0a32642be802b045600f4528401b813a032c00d401f850e002402d80031376258c04782148027000c2e78429075a00242218013075a000c221800f08522be41438a5b0b9e0eb400480138a06007a007c00f0006016c2138975011e03ec4e6400f8006002402d84291bca1d543d080b90afa0eb4418400980b60024001800100de003c320865700e200bc6de8751004205ec02680310026010c815828720ce011c02580390576045c08180f88027004c0184021a3a600b2009c0a7011e08da007c29100e1002603882910c820004037800f00620024009802700f1004e001800f0046004c038802f0062002402680bb201200842c782390df600b6143804a802700b43208013005d00b614880668027000c6de87550eba1a640168013009900b6000806f001e01e402c8027a0560a1c008400f800600c40a68641005e013432b8dbd0eaa1d5c3ae86990d1a003c009903b022204fc09380c2802700c405b8071050e012c7b48125052d003e026802f029a1904018800300d6003c05d9009008a0082007c14d0c82) (ReplayFast.packedGroup 2 0x1828b001600040338071002a0012000c003003602340008016800b001c0024001800e0004002c003129601c4541837f00360a34046815b0506298a000c05300e200340008005002628b2002c0710ca2140c00d8053001a1a3c00780e501920024815806714ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26590 : (runProg 6 (evenMask 217) (s26590,get4 s26590 0) p26590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h34 h38 h78 h88 h94 h96 h100 h102 h108 h118 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R (R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96) u128 128)
  have u76 := (R u108 (R u92 (R u80 Z610 80) 92) 108)
  have u77 := (R u80 (R u79 Z742 79) 80)
  have u75 := (R u80 (R u79 Z743 79) 80)
  have u71 := (R u80 (R u79 Z744 79) 80)
  have u111 := (R u80 (R u79 Z746 79) 80)
  have u16 := (R u80 Z758 80)
  have u72 := (R u96 (R u80 (R u79 Z792 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z794 79) 80) 96)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s26590 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4067 u26 26) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,(R (R Z5107 u26 26) u78 78),Z1108,Z1108⟩,⟨Z2319,(R Z6720 u94 94),Z2319,Z2319⟩,⟨(R u127 Z3151 127),(R Z7445 u34 34),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4302,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1393 u75 75) u95 95),(R (R Z5308 u20 20) u112 112),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R u49 Z2543 49),(R Z6883 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,(R Z7594 u34 34),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z517 15),(R Z4680 u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5528 u26 26) u112 112),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u38 Z2765 38),Z7019,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3596,(R Z7765 u34 34),Z3596,Z3596⟩⟩,⟨⟨(R Z938 u20 20),(R Z4880 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2055 u36 36),Z6099,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2968,(R Z7172 u118 118),Z2968,Z2968⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4133 u26 26) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1176 u71 71) u88 88) u95 95),(R Z5195 u20 20),(R (R (R Z1176 u71 71) u88 88) u95 95),(R (R (R Z1176 u71 71) u88 88) u95 95)⟩,⟨(R u38 Z2357 38),Z6744,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3197,(R Z7488 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4368,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1470,(R Z5339 u26 26),Z1470,Z1470⟩,⟨(R u49 Z2598 49),Z6908,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,(R Z7628 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z643,(R (R (R Z4737 u26 26) u72 72) u76 76),Z643,Z643⟩,⟨Z1886,(R Z5579 u26 26),Z1886,Z1886⟩,⟨(R u127 Z2840 127),(R Z7071 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3675,(R Z7828 u118 118),Z3675,Z3675⟩⟩,⟨⟨(R u92 Z1005 92),(R (R Z4936 u20 20) u76 76),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2121,(R Z6387 u88 88),Z2121,Z2121⟩,⟨Z3010,(R (R Z7238 u34 34) u94 94),Z3010,Z3010⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4188 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1262,(R (R Z5218 u20 20) u112 112),Z1262,Z1262⟩,⟨(R (R Z2399 u78 78) u102 102),(R (R Z6804 u88 88) u118 118),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u63 Z3241 63),(R (R Z7525 u34 34) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z372,(R Z4418 u26 26),Z372,Z372⟩,⟨Z1659,(R Z5412 u112 112),Z1659,Z1659⟩,⟨(R Z2668 u36 36),(R Z6950 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3498,(R Z7715 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4778 u20 20) u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1938 38),(R Z5834 u112 112),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2875,Z7099,Z2875,Z2875⟩,Z3716⟩,⟨⟨Z1051,(R (R Z4972 u26 26) u76 76),Z1051,Z1051⟩,⟨(R u108 Z2165 108),(R Z6557 u34 34),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3049 127),(R Z7290 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z3902 u78 78)⟩⟩,⟨⟨⟨Z146,(R Z4244 u20 20),Z146,Z146⟩,⟨Z1324,(R Z5245 u20 20),Z1324,Z1324⟩,⟨(R u49 Z2524 49),(R Z6840 u34 34),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R Z7551 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z459,Z4624,Z459,Z459⟩,⟨(R Z1789 u36 36),(R Z5450 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2701 49),(R Z6992 u34 34),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3546,(R Z7742 u34 34),Z3546,Z3546⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z4809 u72 72) u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2024 u111 111),(R Z5991 u34 34),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u49 Z2921 49),(R Z7131 u34 34),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3767⟩,⟨⟨Z1082,(R (R Z5060 u20 20) u78 78),Z1082,Z1082⟩,⟨Z2203,(R Z6645 u118 118),Z2203,Z2203⟩,⟨(R u92 Z3101 92),Z7379,(R u92 Z3101 92),(R u92 Z3101 92)⟩,(R Z4001 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4092 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R Z5112 u26 26) u78 78),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R Z2342 u111 111),Z6724,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3162 127),(R Z7450 u34 34),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4314 u26 26),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R Z5312 u20 20),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R u49 Z2550 49),(R Z6890 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3392,Z7598,Z3392,Z3392⟩⟩,⟨⟨Z567,Z4700,Z567,Z567⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5562 u26 26) u112 112),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u38 Z2773 38),Z7031,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3603,Z7778,Z3603,Z3603⟩⟩,⟨⟨Z949,(R (R Z4900 u72 72) u112 112),Z949,Z949⟩,⟨Z2084,(R Z6163 u118 118),Z2084,Z2084⟩,⟨(R Z2989 u26 26),(R Z7191 u94 94),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4140 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1185,(R Z5202 u20 20),Z1185,Z1185⟩,⟨Z2361,Z6761,Z2361,Z2361⟩,⟨Z3209,(R Z7498 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z309 15),(R Z4376 u26 26),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R Z1496 u77 77) u94 94) u95 95),Z5351,(R (R (R Z1496 u77 77) u94 94) u95 95),(R (R (R Z1496 u77 77) u94 94) u95 95)⟩,⟨(R u113 Z2622 113),Z6916,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3458,(R (R Z7688 u34 34) u94 94),Z3458,Z3458⟩⟩,⟨⟨Z689,(R (R (R Z4754 u26 26) u72 72) u78 78),Z689,Z689⟩,⟨Z1911,(R (R Z5583 u26 26) u112 112),Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z7079,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3684,(R Z7832 u118 118),Z3684,Z3684⟩⟩,⟨⟨(R u92 Z1016 92),(R Z4946 u76 76),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2134,(R Z6411 u34 34),Z2134,Z2134⟩,⟨Z3014,(R (R Z7246 u94 94) u118 118),Z3014,Z3014⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4192 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1274,(R (R Z5222 u20 20) u26 26),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6811,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7530 u34 34) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z379 u16 16),Z4444,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5416,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6956 u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3505,(R (R Z7728 u94 94) u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4782 u20 20) u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 (R Z1946 u34 34) 38),(R Z5848 u112 112),(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨Z2883,Z7104,Z2883,Z2883⟩,Z3724⟩,⟨⟨Z1058,(R (R Z4976 u26 26) u76 76),Z1058,Z1058⟩,⟨Z2169,(R Z6567 u34 34),Z2169,Z2169⟩,⟨(R u127 Z3062 127),(R Z7313 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z3980 u72 72) u78 78)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4254,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1334,(R Z5256 u20 20),Z1334,Z1334⟩,⟨(R u113 Z2528 113),(R Z6845 u34 34),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,(R Z7563 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z480 u26 26),Z4640,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u100 Z1798 100),(R Z5509 u26 26),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2713 49),(R Z6997 u34 34),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3553,(R Z7747 u34 34),Z3553,Z3553⟩⟩,⟨⟨Z905,(R (R Z4819 u26 26) u72 72),Z905,Z905⟩,⟨(R (R Z2029 u71 71) u111 111),(R Z6023 u118 118),(R (R Z2029 u71 71) u111 111),(R (R Z2029 u71 71) u111 111)⟩,⟨(R u113 Z2940 113),(R Z7136 u34 34),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3774⟩,⟨⟨Z1086,(R (R (R Z5069 u20 20) u78 78) u112 112),Z1086,Z1086⟩,⟨(R u108 Z2218 108),Z6663,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 (R u92 Z3113 92) 108),(R (R Z7401 u34 34) u88 88),(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩,(R Z4020 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4108 u76 76) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1130,(R (R Z5174 u78 78) u112 112),Z1130,Z1130⟩,⟨(R (R Z2347 u77 77) u111 111),(R Z6729 u118 118),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨(R u127 Z3166 127),Z7470,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u38 Z263 38),Z4324,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R Z5328 u26 26),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨(R u113 Z2575 113),Z6894,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3412,Z7609,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4712 u112 112),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u100 Z1863 100),(R (R Z5568 u26 26) u112 112),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u63 Z2811 63),Z7035,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3642,(R Z7792 u118 118),Z3642,Z3642⟩⟩,⟨⟨Z965,(R (R Z4921 u20 20) u76 76),Z965,Z965⟩,⟨Z2104,Z6199,Z2104,Z2104⟩,⟨Z2997,(R (R Z7205 u34 34) u88 88),Z2997,Z2997⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4164 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5206 u20 20),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u38 Z2365 38),(R Z6783 u34 34),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R (R (R Z3227 u94 94) u118 118) u128 128),(R (R Z7515 u88 88) u94 94),(R (R (R Z3227 u94 94) u118 118) u128 128),(R (R (R Z3227 u94 94) u118 118) u128 128)⟩⟩,⟨⟨Z354,(R (R Z4408 u26 26) u112 112),Z354,Z354⟩,⟨Z1510,Z5394,Z1510,Z1510⟩,⟨(R u113 Z2633 113),(R Z6932 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,(R (R Z7694 u34 34) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4767 u72 72) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1920 u102 102),(R Z5628 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,(R Z7086 u88 88),Z2859,Z2859⟩,⟨Z3691,(R Z7849 u118 118),Z3691,Z3691⟩⟩,⟨⟨Z1032,(R Z4950 u76 76),Z1032,Z1032⟩,⟨Z2143,(R Z6511 u94 94),Z2143,Z2143⟩,⟨Z3018,(R Z7254 u34 34),Z3018,Z3018⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4199 u20 20) u26 26),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1285,(R (R Z5229 u20 20) u26 26),Z1285,Z1285⟩,⟨(R (R Z2477 u16 16) u44 44),(R Z6816 u118 118),(R (R Z2477 u16 16) u44 44),(R (R Z2477 u16 16) u44 44)⟩,⟨(R u63 Z3266 63),(R Z7539 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4460,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u100 Z1752 100),(R Z5423 u26 26),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u100 Z2685 100),Z6964,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3522,(R Z7733 u34 34),Z3522,Z3522⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4786 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R Z5858 u112 112),Z1977,Z1977⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),(R Z7120 u94 94),(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩,Z3758⟩,⟨⟨Z1074,(R (R Z5032 u76 76) u112 112),Z1074,Z1074⟩,⟨(R u108 Z2176 108),Z6591,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3073,(R Z7344 u94 94),Z3073,Z3073⟩,(R (R Z3984 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4260 u26 26),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1356,(R Z5291 u20 20),Z1356,Z1356⟩,⟨(R u113 Z2533 113),Z6866,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3331,(R Z7581 u94 94),Z3331,Z3331⟩⟩,⟨⟨(R Z485 u26 26),Z4656,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u100 Z1845 100),(R Z5516 u26 26),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2739 113),Z7002,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,(R (R Z7752 u34 34) u118 118),Z3560,Z3560⟩⟩,⟨⟨Z911,(R (R Z4823 u26 26) u72 72),Z911,Z911⟩,⟨(R u38 Z2034 38),Z6035,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2952 113),Z7154,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3797⟩,⟨⟨Z1090,(R (R Z5074 u26 26) u78 78),Z1090,Z1090⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6695 u118 118),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u63 Z3126 63),(R (R Z7409 u88 88) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R Z4034 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4123 u20 20) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1153,(R Z5186 u78 78),Z1153,Z1153⟩,⟨Z2351,Z6735,Z2351,Z2351⟩,⟨Z3190,(R Z7477 u118 118),Z3190,Z3190⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4352,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1453,(R Z5335 u26 26),Z1453,Z1453⟩,⟨Z2594,Z6902,Z2594,Z2594⟩,⟨Z3434,Z7617,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z622 15),Z4728,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1873 38),(R (R Z5573 u26 26) u112 112),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2821 63),Z7050,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3651,(R Z7817 u118 118),Z3651,Z3651⟩⟩,⟨⟨(R u92 Z998 92),(R (R Z4930 u20 20) u76 76),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2109,(R Z6227 u118 118),Z2109,Z2109⟩,⟨Z3004,Z7219,Z3004,Z3004⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4176 u78 78) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1235,(R Z5210 u20 20),Z1235,Z1235⟩,⟨Z2380,(R Z6791 u118 118),Z2380,Z2380⟩,⟨(R u63 Z3235 63),(R (R Z7521 u88 88) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z360,(R Z4413 u26 26),Z360,Z360⟩,⟨(R (R Z1526 u26 26) u32 32),(R Z5404 u112 112),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨Z2645,(R Z6944 u118 118),Z2645,Z2645⟩,⟨Z3491,(R Z7701 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4771 u20 20) u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1928 38),(R Z5824 u112 112),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2870,(R (R Z7093 u88 88) u118 118),Z2870,Z2870⟩,Z3704⟩,⟨⟨Z1045,(R (R Z4962 u76 76) u112 112),Z1045,Z1045⟩,⟨(R Z2159 u44 44),(R Z6539 u34 34),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3025 63),(R Z7276 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4224 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1317 92),(R (R Z5233 u20 20) u26 26),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u49 Z2510 49),(R Z6835 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),(R Z7546 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4496,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1783,(R Z5428 u26 26),Z1783,Z1783⟩,⟨Z2691,(R Z6985 u94 94),Z2691,Z2691⟩,⟨Z3536,(R Z7738 u34 34),Z3536,Z3536⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z4796 u72 72),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2004,(R Z5870 u112 112),Z2004,Z2004⟩,⟨Z2912,(R (R Z7126 u94 94) u118 118),Z2912,Z2912⟩,Z3762⟩,⟨⟨Z1078,(R (R Z5051 u76 76) u112 112),Z1078,Z1078⟩,⟨Z2180,Z6627,Z2180,Z2180⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z7360 u34 34) u118 118),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R (R Z3994 u26 26) u72 72)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4288,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u92 Z1369 92),(R Z5300 u20 20),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2539 113),(R Z6879 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3352,(R Z7589 u34 34),Z3352,Z3352⟩⟩,⟨⟨(R Z509 u76 76),Z4668,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5520 u26 26),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R Z2750 u118 118),Z7013,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3578,(R (R Z7757 u34 34) u118 118),Z3578,Z3578⟩⟩,⟨⟨Z915,(R Z4832 u72 72),Z915,Z915⟩,⟨(R u38 Z2044 38),Z6075,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2958 113),Z7167,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3811⟩,⟨⟨Z1094,(R Z5087 u78 78),Z1094,Z1094⟩,⟨Z2295,(R Z6711 u118 118),Z2295,Z2295⟩,⟨(R u63 Z3137 63),(R Z7437 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4048 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4068 u26 26) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5108 u26 26) u78 78),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2326,(R Z6721 u34 34),Z2326,Z2326⟩,⟨(R u127 Z3152 127),(R Z7446 u34 34),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4304,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 (R u92 Z1421 92) 96),(R (R Z5309 u20 20) u112 112),(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨(R u49 Z2545 49),Z6886,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3372,(R (R Z7595 u34 34) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z518 15),Z4684,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5529 u26 26),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u38 Z2767 38),(R Z7020 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3598,(R (R Z7766 u34 34) u118 118),Z3598,Z3598⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4885 u72 72) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z2062 100),(R Z6131 u34 34),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2976,(R Z7177 u94 94),Z2976,Z2976⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4134 u26 26) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5196 u20 20),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2358,(R Z6746 u118 118),Z2358,Z2358⟩,⟨Z3198,(R (R Z7491 u34 34) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z302 15),(R Z4371 u26 26),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1471,(R Z5348 u112 112),Z1471,Z1471⟩,⟨(R u49 Z2609 49),Z6910,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3454,(R Z7630 u118 118),Z3454,Z3454⟩⟩,⟨⟨Z676,(R (R Z4738 u72 72) u76 76),Z676,Z676⟩,⟨Z1887,(R Z5580 u26 26),Z1887,Z1887⟩,⟨(R u127 Z2841 127),(R Z7072 u34 34),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3680,Z7829,Z3680,Z3680⟩⟩,⟨⟨(R u92 Z1010 92),(R (R Z4938 u26 26) u76 76),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2130,(R (R Z6393 u88 88) u118 118),Z2130,Z2130⟩,⟨Z3011,(R Z7239 u94 94),Z3011,Z3011⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4189 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1267,(R Z5219 u20 20),Z1267,Z1267⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R Z6805 u88 88),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨(R u63 Z3242 63),(R (R Z7527 u34 34) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4420 u26 26),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5413 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6951 u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3500,(R (R Z7716 u94 94) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4779 u20 20) u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u38 Z1939 38),(R Z5839 u112 112),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2877,Z7100,Z2877,Z2877⟩,Z3719⟩,⟨⟨Z1052,(R (R Z4973 u26 26) u76 76),Z1052,Z1052⟩,⟨(R u108 Z2166 108),(R Z6559 u34 34),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3050 127),Z7291,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z3918 u26 26)⟩⟩,⟨⟨⟨Z152,(R Z4246 u20 20),Z152,Z152⟩,⟨(R u92 Z1328 92),(R Z5246 u20 20),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u113 Z2525 113),(R Z6841 u34 34),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3321,(R (R Z7555 u88 88) u118 118),Z3321,Z3321⟩⟩,⟨⟨Z460,Z4628,Z460,Z460⟩,⟨Z1791,(R Z5484 u112 112),Z1791,Z1791⟩,⟨(R u49 Z2705 49),(R Z6993 u34 34),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3547,(R Z7744 u34 34),Z3547,Z3547⟩⟩,⟨⟨Z901,(R (R Z4813 u26 26) u72 72),Z901,Z901⟩,⟨(R (R Z2025 u71 71) u111 111),Z5995,(R (R Z2025 u71 71) u111 111),(R (R Z2025 u71 71) u111 111)⟩,⟨(R u49 Z2926 49),(R Z7133 u34 34),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3769⟩,⟨⟨Z1083,(R (R Z5061 u20 20) u78 78),Z1083,Z1083⟩,⟨(R Z2212 u44 44),(R Z6647 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3105 108),Z7380,(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4098 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5113 u26 26) u78 78),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2343 u77 77) u111 111),Z6725,(R (R Z2343 u77 77) u111 111),(R (R Z2343 u77 77) u111 111)⟩,⟨(R u127 Z3163 127),(R (R Z7451 u34 34) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z258,(R Z4315 u26 26),Z258,Z258⟩,⟨(R u96 (R u92 Z1431 92) 96),(R Z5313 u26 26),(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨(R u113 Z2569 113),(R Z6891 u34 34),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3394,Z7601,Z3394,Z3394⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4704,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5563 u26 26),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2775,(R Z7032 u118 118),Z2775,Z2775⟩,⟨Z3604,Z7779,Z3604,Z3604⟩⟩,⟨⟨Z950,(R Z4902 u72 72),Z950,Z950⟩,⟨Z2087,Z6167,Z2087,Z2087⟩,⟨(R Z2990 u26 26),Z7199,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4142 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1186,(R Z5203 u20 20),Z1186,Z1186⟩,⟨(R u38 Z2362 38),(R Z6762 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R (R Z3224 u118 118) u128 128),(R (R Z7499 u88 88) u118 118),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4392 u26 26),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R (R Z1497 u77 77) u94 94) u95 95),(R Z5359 u112 112),(R (R (R Z1497 u77 77) u94 94) u95 95),(R (R (R Z1497 u77 77) u94 94) u95 95)⟩,⟨(R u113 Z2623 113),(R Z6922 u34 34),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,(R (R Z7689 u34 34) u94 94),Z3460,Z3460⟩⟩,⟨⟨Z690,(R (R Z4761 u72 72) u78 78),Z690,Z690⟩,⟨Z1912,(R Z5584 u26 26),Z1912,Z1912⟩,⟨(R u127 Z2850 127),(R Z7082 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3686,Z7837,Z3686,Z3686⟩⟩,⟨⟨(R Z1019 u88 88),(R Z4947 u76 76),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2135,(R (R Z6495 u34 34) u94 94),Z2135,Z2135⟩,⟨Z3015,(R Z7249 u34 34),Z3015,Z3015⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4194 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1280,(R (R Z5223 u20 20) u26 26),Z1280,Z1280⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6812,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7532 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z406,Z4448,Z406,Z406⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5417,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2678,(R (R Z6957 u88 88) u118 118),Z2678,Z2678⟩,⟨Z3517,(R (R Z7730 u94 94) u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4783 u20 20) u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 (R Z1947 u34 34) 38),(R Z5849 u112 112),(R u38 (R Z1947 u34 34) 38),(R u38 (R Z1947 u34 34) 38)⟩,⟨Z2884,Z7106,Z2884,Z2884⟩,Z3733⟩,⟨⟨Z1070,(R (R Z4977 u26 26) u76 76),Z1070,Z1070⟩,⟨(R u108 Z2173 108),Z6571,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3063 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z3981 u20 20) u72 72)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4257 u26 26),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1339 u94 94),(R (R Z5288 u20 20) u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2530 113),(R (R Z6846 u34 34) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,(R (R Z7564 u88 88) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R Z482 u26 26),Z4644,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u100 Z1799 100),(R Z5513 u26 26),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2717 49),(R Z6998 u34 34),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3555,(R Z7748 u34 34),Z3555,Z3555⟩⟩,⟨⟨Z906,(R (R Z4820 u26 26) u72 72),Z906,Z906⟩,⟨Z2030,Z6025,Z2030,Z2030⟩,⟨(R u113 Z2943 113),Z7141,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3793⟩,⟨⟨Z1087,(R (R Z5070 u20 20) u78 78),Z1087,Z1087⟩,⟨(R u108 Z2223 108),(R Z6667 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 (R u92 Z3117 92) 108),(R Z7402 u88 88),(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩,(R Z4024 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4112 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1132,(R Z5177 u78 78),Z1132,Z1132⟩,⟨Z2348,Z6730,Z2348,Z2348⟩,⟨Z3177,Z7471,Z3177,Z3177⟩⟩,⟨⟨(R u38 Z267 38),Z4340,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u92 (R Z1444 u76 76) 92),(R Z5332 u26 26),(R u92 (R Z1444 u76 76) 92),(R u92 (R Z1444 u76 76) 92)⟩,⟨(R u113 Z2576 113),Z6897,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3413,Z7612,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z619 15),(R Z4716 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5569 u26 26),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u63 Z2814 63),(R Z7036 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3644,Z7799,Z3644,Z3644⟩⟩,⟨⟨Z966,(R (R Z4922 u20 20) u76 76),Z966,Z966⟩,⟨Z2105,Z6207,Z2105,Z2105⟩,⟨Z2998,(R Z7208 u88 88),Z2998,Z2998⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4168 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5207 u20 20),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u38 Z2366 38),Z6786,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R (R (R Z3229 u94 94) u118 118) u128 128),(R (R Z7518 u88 88) u94 94),(R (R (R Z3229 u94 94) u118 118) u128 128),(R (R (R Z3229 u94 94) u118 118) u128 128)⟩⟩,⟨⟨Z356,(R Z4409 u26 26),Z356,Z356⟩,⟨Z1520,Z5395,Z1520,Z1520⟩,⟨(R u113 Z2634 113),(R Z6935 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,(R (R (R Z7695 u34 34) u94 94) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4768 u20 20) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1922 u102 102),(R Z5634 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,(R Z7088 u88 88),Z2860,Z2860⟩,⟨Z3697,Z7850,Z3697,Z3697⟩⟩,⟨⟨Z1037,(R (R Z4952 u26 26) u76 76),Z1037,Z1037⟩,⟨Z2146,(R Z6519 u94 94),Z2146,Z2146⟩,⟨(R u63 Z3019 63),(R (R Z7255 u34 34) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4200 u20 20) u26 26),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1286,(R (R Z5230 u20 20) u26 26),Z1286,Z1286⟩,⟨(R Z2478 u16 16),Z6817,(R Z2478 u16 16),(R Z2478 u16 16)⟩,⟨(R u63 Z3267 63),(R Z7542 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4468,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1763 u102 102),(R Z5424 u26 26),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2686,Z6968,Z2686,Z2686⟩,⟨Z3524,(R Z7734 u34 34),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4791 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1984,(R Z5859 u112 112),Z1984,Z1984⟩,⟨(R (R (R Z2909 u88 88) u118 118) u128 128),(R Z7121 u94 94),(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R (R Z2909 u88 88) u118 118) u128 128)⟩,Z3759⟩,⟨⟨Z1075,(R (R Z5038 u76 76) u112 112),Z1075,Z1075⟩,⟨(R u108 Z2177 108),(R Z6595 u118 118),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3082,(R Z7354 u34 34),Z3082,Z3082⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4264,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1362 u28 28),(R Z5295 u20 20),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u113 Z2534 113),(R Z6867 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3335,(R Z7584 u94 94),Z3335,Z3335⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4658 u112 112),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5517 u26 26) u112 112),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2743 113),Z7005,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,(R Z7753 u34 34),Z3561,Z3561⟩⟩,⟨⟨Z912,(R (R Z4824 u26 26) u72 72),Z912,Z912⟩,⟨Z2038,(R Z6061 u34 34),Z2038,Z2038⟩,⟨(R u113 Z2953 113),Z7155,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3799⟩,⟨⟨Z1091,(R (R Z5084 u78 78) u112 112),Z1091,Z1091⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6699,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3127 63),(R Z7413 u34 34),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4036 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4124 u20 20) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,(R (R Z5189 u78 78) u112 112),Z1154,Z1154⟩,⟨Z2352,(R Z6737 u94 94),Z2352,Z2352⟩,⟨Z3194,Z7483,Z3194,Z3194⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4356 u112 112),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1454,(R (R Z5336 u26 26) u112 112),Z1454,Z1454⟩,⟨(R u49 Z2595 49),(R Z6903 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3437,Z7620,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z630 15),Z4732,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u38 Z1874 38),(R Z5576 u26 26),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2826 63),(R Z7051 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3661,Z7820,Z3661,Z3661⟩⟩,⟨⟨Z999,(R (R (R Z4933 u20 20) u76 76) u112 112),Z999,Z999⟩,⟨Z2110,Z6231,Z2110,Z2110⟩,⟨Z3006,Z7220,Z3006,Z3006⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4180 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1248,(R Z5214 u20 20),Z1248,Z1248⟩,⟨(R (R Z2395 u102 102) u112 112),Z6792,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3236 63),(R (R Z7522 u34 34) u88 88),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z365,(R Z4414 u26 26),Z365,Z365⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5405,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,(R Z6946 u88 88),Z2647,Z2647⟩,⟨Z3493,(R (R Z7703 u94 94) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4772 u20 20) u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1932 38),(R Z5828 u112 112),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2871,(R Z7094 u88 88),Z2871,Z2871⟩,Z3706⟩,⟨⟨Z1046,(R (R Z4966 u26 26) u76 76),Z1046,Z1046⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z6543 u34 34),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u63 Z3036 63),Z7277,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4232 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1318 92),(R (R Z5234 u20 20) u26 26),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R u49 Z2514 49),(R Z6836 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z7548 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z441 65),(R Z4500 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1786 u36 36),(R Z5429 u26 26),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2692 100),(R Z6988 u94 94),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3540,(R (R Z7739 u34 34) u118 118),Z3540,Z3540⟩⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R Z4797 u72 72),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2006,Z5955,Z2006,Z2006⟩,⟨(R u49 Z2914 49),(R Z7128 u34 34),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3763⟩,⟨⟨Z1079,(R (R Z5057 u20 20) u78 78),Z1079,Z1079⟩,⟨Z2182,Z6631,Z2182,Z2182⟩,⟨(R (R Z3096 u28 28) u44 44),Z7363,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R (R Z3995 u26 26) u72 72)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4296,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u92 Z1371 92),(R (R Z5303 u20 20) u112 112),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u113 Z2540 113),Z6880,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3353,(R Z7590 u34 34),Z3353,Z3353⟩⟩,⟨⟨(R Z510 u78 78),Z4672,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u100 Z1850 100),(R Z5524 u26 26),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2755,(R Z7014 u118 118),Z2755,Z2755⟩,⟨Z3579,(R Z7758 u34 34),Z3579,Z3579⟩⟩,⟨⟨Z917,(R Z4841 u72 72),Z917,Z917⟩,⟨(R u38 Z2045 38),Z6087,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2961,(R Z7168 u118 118),Z2961,Z2961⟩,Z3813⟩,⟨⟨Z1095,(R (R Z5088 u26 26) u78 78),Z1095,Z1095⟩,⟨Z2300,Z6713,Z2300,Z2300⟩,⟨(R u63 Z3138 63),(R Z7441 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R (R Z4052 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4072 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R Z5110 u26 26) u78 78),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2327,Z6722,Z2327,Z2327⟩,⟨(R u127 Z3153 127),(R Z7447 u34 34),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z247,Z4312,Z247,Z247⟩,⟨(R u92 Z1422 92),(R Z5310 u20 20),(R u92 Z1422 92),(R u92 Z1422 92)⟩,⟨(R u49 Z2546 49),(R Z6887 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,(R Z7596 u34 34),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z519 15),Z4692,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u100 Z1856 100),(R Z5530 u26 26),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2768,Z7021,Z2768,Z2768⟩,⟨Z3601,(R Z7767 u34 34),Z3601,Z3601⟩⟩,⟨⟨(R Z941 u20 20),(R Z4888 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),Z6143,(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨Z2977,(R Z7186 u118 118),Z2977,Z2977⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4135 u26 26) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1179 u71 71) u88 88) u95 95),(R Z5200 u20 20),(R (R (R Z1179 u71 71) u88 88) u95 95),(R (R (R Z1179 u71 71) u88 88) u95 95)⟩,⟨(R u38 Z2359 38),Z6747,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3200,(R Z7494 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z305 15),(R Z4372 u26 26),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R (R Z1494 u77 77) u94 94) u95 95),Z5349,(R (R (R Z1494 u77 77) u94 94) u95 95),(R (R (R Z1494 u77 77) u94 94) u95 95)⟩,⟨(R u49 Z2610 49),Z6914,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3455,Z7631,Z3455,Z3455⟩⟩,⟨⟨Z677,(R (R (R Z4747 u72 72) u76 76) u112 112),Z677,Z677⟩,⟨Z1891,(R (R Z5581 u26 26) u112 112),Z1891,Z1891⟩,⟨(R u127 Z2846 127),Z7074,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3682,(R Z7830 u118 118),Z3682,Z3682⟩⟩,⟨⟨(R u92 Z1011 92),(R Z4939 u76 76),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2131,(R (R Z6395 u88 88) u118 118),Z2131,Z2131⟩,⟨Z3012,(R Z7241 u94 94),Z3012,Z3012⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4190 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1268,(R Z5220 u20 20),Z1268,Z1268⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6807 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z7528 u34 34) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z377 u16 16),Z4424,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5414 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6952 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3501,(R Z7717 u94 94),Z3501,Z3501⟩⟩,⟨⟨(R (R u15 Z741 15) u16 16),(R (R (R Z4780 u20 20) u72 72) u112 112),(R (R u15 Z741 15) u16 16),(R (R u15 Z741 15) u16 16)⟩,⟨(R u38 Z1940 38),(R Z5843 u112 112),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2878,Z7101,Z2878,Z2878⟩,Z3721⟩,⟨⟨Z1053,(R (R Z4974 u26 26) u76 76),Z1053,Z1053⟩,⟨Z2167,(R (R Z6561 u34 34) u118 118),Z2167,Z2167⟩,⟨(R u127 Z3056 127),(R Z7292 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z3976 u72 72) u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4248 u20 20),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u92 Z1329 92),(R (R Z5254 u20 20) u112 112),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨(R u113 Z2526 113),(R Z6842 u34 34),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3322,(R Z7561 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z463,Z4632,Z463,Z463⟩,⟨(R u100 Z1796 100),(R Z5490 u112 112),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2706 49),(R Z6994 u34 34),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3550,(R Z7745 u34 34),Z3550,Z3550⟩⟩,⟨⟨Z902,(R (R Z4814 u26 26) u72 72),Z902,Z902⟩,⟨(R (R Z2027 u71 71) u111 111),Z6003,(R (R Z2027 u71 71) u111 111),(R (R Z2027 u71 71) u111 111)⟩,⟨(R u49 Z2930 49),(R Z7134 u34 34),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3771⟩,⟨⟨Z1084,(R (R Z5067 u20 20) u78 78),Z1084,Z1084⟩,⟨(R Z2214 u44 44),Z6651,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3111 108),(R Z7381 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩,(R Z4003 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4100 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R Z5114 u26 26) u78 78),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R (R Z2344 u77 77) u111 111),Z6727,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨(R u127 Z3164 127),(R Z7452 u34 34),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z261,(R Z4316 u26 26),Z261,Z261⟩,⟨(R u96 (R u92 Z1433 92) 96),Z5326,(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨(R u113 Z2570 113),Z6892,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3395,Z7604,Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4708,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5564 u26 26),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2806,Z7033,Z2806,Z2806⟩,⟨Z3613,(R Z7780 u118 118),Z3613,Z3613⟩⟩,⟨⟨Z961,(R (R (R Z4904 u20 20) u76 76) u78 78),Z961,Z961⟩,⟨Z2095,(R Z6179 u88 88),Z2095,Z2095⟩,⟨Z2992,(R Z7200 u118 118),Z2992,Z2992⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4144 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1192,(R (R Z5204 u20 20) u112 112),Z1192,Z1192⟩,⟨(R u38 Z2363 38),Z6763,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R (R (R Z3225 u94 94) u118 118) u128 128),(R Z7500 u88 88),(R (R (R Z3225 u94 94) u118 118) u128 128),(R (R (R Z3225 u94 94) u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4400 u26 26),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1508,Z5360,Z1508,Z1508⟩,⟨(R u113 Z2624 113),Z6929,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3463,(R (R Z7690 u34 34) u94 94),Z3463,Z3463⟩⟩,⟨⟨Z691,(R (R Z4765 u72 72) u78 78),Z691,Z691⟩,⟨(R Z1918 u102 102),(R Z5585 u26 26),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),(R (R Z7084 u88 88) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3688,(R Z7840 u118 118),Z3688,Z3688⟩⟩,⟨⟨Z1023,(R (R Z4948 u76 76) u112 112),Z1023,Z1023⟩,⟨Z2136,(R Z6503 u94 94),Z2136,Z2136⟩,⟨Z3016,(R Z7250 u34 34),Z3016,Z3016⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4196 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1282,(R (R Z5227 u20 20) u26 26),Z1282,Z1282⟩,⟨(R Z2475 u44 44),Z6814,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R Z7536 u88 88),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z4452,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5418 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2679 100),(R Z6958 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3519,(R Z7731 u94 94),Z3519,Z3519⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4784 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1948 38),(R Z5853 u112 112),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2891,(R (R Z7118 u34 34) u94 94),Z2891,Z2891⟩,Z3735⟩,⟨⟨Z1071,(R (R Z4978 u26 26) u76 76),Z1071,Z1071⟩,⟨(R u108 Z2174 108),Z6575,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3068,(R Z7322 u34 34),Z3068,Z3068⟩,(R (R Z3982 u20 20) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4258 u26 26),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1341,(R Z5289 u20 20),Z1341,Z1341⟩,⟨(R u113 Z2531 113),(R Z6847 u34 34),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,(R (R Z7566 u88 88) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R Z483 u26 26),Z4648,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1808,(R Z5514 u26 26),Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R (R Z6999 u34 34) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3557,(R Z7750 u34 34),Z3557,Z3557⟩⟩,⟨⟨Z907,(R (R Z4821 u26 26) u72 72),Z907,Z907⟩,⟨(R u38 Z2032 38),Z6027,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2946 113),Z7144,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3794⟩,⟨⟨Z1088,(R (R Z5071 u20 20) u78 78),Z1088,Z1088⟩,⟨Z2229,Z6671,Z2229,Z2229⟩,⟨Z3124,(R Z7404 u88 88),Z3124,Z3124⟩,(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4116 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1133,(R (R Z5179 u78 78) u112 112),Z1133,Z1133⟩,⟨Z2349,Z6733,Z2349,Z2349⟩,⟨Z3182,(R Z7472 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z268,Z4344,Z268,Z268⟩,⟨Z1447,(R Z5333 u26 26),Z1447,Z1447⟩,⟨(R u113 Z2577 113),Z6898,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3417,Z7614,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z620 15),(R Z4720 u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u100 Z1867 100),(R Z5570 u26 26),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u63 Z2815 63),(R Z7039 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3647,Z7800,Z3647,Z3647⟩⟩,⟨⟨Z967,(R (R (R Z4923 u20 20) u26 26) u76 76),Z967,Z967⟩,⟨Z2107,Z6223,Z2107,Z2107⟩,⟨Z3001,(R Z7212 u88 88),Z3001,Z3001⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4172 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1205 u20 20),(R (R Z5208 u20 20) u26 26),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2367,Z6789,Z2367,Z2367⟩,⟨(R u63 Z3232 63),(R (R Z7519 u88 88) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z357,(R Z4411 u26 26),Z357,Z357⟩,⟨(R (R Z1522 u26 26) u32 32),Z5400,(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨(R u113 Z2635 113),(R Z6936 u34 34),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3488,(R (R Z7696 u34 34) u94 94),Z3488,Z3488⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4769 u20 20) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1923,(R Z5694 u112 112),Z1923,Z1923⟩,⟨Z2862,(R Z7091 u88 88),Z2862,Z2862⟩,⟨Z3699,(R Z7851 u118 118),Z3699,Z3699⟩⟩,⟨⟨Z1039,(R Z4953 u76 76),Z1039,Z1039⟩,⟨Z2155,(R Z6535 u34 34),Z2155,Z2155⟩,⟨(R u63 Z3023 63),(R Z7270 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4204 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1287,(R (R (R Z5231 u20 20) u26 26) u112 112),Z1287,Z1287⟩,⟨(R (R Z2479 u16 16) u44 44),(R (R Z6829 u34 34) u94 94),(R (R Z2479 u16 16) u44 44),(R (R Z2479 u16 16) u44 44)⟩,⟨(R u63 Z3269 63),(R Z7543 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4484,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1765,(R Z5426 u26 26),Z1765,Z1765⟩,⟨(R u100 Z2689 100),Z6970,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3525,(R Z7735 u34 34),Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4792 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2001,(R Z5864 u112 112),Z2001,Z2001⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z7124 u94 94),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,Z3760⟩,⟨⟨Z1076,(R (R Z5043 u76 76) u112 112),Z1076,Z1076⟩,⟨(R u108 Z2178 108),Z6599,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3092 u44 44),(R Z7355 u34 34),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z3988 u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4268,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1364 u28 28),(R Z5296 u20 20),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2535 113),Z6868,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3341,(R (R Z7586 u94 94) u118 118),Z3341,Z3341⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4660 u112 112),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u100 Z1847 100),(R Z5518 u26 26),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2744 113),Z7006,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,(R Z7755 u34 34),Z3572,Z3572⟩⟩,⟨⟨Z913,(R (R Z4825 u26 26) u72 72),Z913,Z913⟩,⟨Z2039,(R Z6063 u34 34),Z2039,Z2039⟩,⟨(R u113 Z2955 113),(R Z7156 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3800⟩,⟨⟨Z1092,(R Z5085 u78 78),Z1092,Z1092⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6703 u118 118),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u63 Z3128 63),Z7422,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4040 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4126 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,(R Z5193 u20 20),Z1155,Z1155⟩,⟨(R u38 Z2353 38),(R Z6738 u34 34),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3195,(R Z7484 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4360,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1455,(R Z5337 u26 26),Z1455,Z1455⟩,⟨(R u49 Z2596 49),(R Z6906 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3449,(R Z7621 u118 118),Z3449,Z3449⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4734 u20 20) u72 72) u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u38 Z1875 38),(R (R Z5577 u26 26) u112 112),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2834 127),(R Z7058 u34 34),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3671,Z7822,Z3671,Z3671⟩⟩,⟨⟨Z1000,(R (R Z4934 u20 20) u76 76),Z1000,Z1000⟩,⟨Z2115,(R (R Z6363 u34 34) u88 88),Z2115,Z2115⟩,⟨Z3008,Z7223,Z3008,Z3008⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4182 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1259 u26 26),(R Z5215 u20 20),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u112 112),(R (R Z6795 u88 88) u94 94),(R (R (R Z2396 u78 78) u102 102) u112 112),(R (R (R Z2396 u78 78) u102 102) u112 112)⟩,⟨(R u63 Z3238 63),(R (R Z7523 u34 34) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z366,(R Z4415 u26 26),Z366,Z366⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5406,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2652,(R (R Z6948 u88 88) u94 94),Z2652,Z2652⟩,⟨Z3495,(R Z7704 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4776 u20 20) u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1933 38),(R Z5832 u112 112),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2872,(R Z7096 u94 94),Z2872,Z2872⟩,Z3708⟩,⟨⟨Z1048,(R (R Z4967 u26 26) u76 76),Z1048,Z1048⟩,⟨(R u108 Z2163 108),(R Z6547 u34 34),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3037 63),Z7287,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4236 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1322,(R Z5235 u20 20),Z1322,Z1322⟩,⟨(R u49 Z2515 49),(R (R Z6837 u94 94) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R Z7549 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z452 65),Z4504,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1787 u36 36),(R Z5430 u26 26),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2695,(R Z6989 u94 94),Z2695,Z2695⟩,⟨Z3542,(R Z7740 u34 34),Z3542,Z3542⟩⟩,⟨⟨(R Z887 u20 20),(R Z4798 u72 72),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2009,Z5963,Z2009,Z2009⟩,⟨(R u49 Z2917 49),(R Z7129 u34 34),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3764⟩,⟨⟨Z1080,(R (R Z5058 u20 20) u78 78),Z1080,Z1080⟩,⟨Z2187,Z6639,Z2187,Z2187⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7368 u118 118),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R (R Z3996 u26 26) u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4298 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 Z1376 92),(R Z5305 u20 20),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2541,(R Z6881 u118 118),Z2541,Z2541⟩,⟨Z3355,(R Z7591 u34 34),Z3355,Z3355⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4676,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u100 Z1851 100),(R Z5526 u26 26),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u38 Z2756 38),Z7016,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3589,(R Z7763 u34 34),Z3589,Z3589⟩⟩,⟨⟨Z934,(R Z4846 u72 72),Z934,Z934⟩,⟨(R u38 Z2046 38),Z6091,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2965,(R Z7170 u118 118),Z2965,Z2965⟩,Z3814⟩,⟨⟨Z1096,(R (R Z5102 u26 26) u78 78),Z1096,Z1096⟩,⟨Z2315,Z6716,Z2315,Z2315⟩,⟨(R u63 Z3139 63),(R (R Z7442 u94 94) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R (R Z4056 u20 20) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4076 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R (R Z5111 u26 26) u78 78) u112 112),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2329,Z6723,Z2329,Z2329⟩,⟨(R u127 Z3154 127),(R Z7449 u34 34),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z249,(R Z4313 u26 26),Z249,Z249⟩,⟨(R u96 (R u92 Z1425 92) 96),(R Z5311 u20 20),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨(R u49 Z2548 49),Z6888,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,Z7597,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z531 15),(R Z4696 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u100 Z1857 100),(R Z5531 u26 26),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u38 Z2769 38),Z7024,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3602,(R (R Z7768 u34 34) u118 118),Z3602,Z3602⟩⟩,⟨⟨Z948,(R (R Z4898 u72 72) u112 112),Z948,Z948⟩,⟨Z2083,Z6159,Z2083,Z2083⟩,⟨(R Z2987 u26 26),(R Z7188 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4136 u26 26) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1180 u71 71) u88 88) u95 95),(R Z5201 u20 20),(R (R (R Z1180 u71 71) u88 88) u95 95),(R (R (R Z1180 u71 71) u88 88) u95 95)⟩,⟨Z2360,(R Z6753 u94 94),Z2360,Z2360⟩,⟨Z3201,(R Z7497 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z308 15),(R Z4374 u26 26),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5350,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2621 113),(R Z6915 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,(R Z7632 u118 118),Z3456,Z3456⟩⟩,⟨⟨Z688,(R (R (R Z4751 u20 20) u72 72) u78 78),Z688,Z688⟩,⟨Z1897,(R (R Z5582 u26 26) u112 112),Z1897,Z1897⟩,⟨(R u127 Z2847 127),Z7075,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3683,Z7831,Z3683,Z3683⟩⟩,⟨⟨Z1012,(R Z4944 u76 76),Z1012,Z1012⟩,⟨Z2133,(R Z6399 u88 88),Z2133,Z2133⟩,⟨Z3013,(R Z7245 u94 94),Z3013,Z3013⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4191 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1273,(R Z5221 u20 20),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6808 u34 34),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R (R (R Z7529 u34 34) u88 88) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z378 u16 16),Z4440,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5415,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6955 u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3503,(R Z7727 u94 94),Z3503,Z3503⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4781 u20 20) u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1944 38),(R Z5847 u112 112),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2880,Z7103,Z2880,Z2880⟩,Z3722⟩,⟨⟨Z1057,(R (R (R Z4975 u26 26) u76 76) u112 112),Z1057,Z1057⟩,⟨Z2168,(R (R Z6563 u34 34) u118 118),Z2168,Z2168⟩,⟨(R u127 Z3061 127),(R (R Z7310 u34 34) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z3978 u72 72) u78 78)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4252 u20 20),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u92 Z1330 92),(R Z5255 u20 20),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R u113 Z2527 113),(R Z6844 u34 34),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3323,(R (R Z7562 u88 88) u118 118),Z3323,Z3323⟩⟩,⟨⟨Z472,(R Z4636 u112 112),Z472,Z472⟩,⟨(R u100 Z1797 100),(R Z5505 u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2707 49),(R Z6995 u34 34),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3551,(R (R Z7746 u34 34) u118 118),Z3551,Z3551⟩⟩,⟨⟨Z903,(R (R Z4818 u26 26) u72 72),Z903,Z903⟩,⟨(R (R Z2028 u71 71) u111 111),Z6019,(R (R Z2028 u71 71) u111 111),(R (R Z2028 u71 71) u111 111)⟩,⟨(R u49 Z2932 49),(R (R Z7135 u34 34) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3773⟩,⟨⟨Z1085,(R (R Z5068 u20 20) u78 78),Z1085,Z1085⟩,⟨(R u108 Z2217 108),Z6659,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u92 Z3112 92),(R (R Z7400 u88 88) u94 94),(R u92 Z3112 92),(R u92 Z3112 92)⟩,(R Z4004 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4104 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1129,(R (R Z5168 u78 78) u112 112),Z1129,Z1129⟩,⟨(R (R Z2345 u77 77) u111 111),Z6728,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨(R u127 Z3165 127),Z7457,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4320,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u92 Z1435 92),(R Z5327 u26 26),(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨(R u113 Z2571 113),Z6893,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3399,Z7605,Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z4710 u112 112),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5565 u26 26),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u63 Z2808 63),(R Z7034 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3620,Z7781,Z3620,Z3620⟩⟩,⟨⟨Z964,(R (R (R Z4907 u26 26) u76 76) u78 78),Z964,Z964⟩,⟨Z2096,(R Z6195 u34 34),Z2096,Z2096⟩,⟨Z2995,(R (R Z7204 u88 88) u94 94),Z2995,Z2995⟩,Z3842⟩⟩,⟨⟨⟨Z35,(R Z4160 u78 78),Z35,Z35⟩,⟨Z1198,(R Z5205 u20 20),Z1198,Z1198⟩,⟨Z2364,(R Z6782 u94 94),Z2364,Z2364⟩,⟨(R (R Z3226 u94 94) u128 128),(R (R (R Z7512 u34 34) u88 88) u94 94),(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4404 u26 26),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1509,(R Z5393 u112 112),Z1509,Z1509⟩,⟨(R u113 Z2632 113),(R Z6930 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3464,(R (R Z7693 u34 34) u94 94),Z3464,Z3464⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4766 u72 72) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1919 u102 102),(R Z5586 u26 26),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,(R (R Z7085 u34 34) u88 88),Z2855,Z2855⟩,⟨Z3689,(R Z7842 u118 118),Z3689,Z3689⟩⟩,⟨⟨Z1025,(R Z4949 u76 76),Z1025,Z1025⟩,⟨Z2142,(R Z6507 u94 94),Z2142,Z2142⟩,⟨Z3017,(R Z7253 u34 34),Z3017,Z3017⟩,Z3875⟩⟩,⟨⟨⟨Z87,(R (R Z4197 u20 20) u26 26),Z87,Z87⟩,⟨Z1283,(R (R Z5228 u20 20) u26 26),Z1283,Z1283⟩,⟨(R (R Z2476 u16 16) u44 44),Z6815,(R (R Z2476 u16 16) u44 44),(R (R Z2476 u16 16) u44 44)⟩,⟨(R u63 Z3265 63),(R (R Z7537 u88 88) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4456 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5419 u26 26),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2683 100),(R Z6961 u34 34),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3521,(R (R Z7732 u94 94) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4785 u26 26) u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 (R Z1950 u34 34) 38),(R Z5857 u112 112),(R u38 (R Z1950 u34 34) 38),(R u38 (R Z1950 u34 34) 38)⟩,⟨(R (R Z2906 u118 118) u128 128),(R Z7119 u94 94),(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩,Z3756⟩,⟨⟨Z1072,(R Z4988 u76 76),Z1072,Z1072⟩,⟨(R u108 Z2175 108),Z6587,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3071,Z7331,Z3071,Z3071⟩,(R (R Z3983 u20 20) u72 72)⟩⟩,⟨⟨⟨Z194,(R Z4259 u26 26),Z194,Z194⟩,⟨Z1355,(R Z5290 u20 20),Z1355,Z1355⟩,⟨(R u113 Z2532 113),Z6862,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,(R (R Z7578 u34 34) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R Z484 u26 26),Z4652,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1817,(R Z5515 u26 26),Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R Z7000 u34 34),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,(R Z7751 u34 34),Z3559,Z3559⟩⟩,⟨⟨Z908,(R (R (R Z4822 u26 26) u72 72) u112 112),Z908,Z908⟩,⟨(R u38 Z2033 38),Z6031,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2947 113),Z7148,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3795⟩,⟨⟨Z1089,(R (R Z5072 u20 20) u78 78),Z1089,Z1089⟩,⟨(R (R Z2241 u75 75) u111 111),Z6691,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨(R u63 Z3125 63),(R Z7408 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4120 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,(R (R Z5183 u78 78) u112 112),Z1148,Z1148⟩,⟨(R u38 Z2350 38),(R Z6734 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3184,Z7473,Z3184,Z3184⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4348,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1452,(R Z5334 u26 26),Z1452,Z1452⟩,⟨(R Z2593 u118 118),(R Z6899 u118 118),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3418,Z7615,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z621 15),Z4724,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1871,(R Z5571 u26 26),Z1871,Z1871⟩,⟨(R u63 Z2820 63),(R Z7043 u34 34),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3649,Z7812,Z3649,Z3649⟩⟩,⟨⟨Z969,(R (R Z4925 u20 20) u76 76),Z969,Z969⟩,⟨Z2108,(R Z6225 u118 118),Z2108,Z2108⟩,⟨Z3002,(R (R Z7213 u88 88) u118 118),Z3002,Z3002⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4174 u78 78) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5209 u20 20),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u38 Z2368 38),Z6790,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3233 63),(R (R (R Z7520 u88 88) u94 94) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z359,(R Z4412 u26 26),Z359,Z359⟩,⟨(R Z1525 u26 26),Z5401,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2636 113),Z6943,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3489,(R Z7698 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R Z697 u16 16),(R (R (R Z4770 u20 20) u26 26) u72 72),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u38 Z1927 38),(R Z5819 u112 112),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2866,(R Z7092 u88 88),Z2866,Z2866⟩,⟨Z3703,(R Z7852 u118 118),Z3703,Z3703⟩⟩,⟨⟨Z1044,(R Z4958 u76 76),Z1044,Z1044⟩,⟨(R (R Z2158 u34 34) u44 44),(R Z6537 u34 34),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨(R u63 Z3024 63),Z7275,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4208 u20 20),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u92 Z1316 92),(R (R Z5232 u20 20) u26 26),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u49 Z2509 49),(R Z6832 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),(R (R Z7544 u88 88) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4488,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1782,(R (R Z5427 u26 26) u112 112),Z1782,Z1782⟩,⟨(R u100 Z2690 100),(R (R Z6982 u34 34) u94 94),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3531,(R Z7737 u34 34),Z3531,Z3531⟩⟩,⟨⟨Z864,(R (R Z4795 u72 72) u112 112),Z864,Z864⟩,⟨Z2002,(R Z5865 u112 112),Z2002,Z2002⟩,⟨(R (R (R Z2911 u88 88) u118 118) u128 128),(R Z7125 u94 94),(R (R (R Z2911 u88 88) u118 118) u128 128),(R (R (R Z2911 u88 88) u118 118) u128 128)⟩,Z3761⟩,⟨⟨Z1077,(R (R Z5047 u76 76) u112 112),Z1077,Z1077⟩,⟨Z2179,Z6619,Z2179,Z2179⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7359 u34 34),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R (R Z3993 u26 26) u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4284,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1366 u28 28),(R Z5297 u20 20),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2537 113),Z6873,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,(R Z7588 u34 34),Z3351,Z3351⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4664,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u100 Z1848 100),(R Z5519 u26 26),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2745 113),Z7008,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3575,(R Z7756 u34 34),Z3575,Z3575⟩⟩,⟨⟨Z914,(R Z4826 u72 72),Z914,Z914⟩,⟨Z2040,Z6067,Z2040,Z2040⟩,⟨(R u113 Z2956 113),Z7157,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3810⟩,⟨⟨Z1093,(R Z5086 u78 78),Z1093,Z1093⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z6707,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R u63 Z3136 63),(R (R Z7434 u34 34) u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4132 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1168,(R (R Z5194 u20 20) u26 26),Z1168,Z1168⟩,⟨(R u38 Z2356 38),Z6741,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3196,(R Z7486 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4364,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1466,(R Z5338 u26 26),Z1466,Z1466⟩,⟨(R u49 Z2597 49),(R Z6907 u34 34),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,Z7627,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4735 u72 72) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1885,(R Z5578 u26 26),Z1885,Z1885⟩,⟨(R u127 Z2837 127),(R Z7068 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3672,Z7827,Z3672,Z3672⟩⟩,⟨⟨(R u92 Z1004 92),(R (R Z4935 u20 20) u76 76),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2116,(R Z6373 u88 88),Z2116,Z2116⟩,⟨Z3009,Z7226,Z3009,Z3009⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4184 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1260 u26 26),(R Z5217 u20 20),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),(R Z6799 u88 88),(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,⟨(R u63 Z3239 63),(R (R Z7524 u34 34) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z369,(R Z4416 u26 26),Z369,Z369⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5410,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2658,(R (R Z6949 u34 34) u88 88),Z2658,Z2658⟩,⟨Z3496,(R Z7714 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4777 u20 20) u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1934 38),(R Z5833 u112 112),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2874,(R Z7097 u34 34),Z2874,Z2874⟩,Z3710⟩,⟨⟨Z1049,(R (R Z4971 u26 26) u76 76),Z1049,Z1049⟩,⟨(R u108 Z2164 108),(R Z6555 u34 34),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3045 127),(R Z7288 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3886⟩⟩,⟨⟨⟨Z141,(R (R Z4240 u20 20) u112 112),Z141,Z141⟩,⟨Z1323,(R Z5244 u20 20),Z1323,Z1323⟩,⟨(R u49 Z2518 49),(R Z6838 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3319,(R (R Z7550 u88 88) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R (R Z455 u75 75) u77 77),Z4512,(R (R Z455 u75 75) u77 77),(R (R Z455 u75 75) u77 77)⟩,⟨(R Z1788 u36 36),(R Z5439 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,(R (R Z6990 u94 94) u118 118),Z2700,Z2700⟩,⟨Z3545,(R Z7741 u34 34),Z3545,Z3545⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z4799 u26 26) u72 72),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2015,(R Z5975 u88 88),Z2015,Z2015⟩,⟨(R u49 Z2920 49),(R Z7130 u34 34),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3765⟩,⟨⟨Z1081,(R (R (R Z5059 u20 20) u26 26) u78 78),Z1081,Z1081⟩,⟨Z2189,Z6643,Z2189,Z2189⟩,⟨Z3099,Z7369,Z3099,Z3099⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4300 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1382,(R (R Z5307 u20 20) u112 112),Z1382,Z1382⟩,⟨(R u49 Z2542 49),Z6882,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,(R Z7593 u34 34),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z513 15),(R Z4678 u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5527 u26 26),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2764,Z7018,Z2764,Z2764⟩,⟨Z3595,(R (R Z7764 u34 34) u118 118),Z3595,Z3595⟩⟩,⟨⟨Z935,(R (R Z4879 u72 72) u112 112),Z935,Z935⟩,⟨Z2050,(R Z6095 u118 118),Z2050,Z2050⟩,⟨Z2966,Z7171,Z2966,Z2966⟩,Z3816⟩,⟨⟨Z1102,(R (R Z5103 u26 26) u78 78),Z1102,Z1102⟩,⟨Z2318,(R Z6717 u88 88),Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R Z7444 u34 34),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4060 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26590 ok26590)
