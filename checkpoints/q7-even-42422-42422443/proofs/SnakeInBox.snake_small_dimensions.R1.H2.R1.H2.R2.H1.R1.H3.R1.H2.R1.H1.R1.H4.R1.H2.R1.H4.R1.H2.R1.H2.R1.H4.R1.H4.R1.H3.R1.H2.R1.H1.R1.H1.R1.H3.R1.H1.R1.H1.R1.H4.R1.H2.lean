import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s19355 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008923977362178134) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 1044936275599810616) (lf 33538124849165) (lf 33538124849165)) (node (lf 134705007206597) (lf 8560226107782356140102) (lf 134705007206597) (lf 134705007206597)) (lf 115457138689183988937637950)) (node (node (lf 774704907278172292) (lf 6715389554328785485864) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12416639145) (lf 882808885621522440) (lf 12416639145) (lf 12416639145)) (lf 1827031) (lf 3440955)) (node (node (lf 10537361555) (lf 117659287601196) (lf 10537361555) (lf 10537361555)) (node (lf 1564855) (lf 990895278289027108) (lf 1564855) (lf 1564855)) (lf 16040960235) (lf 3252619)) (node (node (lf 352291) (lf 131956428636256) (lf 352291) (lf 352291)) (node (lf 1053962173398212802) (lf 120959433146436) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 2007157) (lf 11544059948))) (node (node (node (lf 4630585349) (lf 774698304234946576) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 936859779543466058) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 5973401685) (lf 8657969249)) (node (node (lf 7600842263877932630150) (lf 954855485616848936) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916399583387) (lf 120952453791752) (lf 103916399583387) (lf 103916399583387)) (lf 1876131) (lf 3162443)) (node (node (lf 121506572230797) (lf 1008908577555300404) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 11140792358) (lf 680003) (lf 680003)) (lf 131957302051044) (lf 756694357259911184)) (node (node (lf 127005875298439) (lf 115455096930312) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405532684431) (lf 15570108504) (lf 131405532684431) (lf 131405532684431)) (lf 16577880279) (lf 12215148598))) (node (node (node (lf 2751602697) (lf 756690502795198492) (lf 2751602697) (lf 2751602697)) (node (lf 33538930286643) (lf 129749620613208) (lf 33538930286643) (lf 33538930286643)) (lf 138003407855771) (lf 3326221)) (node (node (lf 1269907) (lf 123156577386536) (lf 1269907) (lf 1269907)) (node (lf 68723839311931) (lf 11140382756) (lf 68723839311931) (lf 68723839311931)) (lf 6778560549) (lf 3473751)) (node (node (lf 778255) (lf 113262180548666) (lf 778255) (lf 778255)) (node (lf 963883583311200390) (lf 108863060230186) (lf 963883583311200390) (lf 963883583311200390)) (lf 16040714415) (lf 774708756574732316)) (node (node (lf 57728185999369) (lf 120952655151140) (lf 57728185999369) (lf 57728185999369)) (node (lf 132506252353743) (lf 9002857882564526833714) (lf 132506252353743) (lf 132506252353743)) (lf 140753999036600) (lf 1008913531397734458))) (node (node (node (lf 15944059559947) (lf 7084387479601361141788) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104730989123407757334) (lf 11408850952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 12839492374438441861204) (lf 3227941)) (node (node (lf 1237127) (lf 11543150636) (lf 1237127) (lf 1237127)) (node (lf 68723570745373) (lf 15570108452) (lf 68723570745373) (lf 68723570745373)) (lf 16577781959) (lf 3539297)) (node (node (lf 6509830173) (lf 119860592590926) (lf 6509830173) (lf 6509830173)) (node (lf 5436383241) (lf 127555697705016) (lf 5436383241) (lf 5436383241)) (lf 1085498367919587536) (lf 774711505823563816)) (node (node (lf 129205167038635) (lf 13556768842) (lf 129205167038635) (lf 129205167038635)) (node (lf 8929206032956583854226) (lf 9003002003250161090620) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 68727329235005) (lf 14631329882)))) (node (node (node (node (lf 1335429) (lf 1080983768276009050) (lf 1335429) (lf 1335429)) (node (lf 103915460059277) (lf 990896933999181884) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098999269653364932) (lf 990907372917162066) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2105535)) (node (node (lf 3154255887) (lf 7600833269868454576168) (lf 3154255887) (lf 3154255887)) (node (lf 12953526441) (lf 891820483057057800) (lf 12953526441) (lf 12953526441)) (lf 106390194929471084095471648) (lf 3408193)) (node (node (lf 12550627467) (lf 8265096202707324796972) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601592) (lf 891820483057057828) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16040943819) (lf 3375485)) (node (node (lf 1466531) (lf 12818087944) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 114362497499206) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13724936101522781798484) (lf 11678277678))) (node (node (node (lf 1155205) (lf 95667175669776) (lf 1155205) (lf 1155205)) (node (lf 1071961176664260774) (lf 1044946171204460618) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1794139) (lf 2105569)) (node (node (lf 10035389081661512728588) (lf 92367298658344) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 138001260109995) (lf 9395535884) (lf 138001260109995) (lf 138001260109995)) (lf 1990891) (lf 3359055)) (node (node (lf 14832378013) (lf 14227767348) (lf 14832378013) (lf 14832378013)) (node (lf 1728707) (lf 6936777503711955402790) (lf 1728707) (lf 1728707)) (lf 130307833233580) (lf 864780748316999696)) (node (node (lf 8486322021408760414342) (lf 129749620613128) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092016033906830) (lf 129757136912476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577650871) (lf 981884785264377910))) (node (node (node (lf 5033517067) (lf 774704901304713244) (lf 5033517067) (lf 5033517067)) (node (lf 64325524299827) (lf 91262015537160) (lf 64325524299827) (lf 64325524299827)) (lf 9224371956933029609626) (lf 3490065)) (node (node (lf 12013756563) (lf 8265069178910537269288) (lf 12013756563) (lf 12013756563)) (node (lf 33539064438813) (lf 1062940778772611108) (lf 33539064438813) (lf 33539064438813)) (lf 16443613413) (lf 3490139)) (node (node (lf 1319055) (lf 12483264570) (lf 1319055) (lf 1319055)) (node (lf 5436399685) (lf 129753781469226) (lf 5436399685) (lf 5436399685)) (lf 13577312605488510992464) (lf 837759151358033948)) (node (node (lf 15570641062) (lf 11409285162) (lf 15570641062) (lf 15570641062)) (node (lf 131956429430990) (lf 9003001997752602951730) (lf 131956429430990) (lf 131956429430990)) (lf 8389615723) (lf 981890282822516800))) (node (node (node (lf 9887652997285959254020) (lf 105563585773596) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7010591510958326464662) (lf 13153894408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 121510733455517) (lf 3375401)) (node (node (lf 14429642899) (lf 1080958476085526572) (lf 14429642899) (lf 14429642899)) (node (lf 106115557073053) (lf 846774590507466788) (lf 106115557073053) (lf 106115557073053)) (lf 1908841) (lf 3260781)) (node (node (lf 1319069) (lf 117661971955796) (lf 1319069) (lf 1319069)) (node (lf 7047159889) (lf 108864268189756) (lf 7047159889) (lf 7047159889)) (lf 7852679251) (lf 864783498371137576)) (node (node (lf 6862972516324592599178) (lf 1564760) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327403610195) (lf 8707755023276515573828) (lf 64327403610195) (lf 64327403610195)) (lf 114852675792889672658288700) (lf 1335420)))) (node (node (node (node (lf 1335431) (lf 123158389555296) (lf 1335431) (lf 1335431)) (node (lf 103365704237196) (lf 945863680263340100) (lf 103365704237196) (lf 103365704237196)) (lf 135804116164807) (lf 2023663)) (node (node (lf 9731956871) (lf 8264916056523206393896) (lf 9731956871) (lf 9731956871)) (node (lf 33539064487979) (lf 1062957271447273480) (lf 33539064487979) (lf 33539064487979)) (lf 1153045214564941984) (lf 3522881)) (node (node (lf 1286173) (lf 981879285088993324) (lf 1286173) (lf 1286173)) (node (lf 106115557171361) (lf 120952453791780) (lf 106115557171361) (lf 106115557171361)) (lf 15772246187) (lf 3539325)) (node (node (lf 1368103) (lf 105015306240008) (lf 1368103) (lf 1368103)) (node (lf 114912858300615) (lf 114362765934666) (lf 114912858300615) (lf 114912858300615)) (lf 16443547861) (lf 1335348))) (node (node (node (lf 4764803079) (lf 113259361976336) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 990906273606893648) (lf 1466419) (lf 1466419)) (lf 104576584825608357357961242) (lf 17248821441)) (node (node (lf 114909770817677) (lf 105564391079976) (lf 114909770817677) (lf 114909770817677)) (node (lf 9224227824150620029098) (lf 101164465455116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8929278100447367282850) (lf 3539279)) (node (node (lf 14832345229) (lf 1015860) (lf 14832345229) (lf 14832345229)) (node (lf 116561454579844) (lf 9002857875967457067046) (lf 116561454579844) (lf 116561454579844)) (lf 7584210991) (lf 954852740864573456)) (node (node (lf 22542605918217) (lf 882782499154460684) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465169) (lf 6936804531906789441586) (lf 5436465169) (lf 5436465169)) (lf 17248985321) (lf 1080963977066709046))) (node (node (node (lf 13624254603) (lf 774704906136551452) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 107756703219720) (lf 64325255864357) (lf 64325255864357)) (lf 68725987057755) (lf 3473693)) (node (node (lf 1745043) (lf 954855488301465640) (lf 1745043) (lf 1745043)) (node (lf 35738221977629) (lf 11945787428) (lf 35738221977629) (lf 35738221977629)) (lf 7047274567) (lf 3293533)) (node (node (lf 1564827) (lf 117660629778496) (lf 1564827) (lf 1564827)) (node (lf 5973352519) (lf 114361155321906) (lf 5973352519) (lf 5973352519)) (lf 132507192107241) (lf 10469531676)) (node (node (lf 1400875) (lf 12348809272) (lf 1400875) (lf 1400875)) (node (lf 1080987069898670224) (lf 882808886963765308) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16846315739) (lf 13826023502))) (node (node (node (lf 86321394720901) (lf 116558702215196) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653868811560468630) (lf 720904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 121510666338460) (lf 3408175)) (node (node (lf 1515671) (lf 7084387488397454164012) (lf 1515671) (lf 1515671)) (node (lf 103916332482716) (lf 990889780730806308) (lf 103916332482716) (lf 103916332482716)) (lf 16175145189) (lf 3457393)) (node (node (lf 1319057) (lf 14228095060) (lf 1319057) (lf 1319057)) (node (lf 12101532535098593296392) (lf 12617187388) (lf 12101532535098593296392) (lf 12101532535098593296392)) (lf 16846332147) (lf 981877088682983464)) (node (node (lf 8633913991695749628042) (lf 14967079004) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133264076869) (lf 8117513256112264724548) (lf 51133264076869) (lf 51133264076869)) (lf 1056891) (lf 1008919579315667022)))) (node (node (node (node (lf 1597587) (lf 92368640737296) (lf 1597587) (lf 1597587)) (node (lf 1062952877763674252) (lf 1062957271447494724) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1108007568553951382) (lf 9445859000902036996286)) (node (node (lf 13892706443) (lf 95668786282536) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550600218) (lf 1062958370958917640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1892581) (lf 3260741)) (node (node (lf 10537361549) (lf 116559910174766) (lf 10537361549) (lf 10537361549)) (node (lf 1153027620231151776) (lf 97867675353126) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 13429734148749317144620) (lf 3506559)) (node (node (lf 127005338443943) (lf 107758515421192) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858267791) (lf 127557308317776) (lf 114912858267791) (lf 114912858267791)) (lf 2023667) (lf 10939760692))) (node (node (node (lf 13355901063) (lf 123154966773776) (lf 13355901063) (lf 13355901063)) (node (lf 837769598262853778) (lf 1044950569250971730) (lf 837769598262853778) (lf 837769598262853778)) (lf 121510733439131) (lf 3318163)) (node (node (lf 114359947894926) (lf 113260972589096) (lf 114359947894926) (lf 114359947894926)) (node (lf 1548349) (lf 9395961868) (lf 1548349) (lf 1548349)) (lf 7315693637) (lf 3293523)) (node (node (lf 270351) (lf 116560447045686) (lf 270351) (lf 270351)) (node (lf 5839118407) (lf 8707854085975643488294) (lf 5839118407) (lf 5839118407)) (lf 16175194319) (lf 1008913528579162128)) (node (node (lf 57727112241161) (lf 105015708942372) (lf 57727112241161) (lf 57727112241161)) (node (lf 7584096337) (lf 9002839868166017318962) (lf 7584096337) (lf 7584096337)) (lf 140753999134952) (lf 13087752250))) (node (node (node (lf 13624369291) (lf 10469408796) (lf 13624369291) (lf 13624369291)) (node (lf 31339772796967) (lf 11140382728) (lf 31339772796967) (lf 31339772796967)) (lf 68725987057749) (lf 3408159)) (node (node (lf 1745029) (lf 8264925065921484406828) (lf 1745029) (lf 1745029)) (node (lf 68723839311901) (lf 13288128548) (lf 68723839311901) (lf 68723839311901)) (lf 15638257863) (lf 3408225)) (node (node (lf 1564815) (lf 12885917760) (lf 1564815) (lf 1564815)) (node (lf 5973270537) (lf 103366441533496) (lf 5973270537) (lf 5973270537)) (lf 132507057856721) (lf 981891931620196380)) (node (node (lf 102816082665643) (lf 13154115652) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020455122562727954) (lf 9002956967253887303740) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846119099) (lf 14228676692))) (node (node (node (lf 6346382602072256233604) (lf 131951865233436) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737953558569) (lf 16375513096) (lf 35737953558569) (lf 35737953558569)) (lf 778327) (lf 3506487)) (node (node (lf 1946378259) (lf 105564659515436) (lf 1946378259) (lf 1946378259)) (node (lf 516151) (lf 1044936275599491108) (lf 516151) (lf 516151)) (lf 1925227) (lf 3178869)) (node (node (lf 15100813457) (lf 14362312790) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 134153036005436) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16577880243) (lf 92369916493864)) (node (node (lf 59926403964965) (lf 16376127604) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510330785989) (lf 1062957271447437380) (lf 121510330785989) (lf 121510330785989)) (lf 1007711) (lf 963886881576763476))))) (node (node (node (node (node (lf 1106053) (lf 1080981569252753494) (lf 1106053) (lf 1106053)) (node (lf 59927477723173) (lf 882808887433527356) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832804037) (lf 1044943972181147718) (lf 14832804037) (lf 14832804037)) (lf 2105595)) (node (node (lf 774704907479523460) (lf 6862963506918730334248) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416639145) (lf 891816085010481160) (lf 12416639145) (lf 12416639145)) (lf 1827023) (lf 3506491)) (node (node (lf 10537361547) (lf 123156845821996) (lf 10537361547) (lf 10537361547)) (node (lf 1564847) (lf 1044938474622779428) (lf 1564847) (lf 1564847)) (lf 16846266603) (lf 3449251)) (node (node (lf 417827) (lf 15033401440) (lf 417827) (lf 417827)) (node (lf 981897982089117834) (lf 127556503011396) (lf 981897982089117834) (lf 981897982089117834)) (lf 68727329415221) (lf 927836092177694764))) (node (node (node (lf 2483134469) (lf 94567664025616) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971431) (lf 945866978798223434) (lf 131403384971431) (lf 131403384971431)) (lf 6510288983) (lf 8657969217)) (node (node (lf 1187857) (lf 963862685005807656) (lf 1187857) (lf 1187857)) (node (lf 138001394393259) (lf 127550328864776) (lf 138001394393259) (lf 138001394393259)) (lf 1925351) (lf 3260747)) (node (node (lf 121508719730843) (lf 102262903357492) (lf 121508719730843) (lf 121508719730843)) (node (lf 1614019) (lf 120957419880486) (lf 1614019) (lf 1614019)) (lf 1080994218402152620) (lf 89619861766160)) (node (node (lf 6715398561535624495238) (lf 6376062984) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125297862) (lf 15838576728) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577880247) (lf 13087719478))) (node (node (node (lf 9740061023700435124228) (lf 7084306414808068325404) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339638579237) (lf 1062970465587028060) (lf 31339638579237) (lf 31339638579237)) (lf 9224371956933029675210) (lf 3375377)) (node (node (lf 1466515) (lf 131952670539816) (lf 1466515) (lf 1466515)) (node (lf 33539064504365) (lf 828753594659684388) (lf 33539064504365) (lf 33539064504365)) (lf 15906709733) (lf 3211609)) (node (node (lf 86441664369572614215221262) (lf 116560715481146) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035941177349128326) (lf 114360618450986) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8855513644349823500462) (lf 89620667072540)) (node (node (lf 10920940896786378440712) (lf 127550328922148) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 123709085573265) (lf 8560181060790966075442) (lf 123709085573265) (lf 123709085573265)) (lf 140753864818872) (lf 1080966176089964602))) (node (node (node (lf 15944059559941) (lf 102265050841116) (lf 15944059559941) (lf 15944059559941)) (node (lf 101717107957927) (lf 11945787400) (lf 101717107957927) (lf 101717107957927)) (lf 105181121531399715726983196) (lf 3260709)) (node (node (lf 1499287) (lf 954857684640104492) (lf 1499287) (lf 1499287)) (node (lf 106115557187757) (lf 15838576676) (lf 106115557187757) (lf 106115557187757)) (lf 16577781927) (lf 3309923)) (node (node (lf 4362346513) (lf 123159127523406) (lf 4362346513) (lf 4362346513)) (node (lf 7047159877) (lf 129754720993336) (lf 7047159877) (lf 7047159877)) (lf 1153054011731837136) (lf 92369915904040)) (node (node (lf 102816082649227) (lf 13959422032) (lf 102816082649227) (lf 102816082649227)) (node (lf 1744981) (lf 7674737355146901635140) (lf 1744981) (lf 1744981)) (lf 68726792364093) (lf 15033720928)))) (node (node (node (node (lf 1597573) (lf 119859854671962) (lf 1597573) (lf 1597573)) (node (lf 130304812884139) (lf 1044938474623066172) (lf 130304812884139) (lf 130304812884139)) (node (lf 48934106587207) (lf 1098993765584666706) (lf 48934106587207) (lf 48934106587207)) (lf 2056439)) (node (node (lf 5301739535) (lf 7822194198753371848744) (lf 5301739535) (lf 5301739535)) (node (lf 1581241) (lf 936856480001851400) (lf 1581241) (lf 1581241)) (lf 106390194929471083827036192) (lf 3440961)) (node (node (lf 14698111115) (lf 954857687324721196) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 107758045659172) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16040943787) (lf 3391869)) (node (node (lf 88255274378863047984037892) (lf 6375637000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 13288276038) (lf 1695823) (lf 1695823)) (lf 13724904574675183108148) (lf 13087653934))) (node (node (node (lf 13221601413) (lf 9664102416) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260750) (lf 1062960569982378058) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 51133398278219) (lf 2105537)) (node (node (lf 10035389081661512728584) (lf 7822239234749645635624) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 138001260109979) (lf 846753699786424332) (lf 138001260109979) (lf 138001260109979)) (lf 1925283) (lf 3440975)) (node (node (lf 121506840682637) (lf 14630469684) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 6936804525309719674918) (lf 1613893) (lf 1613893)) (lf 131957302001836) (lf 10939924496)) (node (node (lf 8486322024707295297670) (lf 134153237331976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712209) (lf 134155183489116) (lf 1712209) (lf 1712209)) (lf 16577896681) (lf 981891933365026870))) (node (node (node (lf 9597722763) (lf 6862963500321660567580) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 294920) (lf 64324987412517) (lf 64324987412517)) (lf 9224371956382669815962) (lf 3522833)) (node (node (lf 14161240211) (lf 8855364989270316662824) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860077) (lf 11408850980) (lf 68723570860077) (lf 68723570860077)) (lf 15906676933) (lf 3178845)) (node (node (lf 1564833) (lf 1008908579434659898) (lf 1564833) (lf 1564833)) (node (lf 5973270597) (lf 8707709972986590625834) (lf 5973270597) (lf 5973270597)) (lf 13577380161132323242064) (lf 864780749122306076)) (node (node (lf 127555698237606) (lf 936842187357421610) (lf 127555698237606) (lf 127555698237606)) (node (lf 123159329751184) (lf 7674692312553558081592) (lf 123159329751184) (lf 123159329751184)) (lf 8389615707) (lf 1008911880586788928))) (node (node (node (lf 86321394720907) (lf 8265006121918684200988) (lf 86321394720907) (lf 86321394720907)) (node (lf 9076653869361651925158) (lf 13288128520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123709890928797) (lf 3424553)) (node (node (lf 12282159239) (lf 94566321913900) (lf 12282159239) (lf 12282159239)) (node (lf 105565801365676) (lf 891810587452260388) (lf 105565801365676) (lf 105565801365676)) (lf 7584161833) (lf 3342701)) (node (node (lf 10805813393) (lf 119860995244116) (lf 10805813393) (lf 10805813393)) (node (lf 5973352457) (lf 111063291478076) (lf 5973352457) (lf 5973352457)) (lf 7852679219) (lf 11275624488)) (node (node (lf 8633913991695816810658) (lf 778328) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51132995625029) (lf 936856480538820676) (lf 51132995625029) (lf 51132995625029)) (lf 114852675792889672121417788) (lf 1597564)))) (node (node (node (node (lf 1204363) (lf 131952335093872) (lf 1204363) (lf 1204363)) (node (lf 129754989961386) (lf 107758515585092) (lf 129754989961386) (lf 129754989961386)) (lf 135804116066455) (lf 2023615)) (node (node (lf 11745239183) (lf 8855211866882985787432) (lf 11745239183) (lf 11745239183)) (node (lf 32439015923739) (lf 936857579513495560) (lf 32439015923739) (lf 32439015923739)) (lf 9445746397716005126304) (lf 3547567)) (node (node (lf 51131384569869) (lf 1008900882853265452) (lf 51131384569869) (lf 51131384569869)) (node (lf 869299194305118368) (lf 1098999263142838308) (lf 869299194305118368) (lf 869299194305118368)) (lf 1941613) (lf 3359103)) (node (node (lf 30239724216359) (lf 105015708942344) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967755) (lf 115462680232016) (lf 131405666967755) (lf 131405666967755)) (lf 134706416615636) (lf 1597492))) (node (node (node (lf 11208351879) (lf 116557896908816) (lf 11208351879) (lf 11208351879)) (node (lf 32439284441139) (lf 1062963868517261392) (lf 32439284441139) (lf 32439284441139)) (lf 104576584825608357357895706) (lf 3195139)) (node (node (lf 87970662170764) (lf 7822284270745919422504) (lf 87970662170764) (lf 87970662170764)) (node (lf 9224227824150620029082) (lf 103363488743436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1876069) (lf 3162451)) (node (node (lf 14832607389) (lf 981901273039798324) (lf 14832607389) (lf 14832607389)) (node (lf 125357547602052) (lf 8707745999584586399782) (lf 125357547602052) (lf 125357547602052)) (lf 7449731119) (lf 963859940119330832)) (node (node (lf 57727112241189) (lf 76972190007308) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192783) (lf 7305739413381651562546) (lf 62128917192783) (lf 62128917192783)) (lf 17248985273) (lf 100066497888310))) (node (node (node (lf 11476787339) (lf 95667980976156) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299813) (lf 108856349065224) (lf 64325524299813) (lf 64325524299813)) (lf 53332555816989) (lf 3490077)) (node (node (lf 14295474323) (lf 8265105207707556298792) (lf 14295474323) (lf 14295474323)) (node (lf 68723839311925) (lf 12348489764) (lf 68723839311925) (lf 68723839311925)) (lf 7986798631) (lf 3342685)) (node (node (lf 1826971) (lf 119859653066816) (lf 1826971) (lf 1826971)) (node (lf 7047094343) (lf 11946098738) (lf 7047094343) (lf 7047094343)) (lf 132507192107217) (lf 13087506460)) (node (node (lf 32438747504683) (lf 12819333180) (lf 32438747504683) (lf 32438747504683)) (node (lf 131956429430928) (lf 8560172059089269456956) (lf 131956429430928) (lf 131956429430928)) (lf 16846315707) (lf 14227767331))) (node (node (node (lf 95117487743109) (lf 117658213859356) (lf 95117487743109) (lf 95117487743109)) (node (lf 1515577) (lf 14764703752) (lf 1515577) (lf 1515577)) (lf 123160135106716) (lf 3424565)) (node (node (lf 1515681) (lf 102266124582956) (lf 1515681) (lf 1515681)) (node (lf 105565801250972) (lf 1098976173398310948) (lf 105565801250972) (lf 105565801250972)) (lf 15638241449) (lf 3482023)) (node (node (lf 1581217) (lf 119861129461846) (lf 1581217) (lf 1581217)) (node (lf 1663051) (lf 120958896275516) (lf 1663051) (lf 1663051)) (lf 16443662547) (lf 1008898686447255592)) (node (node (lf 1417261) (lf 15570821224) (lf 1417261) (lf 1417261)) (node (lf 64327672078421) (lf 9002956971651933814852) (lf 64327672078421) (lf 64327672078421)) (lf 1056879) (lf 1080977171206242382)))) (node (node (node (node (lf 7158066364012550996100) (lf 7600815242275805528080) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129754989961356) (lf 945864779774967878) (lf 129754989961356) (lf 129754989961356)) (lf 1108007568553853078) (lf 8658067569)) (node (node (lf 11745222791) (lf 7822203205952626606120) (lf 11745222791) (lf 11745222791)) (node (lf 103916399648939) (lf 1098987168514752520) (lf 103916399648939) (lf 103916399648939)) (lf 1925349) (lf 3293509)) (node (node (lf 12684861595) (lf 864793387331960884) (lf 12684861595) (lf 12684861595)) (node (lf 1153027620231119008) (lf 101166210285606) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 13429788191944845590572) (lf 3539327)) (node (node (lf 100616656707719) (lf 108864469516296) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967695) (lf 129756331606096) (lf 131405666967695) (lf 131405666967695)) (lf 2023655) (lf 13087244340))) (node (node (node (lf 13356032135) (lf 131951059927056) (lf 13356032135) (lf 13356032135)) (node (lf 1089973376620322978) (lf 1062964968028889170) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 138003542139083) (lf 3211529)) (node (node (lf 114359947894924) (lf 116559507521576) (lf 114359947894924) (lf 114359947894924)) (node (lf 35738222026805) (lf 129751768203276) (lf 35738222026805) (lf 35738222026805)) (lf 7315693605) (lf 3342675)) (node (node (lf 778273) (lf 105565599039546) (lf 778273) (lf 778273)) (node (lf 127008023109831) (lf 101166478721066) (lf 127008023109831) (lf 127008023109831)) (lf 16175194287) (lf 1080953530431176720)) (node (node (lf 31338833158153) (lf 107758515421220) (lf 31338833158153) (lf 31338833158153)) (node (lf 6510223377) (lf 7674692309255023198258) (lf 6510223377) (lf 6510223377)) (lf 1153056760913526968) (lf 927843788759089210))) (node (node (node (lf 13624500363) (lf 1008892084880834588) (lf 13624500363) (lf 13624500363)) (node (lf 30239992635415) (lf 828753594659684360) (lf 30239992635415) (lf 30239992635415)) (lf 53332555767837) (lf 3490079)) (node (node (lf 116558702723204) (lf 819749693805723692) (lf 116558702723204) (lf 116558702723204)) (node (lf 33538661785629) (lf 13959299108) (lf 33538661785629) (lf 33538661785629)) (lf 15638257831) (lf 3473761)) (node (node (lf 8191210140627507527822) (lf 1008911877969543232) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047012361) (lf 107764488110136) (lf 7047012361) (lf 7047012361)) (lf 141303419347153) (lf 1008913529384468508)) (node (node (lf 96218878664843) (lf 13289119814) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410953392339) (lf 1044938474623008828) (lf 120410953392339) (lf 120410953392339)) (lf 1130536563082215610) (lf 14362632278))) (node (node (node (lf 702640716170477700) (lf 10469998620) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737953542185) (lf 891810587452260360) (lf 35737953542185) (lf 35737953542185)) (lf 778319) (lf 3522871)) (node (node (lf 3959660571) (lf 8265006130714777223212) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 1098979471933243428) (lf 516143) (lf 516143)) (lf 7315742795) (lf 3277173)) (node (node (lf 15101075617) (lf 123159932829786) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519691862294538) (lf 108864805060676) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16846315731) (lf 819749701120606252)) (node (node (lf 33538124898317) (lf 16375513183) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832804051) (lf 1098986069003272260) (lf 14832804051) (lf 14832804051)) (lf 974959) (lf 1008922875703066708))))) (node (node (node (node (node (lf 1138821) (lf 117660831416406) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 936852082962071612) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443482325) (lf 1062958370959065158) (lf 16443482325) (lf 16443482325)) (lf 2105591)) (node (node (lf 1171471) (lf 7084324435803647606824) (lf 1171471) (lf 1171471)) (node (lf 1515703) (lf 103359999082504) (lf 1515703) (lf 1515703)) (lf 1843297) (lf 3350935)) (node (node (lf 12550643867) (lf 11543740460) (lf 12550643867) (lf 12550643867)) (node (lf 1581121) (lf 1062952873400696868) (lf 1581121) (lf 1581121)) (lf 15906726091) (lf 3187075)) (node (node (lf 1368227) (lf 16107143280) (lf 1368227) (lf 1368227)) (node (lf 1053955576127045770) (lf 129755526299716) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 68727329300533) (lf 981879287706239020))) (node (node (node (lf 4630618117) (lf 7600833256674315042832) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971407) (lf 111057050468426) (lf 131403384971407) (lf 131403384971407)) (lf 6510288981) (lf 8657838145)) (node (node (lf 44531361882121) (lf 1008898681950601256) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001394393243) (lf 129749620555784) (lf 138001394393243) (lf 138001394393243)) (lf 1990887) (lf 3293515)) (node (node (lf 10805813389) (lf 12885426228) (lf 10805813389) (lf 10805813389)) (node (lf 1630403) (lf 127554489745446) (lf 1630403) (lf 1630403)) (lf 1080994218402152620) (lf 819744752043212816)) (node (node (lf 8486322024707362447522) (lf 120952655151112) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092566125297806) (lf 16375513176) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577781975) (lf 927841589735833654))) (node (node (node (lf 2885787659) (lf 92369446043676) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864371) (lf 1062977062656868447) (lf 64325255864371) (lf 64325255864371)) (lf 8191345281055680184474) (lf 3408145)) (node (node (lf 1728659) (lf 11275305000) (lf 1728659) (lf 1728659)) (node (lf 33539064504349) (lf 846767993437601828) (lf 33539064504349) (lf 33539064504349)) (lf 16443580645) (lf 3359067)) (node (node (lf 1319067) (lf 117660227125306) (lf 1319067) (lf 1319067)) (node (lf 1035945575395639430) (lf 11409227818) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1974385) (lf 819744752848519196)) (node (node (lf 128105521160359) (lf 12819152934) (lf 128105521160359) (lf 128105521160359)) (node (lf 132505178595473) (lf 9002902918560800620594) (lf 132505178595473) (lf 132505178595473)) (lf 2056315) (lf 12886237248))) (node (node (node (lf 24740957921293) (lf 8264979100320919928860) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107859607) (lf 12348489736) (lf 101717107859607) (lf 101717107859607)) (lf 123709890978005) (lf 3309861)) (node (node (lf 1761431) (lf 963864884029063212) (lf 1761431) (lf 1761431)) (node (lf 106115557187741) (lf 16375513124) (lf 106115557187741) (lf 106115557187741)) (lf 15503777959) (lf 3178861)) (node (node (lf 6509830161) (lf 131955220676686) (lf 6509830161) (lf 6509830161)) (node (lf 5973254153) (lf 134152767569976) (lf 5973254153) (lf 5973254153)) (lf 1153054011731804368) (lf 819747502097350696)) (node (node (lf 129205167055019) (lf 14094426194) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133264076883) (lf 891820484265033796) (lf 51133264076883) (lf 51133264076883)) (lf 114852675792889672658419804) (lf 15033983072)))) (node (node (node (node (lf 1138823) (lf 1080987066810892384) (lf 1138823) (lf 1138823)) (node (lf 130303739125901) (lf 909834883244310596) (lf 130303739125901) (lf 130303739125901)) (node (lf 65426915254355) (lf 9003002015344788996178) (lf 65426915254355) (lf 65426915254355)) (lf 2056431)) (node (node (lf 5301985295) (lf 7895981175048344272936) (lf 5301985295) (lf 5301985295)) (node (lf 1515689) (lf 107758045659144) (lf 1515689) (lf 1515689)) (lf 141302345474257) (lf 3473729)) (node (node (lf 14698373275) (lf 8265105209906579554348) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 108857557303332) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16846250187) (lf 3416479)) (node (node (lf 88255274414891845003001860) (lf 1564680) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100949364644900102929465358) (lf 120959567364166) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 112434676543674628493180980) (lf 1008913530592428078))) (node (node (node (lf 1613957) (lf 954842291477315600) (lf 1613957) (lf 1613957)) (node (lf 1071961176664227982) (lf 945870277333106768) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 67626206978123) (lf 17248952545)) (node (node (lf 10035389081661512712200) (lf 8264961092519480180776) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 138001260044443) (lf 93467883945996) (lf 138001260044443) (lf 138001260044443)) (lf 1990851) (lf 3457359)) (node (node (lf 121508719763613) (lf 15033172020) (lf 121508719763613) (lf 121508719763613)) (node (lf 11953940565910645915652) (lf 8560118003799113007142) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1957999) (lf 13087408144)) (node (node (lf 1384489) (lf 12818939916) (lf 1384489) (lf 1384489)) (node (lf 6510223439) (lf 129757942218856) (lf 6510223439) (lf 6510223439)) (lf 16577896633) (lf 1008906383028650038))) (node (node (node (lf 10403029131) (lf 7084324429206577840156) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286629) (lf 101158828146696) (lf 33538930286629) (lf 33538930286629)) (lf 1810525) (lf 3375389)) (node (node (lf 14161436819) (lf 7896161319033439420456) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860061) (lf 846770192460890148) (lf 68723570860061) (lf 68723570860061)) (lf 16443547845) (lf 3244381)) (node (node (lf 1269911) (lf 113262583201856) (lf 1269911) (lf 1269911)) (node (lf 7047012421) (lf 101167015591986) (lf 7047012421) (lf 7047012421)) (lf 13577380161132323209296) (lf 10469269532)) (node (node (lf 127555698237606) (lf 12819251250) (lf 127555698237606) (lf 127555698237606)) (node (lf 131955422773392) (lf 8117414170323392626744) (lf 131955422773392) (lf 131955422773392)) (lf 8389615675) (lf 105564056027200))) (node (node (node (lf 95117487743115) (lf 864776898684125212) (lf 95117487743115) (lf 95117487743115)) (node (lf 9076653869361651925142) (lf 13556596744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123160135155924) (lf 3162411)) (node (node (lf 14429642887) (lf 7084369473998944649260) (lf 14429642887) (lf 14429642887)) (node (lf 105565801365660) (lf 936846584397053988) (lf 105565801365660) (lf 105565801365660)) (lf 16175145191) (lf 3285391)) (node (node (lf 12953329821) (lf 123159530176596) (lf 12953329821) (lf 12953329821)) (node (lf 7047094281) (lf 114361826410556) (lf 7047094281) (lf 7047094281)) (lf 7718199347) (lf 927833893154439208)) (node (node (lf 8633859947400709554314) (lf 14765514844) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327672045651) (lf 8560226106682844512324) (lf 64327672045651) (lf 64327672045651)) (lf 114852565098911132447113276) (lf 981897979403911246)))) (node (node (node (node (lf 1335435) (lf 85771570872336) (lf 1335435) (lf 1335435)) (node (lf 129753983303820) (lf 990899676537126980) (lf 129753983303820) (lf 129753983303820)) (lf 1108007568553951430) (lf 1958111)) (node (node (lf 13892722831) (lf 774711503206318120) (lf 13892722831) (lf 13892722831)) (node (lf 67623924949035) (lf 108857557303304) (lf 67623924949035) (lf 67623924949035)) (lf 1153045214564843680) (lf 3178821)) (node (node (lf 10478164998020239958042) (lf 954858784151732270) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1153027620231151800) (lf 6936741474914936373286) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 68727060930661) (lf 3383707)) (node (node (lf 100617059377319) (lf 105015977410568) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300559) (lf 13959364688) (lf 114912858300559) (lf 114912858300559)) (lf 2023543) (lf 117660831105076))) (node (node (node (lf 13355835527) (lf 117657408552976) (lf 13355835527) (lf 13355835527)) (node (lf 102816619585683) (lf 115455096979538) (lf 102816619585683) (lf 102816619585683)) (lf 121510733439179) (lf 3260675)) (node (node (lf 114358941237388) (lf 8265006128515753967656) (lf 114358941237388) (lf 114358941237388)) (node (lf 9224227824150619963546) (lf 107761535320076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7852597349) (lf 3227987)) (node (node (lf 121508719730829) (lf 1080980466318344244) (lf 121508719730829) (lf 121508719730829)) (node (lf 1026937276495052932) (lf 8707773021182350671910) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175194347) (lf 981874338628845584)) (node (node (lf 31338833174537) (lf 1564708) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412305) (lf 7674674294856513683506) (lf 53331750412305) (lf 53331750412305)) (lf 16443580601) (lf 864793393975787578))) (node (node (node (lf 13624270987) (lf 837755296490618908) (lf 13624270987) (lf 13624270987)) (node (lf 11363716799950966136882) (lf 5905874952) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 68725718605909) (lf 3522845)) (node (node (lf 1286277) (lf 8855446054063609479208) (lf 1286277) (lf 1286277)) (node (lf 35738221912093) (lf 12616957988) (lf 35738221912093) (lf 35738221912093)) (lf 16040927463) (lf 3318163)) (node (node (lf 1237135) (lf 123158187999296) (lf 1237135) (lf 1237135)) (node (lf 5436399625) (lf 120958225186866) (lf 5436399625) (lf 5436399625)) (lf 132507192074449) (lf 963859940924637212)) (node (node (lf 90068884478223274941366282) (lf 12617244732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033618231379) (lf 891816086218522684) (lf 50033618231379) (lf 50033618231379)) (lf 16846250203) (lf 14228414548))) (node (node (node (lf 95118293082253) (lf 119857237147676) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737953558581) (lf 15570108424) (lf 35737953558581) (lf 35737953558581)) (lf 794719) (lf 3359031)) (node (node (lf 12349341846) (lf 8264979109117012951084) (lf 12349341846) (lf 12349341846)) (node (lf 532543) (lf 846777889042399268) (lf 532543) (lf 532543)) (lf 16175145129) (lf 3506545)) (node (node (lf 1843361) (lf 123159664394326) (lf 1843361) (lf 1843361)) (node (lf 12175328519692063694914) (lf 127555966140476) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16443662515) (lf 1008913530189774888)) (node (node (lf 33538124898341) (lf 15570108511) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327403610181) (lf 990899676335767620) (lf 64327403610181) (lf 64327403610181)) (lf 1056863) (lf 113260637421646)))) (node (node (node (node (lf 1089541) (lf 8264898028930557345808) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 108858027212870) (lf 1433647) (lf 1433647)) (lf 9076798001593970114710) (lf 8658067553)) (node (node (lf 13892706439) (lf 864783491727261736) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648923) (lf 114355115524104) (lf 103916399648923) (lf 103916399648923)) (lf 1990885) (lf 3342661)) (node (node (lf 14832345243) (lf 12482723892) (lf 14832345243) (lf 14832345243)) (node (lf 565315) (lf 103365233573926) (lf 565315) (lf 565315)) (lf 132507057873069) (lf 1335363)) (node (node (lf 100617059360903) (lf 108858027065352) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 134154378182736) (lf 131405532717255) (lf 131405532717255)) (lf 2023639) (lf 878304194132918326))) (node (node (node (lf 891803995751956615) (lf 9664692240) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1089971177395601554) (lf 120952655151192) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 121510733373595) (lf 3244301)) (node (node (lf 5570453523) (lf 117659019165736) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026797) (lf 8117414146134136815628) (lf 35738222026797) (lf 35738222026797)) (lf 7852564549) (lf 3359063)) (node (node (lf 221199) (lf 8265006138411358617658) (lf 221199) (lf 221199)) (node (lf 118211393151111) (lf 103365502009386) (lf 118211393151111) (lf 118211393151111)) (lf 16040943791) (lf 89619862355984)) (node (node (lf 57728185999397) (lf 114355585286180) (lf 57728185999397) (lf 57728185999397)) (node (lf 7583965201) (lf 846774592386596914) (lf 7583965201) (lf 7583965201)) (lf 140753999134904) (lf 963877535123947578))) (node (node (node (lf 7453250302387237781643) (lf 85770228891676) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633258023) (lf 846767993437601800) (lf 65424633258023) (lf 65424633258023)) (lf 68725987057693) (lf 3178789)) (node (node (lf 5838921751) (lf 837764092583641132) (lf 5838921751) (lf 5838921751)) (node (lf 68723570810925) (lf 720932) (lf 68723570810925) (lf 68723570810925)) (lf 16040911047) (lf 3490145)) (node (node (lf 2214830097) (lf 116562057658446) (lf 2214830097) (lf 2214830097)) (node (lf 5973352517) (lf 114361557975096) (lf 5973352517) (lf 5973352517)) (lf 141303419314385) (lf 89620667662364)) (node (node (lf 129204361732267) (lf 13288333382) (lf 129204361732267) (lf 129204361732267)) (node (lf 8043744303020015894674) (lf 1098981670956761148) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 68727329366109) (lf 14362894422))) (node (node (node (lf 774698310208405636) (lf 6420241649148895789096) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1405154423445291048) (lf 1044932977064558600) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 1843423) (lf 3211577)) (node (node (lf 6107144219) (lf 864785694777147436) (lf 6107144219) (lf 6107144219)) (node (lf 1581247) (lf 936852081955274788) (lf 1581247) (lf 1581247)) (lf 7315742763) (lf 3309941)) (node (node (lf 1335331) (lf 131956025983066) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 114362363281476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16846315699) (lf 837764099630121004)) (node (node (lf 59927477723179) (lf 936846585403932722) (lf 59927477723179) (lf 59927477723179)) (node (lf 14295916741) (lf 9003002007648207601732) (lf 14295916741) (lf 14295916741)) (lf 909407) (lf 981902379597906006))))) (node (node (node (node (node (lf 1204357) (lf 1008926176385433690) (lf 1204357) (lf 1204357)) (node (lf 59927477723149) (lf 103360469073980) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443416773) (lf 9003056051943247773766) (lf 16443416773) (lf 16443416773)) (lf 2105583)) (node (node (lf 1140973575) (lf 94569274638376) (lf 1140973575) (lf 1140973575)) (node (lf 12953526441) (lf 1044938474622779400) (lf 12953526441) (lf 12953526441)) (lf 106390194929471084095537184) (lf 3375425)) (node (node (lf 14698127515) (lf 8265069181109560524844) (lf 14698127515) (lf 14698127515)) (node (lf 11806208975238779568160) (lf 1098981670956531748) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 15906726059) (lf 3219847)) (node (node (lf 1400995) (lf 76972189384712) (lf 1400995) (lf 1400995)) (node (lf 1053962173196812426) (lf 134153572876356) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 68727329169461) (lf 1008900885470511148))) (node (node (node (lf 4630814725) (lf 8264916043329066860560) (lf 4630814725) (lf 4630814725)) (node (lf 855780147877691534) (lf 990902975072010314) (lf 855780147877691534) (lf 855780147877691534)) (lf 1549291054346977364) (lf 2105585)) (node (node (lf 10035389073414974177288) (lf 1080956277062271016) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 102816351084699) (lf 1099005860212703240) (lf 102816351084699) (lf 102816351084699)) (lf 1892515) (lf 3342667)) (node (node (lf 12684894365) (lf 105561438289972) (lf 12684894365) (lf 12684894365)) (node (lf 1663171) (lf 134151559610406) (lf 1663171) (lf 1663171)) (lf 131957302050988) (lf 837759150552727568)) (node (node (lf 8486285992611741450374) (lf 127550328922120) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125265038) (lf 127558113624156) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16577781943) (lf 963877534855512118))) (node (node (node (lf 5033271307) (lf 756690507627036700) (lf 5033271307) (lf 5033271307)) (node (lf 33538661834789) (lf 9395339272) (lf 33538661834789) (lf 33538661834789)) (lf 9224371956933029675162) (lf 3457297)) (node (node (lf 12013723795) (lf 7822347321140702724136) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860085) (lf 1044926379994693668) (lf 68723570860085) (lf 68723570860085)) (lf 15638241477) (lf 3391835)) (node (node (lf 1319063) (lf 123157785346106) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 127554758180906) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13577380161132323242088) (lf 878301993364799516)) (node (node (lf 12349415590) (lf 12819185706) (lf 12349415590) (lf 12349415590)) (node (lf 132506252353681) (lf 9002956961756329164850) (lf 132506252353681) (lf 132506252353681)) (lf 8389615731) (lf 13087801408))) (node (node (node (lf 9887652990688889487364) (lf 837755300919853084) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 100617327796375) (lf 12616957960) (lf 100617327796375) (lf 100617327796375)) (lf 123709890977949) (lf 3326245)) (node (node (lf 12282159251) (lf 1008900880973856812) (lf 12282159251) (lf 12282159251)) (node (lf 103916399599773) (lf 828760191729549348) (lf 103916399599773) (lf 103916399599773)) (lf 9076870068535266164902) (lf 3244397)) (node (node (lf 6510092321) (lf 13825441870) (lf 6510092321) (lf 6510092321)) (node (lf 7046995977) (lf 107764756545596) (lf 7046995977) (lf 7046995977)) (lf 1153054011597586640) (lf 837761900606865448)) (node (node (lf 129205167022219) (lf 14093639762) (lf 129205167022219) (lf 129205167022219)) (node (lf 48933972369477) (lf 8560181070686570725444) (lf 48933972369477) (lf 48933972369477)) (lf 114852675792889672658419772) (lf 16107724912)))) (node (node (node (node (lf 1204359) (lf 1080987068958376032) (lf 1204359) (lf 1204359)) (node (lf 130304812884109) (lf 936856481008582724) (lf 130304812884109) (lf 130304812884109)) (node (lf 103367511432038939215052822) (lf 1098999263142838360) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2056383)) (node (node (lf 9731956875) (lf 8043555127638289121320) (lf 9731956875) (lf 9731956875)) (node (lf 1531963) (lf 1044942872669356040) (lf 1531963) (lf 1531963)) (lf 123709890896033) (lf 3506497)) (node (node (lf 8043618171440365453450) (lf 963864886579478572) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 1044943972181000228) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16846250155) (lf 3506557)) (node (node (lf 88255274414894044026257412) (lf 778248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 100949364644900102929432590) (lf 129755660517446) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16443662549) (lf 105564055535668))) (node (node (node (lf 2617319431) (lf 105562780467216) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 114355585351760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 51133398212635) (lf 17248952513)) (node (node (lf 114908697059469) (lf 7084387486198430908456) (lf 114908697059469) (lf 114908697059469)) (node (lf 7010609527555859234970) (lf 6936741460621285212172) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1990819) (lf 3490127)) (node (node (lf 12684861581) (lf 16107044916) (lf 12684861581) (lf 12684861581)) (node (lf 125358554259650) (lf 8560136018197622521894) (lf 125358554259650) (lf 125358554259650)) (lf 7584211023) (lf 927831143100301328)) (node (node (lf 31338833174565) (lf 9396019212) (lf 31338833174565) (lf 31338833174565)) (node (lf 7583965263) (lf 134156257230956) (lf 7583965263) (lf 7583965263)) (lf 16577798329) (lf 1008913531129298998))) (node (node (node (lf 11476770955) (lf 94568469331996) (lf 11476770955) (lf 11476770955)) (node (lf 64325524332597) (lf 103358119837704) (lf 64325524332597) (lf 64325524332597)) (lf 53332555817045) (lf 3391773)) (node (node (lf 1286291) (lf 8265096200508301541416) (lf 1286291) (lf 1286291)) (node (lf 35738221977645) (lf 936842186350477348) (lf 35738221977645) (lf 35738221977645)) (lf 1099008067021611204) (lf 3277149)) (node (node (lf 1269903) (lf 116561118134336) (lf 1269903) (lf 1269903)) (node (lf 4765294601) (lf 103366038880306) (lf 4765294601) (lf 4765294601)) (lf 13577380161132188991568) (lf 10940022812)) (node (node (lf 15570763945) (lf 11946156082) (lf 15570763945) (lf 15570763945)) (node (lf 1080987069898670224) (lf 9002857885863061717048) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8255135803) (lf 13825761358))) (node (node (node (lf 95118293049483) (lf 113260167282716) (lf 95118293049483) (lf 95118293049483)) (node (lf 9076653869361651826838) (lf 13959299080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123160135155868) (lf 3359023)) (node (node (lf 14429905047) (lf 8264961094718503436332) (lf 14429905047) (lf 14429905047)) (node (lf 864795044787617948) (lf 945853783786012708) (lf 864795044787617948) (lf 864795044787617948)) (lf 15638257833) (lf 3375473)) (node (node (lf 15100813469) (lf 131955623329876) (lf 15100813469) (lf 15100813469)) (node (lf 7047159817) (lf 115461338054716) (lf 7047159817) (lf 7047159817)) (lf 16577896691) (lf 963862690173468712)) (node (node (lf 8633913990596238000266) (lf 14764728412) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135158341) (lf 945863679793578052) (lf 64327135158341) (lf 64327135158341)) (lf 114852675792886373586534460) (lf 1008919577168183374)))) (node (node (node (node (lf 1335443) (lf 6346436645261274316816) (lf 1335443) (lf 1335443)) (node (lf 1062952877763674252) (lf 1044942872669577284) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 999917328870719638) (lf 1958079)) (node (node (lf 11745222795) (lf 783718697629237288) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558541550665754) (lf 1044943972181000200) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 106994141370981130044981282) (lf 3227973)) (node (node (lf 85837127663781805736280076) (lf 105564793733166) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9445602264933595545760) (lf 8707628905994274553894) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 68727060930605) (lf 3408255)) (node (node (lf 96218610196615) (lf 107764957872136) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967751) (lf 120960238452816) (lf 131405666967751) (lf 131405666967751)) (lf 7986667575) (lf 123158389325876))) (node (node (node (lf 11208417415) (lf 119856431841296) (lf 11208417415) (lf 11208417415)) (node (lf 133603213631667) (lf 990907373118521426) (lf 133603213631667) (lf 133603213631667)) (lf 138003542139091) (lf 3285391)) (node (node (lf 936836693155233932) (lf 864783495753891880) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9224227823600260169882) (lf 114358605185036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7852630117) (lf 3277139)) (node (node (lf 8117414157133615939724) (lf 105565330604086) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 990883183661350950) (lf 1630279) (lf 1630279)) (lf 16175194343) (lf 1008895936393117712)) (node (node (lf 57728185999399) (lf 778276) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434513) (lf 7748461271151486107698) (lf 62127843434513) (lf 62127843434513)) (lf 17248886969) (lf 12483584058))) (node (node (node (lf 11476885643) (lf 864776894657495068) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 127550328438792) (lf 1499191) (lf 1499191)) (lf 68725718605853) (lf 3359007)) (node (node (lf 1745053) (lf 95669054717996) (lf 1745053) (lf 1745053)) (node (lf 68723839311917) (lf 13153894436) (lf 68723839311917) (lf 68723839311917)) (lf 16577798375) (lf 3375457)) (node (node (lf 1564823) (lf 131954281152576) (lf 1564823) (lf 1564823)) (node (lf 7047159879) (lf 134152364916786) (lf 7047159879) (lf 7047159879)) (lf 141303419347177) (lf 963877533110681628)) (node (node (lf 90068884532266470469812234) (lf 13154902084) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020456222141603906) (lf 8560181066288524214332) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16846250171) (lf 14227767363))) (node (node (node (lf 95118293049477) (lf 123155772080156) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339772813353) (lf 15838576648) (lf 31339772813353) (lf 31339772813353)) (lf 778331) (lf 3424567)) (node (node (lf 1269787) (lf 837764097012875308) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 936849882931986468) (lf 516155) (lf 516155)) (lf 1080992019110461608) (lf 3539313)) (node (node (lf 12953329809) (lf 131955757547606) (lf 12953329809) (lf 12953329809)) (node (lf 12175256455500754599946) (lf 129754989428796) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577880275) (lf 1080956280485314600)) (node (node (lf 24741897609229) (lf 15839256684) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045637) (lf 1044942872669519940) (lf 64327672045637) (lf 64327672045637)) (lf 1007727) (lf 963886879429279828)))) (node (node (node (node (lf 2483101701) (lf 8855193839290336739344) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 1062958370959122502) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 53332287348821) (lf 8658067521)) (node (node (lf 13892968591) (lf 11274715176) (lf 13892968591) (lf 13892968591)) (node (lf 138001394393267) (lf 1044949469739221000) (lf 138001394393267) (lf 138001394393267)) (lf 1876163) (lf 3457353)) (node (node (lf 103914386186381) (lf 954865381221548084) (lf 103914386186381) (lf 103914386186381)) (node (lf 614467) (lf 114360350015526) (lf 614467) (lf 614467)) (lf 132507057823917) (lf 734172510832263184)) (node (node (lf 127005875364007) (lf 114355585286152) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 14764703832) (lf 113813078204559) (lf 113813078204559)) (lf 2023607) (lf 864791194952532022))) (node (node (node (lf 1140924423) (lf 6346436651858344083484) (lf 1140924423) (lf 1140924423)) (node (lf 1089973376418857106) (lf 127550328922200) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 138003542139035) (lf 3293453)) (node (node (lf 1237139) (lf 119858042454056) (lf 1237139) (lf 1237139)) (node (lf 35738222026781) (lf 8707709956493916209164) (lf 35738222026781) (lf 35738222026781)) (lf 7852564517) (lf 3424599)) (node (node (lf 778267) (lf 864793391358541882) (lf 778267) (lf 778267)) (node (lf 1035945575865442498) (lf 107763548586026) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16040911023) (lf 756694358065217564)) (node (node (lf 57727112224777) (lf 6376063012) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192721) (lf 8117414167024857743410) (lf 62128917192721) (lf 62128917192721)) (lf 135256306679992) (lf 1008908582051905594))) (node (node (node (lf 1155085) (lf 100066027552796) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 1044926379994693640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 68725718556701) (lf 3195173)) (node (node (lf 1237139) (lf 864785690750517292) (lf 1237139) (lf 1237139)) (node (lf 68723570810909) (lf 14764703780) (lf 68723570810909) (lf 68723570810909)) (lf 16040911015) (lf 3514795)) (node (node (lf 4362346525) (lf 117661569302606) (lf 4362346525) (lf 4362346525)) (node (lf 7047094341) (lf 12348751928) (lf 7047094341) (lf 7047094341)) (lf 1153054011731837160) (lf 107212853706780)) (node (node (lf 102815948431499) (lf 13557555274) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929188018558074372242) (lf 8707854098070271393852) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 68727329366077) (lf 14631067738))) (node (node (node (lf 774704907479523466) (lf 774711498374479912) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12953526455) (lf 1044936275599491080) (lf 12953526455) (lf 12953526455)) (lf 1827035) (lf 3391803)) (node (node (lf 6107389979) (lf 116559775957036) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 103359999082532) (lf 1564859) (lf 1564859)) (lf 7181262891) (lf 3342709)) (node (node (lf 303139) (lf 14630748250) (lf 303139) (lf 303139)) (node (lf 129207314800843) (lf 13154058308) (lf 129207314800843) (lf 129207314800843)) (lf 16309182643) (lf 864785697394393132)) (node (node (lf 59926403964941) (lf 990896933328093234) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443416787) (lf 936857580050448454) (lf 16443416787) (lf 16443416787)) (lf 909375) (lf 1008923975214694486))))))
set_option maxRecDepth 524288 in
private def p19355 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18f2361c7070d8519f6383867c8d671c1435946018e361802371c7170c01196e38c86008caf1c4c30044978dc6125a0a1c65b028518d632b8142800318d400046338c660002666c02d08060cd214bc2f7052d0a6617b8298886311dc218440f88f2103a1c7c47b071d0dde18f837686f70c7c1bd4375863e0dd21ecc32107b132f61918cbc863705ec18d4ca988fa32a260cc3231831322e2408c8a9957061c6554ca78652329a63ac16518e9316e3128c5a990b13fc6424c63864e318a624c4bb189131560b78c549877062461d4c69864e31a2199c323066530d61918c3498630c0c6184229860608a2117c303045d0ea624183a883d3061c0f441ed830e07b20f5c18703d5110e23f844286630c8c198433586460cd2197c323065d0e26193838887070c9c1c14381864e0e02583c189160d0e8e24183a2874f120c1d3426b860209aa137c30104dd09c61808270856f0bfc15b42b185fe0ac2157c2ff055d06a60c281a8834b06140d241ab830a06aa0f7c18703dd08e60c48238847b062411e43dd86520f720d1c18503450d161928344883b120420e441b8902106a20cc481083109b6180826c8477062411d423f831208fa0f8c18703e10d1e192834686870c941a1433f864a0cfa1a0c32506810e161938384870f0c9c1c343e186520f8220ac4810829105e2408416862b0bf418a431385fa0c4a248c47d0921112e23f844a888f11fc223444588fe1112224c47f0891124e23e8492996f0a1465b4c95830e325261cc4811871314e0c48c52999700ac6104c2d830a30b2352c02d0d49332629d8564998f031406d46598cb2050a335c7030cd519de3818676998b14ec2af4cc382e202e2660c173063132fe0198cb9034d32f62658334997705d407a4cb98136025c00d4cb78602167c071826c87bf0ca41ef4cb58606024c6184cb382be0afc658c0fb022932be0b086e1022a19563498654890f059c243448b88ea122a656c5370a6a12c2134c30101c609a21efc57f019a0f7a243c4750c4a121c62f8bb899570c9c28884b085670bfc1594ca982ea1242653c0c507c1329627184df0c31328e1038aa899430ca406283de993f0ca41ef4c9d81c609ba64dc18509b6069264cc08904410ad617f82b4992f041409b4c958a22016c0f7422d860608b2649caad156607f455d4c918452300e29f853d0961075e0c0804503ad2fde6018bf706b62f92601c367069e300a18dc6310635323e30586030b81323630d85e89917039420c4c8985fe15c42ba82b6990f00946414c85830201240eb4c8389720cb234dc6d50d3532060a2814d01e931fe0c480e1018e06a4252823c98fb128c25285da98f7126c24e85da977713945dd431785fa18c40bd831698f318c40bd831898ef14c417d8089043d0c3630e82f502ce0b5c186430b8c3e0c2a63ac4750c420efc2444c7382ee0c6260dc07500de306c019801a8b8712dc00f85c298e319b432e40bb8b5e16dc30c40b58176052405a425f85f2097a62dc2f518b531be343866f8e2a19ba327c70d0c9d31b60b98c6b81ca03d2377c62108ea14bc1c7854d0dde1aa2041cadb163e06c4537407f80fe001404141a7830a069a634c05107092eee0c28bba98cf0bf4315827f0635319617e831a827b04f40544c6380a20e1a630c47502ce316c2448c5f8d1e1b7636f86dc98bb0be413c8c5b82ce0c3a62cc029184e006a62bc2ff0bae14d430c4c5588fa11ac2484333805a0cca629c57f019a08f2628c17101e918ee32f87070c75313e29d85628b8705fc1298203031d16fe2e186050b7d313637386609897177428d4c4982fe008c102818e988f13ec28c4c4582fe094c0fa818e988713f40ff8518988301e408c812502b530fe150815a8dcf1c0437346a18d421c1434a4c3d8aae154430c4c3b8afa176411f4c398b5203bc20c4c378b5616c430c4c3580560cca619c5390ac530c629d822c985f013c03c449588fa1252614c327185130b626d81c504ca00dc0d44c2b81e6159e078815a8ac3158430385669853144402d8384984f030405f815a84570c0c1154c25890615041d44c1b82320494037815b017e061403d801b0232049460d4af583122bd21d2c48307491bbe38a86ee98471c1435046a586461a92336c7050cd91ade072815a8c6f18dc35b4c21898e2f6260fc51b0d421c143724bd986460cca352c4cd080e0cd2113c303044d18e631c86a48c8f1b6c295c6f30c8d03a607480ed0035149e295849b0a4d039e07580e700352f3e07080df00350c6617e8318979702240554bc18ac6130c2b24bbb807606a25dcc2f506192c1e061823c95fb2ab41028b4895ef2aa457181ff15952bd6061857504792bce0b48aed81c603d2574c149029e04da573c34d06ce0d8c54a418b82fe062a127c185094a08dc0d5424d849e2b9c57a424195ee2ba4120824d15d92ba65dd824315f92b9e5748b0704862f02127cae7049e09041268af297632ec4127824d15c90f561948bd90fb21f841ea87dc95d309141288ae895f72b541258b4e95eb2bd4573cafb0492094c5734afb95f6091c5dc4bb195a6094c5b24af595ea2ec41258bce976b2ed41d7c3b9075e258a5dac981077620ea57bcbb515ee091c5e54c1d8066306e01b815a983300ac19a4c178052036a60ac20703fa2ab2609c1fd04062b2a608c1670615) (ReplayFast.packedGroup 6 0x27140e2c15702960c0418181c51935375e2518384838b071407a4dd58c26182435285b88c7718ec0c546b98d7219926e9c30106063746272803b0355373e251800d03553736006807a9aa3354408a4dcb842602026e4c4c71999371e02386650c7e01a26e2c04700d1370e09a82ee9b8314142904dbf878a02e26d9c2ff060636ca6dec2ff060634a2491c2bf124536ee37580689b730114034463d8c7a19826dbc131182d36d642b8855058221726d9c04f03d136c630486130b811bb626c83448cc7063c2c586ed0cc536be08882ec9b5b055c0a580f49b5715cc6534da98c12184c2dc4d4f8782353a17bc2f70b9a195a12fc2c101ba165c119827504be0c2c33a86869b4f188c67dc16319f5369634e818a9b47061c0c282289a77189c27a855e9a6b15f469d44938b9a17aa1e3c01b197234d20bcc62d02f20f1c2494199845608b40ee8199096136860ba80e50922181420d4d9f8a620ef42a64d9d82f20f1c6a74d9b8a0e14826ccc14d089534fe0468d3e8daf0b7c49f46c18c0a18442af46ad81161b0435e86ad0dae0e3c2f98d869b2f05cc1894d95821a17642234d938c5216f26c8c08f0122006a6c7c46b1b1b18a464e4ce199c2087a14bc0fb0b9a0a5a6c5c629079a12526c4c6251b0d0c6617483189b0f05941dd848a9b0b165c06e82609b030a246c048d188ba23426c1c1bb15c136063158c6496c329945b081bf15a51946378865098b3013c0c38c5895632ac41028ad297472b745d18205157135fe077841c9883172c6204d7d87b610526bdc003001a02026bcc2ff020a056a6bbc1050569099e30185d30bae2f04258424f849e099a6bac1f7136935ce56a8ab303ee2cf26afc0dd1abd35c633d824c9adf013c66ec50703d931de0b38cdc8b9f058c63b86230cde1a1c10f41d38b9e074a09ec15d0c92194c09e4bcb8c4205945e5419d813606741164d6d81a2036400d4d6b87b6106214cc541053135a6113815504e118c631884909acf143c0f74d658b9617aa341c683022929e61258a788cf7030c11c46018cf61802620c61d1881358e65c822c9ac30ca419384448ce308cc5a74299813e08b20e9c1d318ee19c414c4d5f8b2e097a68ec0f501b22f3a355cd1d0d55045e32a81168d07194c34146718cfe19c2617c029185d357601480789a6b076c11544d1871e0e342688d3506f5356e0c982771635318604f8c609a7b0bfc69e4d59829e02e26abcbcf01e935560b481369aa72ee408b8d518ca61a3a5e5c52f01162f2a6a7c62d092935360b580b298e718bc6394d4b80ea3412080c1010206006a6a4c0e50835099e133823c9a8f13ac020864a9a8b0cdc1c746eb8c821baa6a1c6a9071935062d086189a7f14cc1c64d3d8ba60acc69dc5790c3134e60b68d378c5e0c620eac53303a934d631c84969a6700940344d318a1e07c2697c5d7056933be16c8cee995f0b346574d2d811202a2695c45d0c3a0de2694c50703d5349e03a80b48d6f120435b4d258c3e348e5dc85eb1a431bec344469f8d3e1b6a68fc0d5019e006a68ec6bf081d346e318871099b3059c66c4d1987b6322a68bc02b06611a76333869c9a2b191c2454d13811a0e3a688c62f0e21343e2ec844a8e2305cc38840f981f20452686c51f0961342e039806d0035342621183391a0f165c06e840e995f03ec22e8cae9a0b05c40594d03877e3362680c0e304d933562978cd499ff022c1c7835b0a9933f6014807a99f72ee467080a899f3024405c4cf783b208aa388c28718c9195632a8710988331041bc413d827a045a67ac4db034d33ce265832e99e333845dc4cef8c3e2ee20b7c16f092933b6083844899d701040554ce989ca0d12219c0fd08ae172c2194ce7989a146a2a7c10d0bb211222a4c54f0be61522672c15f19c7188c5dc4ce18c921a3a66fc093045533763128bb899b7024c63f4cd98c4a2ee466bcc5f06f13356045838c99a71bc42a64cd186720e3a667c6910ded32fe0bc8490994705e424a4c9d82de124264cc0930165324636e86f49907024c0ec8c7f8a7608aa630c5410455317629982209897131c197464b8156192c2a64c458c6e1a62620c5eb0df61b6260dc1b915c10c6e17e831a9823050c32d4bcb8152152c325c64b0ded1c6e29c83a68e33022c05547178a7608a238ac0cd0afe08fa389c003001e036a386c02918351c2e0148c408e0f0c0464e470586063242381c185197d1c0625b8c4a8de70bd463046ef87661bba36fc20319450bee17d8c988dab038c63f430b85ea0c2a364c31d19051a4e25f8c44861f189462e421f85ea0c3a0eac2fb043d06060c081d486fb0c7c1be448982c62f2a1bcc4750911098617c826084430bec110418d863e0de20bfc17f0319063e0bf818e87af0bd4608430985ea0c22183c2f5060d0cb618e832c86430c841eb443388ee10ca1c6c47b07191a4634986908cf71a4c33d464b8d26192a0a1c6df0285194e36f86528d5f1b7c35746858dbe1b22324c6df0c91199e34286668c831a1432046d18daa1b4231fc6d50c7d1ae636a86b88de31bcc37846ad8de61ab234fc6f30d3d19ce38186728d7f1c0c35f46fb8e1a1c2a363c70d0d8d19fe386867e8caf1c5432b46358e2a18d2362c7150d891af638a86bc8d531c5435446758e2a19d2376c6ed0df51b3e37686ce8d9b1c04366463d8e02)) (q (ReplayFast.packedGroup 6 0x237630386111a92124426e88dc9d3304640404d59998605546284145828a356274bc14f056d3a5617982b49d27142c0f54e9184e6071a6b4c187030a06246b44e8f83263612746c4d509ed3a2e1dd88249cfb06140e446ab811a0eb43554c0581c60a0462848dd980a39f2425c185038d0afe25284a90a8509ae1358849057e2372135c2d10576212a075c26d04d603ac0d34e8982aa02e2737c45f1cdd3a1e0708c509d0b142c71f4683852e0b3407d8682909b0b7c4264197832e00f2741c419082a03b41a14e8181c60a146284e7f830e061472b4e7d8c220cfc1a18c8b001e2a3c1fd811d01b539ee1468e169cf302840ad4e7788b22412412c3ad104939d602981ec9ce7112c0a6841c8d5703743554e718b9603f4737c5e90cab195408a4e6d899216e2355c3390b2e1aaa300c5cd05f2165c3008d8494fb295c1258a7c9acb051422346ab8d560e3a66bc14d04e13016001834297ff189466b83d697ef19dc1304a8d97ee2a325fcc02706592fae5ff834f17d52fa6013817e954b181c3884a99851631924cdc15f06170b64185463d8046266c31e818a822f03f408b8d6495232fa45528a9906962a425f4cc0517d20d645fc4c05869e0d946024e6b87f636da734c3430136089a40dc81f103620761d9881c9ccf00dc0d44e65898a16f2731c05100f9398608682b6954700ec0d34a8d95462b9c5464b0b8c0e18442e04079800601e2584c12f00fd047e001811e94a32c2c5848a510696294a584c35906ca2c2208fc04d023e020272fc6771b0939760ba849496172954585834f16191a7e34f848a881f0ce42074e5b82aa02ca632c17718c9396630386110b7135be0ca8d6e9caf024c11348f79cae0b4c15d88f69caf23c416388fc8003011c0004e55920a23cc16088f89ca705140a780b299ff22dc17088428e1b06143864043803e010a0c1c3bd19fd00060c18000878f368c1e3419998060662133c60d04cd10be25b842e9883114462046ad87621ab2127c037049d2f2e1db8bca952f135454b4e2d8192394a70ac4c11c59271601189c49b5700941964d2d82c634b2681c1651a0506060ff81809b0718bc632419b81d6066a6b7c0e31c290a5e166829699df057c6774d2b82c234aa643c17518d50c7618e8c8687af18941eb4c01841a35ba3c3c3ff1b551e0e3c183ad0f0d2fb60c4818717cf0bac1798105056d060602284fd03012f9621a838697c704cc06d4a9f984e036a18cc16d06312a56083844686930d241b0835517c90d2654a834915192a5e28084c309612a4e26e8342951f185c308848101da106c545c03502b520ee41d88390762258a41dc3bb075a20c2137c26f07760ee441d426f90720ef44c0419b833609ba544c1c11b0502965ca8a71014a2ae231dc16b0122056a1a9ca8906a62a5c1ad8a9286a72a2431d8a8b06a62a3a544ca89152e2a7c5494a898c762a2254fca9706da2f8a549ca9317d92a5e1b08367069e3002549c36d06aa2f9a31dc63b153e0d34549463b86be0d2454b4043836218ec0214e5382a60544728cd35047d393e241809502b5393636686b490b70aec15f885a84ab08cc12a4cff8a5e022c347868d0c921abc3788cff01551bce31286f28c63022c1db852f071d05ee0bd86309c97016421e83869c5b009c7164e49809e07ba70cc62b1c31391e370869118b53916106807c9c87030c06d4e41895212742944e3f809e07b260bc12f182d38361f58e0c9c7b098c11d4e3b899630d268ac12f05e5162611e82b6885f17742c4442d984637fa1ecc50703dd0c7e22e897e817b0ed404581651a2a02aa000c31f07b202f4000442b885e10b460843d988560f6271cc5751c6f030c11f4df5898237d2000c637000138d6088846e9c6711f423f846c9bab12646ea4e31925a2164229892a9c5f132c6664e2d865a1a746fa470183fe1c02715c575047d38a623e847f08dd01e600680789c4f126c19a4da5804e36941964e25811a0752711ccd3043d324631083bf18ea32442a64cd399a61a32690cd210bd13886001849917b1387e06283dc9c3b14141c04e1b8bb2043415a4d238c3e172c6914e1982e60a2c6324ce9807633a270bc6270b813856140826e9c27156429085030a0202ea708c4d90685383e1298201031d3836215896a9c17141c10585289c13141c2924e078a0a0e12702c511070d019e02380669c0711b42398e01820e112a6ffc04709f606320ebc4fd03fe075a6fec263047937ee07284169aff16a46bf4df9893612641c883431bef00341c24df5804e063a60fc04709f6307c0c64df383be04241574a098052036c009808093ff282412389fe9be310d46534dc3841e0bfc17e8dc29aa7057c6a9456d841236ca1ecc0bd0ada0f626f7c4c90b2537b628982129bd7003403e4de9800e004c03d4de785fe0bf4175807505d937960e281b11319378e17f83010cf5313617f830313b52716102818a8e0313f43804997989a14620e2c9c5038a265a6f0c027004226226efc21b0422141c0f84dd5894614a26e7c2ff06020c0c0f58dcf03d1265e6ea899713893776251852098d314146344ddb822211ca64fc573018a0ffc64f4dd3847608e4252800f0355265e4cb89f293b7013c0f84135826a084a4cdc04500cd265e4ed89971ba60d344cd49db86b6374c4ed4dd98a22016c0f84dd59baa) (ReplayFast.packedGroup 6 0x28741aa89a286770cec1b484d90d950cee19d89a706ba0d0a1cecee514250cee774833b19460f6c4d3832f1db10cee19d8ee886bb000c5ec8ed88677328c1d58eed06761844306839d1b32106219dc0e507563bb419d83251946269c20c860b0b420e7c1d2837f096200245ec835d07563bb44d3841919460dfc19284750fc6135a1cfc14f073e112a776c417082a055430883a69d6b3ad4258497388f211dc4b9435d86d20d72651c3ab15563bb250bc62919450d7651f835d142d3bb623a847712f510760aa841c9a1f04346874eeb8ba217542584ee988f211d44ba4ee780b20e1a26bc4d70b4212c2772c3f314293b8e28284b08d731ae4190437d88f611dc02484ff06f9269e76c84c706d21b2e51f836b134d0db61ba86cb1c990da61b4836d13453ae63138eb89407170c5014ee1983e161c6244ed588f611dc76a4edf87ea0fdc51e4edd9c9a27ba76bc3fb194d37c61fd8df09c9b11dc23a8ed6864311dc23c85690641118623b84790ad20fb42308e4d0641118623b84750bba0fb42304edb87d2284a76cced914260dac4cc4ed986c20d744d14c4588ee11e41f78569188a1b2276bc5dd08c13116622832086eb11ec23b84fb06e93b5602383768d97308c3654ed38b3a322a768c43907c20f742d08d489a07117416c8d029d9f18a46544bff82ce2ffa2cac3010b3e1862130c5950c2209840c8822c9a1b14746864aa38a762a8a766c6231d61381602d8e0498e300ec6384ecb89e213b425840158012005403e4c1d983a06aa638c4e50685063e638818e9d93169420d4d678546359a11dcd35047529ae1a58a6a8cc712fc3314ec7801a025c0d48c308af715ec2bb86189d8b132c5ec4ec389b606a2760c28b063515be2b8856f0c3133ae0b183b119d531763138c4e811b023462e4ebf8b3616642584ce182c6338275ec59f196e0a1471c8d928c97058c04586230a5e0edc3254ebb850a1c1a75cc59d0b71338667080aa9adf167c6b74eb7878214e43168564891718840b283bf09153ad600a83869d67167420d4eb18a6202245244b41968229c45d0836716fd2e1e5d28bab07e22e1a5a0cb4106de0d8c534494b867e252c709c4e10c31351e5d2824916a5344e674822d0a82252a081c0d5019e0c0c65c815b0206347a678c16304bd306e0c2822e982b058c0e04b2f82c62ee2596c1630c46060c5dc4b2599e202b257ec4a51d392be624c84a30a452bde1db8da6959b05741708065022d0cc60168330958f14341c04ac38c1a180c2af4abf8c06182c2dc4aaf8c1a180c2b14aab82ea12563148494954713d4549c6270ac922be28180ba90d7210c45b82cd115d216e42d886a849f031c1274a7f8a66344a4e2c4bb1389297e2728aa2885711dc2154a4d8986384a524c3bd1a8d260613c8938872f0e5c54944d58aa213521d7c3af157d259657b8a4d15fa07dc55d466b838619ac34543af982a0ebc55581f9155d0ebe1028a48875b26041d783ad12c9296e261852493030ebc4c04447829a111a34bc6cd0d2d29662aa80b494af137c0d241bd837a3aaa526caf703f22bf2524c1ff040e2b322a5c92118a1150e26e83970a8507060de8ce2837f059c0b08842837b333c2a541b7837629620d9c1bf0366295c52481b7149906ce0d981bd035e297a0d9c1b314fd06fe0df81c1036a06ec56341bf837e2b0c0dc8af8837f06fc0d88b2c836706cc52d458d8ad6163253acb2514ea2cbc5254b25964a306c5604b25837e06c45924eaf94ea06f45254b2f837e06cc52c4b0396062a1c52781b314b92c0e5978b0303722b12597c1b1037e2cba739ca7714c3292c0fc8a6099cf29c459081b115b933965c58b7f069e29c21a4cc1306912e0e5c18c1396fa0dac1ae8a6896fb29bc1b28b7c9707304c5ca44d589aa130c27b435f86be29bc5cc836716f90d7e5c1835f06da29a25c1ca7506c22e0a021c865028a02e47278e9c805f00bc0214c1394e20d845bf4bad840a339a5a5c57f1ce52d2625d817e968f2b6c1028ab695cf2d245a54a8d951a2b9c5a0ca7506ca2e0a570cb4115c12b9e1b78ae714d12d065a381f917592cfe59f81f915ad2b6656c81f916812d266098b4903ea2b8a669c1fb182a2d225a5cb3d16ee07e456a4b058c46334c6724abf957e2d2c0fb8b049d5b002400a80809d07184426e8e8312953aae311821e8a97188c2a54ea982ce18942458c5f18ed19566678ce28c7b07dc31e45eb8b9a03ec32a85ea9b9b35ac2374aed82ea181c3088dcc8d3f14241c98380850305d41408aec8c2b185c30a850b03e21a7c029815a97a30b1c49d46e3830e084233fc2330dc619fc14b42c5858a0b1c4364a8195022f42753c5010a413a960b3848a9d130ad471b45e58df61792739c0cd07c1396e1768212867b0cf401e4dcd9a920e5c24a4beb8012005403d4a9d800637324adc60d0c2239ca49ec1df00b91a7e02b8a9c86e31a7c1b8486b90d624f4166895a8c0311e43004bd3812200f2540cbd306c60dbc5404bd397a60d945434bd197b62f441b38a84953b142c0f8434986922fac54e494b89ba0cfa490c1471cb5219e15d82d105a6219a432c1471d11216e42d894b10ca0b7c4904ea3830e085210bc217056607c2750c6170c2a3a4e026804b02b530fe30b86151d2639d461f4e9f81920a7411c4e9d806a0d0a74dc05702b5))) (q (q (ReplayFast.packedGroup 6 0x662f286d880173c7c005832306520f543268ecf0eb6127c20485810f2e204416f8143101e00646b0880704aa194c38784691e45095607e86270eb204543e3815d0516319439c40198c9a002c7678143101e127c40883d50eb61e5c16f8329064610242c084ad00320c9c68784430f8208fc65b87af04660a5c340867304aa09cc13b8c8f09ea1dd20a1c64d00163b3c4088797064a0f543ad840b08f212b400c83270652050c30d840d1a1e110c3e0823f0b8a32dc3d785970cfd1036326800b1d9e127c408861b02860f543ad879705be0ca419184090b020c9420584791ac2201c07e85cb191a1c3c3848685081a195a327c2771d1d058622981610c3a39c2205c3d500160c8c19383290eae102c3fc84090b021e54327880102c2201422e861d05be39c43fe8d0f0f7a38e43418cb704661e9a327c00b1d9d102e1f1849e87ab035c0058d8d0816035c1ea464d88461f7224fc3d50fb910a620285be88173c743fc42e38436085417181f08463188c2a641438a5e14c43f88c090f19002e0a1840b00161f9420f87d9046232dc3d1842901ae11ba214c3270652343c3dc82330f25050e205800b046211e422683d508d611943a987e10fd632dc2e587a305f2165c0a1872d1b3a1f9c792861b0cae10a20a1c0dd05f2172c07e815d093e1f446048f210f161f9c29880890c36050a24fc15d01ba0be407e8479011618d4214c64d1e460b643ac43d588421f62192c2f51e45002e78f87dd064a002c78f83d50852035c3a944298fca107c3ec43d58fd610a43a98cc10f8e1f643278c0f093e1e4c16983d48c9f161c3c9442988d61d4a205cf1f0fb9002e00583250852248a005c40b064a002c232892302222d12005c1110fb2006400583e301b5102e78f844d064e0ca4205864f10021ff40b08d0f0f7a1a0c402464f88461f92214c2d905a21e6a0a1c4770286196432d86c70819102e2148e34864b3c7c5f18325050a04cc14587c704e60ae4226840b0eae057c33a864f0d120c1a33ac327065232cc3ac87bd1a1e1ff2205c7c70572113419383290816357c3a3815f060e1a3c3298cb30eb21e7468787aa88171f1c15c844d0cf219d4329868708161d643af861f06111d660af80fd0229102e15c87c708161ff440587ab1abe19d434383d71336201c235875888d3172c30f85e888170c9c1948d0f08d20bb2192c4ad00320c9c1948133064a08f411f8d0f0b3e10146c9846e864b1e4c19283290fba2bac202840b04a22bba205c32506522f1c2058bc495df2ecc2058bb695d70c941948aef08162baa55ccab915b92d1622687530fc21fac0af80fd1aa233ba55ccb4503ee2ae20a9c1530c312c8656e81af16412fa62608be89e5704141574da589823692491ccc10f8d219e4918866893f12b424f8d8f0b252f8e00c800b17c50a0e2cf82829e530c8c1928ce49e4f13040c54f258a6214bc3c58c090fa132ee30586030b7910c607182851975103620684309e430c94193853907820e8a6b0cd611e421d7a791ce190f8d0c6631583189e432044229880a96ab2d545d5824b15bd32be6578d2a9ac3358422b845d100d35863ad84510eb134262c38e6e981f119c6b04c098a823022356c3391a12108c3564c09864a0c9c04f83a897eb30245fa83ef181d3c7e19283291bf53c76194842508423b4c4004f1b8a720e8a6b0c1071ac131060b382c11881309604f8c24862b09fc18a4c6784fe167c136814718cd38b624c84a509da38b278cc1691af1248e16c8db490cf36d4433892286e30eec1b84c7b888231ea6e6cdcd08e53c5e26488d49e2b05dc6334f138af60f8249ec109127902de04a83c5016d3c4628782a303e13c3e28085030c3139e67498e789bbb12646ee48d5980612c4283822a9197232c1da88d482df18a40b74f0d85da086a69bc6271a6d3c2e10d804f04253c2630286110ac9334e314859d0b81324e283820d1c912b8e0718e6695770ae46698c928dbf1b7c571820115753c1e0f08f058bae0ada781c4f11d7d3c0602a839507053bfe21d8ac69dfb06a464d8033045537e620183309baf37e41c88bd9000600146eb83429df710d41f04ebb8b3e3aea592c16305aa0194592411788ae045a660c62b1981267624d899c9b6b36d443382c510c13be61fb8daa9c1f10d43c34d418b6a071a240c4811a81269e24e8520827305b44d340ad897e383a053c0a7027202b26a9c61f01fa115c6a94af781162bda317c62f18c93a6e24c84a50b2507a60f480531d352c6e0d781b114c906de0db8b1a9def128c254823f01d53bd63e387c500353bce28283869de313bc27984b09ddf12ac250852891e73bbc48282c111e53bbe16b82bd12913bb60c389650f013b9676c8ea29dc704cc10d4ed9895612842904c1b830e306a141c4f50c4e0a0c2e04e2d995a157a4cbc4bb132e271228dc20b1b7909c607183010c3209c41558e2c89fb13f428d4d998ab2149a62fc4cb1b8116462458c5f1d55163e2c8858f096134de65685649947136419f49a785d234da4cec4a90b250da6775836908911b2e23d847512c5168623c8872874b04342ec82b2873f13341974369864e1324771435d82ea353a19dc33b0c520eac72e833a86ab0d541fa83f307d2285421a8a1086ab284c1f783f7146a10d451e43518b3a106219dc33b06aa0d441b5899c86ab) (ReplayFast.packedGroup 6 0x179416c82df0efe1f2422b8291042217940c2825f16461284255852108de36745f5425f8bca0a3c2508185030e2b2458b8b3904be2cd4642866d0cba33346fa8b328523330416c877f030e37b212fc00b095e128425584a71d69063e3cf82d90e89045e3b482d90e7d017e660801500be063c0c981170ec1017e0c48187055e041415885c504ba17943cf877b0f521d140af845700bd063e0c28ac503122ca40c38b15055e041415885c50bca0a3c660818f022e097c13b824b16562cc42da8b02822f06240c382af020a17943b487710e7e187c0af811680bf354c02f8d2484bf06240c382af020a1d0c0c3818905621714660825f05221f140af8d248523179422b87de84bf0614660828f0bca06240c382b10b8a0abc0828b1516522b146f6818f8efe1d843c2874104f2115c0af8d53093e348c011824b097e063c0eb425d831206140c382b1055e182c66b40fb81f6342202fc51300be086212dc1b114cd08ce02f8674802b1e240c281871cae0052101c0e51d6507f60c28a74802b07f43c48679002a1a141e741fd8f1209740fe8e7f0766080c1da86850e7507f612e86830f1207f40c48185030e39fc6d182270e421844303860d029e05546b482b70e221ca40b3872504661cf4391825f04ea2ffc22884590e6235ac39a42338e521c9c160873c83fb1a0c3c48189030a061c6d182270c2218340a78d69056e07f43b3876504661d8a0fec78903fa368c3088d690c0e096c388879e84b71e246d18185030e07f412d81890c1a089c0a782b70f6a1e3c119c23316a1096e5528da283fb097423a86830f1219e40c2818703fa0a4c1488b2d1b46089c308852d010a35a412d87a4852307f40c4818716a20a445a1429384061a143bb82930582204a149c08b02ca06140c38da3044e1844296860d029e05546b487b11d22189417a83d717fe1a3c22686af071e0e3419b83730836112440188090b2e037421541fd8f1209740fe8189030a061c6d18717044e183474b87c2840719e40c281870e2e1fca0fec67903fa336459687bb0bca1fb422887f483fb19e40c382b90cfe1eec0fe877d0dc6084c02f8513179507f60c38293179607f41018ace8527061c0fd8201159d097600a87890cf21fbc34187730d0a2034297847b031206140c38e7f1b46089c39b83b30c22181c3068085029e35a415b87ad0f7e096c38887ca84b70be40c48185030e188c0b18b5116862c7c149829504b609746084685830a061c38b46838f1206140c387170f1219e473f86830d0a0ecc39d83b50fe51a160c280828d071e2473f8015030a20341d980828d03022c67043b3802a1e2433c868107661cda340c0150f1219e41df83b70fdd0ece1d9872e8307058c31181828cff06240c382af0562053c3068c1a8cf3027c2a08c1a802b1e240c281871cfe368c38b86070cf2327476c80150cfb3a8c77646798f1239fc0c281870e2e2fac76c8ee51dd900560c381350029045e0c382130422144c02f81168ceb144c751467397c22c041258bbe8bf73bbc4b245e5821a17922f8c4a1095e164a2f7c00b016a330c0488d0a8bdb17bc2f885ec881f0ce435486bd071e17ec2074325864a362232fc0951b7d1966098848380a233f21d1c5530ab615ba11dc59b09cd005e005809d013208ec00b84af1a3d005e11d835d013a026400b83a30732120c06b8330893f187c69083088907002c06b8d1f19ca120c3ff84210ff5120e21284230fed0e8e29c86270aca002c29c809d02b2120c05d84ed09e20d141d1850d1d9600241b8cbd90691005e11d835d05160a3404a809d013205547598337093e128406b85931d7213a400b80091dea1f543f1872b0ed618940b3842500820dc224fc00b0476027404c8d1e8477055411d8eb30732120c29c862702b23b4c2bd859d06ba0a2c1468273012a021424f87e30e561f143b583bb008219363128ce0893f002c313848302b214e430c85651d96140c2b1446985a621ea11dc23b08d20e6404f8285013a0a340d18099093e191e53a876a893f002c6b68331151908ee23485390c4e0a2c142809f012a02640ac81550292120c2ac80bb0b6a127c2e8823b19fa0bb46ef82f303d2259447088f715f62de22e8c00b0ba6175c765449f851611a42ac8095029e061c0c48beb093e0abc75182f2895b092c33143f187ea0fa45f843e587e60fc41f28bf288d30d742348539013a02640ac8483095a02ec2768345074614341c344ad8a722a4a234c00b08d212b4326860b0baa174476580990c4e02742dc86470cb1196e16689268cb3053c64f84448c9b002c23484ad013a02640a4814f0892353c323cd6d08e512b60a784ad093e17960c481870bb20ada24fc28b050a025424f871f0e961d243a1875d0e8a33c43aa44ad802e002476983db01b5127e04a828b095a027404c849e895b057c0ae8728893f0a2c142849e84bf1c9439487230e7a1c9c12f873288d314e4313815909060e5423480bb0ac9127e00b80090f223bd43ed87b70fd2097c3d04469872a0dfc14580950ba21764176800b0a72189c6198bc10aca14a47658beb0dc510363118e228817130c290418383063aaa1eac5330d550ca63138a988647189419141b7963606da193c67d0cbd0c9632384888647391c75242978a72157a12acb3b15a607e45b14143859a32c2005c00b1e51)) (q (ReplayFast.packedGroup 6 0x19ac10f47cd852616123e5cdb510b6179c22e89268f931c7422447c785fe174430c47c58b7a166411e47c391ce108c47247c18c7635ea3dfc7bd0ac2332c05a47bd9c7602d23ddc3c518650a4e13c819305251ee61dd83228f6f0c142f382ed16b11ed618080e302b5042e009810b1876112a3d9c1710126056a3d8c29b0e291ebe2328d6b0c0a12423d6c411086e10e430c847d072d15fe01b803302b50336066857f1bf91eae3c8811902b51ea62028db68f4f015c0ad47a5811614bc524475581621af223ec47d0ea91cbe23e872e89bb11f426e43a388fa0e8a2b5c47d0ad51e8e23e8e788f4311f4787479f88fa3c4a3cec47d1e3107a623e81e884e311f4138479b88fa3942081c47d02051e6623e8e928af711f42bd456f88fa15ba3cbc47d12951e5623e8c1c8f2711f4457459588fa16523c8c47d153d18ee23e863a8f1f11f4526478d88fa34d23c5c47d1af11af623e86bc8f1311f469e470b88fa1c2a3c2c47d194918e623e8638817711f405d478188fa30da3bfc47d18791df623e8c568ef711f4615456788fa159a3bcc47d184d186623e861882b711f40ad477595123aba3b8c70f0b791dae23e875506851d9e16c8bfe8ebf0efc464475d894a127427b447d8eba11f471989f08ebb035c23e8e2913e11d6e00981ee8e4b078417646638046198a2c6c4bf0496163234ecbe909821a745fc447f88b2113c488447d8e4a035c23e847f08ab1d6c4bd898308aa25b23adc75b08b2113c4bf475b92e211444b5472588fa11fc22bc31f130625ec22b8876863f0c7c43d845110e90c7e229831e8e4312a424e85248b9f000c6f5425f89ea073a12cc59b0b3218443848d3a84670a142cf8ebb0b82136c0d38af30e25075604581d483fb161c22f85e8837b1e440de81fd031232dc3ae875f046601043b54233802a1c840c98724837b1d6c0de41ff8b3a16f20dec1bd03fa00540c48cb70e4a1d740ff81930ece0a3439041ff8eba06240ff41bd84be06f20ffc25916ae094456841bd83fa38643ae8189196e00540de83ab15561dc40c987790f6106f600a808900be0ae43be81930f3e1ec40b187750a6208cc2e781bd1b4e07fc3bd477d802a022402f82b90ed21ddc0b187750a6208cc2e781bd1b4e07fc3b0475d831206143ae477584f609d43b2475f83121d7a3b3c18904d32d94569824b169907f63be8e19031206143b581fd0b6a1d9c13487750f3d1d9e0fe85b50ecd1df60c28d4103911de61df87ac8eeb00540c28d5a8ee31ddc39083bf0ee51d9e0c281b704f62b4a3afca4b14f2298a3aecb191582092c5934233802a0224298805f057230541198da68eb713d473e4759898a164a3abcdef0b721c3452d475580722a2a3a9c45715991d2e08685d91b2a0f7c159474980ca33ea288c05b0a2207b2054c0a90be6350c3214747847e09323a2c09d003503ee2e680fa80e301ac03885fa8e870edc40e4741809e391239ec4a709b6136401e801a8e7713c42e8871d021d1ce615282ec8e6f1c74156810e8e6b013474c45bb8c22181c2dd473387f632820a3c4650922051c6b54731883e3aa2397c4db030a13142d88c370ade143c25844dd89ba384a005c00b1a6d1cb600588d48e57002c78b4729801638b2393c00b1ac51c8e0058f028e3f002c778458f8016163a1b4c00b06d11c760058eea89af002c26b410180160402387c00b1d7d040e00581028e1b002c765470980163432382c00b1aad1c0e0058a96878f002c1e346e3801636420ccc00b03311b660058d1e8d8f002c6b646bd80163162355c00b1805099e00582668d0b002c68546838016347233fc00b0e0519e60058cac8ceb002c382463980161c32073c00b01cd17ee0058bce81d3002c074401b8016006a258c00b096115ae0058c370a1e163a256c56b095917ae306856482a705440a943f187e60fc2118c5310461179e18288668b23059c2c845e582c63b322c2c08b19d5065e04d8196852b05d414a43d588460f522c1cbed00bd14b60138f2689ff189475243158c560c52269cde5136902b601180ac895f12f477c449f82c63aaa24bc33b13c5124e19d8a0e88570cec4cf43d7867628c21d9c33b13f90e3619d89ca86f70cec4de4309867628ca17dc33b14410bde19d8a2c85eb0cec51742e98016087400a8cb8858b0b342f5429595da23720e9c50b187d05f615d82c482f313d473d404980be04bc024408d836e2b0456981b51495012602481f3030e17ea024c1d30f0205ac02f82e900ea0b9c75180b70a26017c15c801502fa1fa43e287910f6e1c743e7861f04f6173423d853306121a3c34386890d5e19bc17b86fb1a7e023471284d30926179c27f8049089a16142c18179092e1f8c31c8c4106f5074e1d58d270f0103fe07f81d28527058c321852b0cde1a3417d85f3043d0a4655681f51551088663b8c6f0441017e02f81f3030e3bbc573428f8c5a397202fc05f04bf061414681c684bb18b462a41178676281202fccc100be045c3e687b504ba0b1c3c7425d998209743b441178ed6017c08b825d830a096e58e825b15a9045e3f482c10f6d017e02f877904ba1ecc0c48187055e04143ae8015032633043e68185163a0b443cc405f8312061c15781051982017c08b874b05a61d0a0c7c0251b71045e00a8cc10312061c157810500be045c12e818f0326) (q (ReplayFast.packedGroup 6 0x2ffc45840198706002c28e851f0e1e154c28983ab1c32189c45785810b4617ac107820d1c762bd400c85c50c320ac426986148033006453a8bbb151900660df86151c360c7c00c88c48c2b2a042f3886a8bd7209c682856f011e024436385928b47002c6a5808f01221b621c1c627001617bc1c185610bd6159400787bd0c2e168c1a943798016248430a82148033187400c8378870705c432f400b8706097c005484d85a622523d9c71d0cf218623c1ccf91c211206240861887b3189c3944383851a002a024c8eb10a2237a005c0490016221a1a3c1b5109a23f20d3cae302e215fc3d981a6812706dc5694049835a012404984ed15c631440d68049012606440e28171050a3b0c048857f0e6a3412049c101009206b41428093023f14ec52b4093850a189c2af811f035a01240498d051baa06a41ec8d7a823f06b4024828517762814546404989a629d402484ed02e2197c0db81710a9603d4665834714a1012653a84ed09e236740b8865f0016339c024855514b2020c609886500863a843c1802b066a2f4c363404994ea02ec1c1800b02e2197c6ce8e19196a3aec13981ad19ce16bc313804900be1f1c08f438389da05c432f82031d3a1e14682411f823e108c480405980b20e0a47ac57f034d064e0c9890891e30a7c3cd404985d60bcc02485d091df2c845af48d986c239621ecc16b19b6024c65a8ec71cce1e2c1ec48d18efa1c3242ec2cd11e1214616c8848836b0b4c1688850835f06bc0dd81b5158906be52781af14b91f6e543835715051e16276834301761dac08c873a8c03071430081b5035e2622396c5750cf118060e28993036226e21efcd9507be1762299c191034a0e7e0e2878486c3163c1cf42678b5e1f1a08fc8d9120e14cc08f41939cee23fa08fc91311f62364448890d11de23d430f81930c01002e005811f10ba156471d8349023e002c3ed885d0e5a30041b085590fee051463984d90086099c0b5893e8e5b155c2618559196a136c39643618fb6299c005811f1c762d9c42e855906c22db242ec00b023e38ec5a048579c760d7a42ac20110ae0b5c42e42c98592215a15ec2bd05aa21523edc32903e63454005c11f00161efe2658332801707cc08f8dd50f7e002c1e28d051d3a2a32005c7bf03e6047c7208eef0c4e002a3bac23d17cd002e7848e6d0015116e4a78ea912d90bbe422845b11a104063ba8b6080bb0174080810905dd1efe08f85590fee21942a884c303e627c405d8c508eab1c3c3e3439780521e421a3c03901ca0d1a0bbc0290e09047e3138177023e1efa0e9c301096214fc3c680ea82ef02d408fce810c4e0f140f981770162074c3c48cc50abe14dc7428e7315c22b9c08f835b0fb5074e0e9817703e62b9c2aa8627072e16bc0978922872f074c0bb81f315ce18bc68a41d38aaa05dc0f981871b66074c05d850f0ba239220e9c1f31b66074a151cb6706ca299a0e9c0af03a5047e1cb811f0ed5074e743875482ef2594151862703e61b7c4908cc50abe074c0bb816b05e50a8e4f181f309da1b7c151894a945b00340d142a39ace3b1c151494b8aaa252a510c8c11d5222c2507c9ad13ee08144da4a05834a38840d143af95760eba49fc93f1b6927f63ed8a91167e0d3c53041f9938e27dc0fc89b491e73b1c0f542cb83e623cc49d82cb12b124fe16a82e1059224fa436c9d7131a0d9c4f9429196ea299c1ad8b6883eb271c0fa89b484030b3c16d82dd10d907ee6b98291040207ec56549bd83e636f44de46df8dbe2b54559820516ed27c6281852893c713d44e5c28d039d1f063608e168f7f07cc43281450fee1f043df8aaf0f76168c1a449bd938e35d44d6417382e6360a4cfc53f1a01266e0aa8c2d04591a0e31385af0f8e0baa04bc0970d0505b60b68d828823104430c49119222071a4a5c8270176152a491cead0f8e0bc2028c0510751244626d87948e6b00a439a48f78446071a472c6110c0e16f2470c5d30bae1c7a46ec4d91d91235617f86190b4b1df42d248c98ba60ada3fdc7fb03d122be38785b88547143c15145d98bb23982433c4c90746164a040c79901010a8e15181ea904f052c0ac80b28bd7180c2f5424f849e0ada412c47d068920762bf81a29027203c408c799021d203e05880af02b5203629f8618901700cc0d4421d8a76087400a83030c4e1c3c30c48098f0a06a22d2c5d30961120624085a50961201e0aa814901e9201666f860718c9169e2eb84b08b4713741a1453f8b4e168c258453d843a005429f853d0b1e3962401c50d0c3120062d685b30c311ffe28384b08ffb015c1ec47fb8542056a3fcc3030bf61eca3fbc14b02b202e2050c05301411e2630486170abd04ae5858d3a824304ac090815a8e5b017c049872d0a76336c0a2878919251fce02787f31ab91fd667f82d505ae211a3f9c04f0e16049401b86bc8fe305a435b426780be099a3f7c56f0961099e13382b48fdb189c58585648fd71e6403e47e99c2e16fc264870e8fbf132429445e38202056a11ac5dd0bc62de20f3c23503ce006a3eec7df0fb91f9e5a38b9a8fcb181430885628fc30854150821a8fbf3a2c1d889068fbb209441347db95b22e3a3eccab116c51f4610284fb132d1dc62c7877083ef2adc56d81f716851f3e3c6823c8e77003c008800d09da1cea1c4c50d0711110622081528cd7) (ReplayFast.packedGroup 6 0x29541ad8b0c845f027c117477989b63bf2087c00d021e15fa3b9c0eb19351dbe28381fa8edb142c28787808ecb043c23e42a7854e043a3a9c5170c361d4a3afca7103762b723aaccf5001e3bda3a4c5b10ade1d623a1c11b0afd138e266840188020cba20acc391776105420b84e31ccd152628b85488e77136427b4245848a2b4211fc25115a9031e063823e8e6f2ec45ac473397a22562387c2bb05a62522234cd950e1d04b60968344835f06bc492885905b224c20d7c1af12b20b7c43441af85a211a2096cc7d09b9048e096812302b5031e06381ae8e57167c2dc42e1842a0b8410d438189520e02394cbe509523bea393c509070d0a6e4b2829b0dbd1c3e54a82ec8c0f18443038e651d191c1e15f856e8a13142440146eb91860ee446045eb83e617aa36bc43507b919d62ca880885c3076417642d585c20b54493465f82a608fa32dc50f0a162002180c3010b3e1e82323c92f10560efc496439f8b660e7a317c3011019067e0ee819e8c3b318464a8c248c2f128c24d84f68c2b38141d28dd88bd714444b243eb87d6302a2d1cb870b462dfc1fb8b9e8b470fd41f98b808b13130c2aec4f70946296a2abc16b14b514fe40d88cb10361d0c3af43c7918620641df88c0833b06741e3419f833e12c2225c4a9134d0e7e2d687a10b1d0d1e6e787f2858f189c3e341e7830e079a15ec2d50e9103ee16380fa83fb0b7c0fe42a5854a31ea144c2890e55040e0b4810284d70af4135420184020d1a0dac2cf03690af616782bc86f3140c20543259b461c9a0ccc28903310c7e144867485df0edc66a419781c2065a144ce7f0379094e21a83f909360e1c009849d07c109260c8839e83a70b7c68441a1840a265a065c0cb1da105ae280879282172ae4477888681cf2b5c5c28205156903264b6895d076a20ca05ac3bb0649002e6ce800a8023094c1248af0801700440058cb6815f017c36c400b821605ac05a862700220c042cf800b00ea02bc036818900e6039c058815b01921a1413881a10192074a138c6270aaa1cec30c41d38b3e38ac2dc416b816a189c0e9855f001633140088f150436054c1bc816b05d9074e08580110b3e189c05a81890602002c2aa86190f1a1c342878214836f08540a981f083430a74153821282a7085414d821a816b004400580b50312147c28e853f060206dc38380c30d0a17bc0d0855b0aa6054a0dbc00b002202d4036818900e6039c28f851d0a7e098c08583010ab6154c138880e8217002c0c480c30bdd02de2a8855709b6074a05ac0b502e202da05ac0110016147c0c4851d0a7e0c0414480b50ab6154c3c686190e1206dc1778707033e042a177c00b0022147c14480b50ab6062428e853f0602154c30c81b70f1a098c65a810b82160aa410842898016004428f81890a3a14fc18080b50ab6154c3c68619053e38da085c7150bb6042c6ef41b79c0e38740098c3a8127112c39987c8802300442a5800b0022024c425817100e601b438241b38af610620d7c0c902b5024e005831f00ea06cc31384ed09e2024c1818cdb0a76320c65a855d1926158c7618e6705de08720a9c619015e02c4005807300da01d446a871d036d024e0a9831f035e02c431380930f76002c036801102ee31ac1448014836f17ec3bc881282a706cc005831f00ea189c04987bb035e15540588011193606dc66584d314a213b43138ca31c221dac2ce873b02a506be0088d58812706cc64d84f109da189c005831f00ea0044317851d0aa2083c2ac805f09621c8c3aa87f70ade1e343bf824d0e3a11bc44f809300321f2c0d7455d8016077466d406780ce1bac62343d5919a231c45583d511350f1631385bc87071d8c3b282750ed1042600981090b110ca628e87e8863f24840088c50836700440d987c085631b042e041b38016147431380111616385c3f485650b3a061400a83c503660a263b987650eda0f543b7426785120bb20d8cbdb150a0d6c5ea4011851a0044005831f04ce017c2d181b100da01cc1948559015e15546658dcb02e2002c0d8807300be01b42d18c731b3a13b42d784f105620c0c0ee87f9043a1de439b4329863e099c0d88ccb0705099e6ce80110fc60c7c2d1832919960e0c2aa8266870705c432f83718f060d22194c5a3063e02d452c82678aba0ca413382ec863f367400883710a76295c18f437187060dc400580731d8a2d021b8c01102e2367464c83708707189c2af437182e2209c729881d063f29d446042ef8e76203a158c05f0c4e1f1c4ed885b0a1e18644f489d706ca26520dfc65b123505f60be86d680230a3400841b1816a15640df404380ae07c200cca73164606c456f401182e2002c3138e190032004402f80430b5e197c70882b10aaa156475180af00ea379c1768619054a159a158c00909420dc2021c1850c8d006670c862702e2002c00c84f109da16bc32f85a3008615542ac88d505da06fc057806d00e617ec109867b05de1b1c06882b106061fe439b8618856319ec2d784ed090a326c01e833f0f0a35ac6e684d3136a0c7c15842ef890a11cc3c884d3136a0bbc158c9ff113d06fe10d800a808705c427680b50fee010c665834880330e0c313827300321ca466281a514ea189c2af85350f121b0439483ab1c3205c400585b90b46163c17781bf015e01b403985fb0f5506fe005821b0572))))) (q (q (q (ReplayFast.packedGroup 6 0x320406c80d1047a1c1478382ed1e15044e08981e581b6039c6258ccb09e2086c10a831b09da18b400581bd18aa1c943b841b391ba12c426b81b281b7039c4038dad01b6136c35680eb034a155463f87830341067629d819c833f002c0de819f18fd036e2788333001606f41ec84f10ebe36b4640808d03ee079406d800f068a339206dcce5068a1eec001816901b5079604681f702e61ab400581bd07b213c43138dad1902039c0f983e301ae03443b884a90a6a08f478381e514e22e945a98b7f15ba008425641f782e61ab400581bd07b213c43af86271b5a3204073870b01ae03443b884a90a6a08f478381e503ee08b64528423114507de176824c83cb15ac72d40eb89e2002c0de83d90c4e31743f28563193603ac39685bc8343189c00581bd197616f42ca8723034206920d3c5d908dd06860ee877882cf14ec19240e781ce01e40b0c6a50b7d042e007810e81cf2d0403cc07901ce3204403817501ea1ed40708ec30215044e5328b5b06ca2d7a085c08d110d039e03c862901ce044c08585bf0b82166c71d816702c2363465f81bd06c20bcc3b7416189961002089cb410217039c2c4855900f2039c08584d50636285c24a816f037a052c30081a70225042e261810b0ab21572085ca1702c1039e03c80e70b7e042c2718ece82cf1334200817a821701e431480e70b8216742cd8db11902201c0ba8ecf01ea2094070831b02ce042c36f40e780f23b3c6e48807190201e40ba87b501ea03847618dad190e1eec555816712ca039c5d18d050342181c11685eb07520f320d0c187100e32040ba87b501ea0384761808d1b5a321c3dd8aab0a8a15543de84f914a22a441b281a1148d059e35e89fc82c305bc03f410b82660bca05bc4c70669029628785da80f3320403c80a5016e144c0fb85bf0b020d1c02f81e5112222143128167112a0e9c41f810b05b211740b08e81058a223c57a83a51105042e41f8891110a059c312805f191e144c44a810b08ba0b143f488830a0e0ad21a3cc8f05e6035c2c1836883cb079405281f7016e06f41a383a705e50d1e0de80b7014a0d1c1d3c0d706d316fc6f7899d0fd21c821a3c1f700f21fd45b88347037a02dc052807919021c2c2df84c90b3a3b4c70b87870ae62be42398368868f02942df81f700f2101c3fa8a8083cb002c0f241f782e6079629380b79b5a201c03c8c8103ee0e9c57987f101ae38640f282b9025e0d1c05b889111262214446888b102e0efc3984347874e201c0f2812f1a0902de05b8ba304aa0d1c20f88bc874f386417981e580f2017c0f28886868f22b445a82751149095645588b304ea22820f2cae703ca1b7a05bc7d9016e09520f2c80703ca02da0fbc0a50f81044e2618e08814b044c052852682270294274880700f232040fb8e19074e31841a38d0512ca22444498817110a21f41df81650a6208c464886f50dee113432486911a5a338c15c81131aaa20fa1d3ce1903ee0294274880700f20d1c68289650a7e2244449881711122214310852f0116192c2a686ef0dea1b741ac848a868f38640fb8079068e3144038888705e62b9a1a3c1f700f201fc0978ae7110d01c6097805f00e107de0528dad100e32040c383a703ee05a406a870500b60d1c30387bb07510d1e0fb80d7100e0d1c05b80a5074e01e429f83d10fce2e54448888d083e222a0fbc807068e02dc70c80a500f207da2d1c5a311751e0e0c3856a8e171c2c4698421119d1c2e211842511990e9e0528dad100e01e464080e518da1fc46288c2f03ef1e4c085c891110a224c40b883f1a062252052cdad100e01e4640800b09e213b43af810b0ab21c2c0fb8891111a205c21180a483ef002c0de8551034e38642ac81fb03ee1db41d387bb02d20bca3b6c00b10751c2e71d8b8282171ab427884ed0ebe36b4403807919021c2c63f810a8d5b002c0de8627196e167c2de8e390aea2342085ce1909da13c40d286ad0eda2594448888d0846042a356c00b037a239429c86790d5a32241758ae68edb332c3c180d7025e04c43a48ae70b46222a3afc00b037a189c0728c6b0b3a0d440ff814b0ae61ecc3c3470b80f2201c00580b70e16221c5d188c1084622f239bc00b07951c2e00581bd0c4e0394635835103fe052c3b685730e191ab64488881111a205c35688888c030bcc0fd4347830e201c68281e598a200a402785fa816f061c014804f1b6617ec385407982021804046818509b62b8c07a814900f2130c26a84f70c4e069c63f8779060202da0d3c5070f7901e604684db15c603d40b48c811c3201e43ae860709ee131465d81a70ef232dc1798e88834f023426d8e1915c603d40b482f3011a01e4640860109b6069c57180f502920d1c27b84c51c3205a439b4079811a136c57180f502d205240c28e191902189c03c8c7f034a32dc2cf85bd1c72174474a407980f2023426d8ae301ea05a470c82f280f3023426d8ae301ea05a40a48079190218040d3875f0dbe07942aa85390fba1e120f2c627030a1cbc65d81ff0b7a16543918c9b03ca35c43e147bd8c4e13b4391856b0b791eee26c882480f3002c03c834718fe33d239bc6df047e23ac47488e71092208468188de847f2ec439b823f16f11e4e17986de8ad715ac3a4475f8ebe2d7a3c4c09d19e91e1656d8a6f03762d72117c541045d1e0e005807e8eff) (ReplayFast.packedGroup 6 0x2e62a180ba814700445a0404985aa012204ec54b0516027202cc43d00b1027606880d90022002c208818700be0bcc2f5821480af26444d584ad1311010e0e48185082100be13582c8802300bc0518171002203d407080df0d0a128461a402f8022039c05180111996073a008c0d702e20364068801101721b8c2508bd880230ff420180d101b203c40b88ec5005e017c20886e30022378c02b82130101004606c80d1005e017c2088c350936126466586e3080e100c76283fd01e205c41468da90ace1e646e586c70022010c0188ecf1c62365404e864b051605f204ec2470361010e01d80430032227a008cc3509361264665849500220a1c021c00b00760cfc1e4845705323654021402f81b2100c078840702e2002c0518ccb051a36a40408209005e227c53a8ecf045900be06c80d108060ff404e80a3080e332c0178c3509320a9c14e422d8792318411642a7854e0cfe1e18ed3067d0a9e1458abf08d2115a14ec61d050f0d5c35683590d55028e06880d908221284199409d81e205c40c48de3053a1bbc20886e31022159a017c0d91d8a0ff420180d101e2101c0b88287186a332c24c84b309420a9c6d4808103e60824342802f07863b4c19f8030805f002c05183c9013a31845aa802f045b0a14502402f94ea08b401742a782e230140e48191038a0204104822700610a1e2088187030a3a8c4b2801905e60a1c3b0429d85fe062414e86e30ef5015e6f186ef0ace015c153409d882a0272377cd951c6e12745ec46ad94fa2a9a355cb0f180e092c5e1435786ae0dbc3558a7b04962a6a017cb37154200bc58846ab8efe0dbc1ab8a528ce70a2c179464b8fb60dbc1ac8bd68c731c3c3994451911e2244228889483eb07d44e942d585aa2152310c2d71a49180630087ce8c3b2e945a9824b15b9093603f8029049908a663f880b0451069e0d382ec87cb117441e4249849206aa069c0d307c91846166894483cb30a40f242c38c060b0a2edc9bd141d0f6625383d8844b142c1124521830e1ffa240c1bd00161dda02ec00d00b9024e38e8092889f02c4409427182a209c216dc0290f550b0e30688f0837f06fc24e8ca084d70b6c13582c310c10e962ae83a50c39104e209815a859309ac48d82c911bd08961128e7483ef122c0fb8ef2886f113c49443f19c6e2c1c071879c87db1aac11543e58322071431c42c192622494160891c878f076c382431f8c0a12020d2c3fb07c9013603d804d00961dea0b5c22319e905665dd8c2507e1044e18f80d7022616bc2db80f101e617ac265816b1d4e0562089c31f051a17ac1fe80d1005a38bc2658273050a3b3c55f8c5f0a4237742218507086e069453a83c7022500c60188ba6863f33cc2f541bf9c3e041c18f4001837e0002018ca7306b62e32000ca6f15b62e245cb8b5117222adc5c9801f006200020dfcb9d172e0fb45c9415982b206fc2ed89d28c030bfc11c45db85da0bfc2ed45eb8bce2d0414683ea844f089c6e845e799ca179c1b28a6a8bcf29a41ac8b7a8247123c24681230bb7056c39c8618844f318411345ab9a26026c04f8340844f089c63884991cd100f601e801a8b131a4424f457b844e297a1f2c57b07c9160e5c58ba106b629c22b5c629115d04de09b8c97008515766308e051849154603786d884c7098c6e9453d832207140678638863f328470f84a50f91089e6308c71063e2bf41134513837e274a26bc191034607143a18712886f14f4174822a88231b8c68241bf85fa0bfc0bec1bf1b6a179c0be43f194be068c52b8033075106fe2f381bf1b69026604c8744859f392c16743eb89861cea094c129023a056a1f2ced7086e10441f242ab8cf62c1c2be8d76818f056c15580c687cb15ec650432987e20f941f583f706510fae1f283eb17f5113e495844f125913564b8894f0582250a1f8cbf507e22ff41f38c0c8817041c2224011802219ca123c93110b20b3448e416b82d6102a008c0111626091c5e444959a8e2f745de824b15fd120630586110c261202245c5051dcd11be1178bbb18490ca61f68bee849b04943f540db8932128c2528e37133d01e603c80db001606f4194824c852f0a5c2b040db839a01e6313800b037a13b403c80db0aa2147438487230b7a36b42b7407989ea01e214bc297079511b640c83bb1181114e096800d001e1d92200c1750c5a12421d3ca6716ce0d3c5b4436988fa056c3b5809900350d8623e815b00a6006a01ec5fb00790d1e02987a6867b39d43fd432581861e6a16ec33f0682128c6fb41cd839a039a167c39502b5067e0cf887f109a2212052c2a901490b2e1d2846c858b21140328818856b2de45bb85dd16e503b62848c62813b03b404e40db89ea036a028c04b00a109560988cfc849b071c06d409d813a0cf20fbc05502b5067e0cf88b7059e22a20f2cd771c362b1a0d0c2cb1ca9067e16e82d71139036e06d87c0822723044588845117e114c37940eb8f3201ea06dc1e509da039c0898191038a03ac2aa81a10e92002c0de80db0c5a044c0c881c501d6155407384ed034215bc386872f0ef216ac16384f1080a12443aa8149033d044e0fb80db0636044c1268c811b5a05d475d87bb011a339412a84211179093627684f10ebd07de06d8ecf01b618b427884ed0636002c0de80e70ee214d42b184a918aa123c2028d930b3e)) (q (ReplayFast.packedGroup 6 0x16c146828501e21e74174881d0002014c1b08eb3005e017473a8511011e3374251849b095229d40498b07056604bc0998ecf00621c2c5d1405d805e016c07882ff01aa00440de8169019e04140008361051a0a143ce82e9103a026406b82e703c20174159860b0c1a174c55f84e71bde02e4041821a812b311c0238dba810700440988ecf07960d4a02ec0f11d660a1414680d7002206f45838af5093a15ac53a870b0b0500be02d80f10f3a000402980d5019e0ba4145810505fe00440de85b500ba0b9c0f0802f0262020c12e85d1036e085a041c113043500be17f805b01e21e7406a80cf05d2000402e82e7002206f40b4810506c23acc04c80d71d9e325c3a5874107ba00bc2e883cf012900be76785b70b6a0a3414282ff103a004415980bb160e0afc24e85551832020c194802e80bb014c112808f017500060b4805b051a0a1417f810501aa033c078879d05d2207400881bd01320a2c06b80a505ce04bc0998ecf00ba1b6401a8eb307be0f740848b070eea3c14305860307121d5c4b280310b6a0002018ca7500610426052813307be0b9c0978105037a12a424e88c9039629d408480310c4e148c0c441cb8ba60bfc05d82bf0aaa02566258b8280bb016c14280a502663b3c06a80cf01e21e74174828d00220a2c173816905fe041440e81bd0132035c00680550a9e0254769805d18960512000c1bd160e1dd42e88bb507a2000202ec2b9037a01743138109160e1dd4782860b0eae2b0a084c4a9093a32244574095994e2d2c464405d94ea14fc53a809480b7072c0b482ff020a03540b7805b01ae00440de880715e631ac05283df05ca0b9c09780e700ba077c47081e518c20e0408441df8b7e323c6448108839705a417f810501aa05bc06b805303c6077c3da80e703ca2c2c2df81cb1d361e520f2c91101cd05be00881bd0e09016e579805a814b041415582ae80b704cc06b80d5019e041417f8169002206f40b780990f161fc42fd805b05663cac6f9860d191e1eec052405b82660aac02d823c82df06f40828133050e07940b7823d05550a1e313828705662bd43e242878ba2323a0b7c2cb079a05ba11ecc5315ea08f415485791b26380a018c451006109ae209861884bb15645c184c3066506ee65b8ec282ff12fc00f8251037605fa12ac25505be0b6444e425590820b4c421424f8afe3b0a123c57507e101de03b8334846b20cc1dd896c81ff238c4168915126624d407f891e845b1a5c19640bf817e203a0a8c0231b8e0542111c023003e291a104c41b082e181430584490f3d05b6178816d05d5080626584c3168107b600581bd0d05072e0e584ef0f05020e0418c33107507262ac8a5a8363069c12e83cc834f1cdc1e4419f83220a620c9c08b0e32103c321418992ca0a6c3ad8238830f195411841778462333c63b4171801620620a3c46507b6051c248860b1ac90546011818a8247061c2fd81ef03da0ba43ce40d18aba28b41c340af99fa095464e40a587520e9430a4091805a3082047c50f03d901d626585ea80d7178411a8bae80af2ea42ef8baa80871e3405286188023010c413806b00ae033c02182fd002201d460b84d3033e274a035c043051a36b2021c04300d6015a038c11b0acd010e005804300e202bc073855700ae353404780910cfa1b62057c0d100ad02563858a2080e3010c02b801100163534047809118961b64255884b00e2296c33e40718bd63a8a021c057008601ae03a806b0022033c0388735182e18ec05740438086015c06780d51a9a00442f886e28087015c06780d50086015c6a68411012a129c74e40438086015c06780d5082206140c48a75053a1d8a021c057019e0354021410f832611fc48140d1819e035402b800b00ea3b9420840cb899e22ba051c4bb175a271202bc0a300ae0044504882680af032c0f980a313d2055c00881711bc6312c4eb80d100ae0fd41b289aa81a316d407a40cb8146209c0088d1710d902e626685b30cb61fba051c0a300220cc2059c6df0ffa07ea051c01102e22d040518091012a38442f340a3872e02ca04ecda1019637ea039c4dd068901b65b78b7316ce38345b5405f84f609dc476402f87aa233a00ac5ab0ab9004606b8e81013a00bc036801500be01cc2fd81f3002205c400581770bd6034436385ef02a2028c30b8123042616bc626810f17a602e40f8844f1ad616aa05cc2ad03b202e2087c5b50b6e16bc64d81d90446043c05d8441087e10220a8c02f002a017c0b8809d00da0a340bb402f82e200bc7438c6b02a1037e0e780e680930804024408186be1bb41a4402f851a027400a801102e203c406c873501020bf417f8123005e037a0a8c011028b179c3768b4081bf0a8c5b8401581be0ae404e8171028a01b440381771986061442583ab011a1cfc70c80151096061404684810a621da41c18a65160a0dbc5af414581be02740b882f305fa3a1c40380f51902039c35e8711100a071c301824f05e1037e145867303e60a3406f812381e2027400883e302e2002c091875d0b6a2c1c02b880f1c9e0dc202bc9d713d237841b28056824721b4407835e81bf0274339814502a2053c14680d101e20824039806d0022002c05185af0e7a13dc25086c701be0f0c767812307f63a0c2f340df8b6a002c30b8e9f028a05441e481a718c2102464d82a517a6) (q (ReplayFast.packedGroup 6 0x27644ea80270d261974611837d13c2024c15fc34d13b909b623b847512f6068c005807f04da275469c8e1b034109b60058b08834700a40d140c78c16031c13641d3991635240ba86291d9e0b1455541cd8bea256423b895308f2254423a89550bf204fc09d803502ea039443487af129e074c49241358bba0fcc2c6408f820e05a4072827d059e0e640474081802206f417481db010104c653a8048825b04d410a41138c5a157a029c16900a6046415f4035806a3b3a040c5fb02b500d60b4846702260354098811d08d60cc401a8357010204cc1d380010449020607a80e1002206f4382880719d20c9c040848d02a204b449e81cc806b119c1b8803506810dc623583310bcd044e1458112868305a400881bd01e2033c06a811d0252026418bc2bf0681044e0998316806b039400881bd02d204a406780d5023a00d404c833d0226129476b4369929e10844a8436185ba22ba1abc16918d50d4e00883cc813b03940ba8391072a02740ad43478c5e1802177c08b05de2bdc02384d0817f205443783b710f1011602280be84b3011412c40eb808a03aa009c0450025006e022801a84d701141354345808a0d1a127c045049d01ce022807280e301140384043808a010a1a1c04511e907de02281f6834b01140d24129808a04a2167c045059d0c960228324836701140d940ed808a03b219fc04508a50cf60228368825b01140964327808a1eea085c04502150c7602287828607011439342ff808a196a17ec0450a110bc6022870685cf011433a42df808a0e7a16ec04510cd0b6e022882485ab011440442d3808a2002165c04510390b2602287f0858b01143d642c3808a15fa160c0450ed50afe022847c8577011439742b5808a0e8a159c0450f450abe02287a0855b01143cf41e9808a07a2155c0450f310aa6022856e854f01143cb42a5808a1e52151c0450f2109f602286b684af01143c7423f808a1e3205dc045017508de022878083cf01143bd41ad808a18620adc04502b5066e6b583db088d01a6022834703e101265738885110621fc44082bb0ce1007665b801d1c720a8c660801d034232dc38a8285047e2d645b88b7915aa2dbc25f83e90ad2162c37f866702fe299a00ec2a5050a16fc65b8237050a00440de801d0e3e039a00ec2a500d20a8c6608001009232dc142859f04ae175c47280e9190206b40cd81e7047e2ddc5ac8ad5003a09f41938b48854b32dc11b82a31d760a1400881bd05520a9c26d82ab0962142c15242ab808a136c2d3878083cf079c69742a9898a0a9e14280de80d332dc11b8ebb050a00440de82a709be01a428084c909610a9e14282a7191e16543138526854f32dc11b82a31d760a1400881bd09b6130c2588521054b320469742a39c3200c417940e9808a03a214ec60b0b490a6e3b683ac82bf05740af8265802220ba103c2010a5107d602281690bc507ae664825d189d075e22e8766802b00540d3418f8c5a07e20c5c00b0a3e1474313825d030306f445741578a7208220a8c39105b9052e3da81848287069c02e83a8824301143f540a3885a1972041c68d0de21a2437d85150a8e12d42f640698e0616ea02ec1e307a501164da805d0bb6020c0228de3139a01744d6806907c60ff420389e513f215a4125866280d3312c022c04509d221b2022c0450242275c17f830313a6271c6ec89df00d234a46d981eb13ee26b427c84b9040e0bfc17e84d3136a054405182d910b901a618182ff1bb2277c4eb81f300ba26b401280470a260444034863f0cca275c2698142808b074409089d705fa017426981f5136a26b429680450cca18fc699811104c9050e29689b482430c0c0a58157028627dc09089c700ba26b44eb89b50982134c01285db0316199431f818f02220bfc17e82ec8287275c4da84c109a601744d685db05fe0c0c17e8143138e37644ef8daf02a1050e26080250316199434d831d0cc21b9c31f865d0cda18f40c7815d188606040eb818f09fa117c30d81430ca2367a143c4db0ee505c60b8881e84cb0bfc0be89d284b3099440e425380220f4a060c25307f20cd400280070e5102fe09887a9018202fc6f4425584ba1fa2126c05d05b5090e02e824c818f183c063423d8c1e0b0a0d1c0110e8101d628f8074830b06a4252818509320fb40d140c78afa031a06dc4a701b5089631c82c0842f166c2e042098aca09742b141f988ca32a20f2c25902f1078e29c81a683c30a342df40eb805204bc07541df805a0ff466341cb851e14e43b641c5858a221a0c4c255116e22a416888468243141c105851b0679044e20c841709c20d0a084c1090c46187c4c2410992ae186c4ac40e98176039a052c24316ad024e1c88c688027141421a8be50d3e004c1f0879f093a156c6e0408f92b638041d4860b083900de72c8a92806706440e28a9d006600dc090407d80ae2252035c02900f9006e00d847d01d22a3c1044057856a01ac02b404d80ba00a4026405d93d2023c05289b50126370c2b689d700ba07e44fc84d307ea369205cc0c51cd5029604981310a25024e0478de313ae017426989b513f227344f683f704961a72047c05d0c12184c66585b880bb0174041c9f3131a0dbc4f4405d8b6a36b202dc54f1a6233b2029c011037a1542018c00105d500be0158e628003041417f8169002206f406780d501ae) (ReplayFast.packedGroup 6 0x15cc02a8ca1018a009423d847512c61f8c0138107011d024e009807b0ae6015465080c5004a11ec23a89630fc6009c21c8473011f0b2406a809880f70084012802708ea01544b6807b08f6258c77484971c0611cc2ea808e80f7343c23a8947002616042fc813f027617d4205898300b3028c43b4055804e0094010801308f211d420283ff08861114305814d1ad625d2012c0210026009c02a840507fe009202ac027004200d402a859d03a5015600985810bf204fc09d85f508f2327c4b485a112f2343c3088e6e804f004c3c38ed312e5009622180250c060152010c021004e3b3a010c47b08ea258c24b839100420cac00980590f0e0dfc23a87e31dd2004c6a4831f098a2a3202cc497072237ec7744025828e1814012405583f225ca013c49700261014707805507260e4402c8013092e1234154807b143a009c3ac8a3e80f7008424b8013013a0f9c0498a1b0876009c11b8a3880b311e423a8975092e01541c880131c1e37ea02ac0550026101470780591bf601ea02cc49700f63bfc02c86cb091e12340568f010d3e09aa056c01300b230a477f82b70b0217e423d813f027617d4233895d10de25044b380a3859a39ba03dc47b08f2257a02ac01300420cac24b807b002638e457a80a307fe02b40028055048e390a056c57515ea32842d480ef015a0e4420d40ad834e0e1431482fc814711ec23b8d9512e625841c88d7e80f715d457a84051c1e1d645468c3902a1009e1a68020804b180c0cd402193b21a94009401f8a0608da009c01f135e00440108ccb0056004c4fd8025004e028c5228a3f13860fa419086bb0cce05fc2e18a01141604bc03d80f101e60aaa051c025004e028c1b7835b1439028e0108497002627ec6eb8df906620f8c1b78a25147a0db4520402793f615a40108013134626a41f483210d661be46fc842f134900960108ccb004a28d44d0836f147100960e4802193f60094010839d0042009476f89fa80430094056802700420d9400989fb014628f2056c01f136227ec0098a19004a28541b68a0d0bba004423b8475015a118c0888482815b27ec0098a19004a28541b68a0d003e26c401380110da6199c241812f0159009e4cc802513f63b7c01280271349028e0518a40804f004c4d489fb0146009c4c540ad940626ea051c4bd045a3932012c9d9004a02b44d180210026290424b89fb069e0d9c50e8a3f09b202e451a83ef0146289432c83910162016416040ad86ca263a012c01f004a26c2051c3750d421b22012c01f1366030c00fc01f13f6004c18480a307ae0dec17a802505ee0fcc72686d30d9e1b4433386e90dfa02b43808135022e0e343d883b28147007c4fd801306120bd4051849306ca10aa051c02505ee030417d837b08f637fc3538641004a0bdc011820501463712012c025092611841eb8403004a0cc42494025804a311200fc9fb034606040128c45003e279a049c47b08ee25841a583911435007e4fd81a30126060401284b7065a1a643678e4d047a27ec0d180930302077c2ef84b7019a27842fe8477027605042fa8475086a007c4b5897b0722123c23583c1078621d44be8837149222fc15f833b0bfa2c146c081cc83bf009425b832d0d321b3c726847703be08f421a897e847b28f41b289a483bf12dc06689e0830306044ec81c987fa0cc20c0c9d90302024c0d189fb0392288c19086b50d9a39346fc8a268393276423c84751bae072419881df1bf625d20efcdd703be35f4302814683bf024c0d189fb08f611e44af847907820f0c41a85fd027605042fa847912f225a44bb85dd08ca292451b89c10d7227120e4c9731bae37ea04ec47b08f225a404e895c8303024c4fd81a313b237e423d8dff0d461b3c76e40a38222077a049c9fb07c607240498edf06622852049c3e3034627ec04980a31bf2031411e8a0d1be2060436b85771a9108f623d89bb1bfe1a9c33384b7040a3b82051c3e307ea031411e8025065612dc23d824b091a028c60f8a25086a1a7c15640a387c611ec2ef8587140e04cc23889bf06aa31240518a2484970f8c23d847708ea25ec1aa8a251bfe1a9c3208ddb1b8908f610289be812737e4049802507ea311451a41c993f60fcc1fb83e30662284a0d1c0131482004c4d480130346286411e81c906b2287a11ec01313f60fcc6fc8a428393004c0d18a191bae28ac4d480470026068c50c89fb08f611dc1b78a45098e0ddc3518637064228ec1fe832e8347004c5208365135106061c88355070237c200fc47b08ee11e44af896107b62572009c7bf13b227ec00f8013030226cc00f80c2830312f406683f513d5004e3df818100260bec5068a2506c636645144181892e141400981c904021494005855b0301033676a86a11b55030e1b2898681273b6c50840138022007c4fd81bd135e26dc25f8023092e07cc04989ef0f7e276400980ad1bea2754128824b13a2273c03a85eb018608f428e85530ab60d1a009c4970cba1994611869b1daa0cb44f083e307de004c4f3409381261efc4ec4093892e12bc1fb86951b4a3854359825104960c844e889cf13ce095c0668a74803f27ec0d1826d041e125c4e489b713aa263c00f86930cba308c1be89e10126277471d834f13b10b3e31481fe84db149c0d189fb0016125c2ac89c913ea0b3c03f803504d90b3e71d820f136e)))) (q (q (ReplayFast.packedGroup 6 0x21a4036803904e61ee201cc06d015e21bc29c886900162054056874f07761ee4754817d007213d416388450b3e09e442f4039807201b4057886f0a7221a400588150c4e02b469d8cc5108a214c02080b4807302b44348625001620540368d870dc21a443a7887b061a00e4427406d90d201b4058c0ad084602c4439406d815e21bc434800b102a02b41398c5b0d1e1b741dd842300da21ca057c869017202bc141885f017b09d442c40af8172002c40a80ad076a0e2c4348625090a316c19186810d1e1abc0d38359154602ba05cc00b102a02b4434884501160ed43128041017a193421180b910e502b6028887680ff0ec40c94073902a21e4311886f017e1a02028c08f00a201fc42280ad018621bc060807281870144056887310f2188c008881502c601fc4228aab075614bc218885f04f23aac20686810d1606e472f405180fe211455583ab002220541ae886f00823b0443485850c8614ac354868d00a2030613d885880a3004440a81630116087c02885f319a221ca047ce1910d101fe7678629051a346c43480b100fe0d740bc84f50c16078415384e3151901fe03f887a81070d4c555407f9a3606bc0608d1b10d221e4311828110be0a3405888730b2e004440a816305f23b3c226862917721a1c34486fb00fe023c2f485310a5e1604429886f03c216f404f84f30b32066203fc011102a346c434816310f2188c5dc868d0de21a3c35780c1051a2aac1d58ecf089a1d343a885f70b8e17342e585c90a9a020c43184e905de2c2c437807f013e33da060c8790022205468d886902c62aac1d58ecf089a213c43d851701820b5c2fb81c08183145c31040b984e602c61828011102a06f4072859d1da602b431385bd1c2e15cc38688dd09e214d43be8c6b035a05f40ba871d10ee115c1dd8cd8815f29fc42940ad8022205443c8203066e01ac0ba8aab015a0eac429807f0a62022443780af071d01ae03586e10d22004440a83050c4606bc597406b8022205443b83bf0b3a13fc0358c74815b080c19b8011102a21e40ba80ad10de18c4057cc6b0d6209cc2c440ad9d9e18a476982030a82069203fcaab075621e4008881502c6214c29885e5108a0a34140885f10b209d4039840d09d2334a039caab075621e40088815093e1a3c34686490de201cc42985e5091208c4422836f051a2d7a039c011102a21e424f868b0cee18a44398541013e01cc0d6859510be03741304073813e05d4039885f050a038c0634073813e15040088815093e1a2c33b86bf1d9e21cc6c28191045e01cc1d4843b1c0901ce2e28ecf089a18a40ba8873002220540b18305066e341c210887103f221ec0d7833f1a4a076428b884e80db16741ae887709fe1bcc035c42510e2346422b405182c6022c1d886810e3217cc32186a91a8a080a027c87b0022205424f868d0de2188c1de818310de272c27485491b3e213c4298c6103b21eda019c22500d90096012802709ea04ac1468025804e189c019855f0a6a1b041ec8025001606f42dc858f1a2e2a32019c06b004a009c313800b037a13b42788555009e02ec2d785d10e3a03b401981a700a215741d48d310292055407582128067013c00580331b1e0132027c0330aaa13c4276806b004e189c00581bd0ee2013c0d381b106362a7403c8cf505ce07742e88e5a809f002c0de803309e213b4313877109521554012807300f100ce2aa84f109da01ac0138627001606f403f803300f202ec2e8871d016202b402780ae816304e4238817a815b02b41094033801601fc01984311d8500ce0198d8d153902b6176812d193901fe2aa84f109da0094313800b037a069c028807f009602b42cc80730e4501fe0128555034e01ac14c805109e213b40138627001606f403c80bb0b5e174469880ad04260ea40a4815501d501ae012800b00fe02c40d3805100d502c60f1807f801601fa039c04b05fa14341ca8cab0b3e08ac299404b875230943c440458b3e14ca015c04b00550096005802509ea1554058804d004a13b40928119064e0b041cc827c804b189c0058025004e16e470b8045009a363414b4025837a166c0398025153902c63138079016200ec30582e680e7182c2ce8072816723cc0f740b189e213d431380790b7a0aec2bd40ad835a1c74181407f806a01fa051c81507ca20e204ec00b037a19e2049c0f101cd004e0098634811f004c32b407b92ca04bc573405f82d20d14091405d81aa07d2029c053003a017c44282751101016608c810501650156093807080a7237c43f8279003a236a015c0f101e60932013c25d004e00ac3f640278056009c2da8856806f096416182b2805738ec01585590aa6009c15a84c90c4e002c0de80370b5a0abc258852905ba08341078e19050a014c0698a9d030a012c67e405394ea08ec0298189150100de00581bd006e00e628e8254806f009c2ac85530992002c2e785290a0600da015c00b037a00ac28e828d04a900ae01385590aa6073c3ef850305a5009e313800b0316009c2ac85cf00563ae455f8073151900de31381cf05ce01e2015c00b0316009c2ac807f005616fc0b480f10241009e12e8036804b00e400780290232049419e401f9db2377438184c5003e12c2010c01100b9004e0128475004e0084049854f128e01544b680130b0217e409f813b0bea260c02c801300f6) (ReplayFast.packedGroup 6 0xba40218e9b0b66267417885b5000200741a1805f1c6e29d417580488037033c06a8051012605a401a80d700b2056c174804300363a6c4ce8001003a16d4059834305d638ac098401b819e03540288093006a035c02c804300d6006c03d8e2700bd006e06780d500a2024c0b4803501ae01640ad8043002200c40de809905d201f45748057005600dc01789131216006c673841f121d016608d8059015d01ae5c18011037a033c06a8051012605a40ad809900e5010e10380d719e6030401a80d700a2028c0358133019e035404981690236056c1748011037a026405f84a30a0a126c3e4899d09520ae404d80c505ca38dc02180fe818b028c018806a818300d402880a300d6033c06a809302d2046c0ad8011037a026405f800102d902fe00883cb012d028e0288093019e0354283805e80d73304051806b019e035c06a8035002206f405781e7013232f400380bb84ba2d02057c11d020a041c0d0810f16e5028e0b4831300d601440298b5900020682035c051012600440354051851a0142050c1a705360292028c051039d023664082a480bb33a4072805c810f02640d3405d819e035400881bd007631c404c805c80e306f404c800680a3014427a8035002202f2028c4f5006a094a01fc03500a100b600883bb090a028c41e845901ae20ca014c48906de061a00fc03f010e338200bc09102c100260fb8e050431001e1e88016800b007c003802d000a062c2f54005803e00b40148009042a00140ee8071019618ac0634071800a0054014821503b2001c10d800301aa0b84133827f00220c447618299079a362c00bcbb50149001600380290436085400280031e22035406280c3017607c417187e1002203c40798016803f001c07980f101b203540168029000a000c2d985ad0b6a007c2f582af05ba02bc0e580a4803f3864008821b042a0bfc1708f1100d20b4c3f080178142056c1cd83a1002d001e014801f042a01c40e781c709b6023447b831d00e2001c008825f0086030418d80be818300a400f80c7011902fe32383d3014902360038071039e071c26d8003196e06aa003c071038e00a400f8007000a054c11c865f032a0302038c029003e08540018071020202340b58ec3017e01c40808003011a00a400f8cf5018f03541704071818a00a400f8215000601c40b580790c0d01c6014801f04360ae410a802d000e000c011875d0cbe031c06685b100e1033601184e90086229c0a28b830bce01c416783ab1c2218ac4528299113a05dc44b40c7800606ea011c02300f101c60a285e703fe136418e401f803e00b4062825d07d6179a00fc25f018a071c261802d1b36007c11385e6803f097c00f859f1b260044261825f038e0de46cd801f000601c405e40c5805a2d02061c50b0a1e02ea050c21501420bb2021c2690086091457240a185c20a84050815a818312a40db40bf8c560c546338595053e0c9200bc011017e005c38d40bf955602f613780a481630eac1378f1b107502b65ef8b01040a2af2052c0a5172a2e641b78a6e815302445c140a5972a02445be409b87c6329c194409780ea09743df835e80eb149c2f580750665008e0118cf4811f058c04580a919f501c61e983cd1b2618a4630859f0491010e12880a4804713d4073825d0a76002c70c8807186231fc67b84db15c6076c07a816919fa039c26d8ae301ea05a478640158a76002c0de8627012e13d412e84ed09e231740128071002a1dc404785950a1e08540734015812e13b427a853b0176008c760827f0452143c00a4023812e13b4278800b037a14ec05d871d0b5e0b1c2da807107c6097462e80250c4e026c0f681a10dbe2acc5bc8ad50086008c25681d1169e1c5c11f8e3c80871b7c5598b7915aa2cf401184ad00862d3a04dc097001606f429d85af058e097462e80251e1a025c29d80bb00e2097462e800b1b1e00542878c610361005604b84ed09e2002c0de853b01761c744cd825d18ba189c0d9801480e3025c12e8c5d004a13b427a853b001606f4056899b0b5e02ec16380b10452143c0598e191e1a05a4081809b00e2086a05cc10b035102c614280ad812e13c4313853b011e167c2ca83c50ae2164a047c09709e213b427a853b001606f4114831d197608740ee808e812f189c29d8cc5016202e429d800b037a189c66280ad0b7e0aa41448149012d02b605c853b0c4e331400581bd04020b7c395828d015902e63138cc5017a37543138ca91c32331424c80b90a762a4c0d38299013e31842728cf71c1605f414840bd8c4e002c0de84a30932101445740b981ae189c662853b016302bc2518507060208a41468627198a14ec057899d0b7d02be00581bd1526189c1008360803f112c00f40ad8c4e157c11485070b1e22ba047c62709e213b40748229053a143c0594073806a069a036c0d102b101ae12181fa8073013c139803910f202b42428011051a0a14145884510be2164434830f00d61a2c43986771b0a193c0368072809f00e443c80ad00222054057804f1c323aec6b788690322214c2988089035e0882027c08f10be02f401c8879009e02be70c8869108a030401c8879015a38644348011102a02c42c84073807221e4437852f015a20541df816501ba165c13c830f081a01cc34581b917ed00e601c8173051600e2036c19f10a500e6056800b102a)) (q (ReplayFast.packedGroup 6 0x1aa437d838f0be617dc0098953031e00040fe89588027016c4a8833904ca022c00188b10082010c01a803902be1c6432186a9071e17fc07e801301ba0172006c061001a00bc4a94061924a000c458804304ee01762188936805f000c45884eb0a8a09940208043006a00e40af805b12a210c45558959021224dc1a987531d62037447c8917053207640c8805d0cd2070a006c10d000622c42758545008600d401c815f02ea099408481af0f4a3ac44a68917013e0a643da815b049e1b545ba800d05e5000e021862900b605d4767828d1bf201840178003032e0512001c043051a18a4001806189de085a001c04300b610c47678df9051a05d4017808d0006051202fc0fb1249017607e893705f2099436280130866022c1b9846f1299016e021805b1d9e0fec769405b808600d40ba86291d9e2aac1018ed3058a11c2021c00f04ca25644aa83bb02ca028429c8007007234ac36d852b008622c402080a701560214044891704ca0eec03288f919ee24ec657895880b300c42af405780622b0a008c01103890156008817080a700444144051802220c2027c01110710136008883c808b00c4158801500620f6427a80790686008c64d859f04e1010e0188d3a805300a4143403f8c4e00c470b8c8f198a011201ec0310d8100ce018856080570274104400f802200ca006c1d90bb1000e00881bd0006003400788070079007e00f821b0059006600880188053167c64d401f806201d2005c46d00161baa000c929008600ac14089391d9e11340008083007e0a34026894f002220cc0b1896f077a188c24287d30fae09d4168821f003e2d7c345868f0cee194c324813d01f2018403186330d86109c6c28191053200a448c404d8056346c021402b80560006021800b09ea34444a78627051a25c430f804d12da08d400084230b8216744b4404d808634443ea8035155607941d58039129e002c419804309ea23fc15e808b1d6e2572024c0070071010e45d8043008200444194043809225b4015800b0c4e010c4198e19129e013405a80151231013670c894f001620cc45d8423002a25a448c82030912297c1498ebb127100064b8894f12da116c19184d505b209cc000804e805725b44b783b90055012645d80111556386401f88330756253c0ae804912de0f3427585e50c4624645928541013e0a6447f819119ee19ac75e8980809338644a78011106618a445d801506ba24644ae87cd046624e2021c3ab0016055c06440378062158400581bd034e00c408985350a6e2362018c7bf017500be64082da805b002c00384f504ba00b405483ab109e005413988d71046221c020815d011202ac29586db0d1a00bc4818d2b120900be63c88f906162412016c6df15ce07cc0168e3f0a76266c0058242805b030c573402b84a60292013c487005a3aa200dc29503490066003804c8013097c073400780360c640b480d5019e01440008007001200ac00d803500220174013802f0a3a00c400c820b01020674083848b0cf601b405881a704821e1444f4031803605a406a80cf00a2000400380090062053c174867f01b60b2a013c0cf01aa00d40088071004e00be004801b000e14f402880cf01aa05a410a821b023600bc0b7402781aa002400d8169002206f401383c7000e006c018c53d042201440b4811b0586052a013c01b000e14f4015805101ae05a400c821102361ed426b4019841600c2004c01b000e14f402880cf01ae03540048cf3066a126433f805504350026003805d01e2006c29e803502d2004400c815b00aa041c004814306910066003800100a2033c06a8169029e0ba41658263196d001e06780d5006a00440de8027006e001c03c8055010e025a003c01b000e006201bc00700360064008816901aa009c08d80cf01ae00d465e807102b60b240708144804f00d4008802700670f4c05e4027800e006c00c80070036009c1084019842604bc10a4007819e035401a80110032059c14c8006803300ac00080d701aa05a4019811b003200dc19a80b7093601a407885be806f00ac019811b0d4a006600080d702d200644ce8036803300046ec805101ae00d400881bd0086129424e87c908aa00642d140438002376406780d7006a05a400881bd1c6e010c0df83e101ca0d1402d4043888a0ca422a8b55125100ce0008dd90056006c06b804300de276c02d849b0952329c03b8032808705a400d802b043600c61068507026d00ae000801b019e035c06a8169023a00ac65e80310a0e020401bc06901c203940a240318036035c09980cf1b6e0842017c081068a038c165402b8036033c06b8db71dc5006e0288093003600ac403879c805700ac70c82ea805701440498169019e0354015815b05d207a400d80431b2e06845ac807b00a500ae00d811b1b2e041c08d811d0036014406b8035034200ac029810f179900ae083811b0232047400d804300a2024c06780d701aa00d41d7805f095226743a384370159006e02180510126033c06a816900360474099812905d20a2c000801d03d2068433d82cb04b6012200dc28b0086014404980cf01ae035401a816900b2056c174801b00f600040f4401b803600ac06780d500a2024c0b4803501ae01640ad82e90086000400e82eb03420b2c12d807c805700440de80cf01aa01440498169006a035c02c815b0132) (q (ReplayFast.packedGroup 4 0x2431380588013002404880070722179a004c0070c4e055a003cc29000e006401882150011001e0038e19006230a400c821500220bcc00f40119c32278c0188c290032085400a83730a8a00cc1d58627003a016408f8a7500aa2224008888510fe06d4047401b80f2278c01f4015802a00640188964802b07cc00a851080330064012801380f2189c4f181eb007e13c464d80290b3e16f42ba802a801b014c71280508007003400180f102ea2aac7678df906a6004c07b815b0732179a009c0350072000c145815f00023b3c226800d04e604240d78d51043d003600180f10c5a10040068eb300360d42006c003080237e42268035007238640af800102ea353c13981af060e1a3c329811501ee0c5c2f340058c5a05d401a80451555000e643817501ea038400180910289000e00184291d9d000e01a8175100e0a8c00280de80030994021805b12a2000c45880350072057c020800d127600bc2188959126e0374009846500020da403f894d06ba042402f401380862aac1d5843104ca18a400680350072057c0ba80031162016c4a9833f002625341ae895702123ac448b8c251c0a08bc08580b918fa0b52017cecf00850036492800d12ae099400188b10082010c01a803902be05d402d89511a9e0a3c4a683ab01160ce438c86430c8a) (ReplayFast.packedGroup 3 0x6003c3138005007a015c0d68539006e0002002c091000300040028b41005a38640f68b410aaa2e0a000c1f3000a09cc00380190062151470c80010436002415c8a7714da291c52584fb008e088c3e884bb0a32025403386e502be308c183818d0d1e19242c240098092001413980190062086c15c8e190002057c18386870cde044410a81d105c20024026800d06ba013c013836b03ad00260028273057200040af83070d0e19bc4f18009008222640ea88b906ba002c0eb88c08013278c02088c4800b004c003807913c600140508021002e00240258a8c8013006c03c803b13c6008a003c0070a72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19355 : (runProg 6 (evenMask 217) (s19355,get4 s19355 0) p19355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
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
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h68 h74 h76 h82 h88 h90 h102 h108 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19355 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4680,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1093,Z6483,Z1093,Z1093⟩,⟨Z2179,Z7779,Z2179,Z2179⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z298 u102 102),Z5195,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u76 Z1428 76),(R Z6829 u68 68),(R u76 Z1428 76),(R u76 Z1428 76)⟩,(R u127 (R u79 Z2446 79) 127),Z3593⟩,⟨⟨(R u79 Z645 79),(R (R Z5384 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7244 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2727 113),Z3854⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5811 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),(R (R Z7527 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2965,(R (R Z4278 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4785 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),Z6603,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u36 Z2244 36),(R u63 Z3272 63)⟩,⟨⟨Z349,(R Z5228 u90 90),Z349,Z349⟩,⟨Z1481,(R (R Z6874 u68 68) u108 108),Z1481,Z1481⟩,(R u113 Z2529 113),Z3661⟩,⟨⟨Z706,(R Z5528 u90 90),Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2800 u102 102) u126 126),Z3982⟩,⟨⟨Z963,(R Z6007 u68 68),Z963,Z963⟩,⟨Z2022,(R (R (R Z7558 u24 24) u88 88) u108 108),Z2022,Z2022⟩,(R u127 Z3056 127),(R (R Z4434 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5059 u90 90),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1289,(R Z6683 u108 108),Z1289,Z1289⟩,Z2340,Z3380⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z5281 u38 38) u102 102),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1504,(R (R (R Z7174 u24 24) u82 82) u88 88),Z1504,Z1504⟩,(R u49 Z2551 49),Z3721⟩,⟨⟨(R u15 Z739 15),(R (R Z5672 u38 38) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1813 u100 100),(R (R Z7402 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u127 Z2852 127),Z4126⟩,⟨⟨Z990,(R Z6219 u82 82),Z990,Z990⟩,⟨Z2064,Z7587,Z2064,Z2064⟩,(R u124 (R Z3122 u108 108) 124),Z4500⟩⟩,⟨⟨⟨Z249,Z5127,Z249,Z249⟩,⟨Z1366,(R (R (R Z6779 u24 24) u68 68) u88 88),Z1366,Z1366⟩,(R Z2369 u38 38),Z3491⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z5331 u38 38) u90 90) u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1520,(R (R (R Z7212 u24 24) u82 82) u88 88),Z1520,Z1520⟩,(R u113 Z2634 113),Z3764⟩,⟨⟨(R u15 Z762 15),(R (R Z5791 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1831 36),(R (R Z7509 u24 24) u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2908 u88 88),Z4190⟩,⟨⟨Z1058,(R (R Z6371 u24 24) u88 88),Z1058,Z1058⟩,⟨Z2134,Z7729,Z2134,Z2134⟩,Z3196,(R (R Z4604 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4698,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1110,Z6518,Z1110,Z1110⟩,⟨(R Z2183 u108 108),(R Z7833 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z308 15),Z5200,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u124 Z1438 124),(R Z6839 u68 68),(R u124 Z1438 124),(R u124 Z1438 124)⟩,Z2478,Z3615⟩,⟨⟨(R u79 Z658 79),Z5399,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1628 u24 24),(R Z7248 u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u113 Z2738 113),Z3873⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5962 u68 68) u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R (R Z7532 u24 24) u88 88),Z1923,Z1923⟩,(R Z2986 u60 60),(R (R Z4334 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4804 u38 38) u102 102),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1177 u88 88),Z6619,(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2295,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R Z377 u24 24),(R (R Z5234 u90 90) u126 126),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1491,(R (R (R Z6903 u24 24) u82 82) u88 88),Z1491,Z1491⟩,(R u113 Z2534 113),Z3680⟩,⟨⟨(R u74 Z710 74),(R (R (R Z5552 u38 38) u90 90) u102 102),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7321,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2804 u102 102) u126 126),Z4006⟩,⟨⟨Z967,(R Z6023 u68 68),Z967,Z967⟩,⟨Z2029,(R (R Z7562 u24 24) u88 88),Z2029,Z2029⟩,(R u127 Z3063 127),Z4450⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5074 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1295,(R (R Z6748 u68 68) u82 82),Z1295,Z1295⟩,Z2345,Z3397⟩,⟨⟨(R u65 Z449 65),Z5288,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1508,(R Z7186 u82 82),Z1508,Z1508⟩,(R u113 Z2572 113),Z3739⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5679 u38 38) u102 102) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1819 36),(R (R Z7409 u24 24) u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2882 u24 24),Z4142⟩,⟨⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R Z6295 u24 24) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R (R Z2077 u100 100) u102 102),Z7629,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u63 Z3126 63),Z4534⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z5139 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1388,(R (R (R Z6796 u24 24) u68 68) u88 88),Z1388,Z1388⟩,Z2381,Z3508⟩,⟨⟨(R u79 Z551 79),(R Z5337 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1540,(R Z7216 u82 82),Z1540,Z1540⟩,Z2647,Z3814⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5796 u38 38) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1835 36),(R (R Z7513 u24 24) u88 88),(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u49 Z2920 49),Z4210⟩,⟨⟨Z1070,(R (R (R Z6382 u24 24) u88 88) u108 108),Z1070,Z1070⟩,⟨Z2139,Z7739,Z2139,Z2139⟩,Z3200,(R (R (R Z4618 u38 38) u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4720 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z6547,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,Z2229,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z331 79),Z5204,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1452,(R Z6846 u68 68),Z1452,Z1452⟩,(R Z2503 u108 108),Z3619⟩,⟨⟨Z671,(R Z5411 u126 126),Z671,Z671⟩,⟨Z1644,(R (R Z7283 u82 82) u108 108),Z1644,Z1644⟩,(R u113 Z2745 113),Z3879⟩,⟨⟨Z917,(R Z5978 u68 68),Z917,Z917⟩,⟨Z2004,(R (R Z7539 u24 24) u88 88),Z2004,Z2004⟩,(R u124 Z3005 124),(R (R (R Z4386 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4868 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,Z6639,Z1235,Z1235⟩,Z2318,(R u127 Z3300 127)⟩,⟨⟨Z394,(R (R Z5259 u38 38) u102 102),Z394,Z394⟩,⟨Z1495,(R (R Z6947 u24 24) u88 88),Z1495,Z1495⟩,(R u113 Z2540 113),Z3688⟩,⟨⟨(R u74 Z715 74),(R (R (R (R Z5558 u38 38) u90 90) u102 102) u126 126),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1760 u100 100) u102 102),Z7352,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u63 Z2815 63),Z4022⟩,⟨⟨Z973,Z6063,Z973,Z973⟩,⟨(R u36 Z2037 36),Z7567,(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R u124 Z3108 124),Z4458⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5087 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1303,(R (R Z6754 u68 68) u82 82),Z1303,Z1303⟩,Z2351,Z3455⟩,⟨⟨(R u76 (R u74 Z489 74) 76),(R Z5297 u126 126),(R u76 (R u74 Z489 74) 76),(R u76 (R u74 Z489 74) 76)⟩,⟨Z1512,(R (R (R Z7202 u24 24) u82 82) u88 88),Z1512,Z1512⟩,(R u49 Z2597 49),Z3747⟩,⟨⟨(R u79 Z749 79),(R (R Z5719 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1823 36),(R (R Z7494 u24 24) u88 88),(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2886,(R (R Z4155 u38 38) u102 102)⟩,⟨⟨Z1023,(R (R Z6355 u24 24) u88 88),Z1023,Z1023⟩,⟨(R Z2081 u100 100),(R Z7692 u108 108),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u127 Z3162 127),(R (R Z4592 u38 38) u102 102)⟩⟩,⟨⟨⟨Z284,(R (R Z5158 u38 38) u102 102),Z284,Z284⟩,⟨Z1393,(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),Z1393,Z1393⟩,(R (R Z2399 u102 102) u126 126),Z3538⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z5352,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R (R Z1551 u90 90) u126 126),(R Z7223 u82 82),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,(R u124 Z2684 124),Z3829⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R (R Z5801 u38 38) u102 102) u126 126),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u36 Z1843 36),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u36 Z1843 36),(R u36 Z1843 36)⟩,(R u113 Z2943 113),Z4234⟩,⟨⟨Z1075,(R (R Z6388 u24 24) u88 88),Z1075,Z1075⟩,⟨Z2147,Z7755,Z2147,Z2147⟩,(R u63 Z3232 63),Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4775 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1127 u82 82),Z6563,(R Z1127 u82 82),(R Z1127 u82 82)⟩,(R Z2238 u108 108),(R u127 Z3263 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z5213 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1471,(R Z6854 u68 68),Z1471,Z1471⟩,(R u113 Z2525 113),Z3637⟩,⟨⟨(R u74 Z702 74),(R (R Z5474 u38 38) u102 102),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1656 u88 88),(R (R Z7307 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R Z2776 u38 38),Z3885⟩,⟨⟨Z950,(R Z5991 u68 68),Z950,Z950⟩,⟨Z2010,(R (R Z7549 u24 24) u88 88),Z2010,Z2010⟩,(R u127 (R u124 Z3045 124) 127),(R (R Z4418 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4872 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1282 u90 90),Z6663,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2328,Z3326⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R Z5277 u38 38) u102 102),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1500,(R (R (R Z6954 u24 24) u88 88) u108 108),Z1500,Z1500⟩,(R u49 Z2547 49),Z3704⟩,⟨⟨(R u15 Z728 15),(R (R Z5618 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1770 36),Z7393,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u127 Z2840 127),Z4036⟩,⟨⟨Z980,(R Z6186 u82 82),Z980,Z980⟩,⟨(R u36 Z2047 36),Z7577,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u124 (R Z3118 u108 108) 124),(R (R Z4480 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1343,(R (R (R Z6765 u24 24) u68 68) u88 88),Z1343,Z1343⟩,Z2360,Z3462⟩,⟨⟨(R u76 (R u74 Z500 74) 76),Z5323,(R u76 (R u74 Z500 74) 76),(R u76 (R u74 Z500 74) 76)⟩,⟨Z1516,(R (R (R Z7206 u24 24) u82 82) u88 88),Z1516,Z1516⟩,(R u113 Z2623 113),Z3759⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5724 u38 38) u102 102) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1827 36),(R (R Z7501 u24 24) u88 88),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2897,Z4172⟩,⟨⟨Z1051,(R (R Z6363 u24 24) u88 88),Z1051,Z1051⟩,⟨Z2108,Z7722,Z2108,Z2108⟩,(R u127 Z3166 127),(R (R Z4596 u38 38) u102 102)⟩⟩,⟨⟨⟨Z294,(R (R Z5162 u38 38) u102 102),Z294,Z294⟩,⟨Z1399,(R (R (R Z6805 u24 24) u68 68) u88 88),Z1399,Z1399⟩,(R u63 (R u15 Z2420 15) 63),Z3578⟩,⟨⟨(R u15 Z619 15),(R (R Z5364 u38 38) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7235 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2700,Z3842⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5806 u38 38) u102 102) u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),(R (R Z7521 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u113 Z2953 113),(R Z4250 u126 126)⟩,⟨⟨Z1083,(R (R Z6398 u24 24) u88 88),Z1083,Z1083⟩,⟨Z2167,(R Z7761 u108 108),Z2167,Z2167⟩,(R u63 Z3239 63),Z4652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4682,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1094,Z6495,Z1094,Z1094⟩,⟨(R u74 Z2180 74),(R Z7788 u108 108),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z299 u102 102),Z5196,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u124 Z1429 124),(R Z6830 u68 68),(R u124 Z1429 124),(R u124 Z1429 124)⟩,(R u127 (R u79 Z2447 79) 127),Z3595⟩,⟨⟨(R u79 Z646 79),(R (R Z5386 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7245 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2731 113),Z3861⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5813 u38 38) u102 102) u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),(R (R Z7528 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2972,Z4282⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4790 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1168,Z6607,Z1168,Z1168⟩,(R u36 Z2247 36),(R u63 Z3273 63)⟩,⟨⟨Z353,(R Z5229 u90 90),Z353,Z353⟩,⟨Z1482,(R (R Z6875 u68 68) u108 108),Z1482,Z1482⟩,(R u113 Z2530 113),Z3666⟩,⟨⟨Z707,(R (R Z5531 u90 90) u126 126),Z707,Z707⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7316 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2801 u126 126),(R Z3994 u90 90)⟩,⟨⟨Z964,(R (R Z6011 u68 68) u108 108),Z964,Z964⟩,⟨Z2024,(R (R (R Z7559 u24 24) u88 88) u108 108),Z2024,Z2024⟩,(R u127 Z3057 127),(R (R Z4436 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5062,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1290,Z6695,Z1290,Z1290⟩,Z2342,Z3392⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z5282 u38 38) u102 102),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1505,(R Z7176 u82 82),Z1505,Z1505⟩,(R u113 Z2568 113),Z3726⟩,⟨⟨(R u15 Z741 15),(R (R Z5673 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1814 u100 100),(R (R Z7404 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2855,(R Z4134 u90 90)⟩,⟨⟨(R Z995 u24 24),(R Z6223 u82 82),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2065,Z7602,Z2065,Z2065⟩,(R u124 (R Z3123 u108 108) 124),Z4502⟩⟩,⟨⟨⟨Z258,(R (R Z5129 u38 38) u102 102),Z258,Z258⟩,⟨Z1369,(R (R (R Z6793 u24 24) u68 68) u88 88),Z1369,Z1369⟩,Z2371,Z3493⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5333 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1528,(R (R (R Z7213 u24 24) u82 82) u88 88),Z1528,Z1528⟩,(R u113 Z2635 113),Z3773⟩,⟨⟨(R u15 Z766 15),(R (R Z5792 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1832 36),(R (R Z7510 u24 24) u88 88),(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R Z2909 u88 88),(R Z4198 u90 90)⟩,⟨⟨Z1063,(R (R Z6375 u24 24) u88 88),Z1063,Z1063⟩,⟨Z2136,Z7734,Z2136,Z2136⟩,Z3197,(R (R Z4606 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4708 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1111,Z6523,Z1111,Z1111⟩,⟨Z2191,(R Z7836 u108 108),Z2191,Z2191⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z309 15),Z5201,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u124 (R u76 Z1439 76) 124),(R Z6841 u68 68),(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,Z2479,Z3616⟩,⟨⟨(R u79 Z659 79),(R Z5402 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1629,(R (R Z7252 u82 82) u108 108),Z1629,Z1629⟩,(R u113 Z2739 113),Z3874⟩,⟨⟨Z887,(R (R Z5963 u68 68) u82 82),Z887,Z887⟩,⟨Z1977,(R (R (R Z7534 u24 24) u88 88) u108 108),Z1977,Z1977⟩,(R Z2989 u60 60),(R (R Z4336 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1179 u88 88),Z6623,(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2300,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R Z378 u24 24),Z5240,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1492,(R Z6906 u82 82),Z1492,Z1492⟩,(R u113 Z2536 113),Z3683⟩,⟨⟨Z712,(R (R (R Z5554 u38 38) u90 90) u102 102),Z712,Z712⟩,⟨Z1712,Z7332,Z1712,Z1712⟩,(R (R Z2805 u102 102) u126 126),(R (R Z4014 u38 38) u102 102)⟩,⟨⟨Z969,(R Z6026 u68 68),Z969,Z969⟩,⟨Z2030,(R (R Z7563 u24 24) u88 88),Z2030,Z2030⟩,(R u124 Z3099 124),Z4452⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5076,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1297,(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),Z1297,Z1297⟩,Z2347,Z3399⟩,⟨⟨(R u65 Z450 65),Z5289,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1509,(R (R (R Z7188 u24 24) u82 82) u88 88),Z1509,Z1509⟩,(R u113 Z2573 113),Z3742⟩,⟨⟨(R u79 Z745 79),(R Z5704 u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1820 36),Z7442,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R Z2883 u24 24),Z4146⟩,⟨⟨(R (R Z1020 u68 68) u82 82),Z6323,(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨(R (R Z2078 u100 100) u102 102),Z7636,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u63 Z3127 63),Z4538⟩⟩,⟨⟨⟨Z275,Z5144,Z275,Z275⟩,⟨Z1389,(R (R (R Z6797 u24 24) u68 68) u88 88),Z1389,Z1389⟩,Z2387,Z3510⟩,⟨⟨(R u79 Z555 79),(R (R Z5339 u90 90) u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1548 u90 90) u126 126),(R Z7218 u82 82),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,(R u36 Z2666 36),Z3817⟩,⟨⟨(R u79 Z786 79),(R (R Z5797 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1836 36),(R (R Z7514 u24 24) u88 88),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u49 Z2921 49),(R (R Z4218 u38 38) u102 102)⟩,⟨⟨Z1071,(R (R (R Z6383 u24 24) u88 88) u108 108),Z1071,Z1071⟩,⟨Z2141,(R Z7749 u108 108),Z2141,Z2141⟩,Z3201,(R (R (R Z4620 u38 38) u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4726 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z6551 u108 108),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,Z2235,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z334 79),Z5205,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1464,(R Z6849 u68 68),Z1464,Z1464⟩,Z2504,Z3620⟩,⟨⟨Z691,(R Z5414 u126 126),Z691,Z691⟩,⟨(R Z1653 u88 88),(R Z7289 u82 82),(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z2753,Z3880⟩,⟨⟨Z922,(R Z5982 u68 68),Z922,Z922⟩,⟨Z2006,(R (R Z7546 u24 24) u88 88),Z2006,Z2006⟩,(R (R Z3016 u90 90) u126 126),(R (R (R Z4388 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4869 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,Z6647,Z1236,Z1236⟩,Z2319,Z3319⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z5261,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1496,(R (R Z6948 u24 24) u88 88),Z1496,Z1496⟩,Z2541,Z3697⟩,⟨⟨(R u74 Z716 74),(R Z5567 u90 90),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R Z1761 u100 100) u102 102),Z7360,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u63 Z2826 63),Z4026⟩,⟨⟨Z974,(R Z6083 u108 108),Z974,Z974⟩,⟨Z2038,Z7569,Z2038,Z2038⟩,(R u124 Z3110 124),(R Z4466 u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5093 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1306,(R (R Z6755 u68 68) u82 82),Z1306,Z1306⟩,Z2352,Z3456⟩,⟨⟨(R u74 Z492 74),Z5299,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1513,(R (R (R Z7203 u24 24) u82 82) u88 88),Z1513,Z1513⟩,(R u49 Z2609 49),Z3749⟩,⟨⟨(R u79 Z750 79),(R (R Z5720 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1824 36),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2888,(R (R Z4156 u38 38) u102 102)⟩,⟨⟨Z1025,(R (R Z6358 u24 24) u88 88),Z1025,Z1025⟩,⟨(R (R Z2082 u100 100) u102 102),Z7694,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u127 Z3163 127),(R (R Z4593 u38 38) u102 102)⟩⟩,⟨⟨⟨Z285,(R (R Z5159 u38 38) u102 102),Z285,Z285⟩,⟨Z1394,(R (R (R Z6802 u24 24) u68 68) u88 88),Z1394,Z1394⟩,(R (R Z2400 u102 102) u126 126),Z3566⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R (R Z5354 u38 38) u102 102),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R (R Z1552 u90 90) u126 126),(R Z7226 u82 82),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,(R u124 Z2688 124),Z3830⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5802 u38 38) u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1871,(R (R Z7518 u24 24) u88 88),Z1871,Z1871⟩,(R u113 Z2946 113),Z4238⟩,⟨⟨Z1076,(R (R Z6390 u24 24) u88 88),Z1076,Z1076⟩,⟨Z2148,Z7758,Z2148,Z2148⟩,(R u63 Z3234 63),Z4638⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4776,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z6579,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,(R Z2240 u108 108),(R u63 Z3266 63)⟩,⟨⟨(R u79 Z343 79),Z5215,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1478,(R Z6855 u68 68),Z1478,Z1478⟩,(R u113 Z2526 113),Z3639⟩,⟨⟨(R u74 Z703 74),(R Z5521 u90 90),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1657 u88 88),(R (R Z7308 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R Z2778 u38 38),Z3886⟩,⟨⟨Z951,(R Z5994 u68 68),Z951,Z951⟩,⟨Z2013,(R (R Z7550 u24 24) u88 88),Z2013,Z2013⟩,(R u127 (R u124 Z3049 124) 127),(R (R Z4420 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4873 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1283 u90 90),Z6667,(R Z1283 u90 90),(R Z1283 u90 90)⟩,Z2329,Z3352⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R (R Z5278 u38 38) u102 102),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1501,(R (R Z6957 u24 24) u88 88),Z1501,Z1501⟩,(R u49 Z2548 49),Z3706⟩,⟨⟨(R u15 Z730 15),(R (R Z5654 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1808,(R (R Z7399 u24 24) u88 88),Z1808,Z1808⟩,(R u127 Z2841 127),Z4038⟩,⟨⟨Z984,(R Z6195 u82 82),Z984,Z984⟩,⟨(R u36 Z2048 36),Z7581,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u124 Z3119 124),Z4482⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5111 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1355,(R Z6767 u68 68),Z1355,Z1355⟩,Z2361,Z3465⟩,⟨⟨(R (R u74 Z510 74) u90 90),(R Z5327 u90 90),(R (R u74 Z510 74) u90 90),(R (R u74 Z510 74) u90 90)⟩,⟨Z1517,(R (R (R Z7208 u24 24) u82 82) u88 88),Z1517,Z1517⟩,(R u113 Z2624 113),Z3761⟩,⟨⟨(R u79 Z757 79),(R Z5749 u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1828 36),(R (R Z7502 u24 24) u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2899,Z4176⟩,⟨⟨Z1052,(R (R Z6366 u24 24) u88 88),Z1052,Z1052⟩,⟨Z2110,(R Z7724 u108 108),Z2110,Z2110⟩,(R Z3175 u126 126),(R (R Z4598 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R (R Z5164 u38 38) u102 102) u126 126),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1405,(R Z6809 u68 68),Z1405,Z1405⟩,(R u63 (R u15 Z2421 15) 63),Z3579⟩,⟨⟨(R u15 Z621 15),Z5369,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7237 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2706 49),Z3847⟩,⟨⟨(R u79 Z794 79),(R (R Z5807 u38 38) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1896 u38 38),(R (R Z7522 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u113 Z2955 113),Z4262⟩,⟨⟨Z1084,(R (R Z6399 u24 24) u88 88),Z1084,Z1084⟩,⟨(R u74 Z2169 74),(R Z7762 u108 108),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u63 Z3241 63),Z4658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4692 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,Z6507,Z1095,Z1095⟩,⟨(R u74 Z2181 74),(R Z7789 u108 108),(R u74 Z2181 74),(R u74 Z2181 74)⟩,(R u127 Z3249 127)⟩,⟨⟨Z300,Z5197,Z300,Z300⟩,⟨(R u124 (R u76 Z1430 76) 124),(R (R Z6834 u68 68) u108 108),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,Z2454,Z3613⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5389 u38 38) u102 102) u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1606,(R Z7246 u82 82),Z1606,Z1606⟩,(R u113 Z2732 113),Z3866⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5815 u38 38) u102 102) u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1920 u102 102),(R (R Z7529 u24 24) u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2983,Z4294⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4791,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1171,(R Z6611 u108 108),Z1171,Z1171⟩,(R u36 Z2253 36),(R u63 Z3274 63)⟩,⟨⟨Z366,(R Z5231 u90 90),Z366,Z366⟩,⟨Z1483,(R (R Z6876 u68 68) u108 108),Z1483,Z1483⟩,(R u113 Z2531 113),Z3668⟩,⟨⟨(R u74 Z708 74),(R (R (R Z5533 u38 38) u90 90) u102 102),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7317 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2802 u102 102),Z3998⟩,⟨⟨Z965,(R Z6015 u68 68),Z965,Z965⟩,⟨Z2027,(R (R (R Z7560 u24 24) u88 88) u108 108),Z2027,Z2027⟩,(R u127 Z3061 127),Z4438⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5064 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1292,Z6703,Z1292,Z1292⟩,Z2343,Z3393⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R (R Z5284 u38 38) u102 102) u126 126),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1506,(R Z7177 u82 82),Z1506,Z1506⟩,(R u113 Z2569 113),Z3733⟩,⟨⟨(R u79 Z742 79),(R (R Z5674 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1815 u100 100),(R (R (R Z7406 u24 24) u88 88) u108 108),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2859,Z4138⟩,⟨⟨Z1005,(R (R Z6238 u24 24) u88 88),Z1005,Z1005⟩,⟨Z2066,Z7604,Z2066,Z2066⟩,Z3124,(R (R Z4518 u38 38) u102 102)⟩⟩,⟨⟨⟨Z261,Z5134,Z261,Z261⟩,⟨Z1375,(R (R (R Z6794 u24 24) u68 68) u88 88),Z1375,Z1375⟩,Z2375,Z3495⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5334 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1529,(R (R (R Z7214 u24 24) u82 82) u88 88),Z1529,Z1529⟩,(R u113 Z2636 113),Z3810⟩,⟨⟨(R u15 Z767 15),(R (R Z5793 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1833 36),(R (R Z7511 u24 24) u88 88),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R Z2910 u88 88),Z4202⟩,⟨⟨Z1064,(R (R Z6378 u24 24) u88 88),Z1064,Z1064⟩,⟨Z2137,(R Z7736 u108 108),Z2137,Z2137⟩,Z3198,(R (R Z4608 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1112,Z6539,Z1112,Z1112⟩,⟨Z2192,Z7839,Z2192,Z2192⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z320 15),Z5202,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u124 (R u76 Z1440 76) 124),(R (R Z6843 u68 68) u108 108),(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,Z2494,Z3617⟩,⟨⟨(R u79 Z660 79),Z5404,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1630 u24 24),(R (R Z7260 u82 82) u108 108),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u113 Z2743 113),Z3875⟩,⟨⟨Z888,(R (R (R Z5974 u24 24) u68 68) u88 88),Z888,Z888⟩,⟨Z2001,(R (R Z7535 u24 24) u88 88),Z2001,Z2001⟩,Z2990,Z4356⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4819 u90 90),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1180 u88 88),Z6631,(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2303,(R u127 Z3298 127)⟩,⟨⟨(R Z379 u24 24),Z5243,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1493,(R (R Z6932 u24 24) u88 88),Z1493,Z1493⟩,(R u113 Z2537 113),Z3684⟩,⟨⟨Z713,(R (R (R Z5555 u38 38) u90 90) u102 102),Z713,Z713⟩,⟨(R Z1737 u38 38),Z7340,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2806,(R (R Z4016 u38 38) u102 102)⟩,⟨⟨Z970,(R (R Z6046 u24 24) u88 88),Z970,Z970⟩,⟨(R u36 Z2035 36),(R (R Z7564 u24 24) u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u124 Z3101 124),Z4454⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5077,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1299,(R (R Z6752 u68 68) u82 82),Z1299,Z1299⟩,Z2348,Z3451⟩,⟨⟨(R u65 Z452 65),Z5292,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1510,(R Z7191 u82 82),Z1510,Z1510⟩,(R u113 Z2575 113),Z3745⟩,⟨⟨(R u79 Z747 79),(R (R Z5717 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1821 36),(R (R Z7489 u24 24) u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R Z2884 u24 24),(R (R Z4153 u38 38) u102 102)⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R (R Z6350 u24 24) u88 88),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),Z7639,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u63 Z3128 63),(R Z4550 u126 126)⟩⟩,⟨⟨⟨Z276,(R Z5147 u126 126),Z276,Z276⟩,⟨Z1390,(R (R (R Z6798 u24 24) u68 68) u88 88),Z1390,Z1390⟩,(R (R Z2395 u102 102) u126 126),Z3517⟩,⟨⟨(R u79 Z556 79),Z5341,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z7220 u82 82),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,(R u124 Z2678 124),Z3823⟩,⟨⟨(R u79 Z787 79),(R (R Z5798 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1837 36),(R (R Z7515 u24 24) u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u49 Z2932 49),Z4222⟩,⟨⟨Z1072,(R (R Z6386 u24 24) u88 88),Z1072,Z1072⟩,⟨Z2142,Z7751,Z2142,Z2142⟩,Z3202,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4759 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z6555,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,(R Z2236 u108 108),(R u127 Z3260 127)⟩,⟨⟨(R u79 Z335 79),(R Z5207 u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1465,(R (R Z6851 u68 68) u108 108),Z1465,Z1465⟩,(R Z2505 u108 108),Z3632⟩,⟨⟨(R Z694 u10 10),(R Z5424 u90 90),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1654 u88 88),Z7296,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2764,Z3881⟩,⟨⟨Z948,(R Z5986 u68 68),Z948,Z948⟩,⟨Z2007,(R (R (R Z7547 u24 24) u88 88) u108 108),Z2007,Z2007⟩,Z3018,(R Z4400 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4870 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1273,(R Z6655 u108 108),Z1273,Z1273⟩,Z2326,Z3323⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z5264,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1497,(R (R Z6949 u24 24) u88 88),Z1497,Z1497⟩,(R u49 Z2543 49),Z3701⟩,⟨⟨Z717,(R Z5569 u90 90),Z717,Z717⟩,⟨(R Z1763 u102 102),Z7375,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u127 Z2834 127),Z4030⟩,⟨⟨Z978,(R (R (R Z6178 u24 24) u82 82) u88 88),Z978,Z978⟩,⟨Z2039,Z7571,Z2039,Z2039⟩,(R u124 Z3112 124),Z4470⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5103 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1311 u10 10),(R (R (R Z6759 u68 68) u82 82) u108 108),(R Z1311 u10 10),(R Z1311 u10 10)⟩,Z2354,Z3458⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z5307,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1514,(R (R (R Z7204 u24 24) u82 82) u88 88),Z1514,Z1514⟩,(R u113 Z2621 113),Z3756⟩,⟨⟨(R u79 Z751 79),(R (R Z5721 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1825 36),(R (R Z7497 u24 24) u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2891,Z4166⟩,⟨⟨Z1046,(R (R Z6359 u24 24) u88 88),Z1046,Z1046⟩,⟨Z2084,(R Z7700 u108 108),Z2084,Z2084⟩,(R u127 Z3164 127),(R (R Z4594 u38 38) u102 102)⟩⟩,⟨⟨⟨Z287,(R (R Z5160 u38 38) u102 102),Z287,Z287⟩,⟨Z1395,(R (R (R Z6803 u24 24) u68 68) u88 88),Z1395,Z1395⟩,(R u63 (R u15 Z2411 15) 63),Z3572⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z5359,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7227 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u124 Z2691 124),Z3831⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5803 u38 38) u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1892 u38 38),(R (R Z7519 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u113 Z2947 113),Z4240⟩,⟨⟨Z1081,(R (R Z6391 u24 24) u88 88),Z1081,Z1081⟩,⟨Z2150,(R Z7759 u108 108),Z2150,Z2150⟩,(R u63 Z3235 63),(R Z4646 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4780,Z35,Z35⟩,⟨Z1129,(R Z6583 u108 108),Z1129,Z1129⟩,Z2241,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z344 79),(R Z5224 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1479,(R (R Z6864 u68 68) u108 108),Z1479,Z1479⟩,(R u113 Z2527 113),Z3641⟩,⟨⟨(R u74 Z704 74),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7309 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2783,(R (R Z3939 u38 38) u102 102)⟩,⟨⟨Z960,(R Z5995 u68 68),Z960,Z960⟩,⟨Z2015,(R (R Z7551 u24 24) u88 88),Z2015,Z2015⟩,(R u127 (R u124 Z3050 124) 127),Z4424⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R (R Z4875 u38 38) u102 102) u126 126),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1285 u90 90),(R Z6675 u108 108),(R Z1285 u90 90),(R Z1285 u90 90)⟩,Z2330,Z3375⟩,⟨⟨(R u1 Z426 1),(R (R Z5279 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1502,Z6988,Z1502,Z1502⟩,(R u49 Z2549 49),Z3716⟩,⟨⟨(R u15 Z732 15),Z5659,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1809,(R (R Z7400 u24 24) u88 88),Z1809,Z1809⟩,(R u127 Z2847 127),(R Z4046 u126 126)⟩,⟨⟨Z985,(R Z6207 u82 82),Z985,Z985⟩,⟨(R u36 Z2049 36),(R Z7583 u108 108),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u124 (R Z3120 u108 108) 124),Z4492⟩⟩,⟨⟨⟨Z244,(R (R Z5114 u90 90) u126 126),Z244,Z244⟩,⟨Z1356,(R Z6768 u68 68),Z1356,Z1356⟩,Z2364,Z3488⟩,⟨⟨(R u15 Z531 15),(R Z5328 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1518,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z1518,Z1518⟩,(R u113 Z2632 113),Z3762⟩,⟨⟨(R u15 Z760 15),(R (R Z5789 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1829 36),(R (R Z7505 u24 24) u88 88),(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2902,(R Z4186 u126 126)⟩,⟨⟨Z1053,(R (R Z6367 u24 24) u88 88),Z1053,Z1053⟩,⟨Z2131,(R Z7726 u108 108),Z2131,Z2131⟩,Z3194,(R (R Z4600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z296 u102 102),Z5193,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1418 u12 12) u60 60),(R Z6815 u68 68),(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,(R u127 (R u79 Z2437 79) 127),Z3582⟩,⟨⟨(R u15 Z622 15),(R Z5372 u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7241 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2707 49),Z3848⟩,⟨⟨Z811,(R (R Z5808 u38 38) u102 102),Z811,Z811⟩,⟨Z1897,(R (R Z7524 u24 24) u88 88),Z1897,Z1897⟩,(R u113 Z2956 113),Z4266⟩,⟨⟨Z1085,Z6423,Z1085,Z1085⟩,⟨(R u74 Z2171 74),Z7765,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u63 Z3244 63),Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1096,(R Z6515 u108 108),Z1096,Z1096⟩,⟨(R u74 Z2182 74),Z7795,(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z305 15),(R (R Z5199 u38 38) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u76 Z1437 76),(R Z6836 u68 68),(R u76 Z1437 76),(R u76 Z1437 76)⟩,Z2477,Z3614⟩,⟨⟨(R u79 Z648 79),Z5393,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1627 u24 24),(R Z7247 u82 82),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u113 Z2733 113),Z3868⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5955 u68 68),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1922 u102 102),(R (R Z7530 u24 24) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2984,Z4298⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4795,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1176 u88 88),Z6615,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R (R Z2265 u12 12) u60 60),(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R Z376 u24 24),(R Z5232 u90 90),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1490,(R Z6882 u68 68),Z1490,Z1490⟩,(R u113 Z2533 113),Z3670⟩,⟨⟨(R u74 Z709 74),(R (R Z5541 u90 90) u126 126),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7319 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2803 u102 102) u126 126),Z4002⟩,⟨⟨Z966,(R Z6019 u68 68),Z966,Z966⟩,⟨Z2028,(R (R Z7561 u24 24) u88 88),Z2028,Z2028⟩,(R u127 Z3062 127),Z4448⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5072 u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1293,(R (R (R Z6717 u24 24) u68 68) u88 88),Z1293,Z1293⟩,Z2344,Z3395⟩,⟨⟨(R u65 Z446 65),Z5285,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1507,(R Z7185 u82 82),Z1507,Z1507⟩,(R u113 Z2570 113),Z3735⟩,⟨⟨(R u79 Z743 79),(R (R Z5676 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,(R (R Z7408 u24 24) u88 88),Z1817,Z1817⟩,(R Z2881 u24 24),Z4140⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z6294 u24 24) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2076,Z7622,Z2076,Z2076⟩,(R u63 Z3125 63),(R (R Z4520 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5137 u126 126),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1381,(R (R (R Z6795 u24 24) u68 68) u88 88),Z1381,Z1381⟩,Z2378,Z3496⟩,⟨⟨(R u79 Z550 79),(R Z5336 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1534,(R Z7215 u82 82),Z1534,Z1534⟩,Z2645,Z3813⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5795 u38 38) u102 102) u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1834 36),(R (R Z7512 u24 24) u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R Z2911 u88 88),Z4206⟩,⟨⟨Z1069,(R (R Z6379 u24 24) u88 88),Z1069,Z1069⟩,⟨Z2138,Z7738,Z2138,Z2138⟩,Z3199,(R (R Z4612 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1122,Z6543,Z1122,Z1122⟩,⟨Z2214,(R Z7845 u108 108),Z2214,Z2214⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z328 79),Z5203,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1447,(R Z6845 u68 68),Z1447,Z1447⟩,Z2495,Z3618⟩,⟨⟨Z669,(R Z5407 u126 126),Z669,Z669⟩,⟨(R Z1631 u24 24),(R Z7262 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u113 Z2744 113),Z3878⟩,⟨⟨Z889,(R (R (R Z5975 u24 24) u68 68) u88 88),Z889,Z889⟩,⟨Z2002,(R (R Z7537 u24 24) u88 88),Z2002,Z2002⟩,(R u124 Z2994 124),(R Z4378 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4850 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,(R Z6635 u108 108),Z1181,Z1181⟩,Z2304,(R u127 Z3299 127)⟩,⟨⟨Z383,Z5247,Z383,Z383⟩,⟨Z1494,Z6935,Z1494,Z1494⟩,(R u113 Z2538 113),Z3686⟩,⟨⟨(R u74 Z714 74),(R (R (R Z5556 u38 38) u90 90) u102 102),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1759 u100 100) u102 102),Z7350,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u63 Z2814 63),Z4018⟩,⟨⟨Z972,(R (R Z6047 u24 24) u88 88),Z972,Z972⟩,⟨(R u36 Z2036 36),(R (R Z7566 u24 24) u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u124 Z3106 124),Z4456⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5079 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1301,(R (R Z6753 u68 68) u82 82),Z1301,Z1301⟩,Z2349,Z3452⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z5294,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1511,(R Z7195 u82 82),Z1511,Z1511⟩,(R Z2593 u82 82),Z3746⟩,⟨⟨(R u79 Z748 79),(R (R Z5718 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1822 36),(R (R Z7490 u24 24) u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z2885 u24 24),(R (R Z4154 u38 38) u102 102)⟩,⟨⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R Z6351 u24 24) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R Z2080 u102 102),Z7642,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u63 Z3140 63),(R (R Z4590 u38 38) u102 102)⟩⟩,⟨⟨⟨Z281,(R (R Z5157 u38 38) u102 102),Z281,Z281⟩,⟨Z1392,(R (R (R Z6799 u24 24) u68 68) u88 88),Z1392,Z1392⟩,(R (R Z2398 u102 102) u126 126),Z3536⟩,⟨⟨(R u79 Z557 79),Z5348,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1550 u126 126),(R Z7221 u82 82),(R Z1550 u126 126),(R Z1550 u126 126)⟩,(R u124 Z2682 124),Z3826⟩,⟨⟨(R u79 Z788 79),(R (R Z5799 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z1838 36),(R (R Z7516 u24 24) u88 88),(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u113 Z2940 113),Z4230⟩,⟨⟨Z1074,(R (R Z6387 u24 24) u88 88),Z1074,Z1074⟩,⟨Z2144,(R Z7754 u108 108),Z2144,Z2144⟩,Z3203,Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4768,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1126 u88 88),Z6559,(R Z1126 u88 88),(R Z1126 u88 88)⟩,(R Z2237 u108 108),(R u127 Z3261 127)⟩,⟨⟨(R u79 Z340 79),(R Z5208 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1470,(R Z6853 u68 68),Z1470,Z1470⟩,(R u49 Z2524 49),Z3635⟩,⟨⟨Z695,(R (R Z5455 u38 38) u102 102),Z695,Z695⟩,⟨Z1655,Z7305,Z1655,Z1655⟩,Z2768,Z3882⟩,⟨⟨Z949,(R Z5990 u68 68),Z949,Z949⟩,⟨Z2009,(R (R Z7548 u24 24) u88 88),Z2009,Z2009⟩,(R u63 Z3037 63),(R Z4408 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4871 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1274,Z6659,Z1274,Z1274⟩,Z2327,Z3324⟩,⟨⟨(R Z403 u88 88),(R Z5267 u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1499,(R (R Z6952 u24 24) u88 88),Z1499,Z1499⟩,(R u49 Z2546 49),Z3703⟩,⟨⟨Z721,(R (R Z5599 u38 38) u102 102),Z721,Z721⟩,⟨Z1765,(R Z7388 u108 108),Z1765,Z1765⟩,(R u127 Z2837 127),Z4034⟩,⟨⟨Z979,(R (R (R Z6179 u24 24) u82 82) u88 88),Z979,Z979⟩,⟨Z2040,Z7572,Z2040,Z2040⟩,(R u124 Z3115 124),(R (R Z4478 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5104 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,(R (R Z6761 u68 68) u82 82),Z1341,Z1341⟩,Z2358,Z3460⟩,⟨⟨(R u76 (R u74 Z498 74) 76),(R (R Z5318 u38 38) u102 102),(R u76 (R u74 Z498 74) 76),(R u76 (R u74 Z498 74) 76)⟩,⟨Z1515,(R (R (R Z7205 u24 24) u82 82) u88 88),Z1515,Z1515⟩,(R u113 Z2622 113),Z3758⟩,⟨⟨(R u79 Z752 79),(R (R Z5722 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1826 36),(R (R Z7500 u24 24) u88 88),(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2896,Z4168⟩,⟨⟨Z1048,(R (R Z6362 u24 24) u88 88),Z1048,Z1048⟩,⟨Z2104,Z7702,Z2104,Z2104⟩,(R u127 Z3165 127),(R (R Z4595 u38 38) u102 102)⟩⟩,⟨⟨⟨Z290,(R (R Z5161 u38 38) u102 102),Z290,Z290⟩,⟨Z1396,(R (R (R Z6804 u24 24) u68 68) u88 88),Z1396,Z1396⟩,(R u63 (R u15 Z2417 15) 63),Z3575⟩,⟨⟨Z618,(R Z5362 u126 126),Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7231 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2696 u100 100),Z3832⟩,⟨⟨(R u79 Z792 79),(R (R Z5804 u38 38) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1893 u38 38),(R (R Z7520 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u113 Z2952 113),Z4242⟩,⟨⟨Z1082,(R (R Z6394 u24 24) u88 88),Z1082,Z1082⟩,⟨Z2153,(R Z7760 u108 108),Z2153,Z2153⟩,(R u63 Z3238 63),Z4650⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4781,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1153 u24 24),Z6595,(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2243,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1480,(R Z6866 u68 68),Z1480,Z1480⟩,(R u113 Z2528 113),Z3656⟩,⟨⟨Z705,(R Z5525 u90 90),Z705,Z705⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7313 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2792,Z3978⟩,⟨⟨Z961,(R Z6003 u68 68),Z961,Z961⟩,⟨Z2016,(R (R (R Z7557 u24 24) u88 88) u108 108),Z2016,Z2016⟩,(R u127 (R u124 Z3051 124) 127),Z4426⟩⟩,⟨⟨⟨(R u36 Z148 36),Z5057,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R Z1286 u90 90),(R Z6679 u108 108),(R Z1286 u90 90),(R Z1286 u90 90)⟩,Z2331,Z3378⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z5280 u38 38) u102 102),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1503,Z6990,Z1503,Z1503⟩,(R u49 Z2550 49),Z3719⟩,⟨⟨(R u15 Z734 15),(R Z5662 u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1812 u100 100),(R (R Z7401 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u127 Z2850 127),Z4122⟩,⟨⟨Z986,(R (R Z6215 u82 82) u108 108),Z986,Z986⟩,⟨Z2050,Z7584,Z2050,Z2050⟩,(R u124 (R Z3121 u108 108) 124),Z4498⟩⟩,⟨⟨⟨Z247,(R (R Z5118 u38 38) u102 102),Z247,Z247⟩,⟨Z1364,(R Z6776 u68 68),Z1364,Z1364⟩,Z2367,Z3489⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5329 u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1519,(R (R (R Z7211 u24 24) u82 82) u88 88),Z1519,Z1519⟩,(R u113 Z2633 113),Z3763⟩,⟨⟨(R u15 Z761 15),(R (R Z5790 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1830 36),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R Z2907 u88 88),(R Z4188 u126 126)⟩,⟨⟨Z1057,(R (R Z6370 u24 24) u88 88),Z1057,Z1057⟩,⟨Z2133,Z7728,Z2133,Z2133⟩,Z3195,(R (R Z4602 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R Z5194 u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u124 Z1427 124),(R Z6826 u68 68),(R u124 Z1427 124),(R u124 Z1427 124)⟩,(R u127 (R u79 Z2443 79) 127),Z3591⟩,⟨⟨(R u15 Z634 15),(R (R Z5383 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7243 u82 82) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2719 49),Z3849⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5810 u38 38) u102 102) u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,(R (R (R Z7526 u24 24) u88 88) u108 108),Z1911,Z1911⟩,(R u113 Z2958 113),Z4270⟩,⟨⟨Z1086,Z6434,Z1086,Z1086⟩,⟨(R u74 Z2172 74),(R Z7777 u108 108),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R u63 Z3245 63),Z4678⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19355 ok19355)
