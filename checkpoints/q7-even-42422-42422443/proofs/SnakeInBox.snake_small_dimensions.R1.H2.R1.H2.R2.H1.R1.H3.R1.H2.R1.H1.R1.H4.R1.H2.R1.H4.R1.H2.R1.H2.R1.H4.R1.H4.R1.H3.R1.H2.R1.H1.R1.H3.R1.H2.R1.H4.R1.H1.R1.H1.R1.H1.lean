import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s19667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822239234749645635624) (lf 57349) (lf 57349)) (node (lf 26941055131685) (lf 91263223513124) (lf 26941055131685) (lf 26941055131685)) (lf 1135030266232520916) (lf 8658067577)) (node (node (lf 13624254603) (lf 666607514057605128) (lf 13624254603) (lf 13624254603)) (node (lf 3825655833) (lf 1062964968028782628) (lf 3825655833) (lf 3825655833)) (lf 9076870068535266164902) (lf 3293509)) (node (node (lf 12282159239) (lf 7453151215494289850380) (lf 12282159239) (lf 12282159239)) (node (lf 1486246157188947978) (lf 990907372917112880) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 16040911055) (lf 123155503644696)) (node (node (lf 1319069) (lf 990873288056274964) (lf 1319069) (lf 1319069)) (lf 14295916693) (lf 16577880247) (lf 131955623329876))) (node (node (node (lf 2483101701) (lf 8265123224305089069100) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 3758489636) (lf 1433647) (lf 1433647)) (lf 15101305041) (lf 3285391)) (node (node (lf 85771370446980) (lf 936823494652755976) (lf 85771370446980) (lf 85771370446980)) (node (lf 16845856939) (lf 8707908129171172032550) (lf 16845856939) (lf 16845856939)) (lf 9150666052579048063144) (lf 3359063)) (node (node (lf 1946378259) (lf 990868890009763852) (lf 1946378259) (lf 1946378259)) (node (lf 131405532717255) (lf 9003001997752602951730) (lf 131405532717255) (lf 131405532717255)) (lf 141303419314385) (lf 138548935098396)) (node (node (lf 100617059360903) (lf 909808493555744788) (lf 100617059360903) (lf 100617059360903)) (lf 135804116164807) (lf 17249018089) (lf 85772107743256))) (node (node (node (lf 2617319431) (lf 9298167915131978907694) (lf 2617319431) (lf 2617319431)) (node (lf 11216124826914795126824) (lf 1062947375842476068) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 133056612319460) (lf 3440927)) (node (node (lf 12013707411) (lf 936823494652854280) (lf 12013707411) (lf 12013707411)) (node (lf 2097312) (lf 9003074050948594499626) (lf 2097312) (lf 2097312)) (lf 16040943787) (lf 3342701)) (node (node (lf 10478164982626875817996) (lf 990868890009862156) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 131956429430990) (lf 8117513256112264724548) (lf 131956429430990) (lf 131956429430990)) (lf 16846315699) (lf 100067235512366)) (node (node (lf 57728185999399) (lf 936830091722686484) (lf 57728185999399) (lf 57728185999399)) (lf 136354475983000) (lf 2072701) (lf 100065759117336))) (node (node (node (lf 92919001325703) (lf 138555109113976) (lf 92919001325703) (lf 92919001325703)) (node (lf 7852204069) (lf 936857579513495588) (lf 7852204069) (lf 7852204069)) (lf 15906676933) (lf 3424565)) (node (node (lf 86321931657349) (lf 8560181037701221892104) (lf 86321931657349) (lf 86321931657349)) (node (lf 126458200121478) (lf 936856480001851440) (lf 126458200121478) (lf 126458200121478)) (lf 139104396091565) (lf 3506557)) (node (node (lf 778263) (lf 8707754992490189996044) (lf 778263) (lf 778263)) (node (lf 1089990970819895442) (lf 9003074071839315427408) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 139104664461525) (lf 1523770)) (node (node (lf 127554691580040) (lf 8707773011286746021908) (lf 127554691580040) (lf 127554691580040)) (lf 9224371956382669815962) (lf 16980549869) (lf 8264916049926136627228)))) (node (node (node (node (lf 155659) (lf 102265856147496) (lf 155659) (lf 155659)) (node (lf 59926403964965) (lf 1062940778772611108) (lf 59926403964965) (lf 59926403964965)) (lf 794719) (lf 8658034785)) (node (node (lf 13624369291) (lf 7231790284410349322248) (lf 13624369291) (lf 13624369291)) (node (lf 3825541145) (lf 1098999263142838308) (lf 3825541145) (lf 3825541145)) (lf 8121098345) (lf 3490121)) (node (node (lf 1253401) (lf 8559955859918876213260) (lf 1253401) (lf 1253401)) (node (lf 119860593516682) (lf 1062970465587003440) (lf 119860593516682) (lf 119860593516682)) (lf 1974385) (lf 92369446043676)) (node (node (lf 3020234789) (lf 8707610881700160389140) (lf 3020234789) (lf 3020234789)) (lf 16443416773) (lf 9150697582724241866934) (lf 136353804124246))) (node (node (node (lf 4630618117) (lf 8855256906177794457646) (lf 4630618117) (lf 4630618117)) (node (lf 96218744414351) (lf 114354578391076) (lf 96218744414351) (lf 96218744414351)) (lf 9445746397716005126304) (lf 3178765)) (node (node (lf 94568470126724) (lf 1062924286098178056) (lf 94568470126724) (lf 94568470126724)) (node (lf 2072763) (lf 936842186350526506) (lf 2072763) (lf 2072763)) (lf 1117024664621449384) (lf 3375457)) (node (node (lf 10537361555) (lf 765688905688498188) (lf 10537361555) (lf 10537361555)) (node (lf 8781650092566125265038) (lf 1098989367538040888) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1153054011731837136) (lf 1376296)) (node (node (lf 1035923583082487942) (lf 1062930883168043028) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 14430150809) (lf 8389615707) (lf 6346436649659320827928))) (node (node (node (lf 10134560903) (lf 136351925076026) (lf 10134560903) (lf 10134560903)) (node (lf 133603213631667) (lf 111055640920100) (lf 133603213631667) (lf 133603213631667)) (lf 7047258181) (lf 3309861)) (node (node (lf 14161436819) (lf 1098953083654111240) (lf 14161436819) (lf 14161436819)) (node (lf 15302557893) (lf 1098976173398310960) (lf 15302557893) (lf 15302557893)) (lf 1941613) (lf 3482023)) (node (node (lf 10537361549) (lf 8707664920497642422284) (lf 10537361549) (lf 10537361549)) (node (lf 12470512453668972429395) (lf 8707908145663846449220) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 8389566579) (lf 123156980039726)) (node (node (lf 57727649128485) (lf 7748515297854340235284) (lf 57727649128485) (lf 57727649128485)) (lf 121510733439179) (lf 14020102025498824900700) (lf 123155503644696))) (node (node (node (lf 92368171745412) (lf 1099008066416705644) (lf 92368171745412) (lf 92368171745412)) (node (lf 1387172460662915092) (lf 945866977925742628) (lf 1387172460662915092) (lf 1387172460662915092)) (lf 7047274567) (lf 3506487)) (node (node (lf 7822122132367603810436) (lf 8707800026287440527368) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4765294601) (lf 1062957271447273520) (lf 4765294601) (lf 4765294601)) (lf 1080994218402152620) (lf 3441023)) (node (node (lf 1319055) (lf 8707854071681992327180) (lf 1319055) (lf 1319055)) (node (lf 64327672045651) (lf 9003056064037875679324) (lf 64327672045651) (lf 64327672045651)) (lf 1117027414004498644) (lf 136351925076026)) (node (node (lf 10994736874783114616842) (lf 8707800032884510294036) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 68725718605909) (lf 1007735) (lf 8264925057125391384604)))) (node (node (node (node (lf 1204357) (lf 100067101294636) (lf 1204357) (lf 1204357)) (node (lf 59926672416781) (lf 882798990016725028) (lf 59926672416781) (lf 59926672416781)) (lf 1827035) (lf 2105597)) (node (node (lf 24740957888517) (lf 747672307484622856) (lf 24740957888517) (lf 24740957888517)) (node (lf 1531963) (lf 91263223595046) (lf 1531963) (lf 1531963)) (lf 136905372803303) (lf 3293515)) (node (node (lf 84122774184073) (lf 76969035464716) (lf 84122774184073) (lf 84122774184073)) (node (lf 1695823) (lf 936846584397103154) (lf 1695823) (lf 1695823)) (lf 62129454063665) (lf 102265050841116)) (node (node (lf 56628540153895) (lf 765693304271880212) (lf 56628540153895) (lf 56628540153895)) (lf 9003002017000365523092) (lf 70926621024313) (lf 131956428636256))) (node (node (node (lf 9463472261) (lf 119858445107246) (lf 9463472261) (lf 9463472261)) (node (lf 130853629149350) (lf 129749620228132) (lf 130853629149350) (lf 130853629149350)) (lf 942187) (lf 3326229)) (node (node (lf 11745222791) (lf 7231871349203642138632) (lf 11745222791) (lf 11745222791)) (node (lf 1417373) (lf 9002812842170206535722) (lf 1417373) (lf 1417373)) (lf 7315742795) (lf 3514795)) (node (node (lf 14698111115) (lf 7674611223571009454092) (lf 14698111115) (lf 14698111115)) (node (lf 7583965263) (lf 1098992666072973368) (lf 7583965263) (lf 7583965263)) (lf 7718199347) (lf 136350717116456)) (node (node (lf 26940786663461) (lf 7305712375291212873748) (lf 26940786663461) (lf 26940786663461)) (lf 16711950549) (lf 16980599019) (lf 8264898033328603856920))) (node (node (node (lf 13355835527) (lf 123159932829786) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376620322962) (lf 129749620293668) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 7315693605) (lf 3309867)) (node (node (lf 1946361877) (lf 990866690986672136) (lf 1946361877) (lf 1946361877)) (node (lf 1630279) (lf 114354578456624) (lf 1630279) (lf 1630279)) (lf 13429788193594314407980) (lf 3408249)) (node (node (lf 10805813389) (lf 1098955282677432332) (lf 10805813389) (lf 10805813389)) (node (lf 12470512453668972421138) (lf 8707908146763358076998) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 8389566549) (lf 102266795671606)) (node (node (lf 31339370061833) (lf 7453376399873705295892) (lf 31339370061833) (lf 31339370061833)) (lf 138003542139035) (lf 16980599021) (lf 8265123213309972791320))) (node (node (node (lf 1138699) (lf 630578717843881992) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855638) (lf 1098989367538040868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16577798375) (lf 3440955)) (node (node (lf 5838675991) (lf 8707908112678497615880) (lf 5838675991) (lf 5838675991)) (node (lf 7047094341) (lf 1098987168514752560) (lf 7047094341) (lf 7047094341)) (lf 1957999) (lf 92369177608216)) (node (node (lf 1826971) (lf 765693303332306964) (lf 1826971) (lf 1826971)) (lf 64327135158293) (lf 8121147479) (lf 1753174)) (node (node (lf 129204361732267) (lf 8707809040083765051412) (lf 129204361732267) (lf 129204361732267)) (lf 68725987057693) (lf 2105583) (lf 123155772080156)))) (node (node (node (node (lf 80273610948740) (lf 123156845821996) (lf 80273610948740) (lf 80273610948740)) (node (lf 15906218155) (lf 1044928579017981988) (lf 15906218155) (lf 15906218155)) (lf 12987084341976450695248) (lf 2105585)) (node (node (lf 1206988891270258698) (lf 74770549080072) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11585104751532957843482) (lf 936839987327336486) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 132506789388457) (lf 3162451)) (node (node (lf 10268876937) (lf 891789696731217932) (lf 10268876937) (lf 10268876937)) (node (lf 131405666967755) (lf 9002920932959310135346) (lf 131405666967755) (lf 131405666967755)) (lf 132507192074449) (lf 119857237147676)) (node (node (lf 96218610196615) (lf 9002776801278559600660) (lf 96218610196615) (lf 96218610196615)) (lf 16577650899) (lf 16712130805) (lf 138554572243056))) (node (node (node (lf 13221601413) (lf 8265096203806836424750) (lf 13221601413) (lf 13221601413)) (node (lf 62125695688749) (lf 891810587452260388) (lf 62125695688749) (lf 62125695688749)) (lf 1990885) (lf 3391773)) (node (node (lf 5570207763) (lf 8707628889501600137224) (lf 5570207763) (lf 5570207763)) (node (lf 516155) (lf 8707755008982864412714) (lf 516155) (lf 516155)) (lf 16846266603) (lf 3309923)) (node (node (lf 51129237069837) (lf 801717702841729036) (lf 51129237069837) (lf 51129237069837)) (node (lf 132506252353743) (lf 7674737355146901635140) (lf 132506252353743) (lf 132506252353743)) (lf 16443662515) (lf 1409068)) (node (node (lf 31339370061863) (lf 8707664924895688933396) (lf 31339370061863) (lf 31339370061863)) (lf 136354475983060) (lf 16846250203) (lf 94568200896536))) (node (node (node (lf 7305658333200028598407) (lf 136354475212896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3422855189) (lf 945863679390810148) (lf 3422855189) (lf 3422855189)) (lf 15906709733) (lf 3457327)) (node (node (lf 83418980732527781374738436) (lf 7674728314962298044424) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 118211393151111) (lf 129749620293680) (lf 118211393151111) (lf 118211393151111)) (lf 132507057873069) (lf 3187075)) (node (node (lf 14832345237) (lf 8560172032700990390284) (lf 14832345237) (lf 14832345237)) (node (lf 120410819158163) (lf 9003074068540780544074) (lf 120410819158163) (lf 120410819158163)) (lf 139104664576213) (lf 123157516910646)) (node (node (lf 128104447402121) (lf 9002902902068126203924) (lf 128104447402121) (lf 128104447402121)) (lf 9224371956933029675210) (lf 141304224653533) (lf 92369446043676))) (node (node (node (lf 5033517067) (lf 7674476113383164837896) (lf 5033517067) (lf 5033517067)) (node (lf 135252212596902) (lf 1062963868517138468) (lf 135252212596902) (lf 135252212596902)) (lf 16040911015) (lf 3547567)) (node (node (lf 12282175639) (lf 666609713886167052) (lf 12282175639) (lf 12282175639)) (node (lf 1477237857751449608) (lf 990906273405468720) (lf 1477237857751449608) (lf 1477237857751449608)) (lf 16175194319) (lf 102264782405656)) (node (node (lf 2214830105) (lf 891794094777729044) (lf 2214830105) (lf 2214830105)) (lf 64327135043605) (lf 16712130791) (lf 2031736)) (node (node (lf 1053937981860438154) (lf 8707908119275567382548) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 12839492374438441811996) (lf 2023663) (lf 6715389554328785485864))))) (node (node (node (node (node (lf 90117) (lf 8264961092519480180776) (lf 90117) (lf 90117)) (node (lf 26941055131661) (lf 882796790993436708) (lf 26941055131661) (lf 26941055131661)) (lf 1008927827197329564) (lf 8658067569)) (node (node (lf 11476787339) (lf 6272559592575707807752) (lf 11476787339) (lf 11476787339)) (node (lf 8120639543) (lf 1098993765584617508) (lf 8120639543) (lf 8120639543)) (lf 1908841) (lf 3342661)) (node (node (lf 14429642887) (lf 7674512144379207122956) (lf 14429642887) (lf 14429642887)) (node (lf 12175328519692063694858) (lf 1044950569250865200) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 16040911023) (lf 131951596797976)) (node (node (lf 1319065) (lf 1044916484390027284) (lf 1319065) (lf 1319065)) (lf 14832804037) (lf 16577781975) (lf 136353669906516))) (node (node (node (lf 4630585349) (lf 9298140892434703007788) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349415) (lf 107756703318052) (lf 26941189349415) (lf 26941189349415)) (lf 15101304993) (lf 3293443)) (node (node (lf 94567463469188) (lf 945830694041714696) (lf 94567463469188) (lf 94567463469188)) (node (lf 102816351084699) (lf 9003074048749571244070) (lf 102816351084699) (lf 102816351084699)) (lf 1080992019110461608) (lf 3424599)) (node (node (lf 3959660571) (lf 1044912086343516172) (lf 3959660571) (lf 3959660571)) (node (lf 113813078204559) (lf 9003056040948131495986) (lf 113813078204559) (lf 113813078204559)) (lf 9445818464107210014928) (lf 94569274638376)) (node (node (lf 127005875364007) (lf 936830091722620948) (lf 127005875364007) (lf 127005875364007)) (lf 9076798001593970114710) (lf 1153058410315284712) (lf 8043483061248158040088))) (node (node (node (lf 4764803079) (lf 9298239972726016966702) (lf 4764803079) (lf 4764803079)) (node (lf 1369155862660481064) (lf 1098976173398310948) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 1876069) (lf 3178789)) (node (node (lf 14161191059) (lf 945830694041813000) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 97860293378096) (lf 1613893) (lf 1613893)) (lf 16846250187) (lf 3285391)) (node (node (lf 86322065875085) (lf 1044912086343614476) (lf 86322065875085) (lf 86322065875085)) (node (lf 131956429430990) (lf 9002956971651933814852) (lf 131956429430990) (lf 131956429430990)) (lf 16309182643) (lf 102266258800686)) (node (node (lf 57727112241161) (lf 990873288056438804) (lf 57727112241161) (lf 57727112241161)) (lf 136354475966616) (lf 68727329366109) (lf 8855256894083166552088))) (node (node (node (lf 92919001325701) (lf 1004413777510744084) (lf 92919001325701) (lf 92919001325701)) (node (lf 7852204053) (lf 1044943972181000228) (lf 7852204053) (lf 7852204053)) (lf 16443547845) (lf 3359031)) (node (node (lf 117108257235077) (lf 8707754990291166740488) (lf 117108257235077) (lf 117108257235077)) (node (lf 1035945575865442438) (lf 945863679390810160) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 139104127590573) (lf 3539325)) (node (node (lf 86441664369572614215221262) (lf 8560226075896518934540) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1089990970954113170) (lf 9003002015344788996178) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 9298276040563618513108) (lf 116560715481146)) (node (node (lf 15570641032) (lf 9002920916466635718676) (lf 15570641032) (lf 15570641032)) (lf 1810525) (lf 16980549853) (lf 9297933718055750565916)))) (node (node (node (node (lf 1161938600137375748) (lf 123156577386536) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 59926403964941) (lf 93461709930532) (lf 59926403964941) (lf 59926403964941)) (lf 778327) (lf 8657969249)) (node (node (lf 13624500363) (lf 7748299118475156291592) (lf 13624500363) (lf 13624500363)) (node (lf 8120639529) (lf 1062977062656868388) (lf 8120639529) (lf 8120639529)) (lf 7584161833) (lf 3162443)) (node (node (lf 31337759285257) (lf 8707529812508821061644) (lf 31337759285257) (lf 31337759285257)) (node (lf 128656686538890) (lf 1098999263142838320) (lf 128656686538890) (lf 128656686538890)) (lf 62129722695761) (lf 94568469331996)) (node (node (lf 10773348923201055662084) (lf 9002758786880050085908) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 14295802005) (lf 2039929) (lf 123159932829786))) (node (node (node (lf 2483200005) (lf 8264979110216524578862) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971431) (lf 115454224236580) (lf 131403384971431) (lf 131403384971431)) (lf 876645) (lf 3244301)) (node (node (lf 5301985295) (lf 1098953083654012936) (lf 5301985295) (lf 5301985295)) (node (lf 12550774941) (lf 990885382684278826) (lf 12550774941) (lf 12550774941)) (lf 1925227) (lf 3408225)) (node (node (lf 10537361547) (lf 765688906225369100) (lf 10537361547) (lf 10537361547)) (node (lf 8781650092016033906830) (lf 990906273405468728) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1153054011731804368) (lf 113260972589096)) (node (node (lf 1035927981128999046) (lf 1098959680723877908) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 16711950551) (lf 8389615675) (lf 6715371531134182948888))) (node (node (node (lf 11208302727) (lf 123159127523406) (lf 11208302727) (lf 11208302727)) (node (lf 133053390700723) (lf 114354578456612) (lf 133053390700723) (lf 133053390700723)) (lf 7047258149) (lf 3326245)) (node (node (lf 7748434236364146507923) (lf 801715504221143048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14228693124) (lf 107756703383600) (lf 14228693124) (lf 14228693124)) (lf 13429788193594314408036) (lf 3277173)) (node (node (lf 121506572230797) (lf 9002812825677532119052) (lf 121506572230797) (lf 121506572230797)) (node (lf 12470404365078758055954) (lf 9003056050843736145988) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 68727597867093) (lf 131953073193006)) (node (node (lf 31338833158153) (lf 8117450179329202356244) (lf 31338833158153) (lf 31338833158153)) (lf 138003542139091) (lf 139105067245805) (lf 131951596797976))) (node (node (node (lf 756688309476966532) (lf 5460866824533992112136) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1499191) (lf 990902974870536228) (lf 1499191) (lf 1499191)) (lf 7047274535) (lf 3522871)) (node (node (lf 954848893111279762) (lf 9002956938666584981512) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7047094343) (lf 1098986069003108400) (lf 7047094343) (lf 7047094343)) (lf 1135039063399415980) (lf 3473791)) (node (node (lf 1826977) (lf 9003001976861882023948) (lf 1826977) (lf 1826977)) (node (lf 51132995624981) (lf 9003074078436385194076) (lf 51132995624981) (lf 51132995624981)) (lf 1135041812513980628) (lf 138550948364346)) (node (node (lf 10994736881380184383498) (lf 9002947938064399990804) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 68725718605853) (lf 115457138689183988937637950) (lf 8855220867485170778140)))) (node (node (node (node (lf 1138823) (lf 9150404810258172526636) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 891806189405683748) (lf 59926403915789) (lf 59926403915789)) (lf 1827031) (lf 17249018097)) (node (node (lf 9887652997285959254020) (lf 765686706262540296) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11584834533905444192282) (lf 882796790993518630) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 132506789404841) (lf 3342667)) (node (node (lf 10268893333) (lf 801717702841630732) (lf 10268893333) (lf 10268893333)) (node (lf 44535523139655) (lf 1098976173398360114) (lf 44535523139655) (lf 44535523139655)) (lf 111225898279995991999184976) (lf 1277980)) (node (node (lf 10847144907794660253702) (lf 7231889370199221420052) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1761367) (lf 113643749955258445950943288) (lf 136354475212896))) (node (node (node (lf 10000343173) (lf 123156980039726) (lf 10000343173) (lf 10000343173)) (node (lf 130853629149326) (lf 134148203610148) (lf 130853629149326) (lf 130853629149326)) (lf 1594336947366314084) (lf 3375385)) (node (node (lf 13892706439) (lf 8117315064743311228936) (lf 13892706439) (lf 13892706439)) (node (lf 2072749) (lf 1062942977796014122) (lf 2072749) (lf 2072749)) (lf 7315742763) (lf 3539297)) (node (node (lf 14698373275) (lf 8560054939110678544396) (lf 14698373275) (lf 14698373275)) (node (lf 62128917192783) (lf 1044956066809086008) (lf 62128917192783) (lf 62128917192783)) (lf 16577896691) (lf 138549740404776)) (node (node (lf 31338833174565) (lf 7674647256766074994708) (lf 31338833174565) (lf 31338833174565)) (lf 15101239449) (lf 16980599003) (lf 9150341748868272947224))) (node (node (node (lf 11208417415) (lf 131956025983066) (lf 11208417415) (lf 11208417415)) (node (lf 3825623077) (lf 134148203675684) (lf 3825623077) (lf 3825623077)) (lf 7852564549) (lf 3326251)) (node (node (lf 46731190542357) (lf 1044909887320424456) (lf 46731190542357) (lf 46731190542357)) (node (lf 5839118407) (lf 115454224302128) (lf 5839118407) (lf 5839118407)) (lf 13429788191944845590572) (lf 3424633)) (node (node (lf 121506840682637) (lf 7305793435686459179020) (lf 121506840682637) (lf 121506840682637)) (node (lf 120410953392339) (lf 9003074066341757288518) (lf 120410953392339) (lf 120410953392339)) (lf 112434676557187077582389332) (lf 1490998)) (node (node (lf 57728186064937) (lf 7674737328758622568468) (lf 57728186064937) (lf 57728186064937)) (lf 138003407855819) (lf 16980599005) (lf 9298140881439586730008))) (node (node (node (lf 1006739467) (lf 6567671468958578475016) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407757334) (lf 945870276460675108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15638257863) (lf 3506491)) (node (node (lf 5838921751) (lf 9003074032256896827400) (lf 5838921751) (lf 5838921751)) (node (lf 5436383241) (lf 936859778536783920) (lf 5436383241) (lf 5436383241)) (lf 7449731119) (lf 94568200896536)) (node (node (lf 1237135) (lf 81367081975828) (lf 1237135) (lf 1237135)) (lf 64327672045637) (lf 8121147447) (lf 1785946)) (node (node (lf 102816082649227) (lf 9002956945263654748180) (lf 102816082649227) (lf 102816082649227)) (lf 68725718556701) (lf 2105567) (lf 131951865233436)))) (node (node (node (node (lf 1089541) (lf 131952938975276) (lf 1089541) (lf 1089541)) (node (lf 130303739125901) (lf 1062942977795899428) (lf 130303739125901) (lf 130303739125901)) (lf 12987084341976450695200) (lf 2105569)) (node (node (lf 9887652997285959254020) (lf 882780298319003656) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12550824107) (lf 1044926379994841126) (lf 12550824107) (lf 12550824107)) (lf 136904835899561) (lf 3227987)) (node (node (lf 10805780617) (lf 909804095509135372) (lf 10805780617) (lf 10805780617)) (node (lf 114912858300559) (lf 9002947954557074407474) (lf 114912858300559) (lf 114912858300559)) (lf 141303419347177) (lf 123155772080156)) (node (node (lf 127005338443943) (lf 801722100888240148) (lf 127005338443943) (lf 127005338443943)) (lf 16577650887) (lf 16712130793) (lf 138555109113976))) (node (node (node (lf 13221666949) (lf 9298113871936450363438) (lf 13221666949) (lf 13221666949)) (node (lf 62125695688745) (lf 909824986230177828) (lf 62125695688745) (lf 62125695688745)) (lf 1925351) (lf 3440925)) (node (node (lf 5570224147) (lf 74770549178376) (lf 5570224147) (lf 5570224147)) (node (lf 516151) (lf 9002902914162754109482) (lf 516151) (lf 516151)) (lf 15906726091) (lf 3211625)) (node (node (lf 51129237020685) (lf 76969572433932) (lf 51129237020685) (lf 51129237020685)) (node (lf 131956429430990) (lf 8560181070686570725444) (lf 131956429430990) (lf 131956429430990)) (lf 16577880275) (lf 123156845821996)) (node (node (lf 26940786663433) (lf 9002812830075578630164) (lf 26940786663433) (lf 26940786663433)) (lf 123159665344664) (lf 16846250171) (lf 7822194189957278826520))) (node (node (node (lf 1122313) (lf 138553498501216) (lf 1122313) (lf 1122313)) (node (lf 7852154917) (lf 1044942872669356068) (lf 7852154917) (lf 7852154917)) (lf 16443580645) (lf 3244337)) (node (node (lf 86321931657363) (lf 8560172030501967134728) (lf 86321931657363) (lf 86321931657363)) (node (lf 126458200178887) (lf 134148203675696) (lf 126458200178887) (lf 126458200178887)) (lf 139104127639725) (lf 3375485)) (node (node (lf 14832345229) (lf 8707745985290935238668) (lf 14832345229) (lf 14832345229)) (node (lf 133605361377491) (lf 8707809073069113884752) (lf 133605361377491) (lf 133605361377491)) (lf 139104933028069) (lf 131953610063926)) (node (node (lf 11342758024) (lf 7674755343157132083220) (lf 11342758024) (lf 11342758024)) (lf 8191345281055680184474) (lf 17249050861) (lf 94568469331996))) (node (node (node (lf 9597722763) (lf 8559919828922833928200) (lf 9597722763) (lf 9597722763)) (node (lf 135252212596886) (lf 1098992666072973348) (lf 135252212596886) (lf 135252212596886)) (lf 16577781959) (lf 3178821)) (node (node (lf 14429659287) (lf 6567707499954620760076) (lf 14429659287) (lf 14429659287)) (node (lf 1486246157188972619) (lf 1044949469739221040) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 16175194287) (lf 1245208)) (node (node (lf 6509830173) (lf 909808493555646484) (lf 6509830173) (lf 6509830173)) (lf 14832804051) (lf 16712130775) (lf 2064508)) (node (node (lf 1053944578930204810) (lf 9003056024455457079316) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 139103322218715) (lf 1958111) (lf 94569274638376))))) (node (node (node (node (node (lf 90119) (lf 9150404808059149271080) (lf 90119) (lf 90119)) (node (lf 59926672416811) (lf 990883183660941348) (lf 59926672416811) (lf 59926672416811)) (lf 1135030266232520860) (lf 8658067553)) (node (node (lf 13624270987) (lf 6567707497755597504520) (lf 13624270987) (lf 13624270987)) (node (lf 31339772715033) (lf 1044956066809085988) (lf 31339772715033) (lf 31339772715033)) (lf 7584161895) (lf 3375433)) (node (node (lf 14429905047) (lf 7748299120674179547148) (lf 14429905047) (lf 14429905047)) (node (lf 129207314800843) (lf 1062964968028782640) (lf 129207314800843) (lf 129207314800843)) (lf 16040714415) (lf 136349643374616)) (node (node (lf 15100813465) (lf 1062930883167944724) (lf 15100813465) (lf 15100813465)) (lf 16443482325) (lf 16577781943) (lf 138552693194836))) (node (node (node (lf 1409392645) (lf 9298167914032467279916) (lf 1409392645) (lf 1409392645)) (node (lf 26941189316623) (lf 108856349163556) (lf 26941189316623) (lf 26941189316623)) (lf 17248821457) (lf 3318163)) (node (node (lf 94568470126730) (lf 990866690986508296) (lf 94568470126730) (lf 94568470126730)) (node (lf 1532077) (lf 93462246850602) (lf 1532077) (lf 1532077)) (lf 1117020816129425576) (lf 3277149)) (node (node (lf 6107144219) (lf 1062926485121433612) (lf 6107144219) (lf 6107144219)) (node (lf 8781650092566125297862) (lf 9003074055346641010738) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1153054011731837160) (lf 95668786282536)) (node (node (lf 819750800968704134) (lf 945837291111579668) (lf 819750800968704134) (lf 819750800968704134)) (lf 15101255893) (lf 2056315) (lf 8264843990133075312664))) (node (node (node (lf 4765048839) (lf 136351656640566) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 107756703383588) (lf 1466419) (lf 1466419)) (lf 7315726437) (lf 3195173)) (node (node (lf 12013756563) (lf 1044909887320358920) (lf 12013756563) (lf 12013756563)) (node (lf 1459221260487139332) (lf 936846584397054000) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 16846250155) (lf 3441009)) (node (node (lf 10537361557) (lf 1062926485121531916) (lf 10537361557) (lf 10537361557)) (node (lf 16107962577) (lf 8707854102468317904964) (lf 16107962577) (lf 16107962577)) (lf 9224480056519836713138) (lf 1425454)) (node (node (lf 31339370061861) (lf 1044916484390191124) (lf 31339370061861) (lf 31339370061861)) (lf 1794139) (lf 14020102025499227619420) (lf 9150404799263056248856))) (node (node (node (lf 756688309476966532) (lf 1098976173398417458) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7852040213) (lf 1062958370958917668) (lf 7852040213) (lf 7852040213)) (lf 1099008067021611204) (lf 3408183)) (node (node (lf 117108525670533) (lf 7748569334452799012872) (lf 117108525670533) (lf 117108525670533)) (node (lf 5436399685) (lf 990899676335603760) (lf 5436399685) (lf 5436399685)) (lf 1135039063399416036) (lf 3383707)) (node (node (lf 1319067) (lf 8707800028486463782924) (lf 1319067) (lf 1319067)) (node (lf 1744981) (lf 9003056058540317540434) (lf 1744981) (lf 1744981)) (lf 1135043461982863588) (lf 123157785346106)) (node (node (lf 1400875) (lf 7748569341049868779540) (lf 1400875) (lf 1400875)) (lf 68725987057755) (lf 16980484317) (lf 95667980976156)))) (node (node (node (node (lf 1106053) (lf 136350717116456) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 801734195516096548) (lf 26941055082509) (lf 26941055082509)) (lf 778319) (lf 17249050873)) (node (node (lf 1155085) (lf 8707529810309797806088) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 1099005860212703268) (lf 8120639513) (lf 8120639513)) (lf 8121032745) (lf 3244363)) (node (node (lf 10330428900450345598996) (lf 9002677717688710758412) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 128657491845258) (lf 1062977062656868400) (lf 128657491845258) (lf 128657491845258)) (lf 62129722695729) (lf 95667980976156)) (node (node (lf 1368103) (lf 765693303735009300) (lf 1368103) (lf 1368103)) (lf 16443416725) (lf 66528440295481) (lf 131956025983066))) (node (node (node (lf 4630683653) (lf 8855274920576303972398) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971407) (lf 120952453464100) (lf 131403384971407) (lf 131403384971407)) (lf 876647) (lf 3293453)) (node (node (lf 11745222795) (lf 747672308155727880) (lf 11745222795) (lf 11745222795)) (node (lf 16980074669) (lf 1062942977795948586) (lf 16980074669) (lf 16980074669)) (lf 7449976939) (lf 3440993)) (node (node (lf 14698127515) (lf 7231889365801174908940) (lf 14698127515) (lf 14698127515)) (node (lf 1712209) (lf 1044949469739221048) (lf 1712209) (lf 1712209)) (lf 1153054011597586640) (lf 123156577386536)) (node (node (lf 1035927981531652230) (lf 801722101290909716) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15101255833) (lf 8255135803) (lf 6862945483724127797272))) (node (node (node (lf 13355786375) (lf 136353669906516) (lf 13355786375) (lf 13355786375)) (node (lf 133053122240658) (lf 120952453529636) (lf 133053122240658) (lf 133053122240658)) (lf 7852630117) (lf 3162407)) (node (node (lf 1220629) (lf 9002812823478508863496) (lf 1220629) (lf 1220629)) (node (lf 15302434948) (lf 108856349229104) (lf 15302434948) (lf 15302434948)) (lf 110016824881924623630630956) (lf 3252619)) (node (node (lf 14832345243) (lf 936825693676175372) (lf 14832345243) (lf 14832345243)) (node (lf 12470512451469814947858) (lf 9003074065242245660740) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 8389599349) (lf 136351119769646)) (node (node (lf 57728185999397) (lf 8707745989688981749780) (lf 57728185999397) (lf 57728185999397)) (lf 138003542139083) (lf 16980599029) (lf 136349643374616))) (node (node (node (lf 92369178402950) (lf 630578717038575624) (lf 92369178402950) (lf 92369178402950)) (node (lf 31339772796967) (lf 1044946171204288548) (lf 31339772796967) (lf 31339772796967)) (lf 6912794663) (lf 3359035)) (node (node (lf 954848893111279748) (lf 8560280116893024223240) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 5436399625) (lf 936857579513495600) (lf 5436399625) (lf 5436399625)) (lf 1135037413930598572) (lf 3539327)) (node (node (lf 1269911) (lf 8707908114877520871436) (lf 1269911) (lf 1269911)) (node (lf 64327135158341) (lf 9003074085033454960744) (lf 64327135158341) (lf 64327135158341)) (lf 1135043461982748884) (lf 1687630)) (node (node (lf 102816082665643) (lf 8117513229723985657876) (lf 102816082665643) (lf 102816082665643)) (lf 68725987057749) (lf 2105595) (lf 9297942725255005323292)))) (node (node (node (node (lf 1204359) (lf 102266124582956) (lf 1204359) (lf 1204359)) (node (lf 11068532857727317475340) (lf 936842186350477348) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1827023) (lf 2105593)) (node (node (lf 1206980094170578948) (lf 74770012209160) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11585104751532957909034) (lf 1044926379994775590) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 136904835915945) (lf 3440975)) (node (node (lf 10268893321) (lf 76969572335628) (lf 10268893321) (lf 10268893321)) (node (lf 100949364644900102929432590) (lf 9002893911361545863218) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192107241) (lf 113260167282716)) (node (node (lf 10847144912192706764806) (lf 8560054943508725055508) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 12618104422856248573974) (lf 13872528070710259515448) (lf 138553498501216))) (node (node (node (lf 13221568645) (lf 131953073193006) (lf 13221568645) (lf 13221568645)) (node (lf 130853629116558) (lf 97860293378084) (lf 130853629116558) (lf 130853629116558)) (lf 1892581) (lf 3424537)) (node (node (lf 13892968591) (lf 8560036922513145774088) (lf 13892968591) (lf 13892968591)) (node (lf 2072733) (lf 7674728333653995716650) (lf 2072733) (lf 2072733)) (lf 7181262891) (lf 3162467)) (node (node (lf 8043618171440365453450) (lf 8707628891700623392780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7584096337) (lf 1099005860212703288) (lf 7584096337) (lf 7584096337)) (lf 16846332147) (lf 95669054717996)) (node (node (lf 22542605918217) (lf 7748434233061047418900) (lf 22542605918217) (lf 22542605918217)) (lf 16711852185) (lf 16846315739) (lf 9297915701458217795608))) (node (node (node (lf 13355901063) (lf 138553095848026) (lf 13355901063) (lf 13355901063)) (node (lf 3825623061) (lf 891820483057057828) (lf 3825623061) (lf 3825623061)) (lf 7852564517) (lf 3391789)) (node (node (lf 5704458261) (lf 1098953083654176776) (lf 5704458261) (lf 5704458261)) (node (lf 5839052807) (lf 120952453529648) (lf 5839052807) (lf 5839052807)) (lf 13429788193594314358828) (lf 3449251)) (node (node (lf 14832378013) (lf 7674728317161321299980) (lf 14832378013) (lf 14832378013)) (node (lf 133605092925651) (lf 9002956974950468698186) (lf 133605092925651) (lf 133605092925651)) (lf 139104933028083) (lf 116560447045686)) (node (node (lf 57727649128457) (lf 8117459186528457113620) (lf 57727649128457) (lf 57727649128457)) (lf 138003407855771) (lf 141304224719085) (lf 9298167903037351002136))) (node (node (node (lf 2885787659) (lf 7231754255613330292744) (lf 2885787659) (lf 2885787659)) (node (lf 100617327796375) (lf 990906273405468708) (lf 100617327796375) (lf 100617327796375)) (lf 15638257831) (lf 3522875)) (node (node (lf 10268893331) (lf 666609713080860684) (lf 10268893331) (lf 10268893331)) (node (lf 7046995977) (lf 1098989367538040880) (lf 7046995977) (lf 7046995977)) (lf 16175194347) (lf 95667712540696)) (node (node (lf 999887088542466190) (lf 81367618846740) (lf 999887088542466190) (lf 999887088542466190)) (lf 51132995510293) (lf 7986667575) (lf 1835104)) (node (node (lf 837765199746654346) (lf 8707854076080038838292) (lf 837765199746654346) (lf 837765199746654346)) (lf 12839492374438441861204) (lf 2056439) (lf 136349911810076)))) (node (node (node (node (lf 872488965) (lf 136350985551916) (lf 872488965) (lf 872488965)) (node (lf 15906218125) (lf 1098971775351734308) (lf 15906218125) (lf 15906218125)) (lf 106390194929471084095471648) (lf 3162371)) (node (node (lf 1206988891270258692) (lf 891787497707962376) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 16845856947) (lf 8560226090190170095654) (lf 16845856947) (lf 16845856947)) (lf 136905372803241) (lf 3277139)) (node (node (lf 720660063086346376) (lf 936825693676011532) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 131405666967751) (lf 9002956961756329164850) (lf 131405666967751) (lf 131405666967751)) (lf 132507057856721) (lf 131951865233436)) (node (node (lf 100616656707719) (lf 81367618945044) (lf 100616656707719) (lf 100616656707719)) (lf 14430036119) (lf 17249018101) (lf 6198808653873847435288))) (node (node (node (lf 882786900221427845) (lf 8265123225404600696878) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 62125695672361) (lf 936846584397053988) (lf 62125695672361) (lf 62125695672361)) (lf 1990887) (lf 3490077)) (node (node (lf 5570453523) (lf 882780298319101960) (lf 5570453523) (lf 5570453523)) (node (lf 516143) (lf 8707800044979138199594) (lf 516143) (lf 516143)) (lf 15906726059) (lf 3178861)) (node (node (lf 10477894764999764770828) (lf 882782497342357516) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15034097870) (lf 8707755023276515573828) (lf 15034097870) (lf 15034097870)) (lf 16577880243) (lf 131952938975276)) (node (node (lf 57727649128487) (lf 891794094777892884) (lf 57727649128487) (lf 57727649128487)) (lf 1117015867253227672) (lf 16846119099) (lf 9150359763266782461976))) (node (node (node (lf 2751668233) (lf 136355548954736) (lf 2751668233) (lf 2751668233)) (node (lf 7852154901) (lf 1062957271447273508) (lf 7852154901) (lf 7852154901)) (lf 15638241477) (lf 3375413)) (node (node (lf 117108257235091) (lf 8707745983091911983112) (lf 117108257235091) (lf 117108257235091)) (node (lf 117661570228358) (lf 891820483057057840) (lf 117661570228358) (lf 117661570228358)) (lf 139104396091621) (lf 3391869)) (node (node (lf 8117288054694580748428) (lf 9002893890470824935436) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 133605092909203) (lf 9002956978249003581520) (lf 133605092909203) (lf 133605092909203)) (lf 139104933028053) (lf 136351656640566)) (node (node (lf 15570641062) (lf 7748542319452104507412) (lf 15570641062) (lf 15570641062)) (lf 9224371956933029675162) (lf 17249050845) (lf 7822194192156302082076))) (node (node (node (lf 10403029131) (lf 8707493781512778776584) (lf 10403029131) (lf 10403029131)) (node (lf 135252212498582) (lf 990907372917112868) (lf 135252212498582) (lf 135252212498582)) (lf 16577781927) (lf 3227973)) (node (node (lf 12282159251) (lf 7231790286609372577804) (lf 12282159251) (lf 12282159251)) (node (lf 1486237360290619402) (lf 1062963868517138480) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16040943823) (lf 113259898847256)) (node (node (lf 6509830169) (lf 936830091722522644) (lf 6509830169) (lf 6509830169)) (lf 14295916741) (lf 16712130743) (lf 136353267253326)) (node (node (lf 1053944579064422538) (lf 9003074038853966594068) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 139103053766869) (lf 1153058960071049438) (lf 95668786282536))))) (node (node (node (node (node (lf 155655) (lf 9297978760649094119464) (lf 155655) (lf 155655)) (node (lf 24741897609229) (lf 1044926379994693668) (lf 24741897609229) (lf 24741897609229)) (lf 1135030266232471708) (lf 8658034801)) (node (node (lf 11476885643) (lf 666607515399782408) (lf 11476885643) (lf 11476885643)) (node (lf 66524279136281) (lf 1062970465587003428) (lf 66524279136281) (lf 66524279136281)) (lf 8121032807) (lf 3457353)) (node (node (lf 7896026202252887867526) (lf 8117234002149041668108) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 128657491869899) (lf 1098993765584617520) (lf 128657491869899) (lf 128657491869899)) (lf 8855513644349823500462) (lf 138548666662936)) (node (node (lf 1843361) (lf 1098959680723779604) (lf 1843361) (lf 1843361)) (lf 14832803989) (lf 16577650871) (lf 123159664394326))) (node (node (node (lf 2483134469) (lf 8264961095818015064110) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943849737030778894) (lf 111055640854564) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 15101206689) (lf 3293449)) (node (node (lf 774704907278172292) (lf 1044909887320260616) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1532061) (lf 882798990016774186) (lf 1532061) (lf 1532061)) (lf 1117024664621465768) (lf 3318163)) (node (node (lf 6107389979) (lf 1098955282677268492) (lf 6107389979) (lf 6107389979)) (node (lf 8781650092566125297806) (lf 1098987168514752568) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1085498367919587536) (lf 100066832859176)) (node (node (lf 1035927981531660455) (lf 990873288056373268) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 16711868629) (lf 8389615723) (lf 9297861658262689251352))) (node (node (node (lf 9597689991) (lf 9150666024534118629430) (lf 9597689991) (lf 9597689991)) (node (lf 3959873587) (lf 108856349229092) (lf 3959873587) (lf 3959873587)) (lf 7852597349) (lf 3227941)) (node (node (lf 14161240211) (lf 1062924286098276360) (lf 14161240211) (lf 14161240211)) (node (lf 125908377182341) (lf 1062947375842476080) (lf 125908377182341) (lf 125908377182341)) (lf 15772246187) (lf 3457393)) (node (node (lf 121506572230805) (lf 1098955282677366796) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728595) (lf 9003002007648207601732) (lf 1728595) (lf 1728595)) (lf 2007157) (lf 119858445107246)) (node (node (lf 26940786647049) (lf 1098959680723943444) (lf 26940786647049) (lf 26940786647049)) (lf 51133398278219) (lf 14020102025499227553884) (lf 102264782405656))) (node (node (node (lf 83572078723204) (lf 1098976173398679602) (lf 83572078723204) (lf 83572078723204)) (node (lf 1387172460663029780) (lf 1098987168514752548) (lf 1387172460663029780) (lf 1387172460663029780)) (lf 1892455) (lf 3424567)) (node (node (lf 702645114753925252) (lf 8560226073697495678984) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7047012421) (lf 1044942872669356080) (lf 7047012421) (lf 7047012421)) (lf 9298240007368016167084) (lf 3408255)) (node (node (lf 1319063) (lf 9002956940865608237068) (lf 1319063) (lf 1319063)) (node (lf 51132995625029) (lf 9003074072938827055186) (lf 51132995625029) (lf 51132995625029)) (lf 1135043461982863572) (lf 131953878499386)) (node (node (lf 32438747504683) (lf 8117504222524730900500) (lf 32438747504683) (lf 32438747504683)) (lf 53332555816989) (lf 9445872513900345131228) (lf 7822203199355556839452)))) (node (node (node (node (lf 1138821) (lf 138549740404776) (lf 1138821) (lf 1138821)) (node (lf 59926672416805) (lf 93462246801444) (lf 59926672416805) (lf 59926672416805)) (lf 1843423) (lf 17249050865)) (node (node (lf 24740957888523) (lf 9002677715489687502856) (lf 24740957888523) (lf 24740957888523)) (node (lf 66524279021593) (lf 1099008059235991588) (lf 66524279021593) (lf 66524279021593)) (lf 108807751488355205487820840) (lf 3260747)) (node (node (lf 10330428900450345598984) (lf 765688905285795852) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1053962173398212746) (lf 1099008059235991600) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 62129722499121) (lf 100066027552796)) (node (node (lf 30239321546759) (lf 6567806583544469602324) (lf 30239321546759) (lf 30239321546759)) (lf 134704470204565) (lf 66528306077753) (lf 138553095848026))) (node (node (node (lf 4630814725) (lf 116559910174766) (lf 4630814725) (lf 4630814725)) (node (lf 96218677297294) (lf 127550328537124) (lf 96218677297294) (lf 96218677297294)) (lf 942183) (lf 3326221)) (node (node (lf 13892706443) (lf 747672308692598792) (lf 13892706443) (lf 13892706443)) (node (lf 16980074653) (lf 1098971775351783466) (lf 16980074653) (lf 16980074653)) (lf 8255283307) (lf 3473761)) (node (node (lf 14698111123) (lf 7305676342096147333132) (lf 14698111123) (lf 14698111123)) (node (lf 6510223439) (lf 1062963868517138488) (lf 6510223439) (lf 6510223439)) (lf 7852679251) (lf 131952670539816)) (node (node (lf 1384489) (lf 7231925398996240449556) (lf 1384489) (lf 1384489)) (lf 16711868569) (lf 16980599027) (lf 92369177608216))) (node (node (node (lf 11208351879) (lf 138552693194836) (lf 11208351879) (lf 11208351879)) (node (lf 133053390676114) (lf 127550328602660) (lf 133053390676114) (lf 133053390676114)) (lf 7315693637) (lf 3162411)) (node (node (lf 1946329107) (lf 936823494652919816) (lf 1946329107) (lf 1946329107)) (node (lf 125358554259588) (lf 111055640920112) (lf 125358554259588) (lf 125358554259588)) (lf 13429734148749317144620) (lf 3375481)) (node (node (lf 10805813397) (lf 1062926485121597452) (lf 10805813397) (lf 10805813397)) (node (lf 12470512453668838203410) (lf 8560226107782356140102) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 8121131093) (lf 138550143057966)) (node (node (lf 57727112224777) (lf 9002893894868871446548) (lf 57727112224777) (lf 57727112224777)) (lf 121510733373595) (lf 139105067180253) (lf 138548666662936))) (node (node (node (lf 92369178402948) (lf 6272523563778688778248) (lf 92369178402948) (lf 92369178402948)) (node (lf 93694038668630720082395158) (lf 1062960569982205988) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16040927463) (lf 3391803)) (node (node (lf 3691192343) (lf 9003001974662858768392) (lf 3691192343) (lf 3691192343)) (node (lf 7047012361) (lf 1044943972181000240) (lf 7047012361) (lf 7047012361)) (lf 1135039063399366828) (lf 85772107743256)) (node (node (lf 1269903) (lf 9003074034455920082956) (lf 1269903) (lf 1269903)) (lf 46734814781461) (lf 2023543) (lf 1736788)) (node (node (lf 96218878664843) (lf 8560235087493820203028) (lf 96218878664843) (lf 96218878664843)) (lf 53332555767837) (lf 2105591) (lf 119857237147676)))) (node (node (node (node (lf 1204363) (lf 119858310889516) (lf 1204363) (lf 1204363)) (node (lf 11611234445) (lf 945849385739436068) (lf 11611234445) (lf 11611234445)) (lf 1843297) (lf 17248952545)) (node (node (lf 1206988890263601156) (lf 801715503818375176) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11585104751532957909018) (lf 9002812839971183280166) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 136905372803301) (lf 3293521)) (node (node (lf 88520954912905) (lf 882782497342259212) (lf 88520954912905) (lf 88520954912905)) (node (lf 114912858300615) (lf 9002902918560800620594) (lf 114912858300615) (lf 114912858300615)) (lf 132507192107217) (lf 116558702215196)) (node (node (lf 100617059377319) (lf 8707628896098669903892) (lf 100617059377319) (lf 100617059377319)) (lf 14430134471) (lf 13872528070710259417144) (lf 136355548954736))) (node (node (node (lf 10000375941) (lf 8265069182209072152622) (lf 10000375941) (lf 10000375941)) (node (lf 26941189365801) (lf 882803388063301668) (lf 26941189365801) (lf 26941189365801)) (lf 1925349) (lf 3490073)) (node (node (lf 1204243) (lf 8707610875103090622472) (lf 1204243) (lf 1204243)) (node (lf 138550948757660) (lf 7674737340853250474026) (lf 138550948757660) (lf 138550948757660)) (lf 16040960235) (lf 3195235)) (node (node (lf 1286173) (lf 9002776796880513089548) (lf 1286173) (lf 1286173)) (node (lf 1513271053890756686) (lf 1099008059235991608) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16443662547) (lf 100067101294636)) (node (node (lf 57727112241189) (lf 8560090972305744085012) (lf 57727112241189) (lf 57727112241189)) (lf 16711950489) (lf 16846315707) (lf 6715389545532692463640))) (node (node (node (lf 13356032135) (lf 131956428636256) (lf 13356032135) (lf 13356032135)) (node (lf 7852204083) (lf 936856480001851428) (lf 7852204083) (lf 7852204083)) (lf 6778560549) (lf 3440941)) (node (node (lf 5704491029) (lf 7305793433487435923464) (lf 5704491029) (lf 5704491029)) (node (lf 127008023109831) (lf 127550328602672) (lf 127008023109831) (lf 127008023109831)) (lf 139104396091627) (lf 3506553)) (node (node (lf 10537312397) (lf 7748515293456293724172) (lf 10537312397) (lf 10537312397)) (node (lf 133605361361107) (lf 9003002010946742485066) (lf 133605361361107) (lf 133605361361107)) (lf 136905641320661) (lf 117659958689846)) (node (node (lf 57728185999369) (lf 8707754996888236507156) (lf 57728185999369) (lf 57728185999369)) (lf 138003407790235) (lf 17249050869) (lf 9150666008041444212760))) (node (node (node (lf 5033271307) (lf 7305541231908302716936) (lf 5033271307) (lf 5033271307)) (node (lf 135801968418983) (lf 1044949469739221028) (lf 135801968418983) (lf 135801968418983)) (lf 16040911047) (lf 3350935)) (node (node (lf 10268893319) (lf 6272559594774731063308) (lf 10268893319) (lf 10268893319)) (node (lf 7047094281) (lf 945870276460675120) (lf 7047094281) (lf 7047094281)) (lf 16175194343) (lf 100065759117336)) (node (node (lf 1318945) (lf 882786895388770324) (lf 1318945) (lf 1318945)) (lf 64327672045589) (lf 16712130803) (lf 1966192)) (node (node (lf 1053944579064430763) (lf 9003001981259928535060) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12839492372788973043740) (lf 2056431) (lf 138548935098396)))) (node (node (node (node (lf 1409359877) (lf 138550008840236) (lf 1409359877) (lf 1409359877)) (node (lf 129753983303820) (lf 97859890708516) (lf 129753983303820) (lf 129753983303820)) (lf 12987084341976450596896) (lf 3219847)) (node (node (lf 774704907278172292) (lf 909801896485879816) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12550758555) (lf 8560280133385698639910) (lf 12550758555) (lf 12550758555)) (lf 1117024664621465828) (lf 3342675)) (node (node (lf 1269787) (lf 945832893064970252) (lf 1269787) (lf 1269787)) (node (lf 114912858267791) (lf 8560280139982768406578) (lf 114912858267791) (lf 114912858267791)) (lf 141303419347153) (lf 136349911810076)) (node (node (lf 127005875314855) (lf 882786895388868628) (lf 127005875314855) (lf 127005875314855)) (lf 16577650839) (lf 16712114409) (lf 6346382606463792283672))) (node (node (node (lf 1105927) (lf 8855446057362144362542) (lf 1105927) (lf 1105927)) (node (lf 1369121227842879528) (lf 1044932977064558628) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1990891) (lf 3522845)) (node (node (lf 10403094675) (lf 891787497708060680) (lf 10403094675) (lf 10403094675)) (node (lf 2105505) (lf 8707908131370195288106) (lf 2105505) (lf 2105505)) (lf 16040943819) (lf 3244397)) (node (node (lf 10478164982626875818004) (lf 936825693676109836) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16107839694) (lf 8560226106682844512324) (lf 16107839694) (lf 16107839694)) (lf 16846315731) (lf 136350985551916)) (node (node (lf 31338833174537) (lf 909808493555810324) (lf 31338833174537) (lf 31338833174537)) (lf 136353804877976) (lf 9298289549712696230074) (lf 95667712540696))) (node (node (node (lf 9740061028098481635332) (lf 138554572243056) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3825508373) (lf 1098986069003108388) (lf 3825508373) (lf 3825508373)) (lf 16443613413) (lf 3391797)) (node (node (lf 117108525670547) (lf 7674737322161552801800) (lf 117108525670547) (lf 117108525670547)) (node (lf 126457663250566) (lf 909834881834975280) (lf 126457663250566) (lf 126457663250566)) (lf 132507057823917) (lf 3416479)) (node (node (lf 221207) (lf 8560181039900245147660) (lf 221207) (lf 221207)) (node (lf 1089988771796639890) (lf 9003002014245277368400) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 136905641205973) (lf 138550679928886)) (node (node (lf 127554691580040) (lf 8117477200926966628372) (lf 127554691580040) (lf 127554691580040)) (lf 9224371956933029609626) (lf 139104664527069) (lf 8043555121041219354652))) (node (node (node (lf 11476770955) (lf 9002641686692668473352) (lf 11476770955) (lf 11476770955)) (node (lf 3825655849) (lf 1044950569250865188) (lf 3825655849) (lf 3825655849)) (lf 15503777959) (lf 3260741)) (node (node (lf 14429642899) (lf 7305577262904345001996) (lf 14429642899) (lf 14429642899)) (node (lf 1486246156383641610) (lf 1098992666072973360) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 16040943791) (lf 116558433779736)) (node (node (lf 10805813401) (lf 945837291111481364) (lf 10805813401) (lf 10805813401)) (lf 16443416787) (lf 16577880279) (lf 123159530176596)) (node (node (lf 1417261) (lf 91262686642212) (lf 1417261) (lf 1417261)) (lf 121510733455517) (lf 2105473) (lf 6863008542915004121128))))))
set_option maxRecDepth 524288 in
private def p19667 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x62625c57f0bf914f629e85fc989303bc1394c47809a019a20ec3f10c0a107214cc1230b560a62622c4bd03ed24c610689308d3b104c34e4c438c3214aa620c0e101b6006261fc6a30729308e30d86dc821f107c611810e987b00e41654c3b845e08d427f81fa9863104c61846838c961a0a61cc17302390486090813e986f137c2204c3585a615d407983948dc724744988201127d18fe31f86e2986703e413e46eb8dd61072618c5870bf930be23a81a8985b11841644bd5825a0f7a5e8c47f05c12f3e5d784d2977b116c2524bb78a0a08ca5d1c3a505c12e4623984a494071174164467f8c4219fa376c4190dd7171c374c6c30d551b9e0c082c08dcb011c02481748017002c31146df88b2128236ec18305811b6627c83288a4713e429146d586da267a359c88106e222aa33ac6750d651b360648543049d1b2e5018bce8837182420d46c9850e2e42358c20b17a916c62d88bbc8d4f12d45e846898c2e2eda33cc03117451076204841c84e70aec139426f857609ba14ac2b90529089e15e82268ceb19e433a466b8cf219aa31ec6b10c7919de35886888c6f1ac431b464b8cee192a317c6770c5d002e353800a8d2f1a9c34b462d8d4e18b2363c6c90d8d1a1e36486868cb31b2432c46618daa1982351c6d50d451b0e36f86dc8cdf1b7c337465f8dbe197a32ac6df0ca91a8637286a08cdb1b9433646638dca198a35cc6c30d951a9636186a48d1b1b34346465b8d9a196a315c6cd0c55190636c86408c3b1b6430e46998db21a622f5c6eb0bd51ade37685ea8d6b1b9c2f546a98dd217aa219c6b70865190635a84328c471ae421941638c82058a005c6230015187630e800a8c7305ec204841d0d561b7c31c8123027e1b742d585c50d521b94336825d052d0a4e15c8292852f0ae414b429985720a621cac40b07290c5620683148833102420d441188121062076c41101d92f960c38be4985701345d441278572049a5dfc411177d2e1e01c82cc970311745c0456d80762e1a195c41506550f6620883d8864b10541924329882a0ca21d1c413074510a6056856c87c310441f043dd88220f721edc41107b50f7e20883de881f103c2144c2980721a421c7c03b071d309e22d8564984b0434611c6ad0c6b1b5431a4c21834a06ac23c8232983f13ec1194c1d88b6128460dc43d0ac9199e36a86669833013c0ba4c1789f6149223ec47d08ea168a60ac4d709ba1102609c0b1015a0062608c57d181f03e413d4b4186e22d02606c4590949302e30483ef180605ec359813f0c7f19e431f441f8812107a167c035059d302623a84a4980f13dc27a8440980b1ab4369c6d50da5300e204817b07de106a600c47509412d1e4fb8b4706de2d8a5fec54317f92ffe57589ab06de2c1a5fec0c906bd2fee263844097f305940b6811c8ca719dc3294bf7809606aa5fac47d08f217f25dec60f1779189e353862697e700cc08c806a97e311cc16f4bef88ea069a5f6c4c7011607ea5f5c6010a9a17125f4c23117cf140c27f844083d701d40f54be58c360b025f0c28105061f32328c20b00ea19425eac4b300ea2f540f5864f0c51194625a865117c12f8e0148bde97c301e40f54bdf889e0b12340c6a70d012f7622f85e10ac92f6e1c285668c631a0c33b86308b7f10ec21e85be96f711fc5bd4bd981ae04fa5ebc45908ea2f125eac07517552f4e5e2860d0bf92f4603c81e8969b2f4422a845116992f4652e844d14bd280e0e381bb14052f3e51181b5152509c615d8270979b02041844bcb8826040c00c812902e92f263558bc78dbe18e25e2c5b1102f16bc22040a987ce205a052c0a5001e02a25e1c08106152f0630a82c08abb116c2ae84a0864f105405a8326977f16d41ab83dc824f16b409382968b7716ec5dec4f50bf92eee20885bd0bf92ee601d82cc976f061c1604bb58a6611042bc8568976713ec2944bb18c1e179a5d7c6bf0c8d2eb60e7818a9757007404b4ba9886a0b7a5d3c4b1099d2e9627786bc8cfb19f435fc6cd0d7d2e8e0a8809e9743161c082827a973f142419f468b8d161b643214b9d88a600b41bc82c49737146c28a85fc973318dc35886d6972f13e42944b9582d2059c11a85f904f92e4e27d823497230aec077857304e6165c33186e50d9d03b62d983dc81d703b400880ea8a5b14b4107820d10f914b64368211115101be03f809e80db01bc006806c89ab127c268c59b0b4217f2215c4d508561342293c5270be214b25c7c4c701160c2a193c505064d2e3620a850506552e2e0018b849713105419346bb8db21a2a327c6d90c9d1a7607d81748c43188434e461f8c3e1aea5c3c38b05952e1625882fe8ca30bfc31286509707134c34586d90d790e3e231838e8d231174166438f871e0b3a326c0230042007400d864d059a245a312c6250d212e061c582ce8c9b245c22e892289df1b64326410381fe040c00c44eb89de10dc27540fd820203f400c4b7f81ee03d400c4b7d8a5211642954b7b80ae06aa36dc66d0dca1b6a556c0c1049915b62f881ef83de08ca2b3c56d0872159a494c9351252084c5564935841e0834100893496f32444518820b14152dde5478a330422249a5bac213041e251a425c777066a0cc44254b738be62dc6027805302e92dbe5b78b71003a008447a4b7196de2204013886a96df007c012802b10d9) (ReplayFast.packedGroup 6 0xb7c170839305fa240418b82f712050bf618886990d7614bc258862512060bf41e2830300120d42312c4b10a16133a17ec4210802170426685090689002e21b8443086a006c008800f001a341c00582d505fa242c47a890d0a5e121432186bb0d32189448084b10c8211a447f82df05c20c441c9834d00120bfa312c30d078a0d24177839305c223fa298c20f11f112160e784390886096c0c588fb0412121c47b42fd887210dc2218435090a27f44c282fd05de275a17ec1cf0a5e0b7c17083110726096c4dc862305fa190c4f086990a620c3217ec077039e188c32186bb05ee27a417e83c5078e1a344fa46238316081c4cb84878536093a242c437088610d417b8485130e25f429782ef12f20b7c1708d0506220e4c4bd84b1170a1a3c31286b90c42188c1a48487078a0f1c2a9884d130217041d58400890b0bdc24289eb0d36278c18583170d3f0bbc4ec469b839e084c329c18b0c9218b43584485839e084c0c586470d7e190c2978653090a0bbc34d44858962190424284ce8d3714bc0e782130316192431686430d3227441708393069a002404b468d8842100420182af049d194e29781cf0426062c3218699061a0f141a4839305c20bbc13089bc8a630f141a442d59102223c0f5c261110d002e21c8437088610d400d8011001e003405c85310a5e1a3413288a910da002c34f865304ba225c1278291053607ac449400b869a0d3c1c983c505c20c3444e889f08d201dc25882d500151a365948b3704ca14bc05c8d0b04ba10d4686869b0d1a0bdc51e843505de28e416f8d05062228ec5c2c077170934361a6839305c20bbc51c4d0b84ba290259bc43504ca14bc05c843904c6093c59b869f069a0e4c17082ef148d2cde148865314a207ac14d8a0e83d712cc10581ea96530994593c263122914c62988abb924e097c4a845318a622a3c12f8b368a6314c445588d584be2352358c077012d14c621c8437088610d4008800d15760bdc53d80b905de299c16f82e1062e0c441c98a7100ee12c417f868f0c420d342988a43049e0a4414d86b114392aee05c801b001e003410981cf0316097c32186bb0d32096455d800500862c9c16f82e106220e4c1a6834b08620f1418682ff16512aee34c801b0022003c006861d00ea01dc685824f05de2aec170839306960f141868b2895770a6c55d4d0b801e003458c830d078a0d2c1c982e105de2c5a683c9c51a0e3426546825f1669341e1328263149d27164fd898304c22712642c5871909341621b8435062e0b7c681c01306152e0e03b84b117060bfa33fc67f058934060d8818a99ff1b3c2cb4191802e028a0c7c18f0322002a05ec0bd0a620d3a67ec45f0ad533ee25d84ec99f311cc65e4cf789de064a67ac0130145331e0188cc699e7004400b80a099c311646704cf1823201b2677c213031533b61e3830099d72ebc2674ce980963362673c451099d339621f81fc99c7167c24f4ce18a3a127a66fc43b09d9337621d84e499b7187c2474cd9806604640334c8381e2320c5cccb990219335e22f85df0ac52f6e2ef8bda99ab10fc2b24cd380ea025a668c4210689333e263808b03f9333625a82fe999710ec1854b9f86222e7a664c47f00ae06b2663c067198b004c0504cc3872e0b82660c0770c9218b404d4cbf862e2e3a65ec397197701341704cb988c60b22334c6690c6e043265bc5370ac532d625d84e49967117464e4b8180762e02658c6bf099932be222850d099d32b629c824a99571084203462b8c56191a654c45b0ad1329e03f81f4994b133c216848e99470e5c650c47305c1327e2318389059d327601a82cc8d071a0c0c54c9b94220b9c509435d887a0b7c1ae83a29933186436e4c978c261274292453d8a8214f22e3c5ab0b8d32564e08b3104ca292a649c421067907be00c8c1303dd3246119823503e2066c2204c8f8bde17e429245bd826616f41ee466b8c0a19aa646c1230b560a5a630c18718c1322e1538c3a82830fc40a04c898cde1ad2577caef05d22b9a643c1cb145d1ba637485c8961b2c346438a4f038e2b5a643c1d5039e2882586c8bb11a6072444c4273850e03bc2b982729287250c1098211145d250e4a1820f1245253e4a7893b041e24524a7c21304222882411c94f041a29423f1ca8b161a08344b647df8fbe208c1f387e28fbf0f941f887de990b04141d147a787ca1e9a641c5710b290be624582f899030d4c1e04c7f84222a1a087c17d021d31f63cb83310ef931ee28280b5065131e603f8c77897a07e242ec33510b912a629c8568894f129c21a84a8834302c40d0823481bb0374071801898eb00c404f4c7388be1592632c50518c931c626281fa98df18dc3344c6d81a231ae1238c5f8b56048c14b8c5f027d216642c83f10fe918e6302863898d300cc0334c678dca019a093c247024d1ade1f6817d0cd50ae607982b88cd71064205c6e90b890ae620582b90aea091c138866b0d6d1bae30286ea98cb02d411a4c63864e2fb40904c3f802a039a34acc3f0d29318630d840e976f0b042f785f1176d317e31e867298bb0104235800a98b700dc04f463987e218e262cc24504f510ce30f8432976f065c11a817304f9048605a8bb6819f033c0904c578dca019262ac6e90831314e01a82ca89c313842944c51886e10fc2b44c4f8d461ab2626c1290256)) (q (ReplayFast.packedGroup 6 0x141418c8c7503f2004401a81ad04f6093c1488c890a1a29b44918651143132265458a6505ce2972643cc91190e17c45f282c1148e060c18e806d194a322428688a68e6b055c052423b8e4608ec39a409f806e027a677c05d0e453246677850f192133be545851114f133b61c18c3c99bf01f4053c149014d32ae1d282da994b2a2c63c88a8948f212c1a18a471923143453b4bd1801e2f42523c84b068629e2522ca451132292c1a1831d148d32260e88722948f0ba45234c8794a214345274c3b853e021c61d4c7985de299262dc15901d530ae03f822e98330aa41274b3d85de0bd459e47dd85820544052409f82ae039c00b809e82b7056c052459781aa1f7204ec5730b2d026604e800301311b160268bf08a27181c2b985130b2e1b4c36246c78d5e1b1c2894c0580fe028a5e8c01300cd2eb601880a29757013416f4b9f863a30aa5acc22b03ed04a609480ca92872f9c6484553889a154a1a3c601068d1f8e4a187e2828305ec0a046b78c0a1ada538c46f14e12d4e0138cee9677082c59d4b3983b22ce25a7c61905810676080819c8fab00843ea441d82f6107210dc21b18f12cfe58681c503a6229a59dc075096607a259cc45b0b3e302259bc46f08e217f2594c57304e12aee03f807b04650d7609683dc81ff005407f835c94e312dc22c844093af11dc16f48e180a205d246fc775065e1db246dc775066a1dda0cec19d04f923660e881d7190d235e46b88d913ae0bbc47048d991ae237c46c82eb11b5235e46b89d714e2238246bc8df11ad29c64eb82f7167123864708b3e93af0bcc4eb4a6185ce0bc4530419388d6064a51dca3b04b2099458d4a3b93d6096c4d949e793ce096c12c89d893cf26c41328b1693b7276c5918265136d276e12d825913f5275e17a82e9169d238617b82ed1675237e47088e705ce237a470c2f105ca238207bcbf5035603dc60c49d58a7a093a133c24704cd274e4f38a7504ca2d7a4e8c4fd08810f3e04483cf0619271603f81fa937f17c42fb85e6937b185436e49b98436028a4bdc15700fe085c62d48ff8a721592181c29b04f50b1e1e382c70605227e0ab8c5a912f00c403f80a0910f00dc0ab80e6910b10fc21c84ec910301fc0fc45538b86154a434c027089608340e4818a90c71aec5c247d588962eb23e9c44b03151f4625e81fa8f4f12f427340bd878e02f23d2c5390f47030412746b382fa182420c8c050b2d121e06084868d370ad4200468d878e170c42a42fb89620f1c17d4415882610542984683886a337a320c461170d18c6230862f87060b22313c08b098e0c3a06cc539049d009601280b906de03645f14625805e1a0c162433b867618943e883f10fa518961f383eb0fa905ae2f9816b0581036631880d88b5b16b464481268c4712f427582a903f5187e16e82db001a10d416645b38446064a183c4bb060d14c602682dc89a718142e444cd843a029220dc05717a10d1e20483ed0a96106c602859486771e8c3d387a483d701140c9409b83d6026a181c07719d907ae01d803503d50bf617e825b04ba220217ec88504ca225a0f5c1eb1102098c44c41eb84ca07aa163c431069d026e01a88ab0076235444740938bca017a003c0070591017e25e821909d9010e25e84e8803712ec185400b898e0c32003c039006a00ec00d8011001e00342318461058e1174005809b06e2001c46a86b2800f003400780110036026c00383711575001e006800f0022006c04d836b06e234240038a8f15122ddc221804314e2017c68282ef14cd017e17b8a7a808712c402186290c5e1aec3608b850c4a133c1888a7b0a12108419d404380ee2eaa003c00d001e004400d809b06e2342421b8443086a017c0038b5906160bbc5a9831705ee2d82003c371000e0834587400780ee0dc41b58b6b039e02e400d800d0316190c32486bb0d321874313862d00862d4c16f82e107260e6c188804316a601dc43482f716c2024c210831d026e100c20383c5000e10c4181405f801a003c008801b01360dc468481cf0886084c0c586490c4e18b402f42d589622e145cf84ce80bf035406b805f000a024a04dc9c505aa10e421b8443086a0bf404d84d3068e278c18582ef13b20c5c242c2f713d50d1e21b8443086a0d1c4bd82f712fa34142984347839e084c0c586470c8a1afc30f8485068e0bdc4ed434786d2277c21082ef13a20b7c170831f073a0d1c28689a0800f0f142d983510bfa0024003862287a310040968406868f277c1a383d10c8213342e08401080e04b41f043d193be0f442668641885a123c2c789be87a3218c2e08401080e0f440aa8174890b0c340e782130316190c17783c50d320da4297848506a20e4c17089d50c820bdc4e94641839e084c0c586450c3e191c35f84210772162c1a2850919491216004848487770f0c2bd83ba8c47024c02f81370212101c30683c289a7278418582ef13ae0c5c17b89e88137026c4fe89850c4612d44cb848709a5188e31186430d7614bc03b864108d2275c16f831105fd188e0e7862309a7096c4dc409b8d36261c1b489810d1a1a4c35d862f0d7a12c403b88870c4a134c04d897d0b8204dc6554887842225ca346cb8506220b7c298c2ef12f112160e78213031619243168baa85fb110c21a890b11ea243424283690c86191c48386bf05fa0bbc47f42fd8a62) (q (ReplayFast.packedGroup 6 0x43e0778605021d1ade1be83a286a70d4c6424347840222e214ac17d068e152c2f486b6814f029c3e5849912560cb429384c909ba0a5434487790be21b9c3ba86fb0e261dec2a686fc9257029c3e582950ef2029c344892a926b07dc487c935121d258e5cc859492571bec2f886e7051a1ce405384fb086e17c42fc80a512560b040b3827b10f2255614d81f692571dd41468c870ea50a5624c84f90529239e27c833c852b349422f88e684df198c336826f04460a52473c5270d120cf23e5c739014e13ec39482370e891bf60bc860107e2315426946e98c12153428942918be21b72053c5f10dba029c14887ca86631bcc11e86f0852324ac11c829108be11644aa8d250be21b7405384c909e21c1437a850511ce1bf468983310ded144e1f886e908390cc6198851292ab029c2f8892b047a1b74378492b814e17c436e86f2922b261c106890c8b2f03442cb45ad857616b2473c19703b922ae50e8203124d1cf652b873e8ca32f2420c450783aa071c283463793b6141e4c18a3f15190c0e51d8a7b12fa097451e42fd85fa22aa053cbe5014d06763ad876701de29b2084c1890ca1029e31b81090522116422f85f10a0e349439e819d03c6077416080a702ce0c0c6898878833b10e414884590a0e04242f885f9033a078c160806702ce004413d8c1909d521e643c8915040224aa43cc20d0406283a385c203122d18de14886370476141443c870b09d5144e244851290f318dc283c23b0a0a0424036829108c2116421a83431096235c5ac88e70a0e0ccc16f822d001a004c645806f10f20834391487990f2258c17a895494af08f44064a3f84ba099451f463782120a44230845908be10d453b80a70c6e349455b850517562f9455b850518fa0d0c55b81dd0456295c39f8a61041a258a692c5f10bf2168a55bc73f156b08e43a64637852211642648be50c6d1c2e2f2870a8d2b08e43a046378c6e13c434a818d03b918de2f884f103ba0b040cb81770c6e1b1e19a86c68c6f1d2411c873a813b18dc36b809c94ef0a44364c45903c51a563648759066a05f436343158d2a0c5252bca5714ed298652b8201156e0b9c55a4a5794c2295a078c0f11a49239e47381d503922282693c0ef1651239e53b81c711cd349616985710729347e305841e93cf182c208498393b6260a4bcc9e712f132064cc8201130d1b2624486c894ab0bd41778a5496b3228452b82f514ed1b1e24486c6929300bc16242a3854605d2363c60b0d8e107a423cc8107851b86479826511190a461488847086e17c468f850516b2083c49a820d03ee07e436e82a70536003c00b894901ce1b82691cb2f04be27a268fc291108e347c107820d1a460cfc4b24d2397ca212a690c10504f921be437892f05de24ca68fc291108e2d6639e8d1f08b62d6439c4d1f8e72083449a820f0be21b7421b8d211a3e141418e81f917a221f2690c96d0a22259262dc38718b5347e5f283429a3b2f941a246c98c0e1b2267bccf70c85346600a806696a325b468c895a90fb25b443e82ef12c12d264788b4905d22d42658ccb10c8d07ae23681ea8dc30964485462b804e18ac669463b804e0264315c62b03150bf617e888f04b223322e4c68b0601164e2a686030c7618f436986e117d617242f485929a3700ac0c54d1985ce2582686c15f027d2d661078935041a2d6414d896f04b625225acc439086e083c49a820d03f625bc00b825b049e2522385c33f18c1164e28685928e131c2411e870a84771c9411d873c8a0f10d41998437086a141c524c2df016208ba199cd0b00ae14144eb42918be217e4148833314920b0436e8167108e243c686830303ba09f424d8d12860710dc21a85f9009608ac5ac83030359345e1028a0e949329241994d1583a606e45034333852210dc21a85f10bf2211c16081670666076c487822b16b207e414d801304f606b2689cd13051a0a0c37b4d138eba0a04382433397ca1c94282852d1a1a074439781d10e5a1cac19983431a210a3e14787029a1b253c52848478be21f723ebc70d01a21bd23e1c7d7051a0a0c3e147d7908e0a043eb405380a606aa633cc6711a606f44574c6783aa06ec54d4a6783a206e4448490f921e3432489c8f504ba244a52ec383059528e612e897092f3299c4bc825d147117ee6898a5c814f2f4401880a717a217ec018867918cd299653287e305ce3224689c211122d299648c874b84222992392c74b047208f43924d1194f2084448e4d0f85de2462685c0570351326e64d8a18994b342c652820514320bbc5094d0d9436080c4924c2b815a30aa685c8a91a130814449490f8422081448748ab85fa22aa683ca79040a285261dc16f187608ba099c133025a0ada3a5c72f046e1d2a677c055073a0b82643c17d0ae603bc304841f0d5a2e7e31a86670da62ca4086825d0b2929b61238b2885230a4439e4a498be20b040c1806c948b18042a685948ca3017424688a68523110c2f8829108b619445f282c1030601b424d8bd10cf2291c5288a53122a143c525834306320c44524873f0a9a2e0a328c29108ba17c45f282c10306194424d8a45148f1cfc14686f2948b29442878a448ca317c4160818317ca1bcc11d850510960d0c67788a08523324421c8437086a17c42fc8c8703c607745cf804b17ca0b0436e8a4702ce06045e880670622) (ReplayFast.packedGroup 6 0x17c455b45a98e3a1e64069875a8b2b126426f85268a870b9c4bc44d387e2171a20cc0d10b5618fa137c5ab04de1b3a206c45f09c9102642c886085c711dc171435987c20f7c1ac840687ff0a3459f4355898207f21a3c45b14750cbe23b82da857b0acc055429581a2317a139c561137d09c625f830a84d301f403d8174844b322c05241e78e5a0cbc395419d80a20b7a0b1c347115104fe26081f8827b3294100820f157e2ae417788b88273021c0ba40ab8be21b740554133897e2f0a093c4f509d9043600b80e88213181431a40ab8df602ac3bc40d381a205e4300854d173102ae5f280ab01a6042408682b50e721c6c14680d10552182c3b281e70e72264404f8878821b049c27c80ab056a1ce4069828d026604e4146810d0ea504e63878715065e321a099c4f709ea0ad405385f10bf20b040b2816704f6150c389828d0c1217dc068863507c60f9c1ee8772824f02ac1388132821b05f43048b9f0d5a10641f1865701de15cc20482bd01a2049c08685470c6626fc33184c904e6349c111822504b6058c09c821482671e4430482b50e3a05e42f885f9051a034431a83e307ce06743c682c102ca059c15480ed0d9a09ea055c0ab0ee904962d483eb024a04fa093c0d102f216544b186d70da2057c31e865f027a083413440ab824e034c138813309ea13e427b80aa8493153430485e881571ce405385f101560b040c082b6815718240be8409057a13c415387210e2a110414684d30156092438b870f0ae603bc5cf86ad0d52058c20c85a9023e0f8c5df8718826717c4373871c824f09c4093828d014e199409942498be217e412482c102ce09ea099c60902fa034452b86350f0a0f8c1f38c0702661e3a093c60902fa1e641468a5681a7042441980d3056a04243f2828d024e042405386650c12034431a83e307ce20bc14a8c06824f042413880d3024e05f43e1882901a203bc08686330cc60aa45948247105904de09b8970852b13e427a85f710622efc1ab874c826f08144c24127906a0a3427b84f5014e17c42fc82c102ca059c13d85430c12034431a83e307ce03b43a340d3851a09c408480a70bee13c40698137052a0d5427c812710821fa441b8827180e1804153840d0ae60ffc41585ad1079049e304817d0bee1c343a08c07173e0a9c1ff86710e86049c3a34355907e1fac4218829081205f430482a7057615cc41685ab173e1aa20a0c3f10ca2050214ac833167e1d3a09bc5f1026e0d543738668826f0a5409b8669814e17c42fc82c102ce0adc13d8249180d0a5641f8b3f1085034e08485f101a619a416081810fda0a543f446698dce1f9a1aac6e70fd5034e08481370cd2034c2b380eb02121ce42a783551902086c48a466982f220e441d860914ad1996304866884e30424138460b898207da138c73904721d12084c27102122f9438044ff94ca08345a8427184e204245f2879284e32f9408484fb04e21e4220fc20f041a242a1aac0eb0ace261c10789fc84e317c4373827084cf03bc1aa841f0e221c5c594854f01aa199432f826684e3042427f8be50eb20a1c13844ff8e7208f40cb8be50e59107e1aa82470e210d560bc80ef0ae603443e5810d0ec618cc12386d284e3181c3ac871b02f203440778573021a2e64319854d0cc61e5413882a9048e1d92198c0a3121d042627d81090e06141420b8109014e13fc28185f10bf20cc41aa83c08213042420f84fb0f2d107e084873d032e182c27d850510ba05f4053841709fe140c2f885f90efa1d7420f86ad0d4630d41aa87888213141427d86c70212065c20b884b1a26321c3ad410989f6029c51d86c700da1ce4084872e8d8f141427d8417068605f40538a3b0e7213c436384c9041e3242411c22b17291eee4a788228d43083c10089968cd31eec0af866887ff0ffc350466981a6302a0cec75b050e03445cc875b01de15343cc82b505521c740ce80d10cd12e7e0778573173d2f260b482c08e131c2438e46c38e7a1e5a330c799047a1cca269c17d0c0a0fb420c86ab0d861ab433080d50aa2134c10782688aaf155c220456b8bc215aa5dbc46f094519762ef84ec86b70d6c2a2463f81de099c123826f0cb904fe09f863f17d52e66077857312c50ff61fe8bbe820309ec13c8101035129de30280d114ed04ce0998bbe8f7f0fcc3df4b3f8c0205ec52b4abd82462f6255bc5590bcd14460688247021a31bc594409d82fa03bc3038c8701a2144404e810c94ef0fc431a4a6d806e039a531c4b709cd298626088808c6b05e420c86ad0d5618d45e38d0d0219295e1f8854d0bd317a420c4a3f87e6317a51dc46f093d276e25b84e893a30a1c64345018a0227424c1c6dd078524ae0c38bc08d430d5c1ae40f18d4203c23e5c0d50a9e258a2a1c54308810d5636e82c102ce1f2c1d183c306aa11020cbcbb7032e2e523e5cbab05be06640ed45078a0e0bf2035c03100d51eee0be80d3184a300a3cfca6305d2296a350c5710d4233fa2cbc5970f76035c3cf474d87b204c4185473189fe029c2744575967e074458642918aea341a053c291014d1b4e3318b28846f1cc411b874c8bd31ab435586d30d8616542f48bea85a7020c0fc40f3815603cc16947bf8b8a18fc09f45c798aa171a2bac201041e2af218ac7af046e1efa169c2d30aea0c5237ec37b07c10d4e1e083530785)))) (q (q (ReplayFast.packedGroup 6 0x258e4b1832892ef11cc65d414788b6158a074c14701d104be097801892cb05bc19183e092c705cc1d1495f82de0f822a7c54f0aa221824abc5b50b7211024a2c4f9171124a6044830c821b003c086491588e215fc22048f1897212ec1ec48d3887613a2462c01501d122fe0ff80a4810300c404080a09173020400c48b78232311a180c4b1060122ce22b8d00872b347c6278394915b0acc60c80ab0a7922ae2be85fc913b136461b400b8116002a426c0571099224624b8491088121ee2bd85a290ef185c27c840f02d20ca242ec0a716f92166455820d040224da0c8c011032121065b881ac907b20f4132825b135d1e7e4208a550f3d213623f82de9087017437d4841914e226c173889c907f0a84638483d92ee097451b46db89f62e4c36d8230907710ec21b84a4907314f41254837802602b40d58b928a7f09944d3453b8a7e14ec2fe48358afe17f429f83a29067213c2a6884c843b08740ad483188c20b3236dc0ad03f517165f88473033a015c5c9453588ea06aa0bcc1790df50a6630085ab053214ce36d85c4882314d429985fc881718141f685510b56102c208482f88b2127a271c5790aee110226dc4db09c520b619c84f90c2e14aa415cbe507811c5651c8a0c88f301340318bca83831c5423c81cd038227fa414c47b0bf9209e59b849e8f971f2c25347ed85d22baa197c41b046a1414197412b81c2036c6098175025631023f5c0191826012c11a47e98362071454d47e784b2271a3f2c0f902391f2e0ed8475093d19de33b8b4a8f8710f40ce46cf8d9e2b945858379134d1e3e1ba8ae28f1b10d421d84e68e2b2b5c38a8a208f170b840288b888f130134034478795ca2c041b789a6807700ec165477d8972139a3b4c5f70bda14923aec5f70bda1d3429247578bee17b42944751892e12445e2474d892612645e247498c2614aa251c47309451d1e0e3873c8e8b2d3c0b48b928e8712c41078cae8e83118427246e7921e1b9a303c4c90c0d03fe2bf80fe8e7b11445a9472b8b0e3482390c47f1a151c6e56b8acb05ce2b3223cca95036628ba199c47906651c6618e89d68cd314543344715836e2a42373cb790dce24a410389448e2300d452e470d809a275a383c46119391c1623b832117551c0602581a886e30dc44ab467796ca0dbc4fd46738ce619dc4c3467386da0de44bf42978ce60a5c5ff46cf8d9e26ac1b9899e8d9f0ddc1ba8aea8d8f1b3c36381cf036a2a7a37cc479034d1bde45d8ad703862a42373cb79041224a235ac6b515422a2c0da88f08d6b1ad445481b7116d1ad60e786b48daf2b5c56582f511751b561b982c48da721dc173887a8da301e466646cf916622940db88ec8d8f2a140e18a048d6f29f44c0837115111ad650481c315151aa60e588ac8d471aa435188a71122070444c46a38d4607340d988b48d471a8c46946a98d52075c0df81cb140d1aa63548a010386293a354c1cf036a2a6a0d4c47903511a8e0db88ae8cef0dbc5414675918a073444a467397fe0dc41bc8ae28ce329644bb837114bd14462888ae10ce222f2288c5110ce20b9445f45118a222302338c2ed05e62b72337cafd04122aa2334c46f08b2128a332c66511822bec17a8ae08ccb199417882f71179199646282f315cd197e32f88c5117e0b9c45e465f95de0bbc17a8adc8caf0f0c1dc80fb0745194632881d7037e2a72328cb2d03862a6231ac213179d18ae48b82e91231181e2278b4c8a230ba457644f195962b3417488ba883334441078965041a34421acca29042624fa15ec90f0e710aee1e186b707810ae64f6836d13950a5e36a89a4852b0ba44af426f840e18aa133c6770ce5092620e86750531057e0978358824b018c0f1410986ae101a077c32d0a4d02762f886dd0139034e594815f052d027605582b1057a034c344809c81a7034c38080d301561e4c3ca871b0c020a34068854d02f20494641878b0f0e04243ac82a501dd04260bc80d10be217dc1608ba1054a059412286cd04ce317c1f183dc81a71bec069877b07fe1c4a069c17d0be202ac2fc871f0f36102406881091a260b04152816718b2034a0bbc0450329027605582b1013905861c383c2813b02ac2fb85f10bf202741608be5054a0acc0bb816502ce09ec12286cd02c21c1437786f90e0e1c042a685ab07e219aa0b0c24901a605843cc83ff0f21092638f87210e360a3412483e307ca0f7438c416181a6181c14680d102c20f8c1ee826f0f2a04943c5426f94ee0f9c3c742678ed60ffc3b241618c6a1e5462f876481a71da43cd84090529027605582a5056613c468982b9013a1c0c37b86ef0df21c1c30382bb0ae6091c2d58c8d0ce219bc33386b502c22ca204ec4f10572344c069875b0e1e1d7c3038179013a03442a6875919061d5c1d2826681a713c406940ef8f2a1d9438d84190e91034e07782b90ae6344c069870d0e421c44522824704dd034e069817901de14443b542b99a261c143cb875d0e3e1da43cd817901a2091c2d5860318be28fc15c84090f060e943c4463f8062028231ec6cf148918ce0bc8c6c8c1312dc272409d82fa182452b809d0ebd138e27184408b53078c0ee80610359164e6798a6c87e700c403342678b52181c133870f0eaa1d7c3a8817907e6164c55e44198a9a10622f4c00d1989171e679824e8b5316a43cb45ad8bee) (ReplayFast.packedGroup 6 0x5ac498460d82d6183251bc16b146d16760b5859c907305ac41c4b7982d62de2149c16b05252e660b58b9884eb05ac13a44d182d6134209cc16b02712a860b58aa090ff05ac43f483582d620d24eac16b13a9209e0b58826825705ac095426982d609a229dc16b0a7510460b58410908305ac42048ab82d622aa07bc16b01ed2cde0b58b368a7b05ac29e46e582d61b922d8c16b0b612f4e0b58bf4973705ac5e948d982d62e6a2ddc16b0b7513560b584d48bfb05ac2fe417582d605d233ac8d90aea19d261fc16b00aa0b7a5d7c04b03b230ba42dcbaf174d215635d86bf05a915a621e856890a3003461f47f784da05da163c6bb0d320b1a224c20f038e1a1a162c449005a0b123f7c77b07ca1dca1f3c3e710b621441f587f087cf0f9c3fb83e50fdd0f9e1f383f110a913a621f843909d12ea60068cf48af315e42bb85f9113a325a52fc2cb059200345d443cd879a297a2cac595180e272c29484931139138630784e0986f00c462b4c358c3214ea612c21702a201ba609c1dd00d9221e0608886981702e41b7834c98070df45014bff8c322e5a4d6c265135924e6488893904b6251a5f9cadb1442096c56148e19356266c12d89728ad7117c2b5405580aa23825f5cc4d02b92f6604584c703f12ef66048b9296e702cc00c4ab5809a281a4dcc07f1371183625d846108e60b34006800f05be0b841868321122a255c5cd85fd093e183451c4a1581720d3a2f9c5f30be205d45b980f916fe2aec0d64931888216c424f4829898a110223bc47710511e5e55a8796923b24741008930923b2854101891c926f2ef45bb48f791ee099449b49139226249a5e5c5c308552f0e115821f0579256e106820f12b52ef6106820f12dd2a465488a1e973f17dc29544d382f6134a0a0c17b028102f61b380bc836706c40d948b3805e22ca0e0c02f03810b6605982d893ff18645d948ad871232e243bc33910ed144e03f88ac89a71814269444f8c0a144a0dfc6a913fe28840df8894881f113c2654185830a103a51eca3d149609544be4b7d946209944d44b4b87360b8252cc47503b22fda51fc397083516762cc859d0bf928de28b851f0821281e01a80688a8720f42a1863693cf12740ee498f8c26305a456c217107d157e2af87be876f0edc1a246a983661aa23dfc57d04f91e0630882c08eff2cfc292476b92e2263c12d89988ecf0a9c07346af90f22a945108207127519fe5be821e82e305c42fe40bd805e115c33f80bc84f315f413c462588ae1892343c02108a233ac0c541418c0a05020e0c457031505de2368176837b06f40e0468585360a8a33bc181169d0a8e0c180f9054609ea336ca8904b22c822ffc1811781176615984e88b9f18f45a5454b82d2307a299c169169d14c606b85510f7d11ee64c806681db13e419240d9816a2e32062c0d90d9a031407644158afa09ec0b38bc087db10d421e849114b10ebe5bd8c64866b28dc1194267972a099a17cc41b18ca14c2133c267094e26f4036426784ce1ca2149c5fd07a62e6213ac5d90b9e17f2133c06d147e06f4426812103ca106c5bd810508f628dc20a804d05a22fcc08d8397181e05d413a811f018a021c00c8035048a0ea41d683af00b61b7445685ff04ce0be43c887970ece1e6414985ab0a960fb429942f9848a08f417c873b0f261e54503848b0a9619da17cc33505f21a14343866d0d5e0a4c4f383ed0ed5099e3c0877f0ec60be41338292947f1ca439081bd00da060c51f4b998a760d825cacc9900d911ee23d858719752e462e8868296fb0a940fe46eb87e205ec375457b88f615ec65d47e9898a0a840fe41bd8fd234540de4a5f87a60e42386c4f90e1920f641e8a5e96f312dc25c85fc96a710d466e48ad8c2222b25a5c4fb16950a8e2f782c084eb09d4151427198ca09c45a94b71886e33525a9cb8f046115562aa855b08812cbe525820f165d2d466328b8e82bf057c2024029840600a46694b29897a2ca2527c21918ed06f63f48a01037a293a5a5c60f0a551fa60e487e8967f13ec04e4b298fa207dc041823485c713e41714007800e0b2a17cc33505f12c06391805d0de52a6656482591355297e54c8a5e95f7060c3f24aef82362f42576c4c3079a0c32573c31710992b7624b84e28613002c090830895af10f421c849e959b341418b82cd001a003c66582de957f0c5c16f4abd88ba18ba16cc4f905b20ca255cc2231675104e2098c4a956f10f421c84a4954314f41284a9f8872139254ec33d18852a4612e8a3291771e3436f413983ea020c09c41b3836606d445d46a98d522a42419c43b087e093c080480d85120a34406454f8a9e20ca54dc4bb06192a6641e8b1504b2273a250c43b086e128254ac43505c129b621d8437093d299622e8b9094b3301c2924a57862e1b1252ac45119d61cf2522c017001e039a279c59f177903ce27980f2947f26f4160861d8c32129a03ac0750c3928ee28e84ea936b28ec4dd836d136928ee1bc836f163928e62308cb48c7b2f9419e424799ee062a069c283048e15cc2d580d30c79198e30c852481a7198c33680d2946f1c8405a884c940f0acc1d485668cd70fc40bd866a8abf059c16045578abe155a43fc5030bf921ce439887f04b621b24e5cc070a5504c623982da825f04c409748b9806222e24c8c1d9094d259619289651711)) (q (ReplayFast.packedGroup 6 0xbe4107861b111a212c474810b165d014e02981ff00fe0892029c08f01aa07fc1148b7b00a600e446e405380de30941538149138a05d421d8052819f13fc108820f0ec502463f1852d01220bbc43e820f1231024610682110fc631e4296408f81aa07fc25e8cd5011e176c2e885e50bc20aa415a8bed0fa20f7c0078013002e245c27480431832029c23085fd1652254c20a82a30b0e2f9407383630779023e0ff8cd501aa13ac27d8619188619dc15b808f05421a140c180f718ca18f2047c1ff09d613ec621832d097a13b4221861917ca1a0c26481e5056e0a842fe856f0fce2544455877b0eea1c4c0c4817b07e2113c375841d0a92169c35686ab0cce2f1c32a80cf042a024404786fb0ea6063c1448c4892a303544a88587078125462ba8bf703791f9e06a87288dd315344a8828d0f621ba43ce409f83fe344c4a88a531626027c3f34a1389f6184c27185fc922f13ec26e89170db525663ec82491011254e5e981aa922f17f45e980fb03551d8e3b1891690eb254c4ac82ef10e928465f28a9c8e171c2c50845439232080c50940d581aa13ec2a18c4316b32f944914aef84b209945584a639912081464d492382420cf2471ca6316d521be1ba82b886f30ae41bc8b4690db21bc1008cdd1a1e21b23c1c4b90b6f16dc220454381aa07fc0f185430c1e305c15487828f0b00345ac454381aa13ec33181e303fe150c3c1c7d115de2d3a2a1c0d509f6310c5f2854311c5160e20985830881150e06a861909f60a842fe8663097a2f9464c819b0a86138c67584408a87035464c81e3033213ec66c81ff17ca0a8430c85fd0536198c25e8cb508be1e0c2bd85428f070f041cd85428ec72464173892287770eec1c8839907811d563c287830eaa034c3b149cd88c2017a4cac2a1056d264e29d83909213155469248fd8c220ada1adc95706b522364fc89cd05ea2232435c90910d60bd447e462386de0de44b3436d91fa24341b689048bbb17742fe458185521f42263c99504062422232c8fd0406264a17cc47705bd03ee2c28581088103560ff862303ba078c5f2819b03320a44683890f1786341407d89bd0c2a17fc5e88067107e00d42fe85770af62e342638bfb01aa155c23240fb97ca34143dd890f032e07fc68986dd0306018c30881f3056e2fb407d82f9171907ce0f9829f16fe05d2683c03107e6337c36e81830be5321e64382309a0b0d0c42584189a0317342fe4cff8ace153c49b4cf792ae1a8609783de81ab0354075841e826f1a8409b4291816a08a41a1884b05212eb626185fc96930ecc1a2495b8d3a106a2fdc95b0bf52d16090884d027923763cf820f11b9107e20f88f504222612531c37906ee2d121dec3910779188e0ff81e30c462d2436e462397ca07fc5318bad123a2f443114cf58972167231bc83d05fa0bd431b4cf3897a11025d6c1ff17592476090884b06862472675c413078125464a8820d14a5337650c8203124523de100820d11ed1e6e1cf83c08e3f1e6c3c986eb0e3d335614f80870fa1334e2e885db0bf92d262ed84ea967b186460b48e398ca0cf246ecb49167a237417388e2902f205c2764ccd89c6168a13acb7904ea13b200dc0890035298e2818a629997349464b4cc58a7a09dc5bc84408dfb101420389570df903f60ba80fd108131360d58c4d01fa05d25acc0150fd5296e4548a7905ee2a2a506c9db0461229e2fa85ed0b45054e5ac815311360bdc52d415385e20bcc453414b82a6052c0ba497192e2287412e8a0c92fb29ec4be4a638bf217c405380ab096e298c2aa85a2975b2aec5d64107820e05d232ec45f0cb932e6060824c952313743078a370b962a4265ac46109d932be2718b9a994b00e40514c9180723012646c6630689322e22c8042990f00c46024c83822a046c0ba4c8197a231d263fc8d3093d31f613480a2953307fc2754a9197a611024b6caef17a204540ba4717801a00dc3f281ac8dff31340ba40d795322a4206ac6ff01aa035c37746ff8dfe034438b492592da2494222892292db112c228896c8bcf2f142f34c7184be098c5194c6f84be28a25baca3316ea2c3a1acc41906b22bf25bbc25f04c62dda636c92118fe28b262cc5d1166d315e4ab83d898ab17bc2fc852894f7097c1318a7a84fb1efc13e8471093d2aae14f821e9533099454c4209945a2aac1048b08929f1eec4a746278c4e131c5fd85bd0aae2efc667849f02de2e4a627c4510c75253e4a78ad88ca70834329445588a211544fe430f886212ac1a783c5061d0d2e35d8699060200241a54653804e194a358c0270d61172625885c8962326f425346e38dc6023448e8a29040e2aa24e4c9dd04ca29a2126c53d049927061ea81709367255c1ef41438286097c12989b28287270412c8b10822f13e45db4111806e044408b8269139202840a186e4987305a461c4c4b8c26127460b495f88e633ba07dc0fb02fe04ac34e811d00c63132182c3050b72257c19544a388b2128a605c29b0d9927261348037188202824a4c45712910cd62978c0a86670ccc19a872085730ae462589f306e62722625c36706d2273a15cc2b913ed30de043817497af15f42d149558b5619aa1aac21912a908ae11583548efb11645eb877c90531054455853d105130d629085fc82d705ac61a405582d601525fac16b186d11de0b584769263) (q (ReplayFast.packedGroup 6 0x17f42dd85b681231e0c209408f8bf60ba40c385fb05d218ac107896080a70244047805303fe2e5411d408f812207fc04780a382a600c466f8c8300f6028a0a9c0310409023e04781530c1e024402981ff0406149412582bc8407023c0a9860f0122014c0ff85e109ba174426b8263057e02ac2fe80fb19320ad4154883904060cc64288cd8857f023c0a984dd09ae17843078ccc8543183c15f85fc82a7023c048805303fe054c4878663049713d4106c60b027e0b4c14f896c82a7023c1258c43011e024402981ff09ea1c340a98c7719aa0832125c09100a607fc13181530122023c1508053009a07fc13185170a3e0cb42648683049632ec19c839b16f217f427685a508be023c1b18b4f03021c7a150c51f13ce15ec2d1847f16f228dc2ab856a84c731dc66a84bd041b0b4c4b6420198da083c106896882a7243c04887070401023e04789bd011e07fc02985ff0c2a024413181dd009604ac0338599006608440a9841e852b0a0411641538bc2117c5bc84e6825711f42d1857d0359023e0958153052a060c048805303fe243c0ee811502721a1414f808f02e90a560298797042a054c0958191851a1eea0c4c4c50529054e095809100a607fc01882630f2e01bc0c186dd0bde1844112854d03220a0c1168c3301f209a40a9825f0312159c64f83a90836298a0c4c189151d098e048825d806207fc102ccdf17a20fcc33c86e48257014c0ff8797040a04ac2f082a9188a0d8a095c1ff00a609743c682050f2e16a40958363097a1a140fb425d83fe014c0488bd1149e08143cb812b06c508160ff80911532176c15a86dd1901080612e82a105ce0802101c85911ee244c10187148403150c100820d125d068e48787bb05360a0420a822c8343183c292419183fe01bc0c7c18f15660804528418f841e345a037c06f00fe0a9c0fa4189841e081450c8a0f0b1e287209ec03119be2fd2095c45f16e2139a093c41118e502460c781270a4e014c0c486130a4a13d4048813d02561c62048c053031e049c29381ff14c204fc04880130e3106260c7812703fe02ac331412b83fe003400981f90661049e0c7805303fe186409382b50bca174426e84d7055202940fb81a308ee04ac65784f90a2e318446f86e28257063c093805303fe078c15a80a509ae0aa40fb85e106c608da093c12b08be07fc1af818f024e13b428b8cf482c71c9c14086f08257063c0ff81270a2e1a0c1af81910256058c23082cd185a00341d382e082c7078c029818f03fe049c28b819102560d7c0d08683034e26f430c835504ba0a8417a818910b226f40c7861910f61abc170826310a2058a1aacc77097a0d54594800f002e1d9c31b41918c8206420c4c2a7107221cc106818886bf063c0ff80ab18860d7c51b8bdc87572d2c5bc435f80a607fc0f1818f0c320b040c0818317ca02ac1af8c428323063c0ff8619099a0644153815713aa18da1afc32d099215d41af436390b209742c786ae86bf07fc05282370dd2203a15fc47705c215fc60a42a39742106a150c70b040208344964295854207da147c53b06bd097666e8201041a24ca093c61918862174093424b85f22e4416f412b8346273409542398bda2e7a0c7c053031d08b634a875a844b1e6411c874e842b1c0c11c86f48423084438180d10e39084611c87d682c7058c43582031105068630a8bd680ab0154170418f83c61c920c3c20d0e95058e23282f5098d04ae3cf820d030d04160b1820f1a1103562e985dc811f05a4169843b1081014e029812104220354047805303fe01b44de80ab025601a40188be51239023e02981210342173c0298121031e03540ff8053034218442e881050e62023a0d0c05302420684108c4fb1421068e436820d040633742a182ef1125068602981211532063e0c78231045e140c0ce813c831f014c5a241898406224a0a9c1ff121e227c09b41058c22014c0ff85e117ae02ac5e48232819f17d414e827a811f08c4119804f12a5014e02981ff020a26f4055812b011e03541338069140e00c406741418de208f4381412b80261e12082c0d500da014a04fca53146a09744ba405383fe014c4de81830156027c3428afb01f20684160812b11f9027e0a081ff00a6060c03f889f013e2dfc08e409f81aa023c0ff8053137a02ac03f889f007223745bd8c390469014e04781ff02a6027c055866303fe054c04f8053011e0354082409f8c2a10545eb8bc1013e0a6c0c085cd056d054e0298141811e03540a98140830f21d436982f50529054e06a808f0c2a305c0ff809116f6319461d8d05030e0eac02a82dc828307fc0558663020b0414361411f847a0a3a082c7e3091a122439740f78de21cb433081ff07fe1c22029c08f01aa07fc046851300a6027c0558663034203dc648815311ba319405a841b17ca161c08285750bfa1cb415f861102ea198408f814902821c2207bc51300a6027c06a81ff011e02ac33181a100fe227c0c48c650d461bc465280f68313014c0ff8513013e02ac0d0807f113e035411481a30aea1bc40c4803900de3094626418983fe027c055808f0cc6068407b88dd18c6106c14d8ba0813f18545e088231155014e04780d500a605a4116866317821e0404f88be82a7023c1a188dd0c360be204fc66103fe1b0c15389c50a9a10fc5b8824b013d03de04788d702a6) (ReplayFast.packedGroup 6 0x4de27d8700817b2b2c5678ad515862b4c05e8a20823f28cc1038aae822f1b2c45e4113806e24f45118207154d04361ba88e2820b00dc3374101888203ec29e810081f3118c16640c781f2161c64288350bfa031c0b683a907460f541b040f788e21622071c89505e6288a05ac895144a0ba451140ab945e28941738a2280df174425c84ec80bf1f3c3e380d30f81014e01b8aa515b2082c49d402d805a25ca01bc06f0156017c0ff8053006e0ef43928615058205a43348232815b25f453d826113d502ae02981ff006e017c05580ad03b211640378a0c815b017c01b805303fe02b402980ab03fe017c01b84590122076410a80b51782054c0b386af04fa0a5205ac05f00a607fc1028036815b26f4102409181221e9a055c1ff00a6017c01b820508b2076c3be820e81230aa4622406f806e014c0ff8c8b00bf3264037806d083a017c029806f093a07645f2887907821cac689408f8926145428e8459011e1102037cc990122017c02980370a360b040b48c1f062a059c5f2841d0a2a147422c86e310f20a240b1808f051a01bc11b80a78a7a2242048c0530926127402f841d006e145428d851d08b22f94160816702d2307c1e081db0dc6023c22089150a7a20d413d8cc8811f12ec5c488de80bf023c01b84bd00a6145428d8459169e059c0b48b9308ea110429e805f00df03ec13d405f811e2d3c0c1805303fe00dc0b48b9308ea059c22c84bd088201bc02f80aa80df014c5c9847517ca00dc28a851b03fe127403788350781023e01b81ff00a61164622805f8552017a043c0fb181d01be28a851b0a3a11642e280b518c60244197406b82d610441c8405d8232076a01bc053006e01745888c9900bb014c03581ff006e017403780ad02821eec036852d0216107c5c086150582060448780a7010e13440478475107e015c07182e0815b01bc30a805d00d600dc02981ff09f6125c248890f105220dc1ef406f806e014c253806b00ba2f9402983c1006e2adc48787bb00de116c0568b77083d02b65a78169172606044288535090e2e82055c1fb0db611d441b406f969e05a45de405d80d600dc18a806f00da243c01b81ff0476014c24b81890a5a01742688be50a32045c0f3841880df01ac4878053006e07fc11d861900da08dc18a806b03122cdc296883b09e607dc02e893705521534399406b815a01bc0ff8053006e185416080ab028201ac44f810d026e166c28980a70bf901ae01b805300de02b430a82c1015605040b4801300fe30ac0358c21110e1052055c1690c2a125c24884fb183e2e4c4148c25001a14d2037c1ff0156041455d889f006e01b40378233026e05a45a7814080df014c01b8be503fe01bc0a086c30942271415382a90e1203dc330823d0f22047c53b410580a600dc03681ff10762204082823717ca063c1e081d10de204dc143888717421c9a086c679027902b60ff8037047601be30c87dc806f014c037849b092a00dc10081ff015a243c2cd8be50bfe341428284d117362652071c3a7021902b603785ff117d021e11a823109a202b441f406f97ca00dc1008053022601bc09c86dd0c22060c089890f006e076c114805308ea08040ff8a6d1a0a127c22e808703e633fc071803c810f08a45f681fb171a021c4ad413982261eec01b81971a25044e0ff80ab006e014c08981d9190d044e0ed81ff02260a9c052411383fe02ac01b820100a629b414889c5046501be0ec8c651a0900de5f281ff040200dc0378bc1137a18545e8816902a6243c682818917b204fc195857b0bf901be029803703fe0804055806f121e1eec5ec8113030629b41b18d0505a60a7c195869d12ed044e3cb828d042901be100879703fe014c01b81d9006201bc0c7825d0dba17bc6198283045900de0ff820100a600dc4de82150226243c0c484d10346182a089c20103fe00dc4de821500a612540ed8113040604da089c9bd113e221c0098415035900de01b81ff00a606440c181db121e084408981390d0a0a7c131421197f21f941314191806e08043cb8191042900de0ff8053006e060c36e81db08ea1c5c66f85f300f6227c61c4037840207fc10a80370e6a04da01bc2150f2e07fc0378881194e00dc21b843f054e0aa410882250aca153414689c68403014c1f0820103b21d12100cbe500a60f843a2841d0a5a2d3c0b2867713fe326430c81ff093a02ac24c84930676107c1e084891702080415e844f15ce0e843ae83e68677014c24e8c99083a0f0c3dd852d02160cec1c48b768677107402983e10e8a12742498499193227fc33b8b4f02ca14b42448201078218640ff80ab057a113c57383a10eba0cea244c053093a32641e083e10e8a10741e1852d169e059433b89ff03fe02ac24c849307060af42278ae70eba1bf223ec3a90b121196208899287c332641f0444f80a617ec04782f3073630d420c43e18d12014c24e83c103fe1074487818900a6127405587bb1a26186461843a192ae0f841d085fc883b22fc0a88b4e877b22ec2ed83bc87bf20fc26843bd877a22ea084c10908090ef662c86de814f029c5db406b80d604da1b1c05303fe29b4102893486bf114c22b8607151d0d5622d84110ac90afe21b84d4857b023c296426388ea2102125c0d11385083e4ed84d0840b116463f42038a2629842684137820a063c0858136830f))))) (q (q (q (ReplayFast.packedGroup 6 0x204440e881f01a6205215fc43b057d17ce54a82cc8bbb297c1d2861e8483143412045d988a218d439e447788ee0b822e9c4a702810d7e1af8b4c8397167c253416b839605aa2b4c4350ad10e8e14683a28287050c51e45cf888a2a2c2268a8c888b112c2238445151d16e62de8bed03f616e41ec45bb950a2da412d8b1e8b270a9428944898fbe12222c2c187026915ce0ab85928a0b1cdc39f85730de61cec359873e82fb05e40be87f0822f045c365889b036222c2140cb7905010b8e171852a8867161443f423b88be04f207dc43301f506fe0df85050475145e52981c9166912061f8877a833f147c28b819f154110163f78774842b17f4240895682131014084821488673314043419f833e33120e6c4e30459072e0e588ed039a2292131c4b50865081e01b820681d300dc13140bf817e03a20d1c5ed03450de61bc83e30b7511f62f7847c8b8b116c3134059801a01622dfc615105101ae30c806a8123086404841a38bee068a1bcc2c306f116ee161886e8913209441083eb0fc105f60be84888b6f2d445ec41b3828230040d945b1878e1dca25ec1690979084621e82108b5b19b44fb41a58096281a06ccb7b01b206922d4c55f0a022e220a7c14f028a1b922d3c0111a31168e2af832886df16244d18af706de2b822c7ca2d0c4a2b922c4cae10c4a28a22c1caf10fda23222b7ccc9045f0484117884d086a2922107c56f041e1e4a2bdcb51199d141e28380d68adf017c2b789d10aeb1c3c1ff875e8adf1e543ac80d30ec915ae21081028ac7048400580d88ac31e1c1b5878e845f04844268be90f8608ba0d2c721034a1be4027832a8abf02bc5b94557865202bc54d455588d6091a146c5ef05190f6e09683da8a4b0034462428d8bea17e4100428188ee11020a6c14d080d075e2b18281051a204a0e5c1cb03ae2a121b8c28f02050db61b6862306e2257225ec16f00a9125618f8c3e881f12f427941b9993206e2205c39b09fd03ee07d8c3286e705bc1944083810630da09ac0c113a903fe07f8c3f05be004c09a429385b60b7421d8d0284ff0dcc2e1840e83a71d345d841bb87320a4a0dccbe50371051e1c281468373074c0dd81e105660a9415881b9099205042a141b98aaa184c24a81d305620a9415983cb037607840fb8c8f0a4e14942d1832d09ea155c13f81b9081509fe0dd8560844b078439441d3837612542aa81e1079609fc11241b983a206e40e988b4844b078401b82250e4512562aa86130abe06ec0f0814102c61b5a205c4950ad60a0440087ff0816201a2b5c80305021ec20ddc5550c26157c0dd427f806e09fa0ddc555093a06ec0d981628377155424e81bb0e5115560ed85548ac71edc14187bc881f103c5ef45558aaa0f0439584868ac3078411287288aab06ec0ed87288a93149c47386628a8b021418645439016203c3ec84d31011126e406849b05161f3209ccccf02722fea244c17b0ddd121e2448486881f19f420745358ab21584220452d84d202820a3c411028d144e40487d9101e18e44054505838a07444504503801a0b8227fc78b026113f6658818a8417285c48f820b1501139e19480b3185d06fe51488c103962b420d9c1bf037606cc53344cd918e22541098870890f121c3d982830f55121e1468486898f30bc00a883284af095c50f427f898e0a2413f87b6898f1ea414087f889130a24145848881d30e1c07444c58ed62bbc4b8415582aa0b8225fc6730ce105562df8476829b05540a68174897b173459b44a192ae0f7215cc151029205d211ec4351835040e08182b906ee08f224dc80d0f5d12563d8879d0f5a18e43da441f933e0d9c4d243d5886a10ec1ea4287883e0a1a246c4630619122613f87c4890f0a24140880488f32f641528cce88c712fc5d6437583fe0dd2227c85710be29dc3f9441f98e225cc13089aa883b2df4587441983ea1b9a1f6ca2704ca26821f0cc6f13450f7e1308afe87ab176427243cb8c2a157a1dec7fb05121ee206bc0d711c10ebe1d78c7a84a3339412843a182422fb406c4391809a1c621bacbd90dcd0d8e1ab8c5686c3112c31d433b84ca2baa198c43511a50cbe21f8a9e84e717d4139431582320cc2182c93716e9082601b8208847f00dc11f4243806e090a120c03704810b4e27e8304857b00dc45942a784ca235214fc17f08f10a561098a5485230dfc65b4287933a28841328ada840f25cc4c6820711f109f601b873884e7137c44e8c070901098e5118ae9042624f212ec03712e626a410988f8815b02b464a4237846e202a065c539019508f61b5886f168508ee46781c71495029e3098515014d017e02f87cc846f2564407422d8c26168a112cc670ded08564ab8544842314ec62b420f8fea218431c884882072d1c1bc8b4105710166081839700b1081626e860f182a2f142094203893a080c107820503b9083e307820e8407183c29582030a4d083e64783ed199616c42aa42058c1e137426b8a911999080e2f08d248403160c2fe41f78c260fb206bc0cd01ad06ee0d98a21113206ec50040cb8a6e032a0d9c6a90366071c0e288ae83e7268c1328afe83cf17f40d1c29d13a906461e58400831f1044654418984e616b4603405588ee0152097c12f07b505b6097892882d7234459981cf1499054e30286ec828319d4586413d8822158a09cc57f030d) (ReplayFast.packedGroup 6 0x37e01b853d01ad013e0a98227093a124c22c85150a3a146c02c80df0772013c102823b08260154056404f844e127406f83c302fe124c02e8c4101c20664027814501f9037e22c849302a60164113851d02fa110460a84bb17aa03dc07280df0b52237c202819c81ef124c0be8c1508b2054c02c8227093a09bc46c80f702fe09c207bc22708b2124c0a9805902fa09bc46c8c15093a145404780f704e3309c1dd40f788fa1f94031806118fa2faa047c39f0f3604543f280f680ab23642498459088212ec28e851b011e237c0b7816900aa03b2137c2270c820e24137808f02bb05bc0b4815c84df1474056417d82a60ad44424153856208fc28e851b0b2a136428a84e1044e1274249845902a611940b883e7061a05f40ce84ff19de237c16c826e82e30e044ab819307ba05c40b7828d06520f0420d805c82a7136422c85150a3a146c1be82cd001a054c2fa863702fa064c1b983dc82fb136428e851509c20f9c186819d064a237a0a9c45909b2147428a84e10a3613240b883e7061a067446f80ed09fe0ea410085a50eea1dec0be815284df147428a84590882146c06e838107820e8c48a82df02e20c345e48b8884871b741e042418a2a334a11fc227093a146c4c142278a3a31820b8c95702e22efa0f4c49308b2110460a85fa83632e84662872a833b06c446c85d1033906c628d86dd15f22cac2cd81b10b0e1a241e041b1806e166c22c8be507820a3426c81d6833b145428d819d0b3e0d520cecb5f14ea09845954193887a2efc00d83628087307c6108043035906362cf8566822317bc2fa85f90c69026601b8c6d1282084c584407f8716314a03ac34708b614dc60340738bbe0e1432e88850d0612dc66b845f00b2167202dc557060d016625c881680af146c22c88d9166e2b7425240438926078a004c45b19c500162538c09037100060008b1b000a2c8c00482f71199002602b80051646000458d82f105d62c5458b81dd1569001600488cd00022c6c00282f3162900165c0800480131914002803300022c6c17288b7162d00161218a4280032b2402b8a97148600dc0d88043164a11440008643057a346c58a856d137500060008b1900b6290c0218b2508a2015c54b81b1006e193c277869903d62c5c5668cbf062e2c54558802f09662cec0f4894b000a00245e68247078a0a4c217839306a20e5c58e400180e6252c02d8a4300862c942288057152e06c401b8059057a062c58a800118522c8c3a18ba503250166039894b00b6010c5928057152e290c0d880370c861924323864f09de1a0435f86a703d61d0c5588b17164601fc2398c29162a01d404c8bf119260b6c5908607163a067402c409980e6252c0218b251486191c35f8743164600dc02b8a970362016c321864f0d4e2ac427781eb162e01d463281db0ff901d603f8031112e25dc3628267009a0c7c14f806680e7010c5928a4308a2015c54b81b1006e1cf432188550c8d016e5218043164a015c54b81b1006e016c4a5873d0c9218b43028057152e088c558822108f101c6228803710b60af202dc057152e088c5588037042e1ce2021c057152e010c02d82210446086c558405b80ae2a5c03980710a3a290c02d8b15057a190c27781b103d62c5c0ed84a280e701c45218057152e016c58a82bd0c8613bc3278043036200dc01889b91562088c0f586a7162e295c58c40719486015c54b805b162a0af432184ef008606c459182f5119a00c44dc81dd1562099c11181eb162d016e32080439486252c0138057152e06c401b8043162a115c15e826f0c922ac431680970cc201c41388a4e8087290c0138057152e06c401b84610e0e15b431788cd185a26ec590804106fa04ec58e8361013202e4591862900ea147455882190085015e02b8b23159208fc592805b119a012c0c68a4310ce2194589807312960fcc088825f137501ce28681c9089600dc013886904de10b414a86490c8e16442c684ad095e18b432d85eb012e090432c8073044d08fe02d88cd047e1c1c58a423f80b6233402b8b231592290c02581c9006e070432482e70d022c5c23f8cd90589016e02d823f00ae078a11fca4300ae2c8c564803705de2c5c3ea86470cb607243908221047d015e5218057162a11745dc82439376097c58940698c8e196c12140579592199c03488cd1486071c01b81c10c9218b433082f316360ba458b80570c2519864a58a430c0b1ac458c40698cce252c23a8ac9006e290c0ec8cb3175e012c52c82670cc22c5458b84570cda1814324868105ca01a42ff8991181a2c6c01984fb0a422c945f18ba106ca0a3c4da466d9592290c0e28b128ccf19b43338b1700ae11d41708a4316262e842b7807f042e097c44f89ba8ccf0ba4333466d919a19a60ec804b006201a2333cc291629198652c8c1100d9195620d8ba10add0b164dd82c5136a0b9c65e8b168c8b32cc58a442d8e7a0a54322842d19b50226044896c892b054424a82b88c6f080423b46358bfa16746288bb4825311cc32b40db81b604a22b4c45b0ad2129227ec45109f9140e16482cb086a140a02ac39b00a918ae0138cc10c090ade33b82b6827b116c2fe874d0279189e19c8b968c472b2c3128a2087bf28a41ef8ad08c3f1164657882e8c2711cc55f460786ce2522302c027031517fe008801500d117ee47883e68bef)) (q (ReplayFast.packedGroup 6 0x7444e3403f8e52020c013c073009a27640488707008a261c01489fb00e6012c4c581b7009a2764234803f089614244fe8047121a009c14a8213048e12cc2588221015d011e0228ba900e50116039804b009a276404880470e0e2e4c02284370192243415885e88193004c046867e80e701cc4ec8091006a11ea057c99917b2278a039c02913f6261c22589ab006e01cc057890d139e21a432186470d761afc064870701ca27f2064c0290e0e149a039c9ab04ce00dc0648987005227ec38680af139e19044fe8527192e01cc566833d13c60c443a186bd0d821aec3258b8b0fa502be0648987005227ec16180f3121a00c417883f30f1227ac08d81151356077401b884d147e189418f80af020503ce079808113d503ce06480f30e1a0b0c4c380290a1203dc4fe851f135600dc312836501f611fc20d884d147e081443d8339063e040c1e183d1190503ee01481dc81ef261c14a84b30962266465f89e281e7099c4d540c9805227ec0388986818f29744fb40af829614b2048c9cf00520b9c4fd4083809e078a040c2f305e2223c01489fa80e307244d54045805227ec1738c9d139d00a64c389ab005232cc4e7804513d6099c03840299966273c02289eb00521b14038c2e513b100a665989cf135607644c582bd0c8613bc3278037035e319403889fd009e00a4486821b1332088c0f586a713b2278c382847309760322014c07113fa013c22c81d918ca32cc4e789ab13160af4324862d00520242038c1d9062232cc4e789ab13160af432386bf0c921a5c3408037035e115c017804513d6143c5ef82e500e210ac26789d913c612bc67c897706f20e74040890d0c7619ac19b40818646052c0404045808a32cc4e74045818e06bc0ec89871356262c4e382bd0c8613bc04185a717a202bc4ec804508da07ac0bb85b3044209ac136899900020a6c12840af8106031c4c389ab03b2262c15e86430d7602bc026839114ae1b1423983f313c60c444868077170a0bfc4fe84ab0193116430f84e48107031c4c389ab03b2262c15e864309de06bc05783b7010627f422c8ce108ce11cc4ec804503d616cc110809181222662041c11b022a031c0308063130e26ac0ec898b057a1924340864309de271c0d780af01062434668826913ee006430389f3194603244ec87f70001020e26480af018e261c0ec898b13560af432183b714da046c08a86490d02193c0468be31572266404180f3075a0d0c632867f03f103ce1b280c7130e26ac0ec898b057a190c27789c7035e0b0c4bb83b913b215ac0bb8bfd04da0002063c0af094e0edc03640af8a12148428e8519135627f465989cf015e03cc0ec8baf0cd229642ff806d121a261c4e389cf006e0714312829506ca12ac25984b11332278c1148c83079e031c1b840f38a4214644d5851d13fa32cc4e780af13b2262c5ca846d008a00dc28481af092612644c389c7038201c432189e309de05dc2d9826d1332000429e8bfa815f14744fe89ab0a12099c52b898703b2278c038898a8127261c4c581c3008211ac010844b090a0cb404987d3048e190c27786bb032a1a7c057890d05ea273c01c8acd059619044f1836513fa29741be89f713e60bec1e380f3069502be4c580930d3e00840e187d30c8e1afc32186bb090a112c05789fd01ca0bd44e740e5959a0b544f140af8042262c0e180930fa6190c277804108d602bc4d585b304322662057c98b0126112c17a89cf1062003c01081c30fa6190c277846b0082091c1108c77015d03861298000815f26642d989aa812700dc4d540738c2e1dfa02ac4e30781013e02a821d009d015602780550bca05641c38be5080d01662bf835a80ab013c318845900aa0164049811280b3015402786310a2a146c02c84110a7a20f202ac04f00aa02bc0ff803700e623e448880df84ca251a057c055009e18c428a851b035e016429d84110a7a0db4312891280ab013c24e85150a3a146c02a85e5028e02b202ac04f0926116428a851d0a3601540ff803704ea01cc06f844119e612ec103811f173a19ec35d8265144e282c36883130816289202ac04f0c62127424984590a2a147428d81af00b214ec208853d0e72138417282f300aa0bf44bb897880ab1ce41f1857f030e02bc1d2876f0a9e12fc02a8296815f0ac408440598a3a146c2ca873880ab0704324862d08ae00a43bc877b0ec20a6431d404f809e005c009800f044e127424984590a2a147428d82cd00aa13640f7805901c2237c0578b89011206e2070c51b0a2a124c24e8227009e004c02a84d9002e003c0f780590a3a16542708459033a104429e830300ba0f042bf835b011f0ac41f3405988b206b407d81b107810156027800f08b2004c113849d0926147428d8055033a01642208cf3182a12ec67b83e716f21ce4371807b02a2055c04782b880b3145424988850a36089c24e82050485015622c849300b2013c00780170026089c28a851d11be01542d182a11109013e113849308b2145428e851b02a6013c02c80e1087e2214072830d01ee237c1208b8901da0a3425e40f7910a029428e819d0152160437140a98fb602a440c40e58a36116424980e1087e054c11f8885044e127428a851d04220ff40c9817102de0ca4306806a81c3013c0a9845909260164113849d0a3a146c60a8055033a0f9c0f486dd108d) (q (ReplayFast.packedGroup 6 0x25c0818be50a1213ec30c808d00e6312c068877480bf0acc04e8097054a065c02f87cf12561f24083810281a3025c04e819701a215d442240d197c2034442488610fea102431940d1812e02744e8844f065a13ec058c6190119018e0bf86fe807b326401b803d054a1ce201ec0970dba18444de809d032e00dc2fb89bd0ef21b743088063007a15343bd4063812e027436e8429056218442f885ed1846065c11a823118ca076c2bd80b110960d043a980630fd6057c350828307ce2caa01ec09d012e308c0cb803d11b60d1408c80ad195a050a01ec097013a066c0cc86dd085217c40c189bd03c6034461c811d04662dfc10b803d08ba127a068c09d012e1b7421482b10c22308c4de819701ba159c20388db068a2d7c3ba871307de1d5204bc0d10b1604245f2810f04fa0ac415282b303060b042f781130ec21dec04b828b01a615343a98c0f1866048421c85ff049d048660088ff0a2d044e46d8512812f04240878183058217bc13e82b3054a03442c587610ef6034c3a98c0f15f61e8c21c8096821f0424068858b006e01b408785d30ff5043e5f2809d021e0ac408981ed1245044e08981e5021e0cb40368be5021203442c582b30ba608da089c10f17ca248c04e410f80da2f9408480d10b16027415882a50566043c090884b0936144c467877b0a9a07545988c1d1659043e03682b3054a0ac45f2810901a2162c0f285d311b608da084c61917ca027416081690302307c0f2827d054a0acc10c8bb3065a1dd43bd871304921d82068c1090ef61de44de81090226027401b80d109f6125c2488be5025e051c08781450245043e3fd87b9160220644088285021d051e27d8bc10b7e152a0a2c779137a027427d8113092e12445f2812f00da06fc31e812118ca07c42df8b7b1426255c2b1412f865a237c09085bf075d03463bc810901a209f2089c7790212044a091cbe50562164a089c27d0226034615882a5137a1ddc3bd86fb0e261d8430181790b56048c06885310ede04bc6358c5f0ea6091420a412f87e20ec43ba411f876a33f2089c27d013a263c27d80730e910426159827c813b09f4159877b0206326430c80370226042408f87b905621e84083809d011a0cb431c82a50f8d041e15887a1093a15e4152822d020e1f1a08fc0370206044c084873905621c4c1ff8779093a15e4152822d020e1d82084c11304fa0ac408487290e260a2453b411397ca1dd2084c10319321bea083c54712a9040e3bb827d02061c4c15282b30ec21dec5f287750c72143c2694103856209f2077c4c901dd03fe15980a481fb13e463d84e681f700e429640f791ce0d1207ac1ff041a1b9a03cc4b500f103ce290851906a901e603c8c5c81cb2f941e1404588a2011206dc6170c4d00d601a8c46819303d406d40c7876a11f205bc43d01fd02be2638bee812f06bc0d9409383760a3a048c5d7081d016621e8058811b14ac0278528810706442fe408189f2237a039c21916b101c635b8071130e0dac541407186d20ddc4bf4055851a0152028c38318c101262308cfa8053304c0f04027804e00a44f54027804e3472023cbc509a900a600e8081139d007600e845d004e0b24014804713d60ecc46d40478052007422e82c9004e2d22014c029004e0d1446d89ea8053007422e82cd001a0b24014888f004e011c4fe804913b20bb44f583b107aa3382023c01d08ba0b3400682c9008e2764024c4731745011e4c38451003a11741668011001e0034614890d059200a4447802705da27ac31783a5084a109c1d889f7104e129c24f8a6d035e11d439e80451316190c4f184ef061a0f5c1858177063609ac083401d804e00744478035008e24340288c3d068a0cfc1d985a707e6331c2af8049057101464f58047121a19044fe805113c627ec285801d111e00d40138c5305d627640268ced06fa04bc4fb89f3078e214a028c9fb008e243400e888f006a314c17589d9009a17cc45c83a90b4d011e02889e313f6261c22580470ca626aa028c01d111e00d438389fd018e27ec4c3807113f601444f5850b003a223c4c38213006a1cf417582950c86192432389d9086212cc34c86970d7e01344cc842b0116006405b8073059e10d465d8cbd072627cc1a883e9069901ce218836506fa27cc187834f06220f9419b4051803a223c4c3808d004e1c1c4fe821300a2278c6298073068a0cfc18c801d111e327421b89fd13f600d401389ab0a1a206c10f800b01160df41d985bd0b4e1fac0fe4073803a1c444474051803a223c4c3870713fa011c39e86470d7e190c35d821313f6112c16a404580ee1cf402285c8808f0074447898713f606bc0db81a51315011625882130c560fac2ec403f88961a4c35d864b0d7a1f4c2458ba6803b26ac00e890d13f60bbc4ec864113fa143417b809313d62b9c4f184b10892261a00ec9fb006e007401f89e300ee025c31686490faa261a01fc9fb008e1212013c027111e26ac022890d007e27f42848987038e01a43a34045930e01144e7807313c630a401f802700a2223a039c027111e26ac0e38037007e1154010818b0c8e1afc4fe8509174d01464fd8527008f0bbc56689d8808b009c44789ab038e00dc01f84550042062c32386bf13fa14241798ba713d6278c17a82e913f62764239861319de014415c85e8807f26ac01f8027111e) (ReplayFast.packedGroup 6 0x2c3a005cb8f0016036c4ab80c8819700f46278a32814706bc0278091170230a44568003019614642908b6f0932124c05180e312dd0396482891f04ca259a071c04f1852126424981af0a12028c00e8305128e249c22880691a35028e0518b2711e9028e132825d0a12242c2e184fd04b612ac05188fa8007280c00183a50766013c06d8abd115a1a4404d81d317021274241803d0ef21dec3b686fb0ee2269c300810b01e1000e55e88ad0196038c5c082c3093a013c0018a8716d609944fa40e39852013c55e809901960cb445681d3180612742418c9907823214689850505620a9410740cb9406032c02880d191be01ea065c04f17fd0326202835d0e2612043ba40b5829e039a048c091093a013c02c80e3012200641ef40919932127441585a7016a146429081d9093a1cac12680c90cee075c18a80908193006401e8bf2816b076464c849d009e02d410f8be507822f4428c85210932124c19e8c6502721fa42fe839b0a660caa05acc990562331a051c53d0881020e1dc83990a7624c4041409199660764027850903fe00dc048802b129e1b9c12e80e90b6e00641828b9d0cf6097c35d8911144e28c45c284b1062209fc3628099144a324c172807a804b009451582551816287a048c1ff014501ee01e804f035e28a4048807b15a20f8401980b50b1207fc0828c0506b102d601e809100f62b441f081d906ca336402e814f0a49024601e804f15fa28a424c8493035e14246148bb9140624fc4d18365052a1cf421884ab096212cc321844115e62aa434c800b078a0d5c50a8af680f700f45148ad10372010c12f89a280b3186406e40439932010c39a849d01ca010c5c0849d09320764027849309060e1c1c681d310560e341c08387074a00f41b281af0a12016403d858f0cee2d3c2448165094101ee03580e901320c14179864d06b2098451880b504fe2b9c2588a2680b3253c311404397ca2e0424e849903b2013c249816107860f041b2838d03a607fc0d786190cee2d3c1528169148a2144021821f045604d45d081ad128601641f3803d0b1d010e443897b1742010a035c037099900c619e82d308050066068837f0b3e116c035807b0c7e00c40a88149056a1b9447f83f301920062035c09101a20e1403581ff06ca327c02781af06fe124c01e858f08b6032c62b80f50c7a036c33b82b307cd03d60688c9f0122013c01e81ff035e0d942c480e397fe034e5f288de81970244068838500d6013c10f8b3906fe124c2e28c6508f101ae5f2859f167201ac39580c799320f02035c45b0b3e03441c68091009e032c24983851672327c069806b0a6a156449884f5018e2f440eb874505521062035c45b01a202442cf838d009e032c64c80d3070a327c2b28b7101e627fc03580f5148d032e018807b19be31d433c86e5056a0fcc00c811501961592069c091009e06bc0688365193e253c01e86228123167c22d8ab701221592068c59f0ad22f940c680d10926167c22d860f126204f429b870d0cad034622d8110818b12742b340bd81c628a2054c04f0152178c05e40a98c1e02a205ec1af0b3e116c59f8c0709f213ec03a853915a62b545108a03017a2b2c099837506ce1892054c59f031d01ce069856680cb114c36a405384ee076a00bc2b300a6005c08f8be500ca1cac1e583c080cb047c13b80f70059014e2eb86dc802f047c2eb82a900a61b742f08539049e005c05285d70b9a019405480730dce291a039c1af0bc6318436687a50bc203e4052803d0bae173429c855b1156080c280884b00e502a637383bc80cb07d40fd8197098222ac24d40538bc6178415a82a918c214e41278015002e004406287a5014a047c2eb85cd0b821b740298bed03ea07ec2198327032e27fc2558437098201944258635005a2dbc467811d149625342ae82770ca2084c068405398c2014c3ed87b90152092a08fc2a9195903e629c82a9049e004407c40a5856a047c15680a4823f14e415a85c6823b348c53c4117958e28c412c89a8805b175c680402b805600b4511402b805e00ac4cf410983ba33a40f140df8ac2107c3c3407d859a06e2001c109023a037c001803d15c9000e084811d01be00f4258847319de132408f86bd0d821aec3258003024603a2001ca2308a211cc03e8ae3078e0bec180831100062eac4268117031501f651f8cf9152601f445e411f94461144284811f099e048e0ff81130149047e26480e919ce288a06fca65035e11745c38b81096211cc29084c90a1222b43488c030bce315c06f809b0132047a090c907124209944b5411f807a1a1c51640df807a047c02280df11f1047e01e8a2b0d1a28ca08ec109023a2e04456803d13422bd41328a26823b00f456f411382921252084c5210c260c5c009813107360422087c397077d018e03d810f00622dfc31f8be500c60cf2087c04d07e501f601081b5031501ee03d807d12d90426231830a820f084c3ea404788b2147451d833113b6011a044c4b9057d015e0278056810b02140444103825a2f940bf89650cae0b84191869c80c70c7c026806281bb2cfc04640d38c1e063a068c451179e062a04fca7d027625fa000c09f01a2009c12c800081a3096c4d6409d84a6097c4db89af05ce26c204bc11f114d01ce373836e807b00f413e405f8896155201ec03d00be0acc158809d054a)))) (q (q (ReplayFast.packedGroup 6 0x9c61e80071406297c18882c9086a0b2c00682e1072e011401d8b6f159a039401f89c880d3108406a814c807f084c5c2803f04ca27ba022ca8316ca2d744b388eb020e2b34321886316a9009e0228053004e00f45144027804e2e1c21a8cef00b213240344045804e2e1c21a8cef00b20e2c02984c9115a0114034c06b063e0c74089806502ca03ea032ccef02ea109c6464045807a07ca013c38b00a622b4056804507162dbc02c838306ca014c4568acd00d60c44034806500e6009c05c813b00ea01dc1638629012901d601e8af480e700f41b282d1089a01cc1f6406589920b444928065123601cc4934065807a251c264892505a201cc132806480e7170c29784b1078e0bec34786bb0d72188435286bd0aa60d3c1a483f507ee132c2b880bb02f60e52034cb6f0242132403485cf150a26044528a8914d602e429784b100ee2e143478621069a0e4c20d8c5d140901a603488ef16ae2da45c2868b020d01a6034816b0e7901a632186bb170a0172022c38307160df4456804513da2d8c1328a7c808b22b41be838b00a601140278acd14d22d5413289dc809f2794539826516b90116456805306fa0e2c02c804f01ca01a453988e5039e0112034c8ad06ca0df41c5838300b2013c07280770962132422280691506027c2e1806b06220bfc34786bb0d4a1af41fc8417068a1424265406b8bba0cf2034c03d008a073c461406592062b34480405d80ba274c1328acd13bd017653a8acd14d5014e029805900ba03bc46d4035806a0ea464e843519750176029832d00a1013e0278a7e80b311742398691006200341d38ca080a7001c5018c5305960034164843505c20e5c029803b115a016401e8b0280b30bdc153888a80a7228c17b8a7e809f27bc1328b64808722b45b08043071609944f4404385920b2c0038435001a330c5ad403784c20382018c4a50006127a017c2c117821872015c5d50bf90026004800309e5009601e899c80472f9464c8344803b069c0578100801717f44ab848c800706bc0278091000600740188023005e0094005849d007a00ac312836501be01d4039402b8046002c24c849d0055009601b825d013201ac373894f04be042c518891102760092017c03100a600bc021800b092606bc02c825904be017405280a9158600dc046405d80a6016412f82590046002c01880910932127407988ff02860bcc465405980a6008c0058031093212740d780650ace23fc1b2805900b901960188053005e010c011800b093a124c0d780a500ba00dc59f808d00e501764ce82531335014e24e800b0932008c01e802b944225cc12a802b143d010e02e8023001600c424c849d009e06bc029804280bb008c005849d009e01cc2b38b3f014a045a029c3650c4a00dc4d4825f15b1010e528898504aa2904015c01711fd008e00180910055002e00e804f001600dc0118099041228b4585897b0a7d008e249804f0932024400580230086148428c8053006e07fc39a828680a700dc182826504b609740298ac7042624e2029ccb900a61612021c00b009e00c4048807b00860bcc0354043801600dc03482868047002c01b81ff009e00740188003012212642498509112a28c4519802304fe12ac25884b30882289c50580bd17b213ec04585210a7616e4184400b8a12013c04880310016010c01e8895146228cc0118bcb0cfa0192021c00b003a00f4516400b806206bc3128003003a002c01e86ce8017002c0d780310382191c35f86490d02000c048849d0a12010c02e80930c4a2f2c303803d06ca160c0878b0681270074049803d1615024e28481af0062070432386bf001618942a8842a8017013c00e800b007a2c22005c1af006207043248681005e0194049804f0062007424c849d092606bc5878027167e010c02e862506ca0d9c1e18b670c2e002a049c1af00620074001804f021a1892046c5090b8214d425584fc81070ad407f4031807a00c40018a2304be2b2a005c0c3001501a6021805d0ae500c60018091007a267c015c043037100760018091009e06bc284801d070e0e141af802b006202344cf888901060084034818a811b00ac001801d070a00c401e833a806300741b281af0056013c1c380310c4a020e0ff815b04b900c6015801d070a0d9402781af0062016601b8624806300c43248681005e09945ef8b0e8063070413281ff02b60c12015c0310842013c001801d070a0dec1c38365093a00f40158a23146225cc5198a2b17be19ec34c83350726031a018c49d00b2000c0488511009e2ffc249804f003a034406d8caa803b007421080030c2e00c4062804f093a037421180db0122124c2888bf105b60e5c61f800d075a02fc14b876e80630ad407f8003003a108424e861701ba013c06d83fb056a12640468c071766108c04884930a222fc416d8c3f016e004c555813f0191007600e833d01a10076049849d07721264027849309f2007429080830bfa08041cd803105a61a6a049c4990926255c3a68400803b13e41dc83c318aa1d5c5cb82d90c1e101c2008103072e0f24076400b81260a3c5cc89b307322702001cb810932013c24981af1852300c55e88ad03a6000c051800b007a1dec58385c31609002e065800b18ae00742d880e30b861dea071ca6f04ca2782065c21f01931b9c39c401d803a0c1409d80cb007a) (ReplayFast.packedGroup 6 0x169c0cf8037000200f404e80aa8077004c01a84bb09da117c01286c9010a0c3418d8683006a1474084801303ba012c19c851f0002326401d81ad02560d4a01dc01300020e8460f829b00d100de01a80070a3a000401e871a80530494030804e804b000401a851d000e00f401d4019850e00dc0608018802718f401a40018026213400081b90d8a0774006401389f2004c00680b109f2004c28f8043004a106c1cd800d0006008c5e885a703ce2e8432a8053107d0096009800d0006009428f86dd0051010e2fe839b0091009627c801301620032009c04109f2015c22c851b0026009425c80a700862dec00381b880af0504394405383ba08642b74051850e2ab401b404d80aa334a024c04d08ed00ee006865e80670204621402d8e42009a012c473004900262cf8009047a11c4237802c804f000c07e4019849a09dc0f3400d801a01b408c811b169e0b0430d834511b602b2006c00d006606f4394400d8096117c036801900922ce400685990b3a009c04b4019887a00640d5400d80da117c2f085670752106c1d9829117b62ce4028800d007604dc304400d801a23c4206403b80b600ec01a405180da17842b383b3068a03dc28f8126803310fc29c8086801f12ec00784ed061a00640dc82c906fa0e0c5dc8389000221dc02881cd00a62fe45df827307b9014e27c80550782085428f896280a313e402b851d0bea16d41948963112230e41e040198976003c186870700a2015c001851b003201b428e8cf10bea16d457683d312ae0f3444881850251014664c8c12801f003c042807c809f05b4641404997ce06a2015c56d115a006e01e8286800f118416688ad000e026c0158c99003500ae3838041000f001c23082cd05921c1c456809b00220d141d981e30035001e01e802b08c2001c1644047807a0cf446f802a808b0d140154043854609e201bcbf3006e095c51940418006078a01fc615082a22ac14e813480770cb446d80ed11bd00e61968006806b00f401540338032072a018c45b006100ae019803515fe0e34015403594520984568403387be2b445148035134600cc2cf845b0952094c562403380720e3c5704015823200cc0338119002a00cc05a4039805600e408c8c13009631a201cc2c30cc900d6066802b87c22b42013c5cb0055009622c80308043165c0758024803f2f9c119401b90861ca2009c4d1166e00c2008c01100261484160816717ca3264001845d0062299423882ba8023004c29082c102d22f9419e851900221174166800f03ee0114005832a80271174164801307620d12005c5a10b36002a009c45d193a1f2a008c01114e2147400980890e81004e0088a71008e136c2388cd280231174164851d087a2b5c2bb832f17360ec407b4007800e00441c1837d000213e443b832902de004c1698bbf001a05bc1ee85f502e600044488c990575004e000801109f20ca40768545087610dc261801309a200c2009c011000203b427c805b0a4d004602888da801b149c11c83d907ba05bc36c801a800f014446f4001800230f401a8027008a00043208007001a296c29388db008500360298001170e10d42218641007201142b68027115a2b34031806b063e0c740328cdf03fe085c0f18333001a14bc0088a8b130a22a45378a1b141202e400f8078802322b40138045000219042b6806300722e1c21a806b063e0c740328cdf03fe085c0f18333001a1ad43708265004227e44d4899700822622006c6b511e62a3c5b68b0f15822a8c0108040800f17740008b87086a30f41d282e10166004c677803905720282000c8ad004e00ec0008383000e30b42b6804e80030114013803f08c230b438382cd001a012402c89cd045e0004008861909d62d4c17083a503c60ac41528542802306bc39086c6800300fc61687070092011400083a908361b1c1124001807e1184166800d115a15b4383804900b2017c022806f09f214ac196882d0a12273402980110002106c170847707821b1c233858b034616b426285bb0a5e01742238263091d000602c800080df011403589d70a5500061cd8b7909da017c16b84f9113a14f428381e300022e840b14049807e1184166800d009201662ed85d108ee0be41cd8cd3050213e415984e8809300fc23082cd001a1c1c022803b004e012402c805f00de106c16e82e3037a077c4168acd00e216f41ed854280e3055415583e680df00fc23082cd001a016402f8049008a15b4456806f087a0b5c03589ca80df0b7c44e84f90a7a01a601e80d680bf2d4c1d584e480b3012401f8461059a0034616803b0c3228e45a98c5705c20e940474049807e1184166800d185a15b401d806f009213ac442868307b2301c17082df07360e942fe83e70a3e05744a240418082088c02f404989761184166800f06160c84006806f0092176c31b4053807a00ec4568b0700a600f42b6803b04ca2692029c03d007628aa01fc56d007d013e5b38a8104ca27c2022c059140500fe01388ad007a107201dc39706fa140a013c03d004e01fc4568286804f22b40298027187a001c5018a5f06220b2421a82cb001a0b841cb8045073633bc0078437088600ec264803f123e29cc566831f063a29a40348071013e29f438985c31706213c0ff820b055e07ea01fc8ad00a6009c00382c9086a0b2c00682e1072e00ec02788ad00a6)) (q (ReplayFast.packedGroup 4 0x6a004c01308ea18642be88ab082a125c2df8541003e005a000cbe5006a0cb446d800111bd001e01e8be5004a00a45f2802d008e13e4003802100da00240dc817312be00441944021993200b2003c02d17ca011c27c8619000e00bc64c8167004209dc2fe80cf056d00865d08020805b00f45f28024804310541e0400f801e2f9401e80251932011c1e084f9007d003e5f2858717421cac060803d004a186400780f703cd003e30c800d008e00b4007401d805606e200ccbe5008d005e23a801c800300045ff40098e561efc1e0400785660ad4003860f0002326416085e3002e059c00481a1191e006427b84f51212062413d81d7004100660008b3d0106068437382a90c15001e0008019034213e43b48bb11926001a00ccc990c1e000401e8be500662ec44df85af0ea20f0400c872b00a100ce01e8c5b050d009646d8044800700040368003004900a6000802597ca152200acbe5008e13e400180138002198a007c001006a148c46f400d800227fa003c5270003003c1968001000e004c001800d0372009c0694013801e0cb45f28032801f32640098035001e135c26e833909f20132007c013006a147c27c8001001e2f24195400f804a010401a851d0a3e004c19c8007002a12ec18d8025007600a4042830d09f2137c02a8bbb001e) (q (ReplayFast.packedGroup 2 0x362002c0030052001c00c8015000a0c5c0068720800b00a400c8027002211d400184f9002a00245f78837000a125c0058023090d002e01e84f080130054000400580160012003c1b9002200d401c8a02800700545ca400197ca00041a280f7000e004c0158c99000606e423a8b4f02d20a940048031001e) (ReplayFast.packedGroup 0 0xb4001801d17ca011c00280150002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19667 : (runProg 6 (evenMask 217) (s19667,get4 s19667 0) p19667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h26 h38 h72 h82 h88 h90 h92 h94 h96 h100 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4013 u8 8) u38 38) u72 72) u102 102)
  have u81 := (R (R (R (R Z4014 u8 8) u38 38) u72 72) u102 102)
  have u33 := (R (R (R (R Z4015 u8 8) u38 38) u72 72) u102 102)
  have u97 := (R (R (R (R Z4016 u8 8) u38 38) u72 72) u102 102)
  have u36 := (R (R (R (R (R Z4859 u8 8) u38 38) u72 72) u100 100) u102 102)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s19667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5240,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1077,(R (R Z7176 u82 82) u92 92),Z1077,Z1077⟩,(R Z2395 u102 102),(R u63 Z3265 63)⟩,⟨⟨(R u65 Z227 65),(R Z6731 u82 82),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1397 26),(R Z7281 u82 82),(R u26 Z1397 26),(R u26 Z1397 26)⟩,Z2645,Z3639⟩,⟨⟨(R u79 Z555 79),Z6893,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z7553 u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u127 Z2849 127),(R (R Z4747 u8 8) u72 72)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z7049 u82 82),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,(R u108 Z2166 108),(R u127 Z3057 127),(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5408,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R (R (R Z7203 u82 82) u88 88) u92 92),Z1129,Z1129⟩,(R u108 Z2491 108),Z3324⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z6757 u82 82),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u94 Z1482 94),Z7395,(R u94 Z1482 94),(R u94 Z1482 94)⟩,Z2695,Z3716⟩,⟨⟨(R u15 Z619 15),(R Z6913 u82 82),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z2015,Z7629,Z2015,Z2015⟩,Z2902,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z960,(R Z7087 u88 88),Z960,Z960⟩,Z2229,(R u108 Z3114 108),(R (R Z4912 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5505,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1205 u8 8),(R Z7225 u82 82),(R Z1205 u8 8),(R Z1205 u8 8)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3463⟩,⟨⟨(R u65 Z440 65),(R Z6799 u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),Z7488,(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96)⟩,(R u113 Z2739 113),Z3817⟩,⟨⟨(R Z695 u30 30),(R Z6955 u88 88),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z2080 u72 72) u102 102),Z7755,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,(R u113 Z2956 113),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z979,(R Z7111 u92 92),Z979,Z979⟩,(R u108 (R Z2293 u100 100) 108),Z3177,(R (R Z4982 u38 38) u102 102)⟩⟩,⟨⟨⟨Z175,(R (R Z5816 u38 38) u102 102),Z175,Z175⟩,⟨(R u26 Z1303 26),(R Z7258 u82 82),(R u26 Z1303 26),(R u26 Z1303 26)⟩,(R u113 Z2573 113),Z3566⟩,⟨⟨Z496,Z6853,Z496,Z496⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z7524 u88 88),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2794,Z3878⟩,⟨⟨(R u15 Z737 15),Z7007,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2134 u97 97),Z7832,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3008,(R (R (R (R Z4840 u8 8) u38 38) u72 72) u102 102)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),Z7150,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,Z2347,(R u94 Z3221 94),Z5084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5249 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1083,(R Z7186 u82 82),Z1083,Z1083⟩,(R u63 (R u15 Z2411 15) 63),(R u63 Z3270 63)⟩,⟨⟨(R u65 Z238 65),Z6738,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1408 26),(R Z7289 u82 82),(R u26 Z1408 26),(R u26 Z1408 26)⟩,(R u36 Z2664 36),Z3658⟩,⟨⟨Z565,Z6898,Z565,Z565⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7562 u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,Z2859,(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R u26 Z875 26),Z7066,(R u26 Z875 26),(R u26 Z875 26)⟩,(R u108 Z2176 108),Z3068,(R (R Z4892 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5440,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,(R (R Z7208 u82 82) u88 88),Z1167,Z1167⟩,Z2504,Z3372⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z6762 u82 82),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z7404 u88 88),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,(R Z2699 u100 100),Z3758⟩,⟨⟨(R u79 Z645 79),(R Z6932 u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2028,(R Z7666 u92 92),Z2028,Z2028⟩,(R Z2909 u88 88),(R (R (R (R Z4775 u8 8) u38 38) u72 72) u102 102)⟩,⟨⟨(R Z966 u81 81),(R Z7093 u88 88),(R Z966 u81 81),(R Z966 u81 81)⟩,(R u108 Z2272 108),(R u63 Z3127 63),Z4921⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5678 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1274,(R (R Z7230 u82 82) u92 92),Z1274,Z1274⟩,(R u49 Z2544 49),Z3495⟩,⟨⟨(R u65 Z452 65),(R Z6805 u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z7500 u88 88),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,Z2753,Z3830⟩,⟨⟨(R u94 Z705 94),Z6969,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z2104 u33 33),Z7766,(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R u26 Z2972 26),(R (R Z4809 u8 8) u72 72)⟩,⟨⟨Z983,Z7131,Z983,Z983⟩,Z2326,(R Z3203 u30 30),(R (R Z5025 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z6712,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R (R u26 Z1314 26) u30 30),(R Z7266 u82 82),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,(R u49 Z2597 49),Z3578⟩,⟨⟨Z507,Z6867,Z507,Z507⟩,⟨(R u36 Z1822 36),(R Z7529 u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z2802 u102 102),Z3883⟩,⟨⟨(R u79 Z744 79),Z7032,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2142,Z7850,Z2142,Z2142⟩,(R Z3015 u90 90),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R Z1046 u17 17),Z7156,(R Z1046 u17 17),(R Z1046 u17 17)⟩,Z2354,(R u63 Z3237 63),Z5098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5343 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1092,(R Z7192 u82 82),Z1092,Z1092⟩,(R u127 (R u79 Z2443 79) 127),(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z264,(R Z6748 u82 82),Z264,Z264⟩,⟨Z1447,(R (R Z7308 u88 88) u92 92),Z1447,Z1447⟩,Z2678,Z3668⟩,⟨⟨Z593,(R (R Z6903 u82 82) u88 88),Z593,Z593⟩,⟨Z1977,(R Z7571 u92 92),Z1977,Z1977⟩,Z2878,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z926,(R Z7070 u92 92),Z926,Z926⟩,Z2187,Z3089,(R (R Z4898 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5476 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z7213 u82 82) u88 88),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u49 Z2518 49),Z3420⟩,⟨⟨(R u79 Z343 79),Z6769,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z7422,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,(R u49 Z2706 49),Z3763⟩,⟨⟨(R u79 Z659 79),Z6939,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z2036 36),(R Z7672 u92 92),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u49 Z2932 49),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z971,Z7098,Z971,Z971⟩,(R u108 Z2280 108),(R u127 Z3152 127),Z4933⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5807 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1287 u81 81),(R (R Z7236 u82 82) u92 92),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u49 Z2548 49),Z3524⟩,⟨⟨(R u26 Z471 26),(R Z6825 u92 92),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1765,(R (R Z7505 u88 88) u92 92),Z1765,Z1765⟩,(R Z2777 u38 38),Z3859⟩,⟨⟨(R u94 Z711 94),(R Z6981 u92 92),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z2109 u33 33),Z7794,(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u26 Z2984 26),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z987,Z7137,Z987,Z987⟩,Z2331,(R u94 Z3212 94),Z5047⟩⟩,⟨⟨⟨Z194,(R Z6717 u88 88),Z194,Z194⟩,⟨Z1364,(R Z7271 u82 82),Z1364,Z1364⟩,(R u113 Z2622 113),Z3593⟩,⟨⟨(R u15 Z519 15),Z6881,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u36 Z1830 36),(R Z7538 u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2806,(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R u79 Z750 79),(R Z7038 u82 82),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2146,(R u63 Z3024 63),(R (R (R (R Z4870 u8 8) u38 38) u72 72) u102 102)⟩,⟨⟨Z1053,Z7161,Z1053,Z1053⟩,Z2364,(R u127 Z3250 127),(R (R Z5161 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5386 u38 38) u102 102),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u94 Z1111 94),(R Z7199 u82 82),(R u94 Z1111 94),(R u94 Z1111 94)⟩,(R Z2475 u44 44),(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z6752 u82 82) u92 92),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1471 u30 30),(R Z7336 u92 92),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2686,Z3697⟩,⟨⟨(R u108 Z606 108),(R Z6908 u82 82),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z2006,Z7611,Z2006,Z2006⟩,Z2891,(R (R Z4763 u8 8) u72 72)⟩,⟨⟨Z949,Z7081,Z949,Z949⟩,(R u108 Z2218 108),(R u108 Z3100 108),(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5490,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1186,(R Z7218 u82 82),Z1186,Z1186⟩,(R u113 Z2527 113),Z3452⟩,⟨⟨(R u1 Z415 1),Z6791,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7459,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2731 113),Z3773⟩,⟨⟨Z680,(R Z6946 u88 88),Z680,Z680⟩,⟨Z2064,Z7734,Z2064,Z2064⟩,(R u113 Z2947 113),(R (R (R (R Z4790 u8 8) u38 38) u72 72) u102 102)⟩,⟨⟨Z975,Z7105,Z975,Z975⟩,(R u108 (R Z2289 u100 100) 108),(R u127 Z3164 127),(R (R Z4943 u38 38) u102 102)⟩⟩,⟨⟨⟨Z139,(R (R Z5812 u38 38) u102 102),Z139,Z139⟩,⟨(R u26 Z1296 26),(R Z7251 u82 82),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u113 Z2568 113),Z3540⟩,⟨⟨Z481,Z6841,Z481,Z481⟩,⟨Z1809,(R (R Z7510 u88 88) u92 92),Z1809,Z1809⟩,Z2783,Z3866⟩,⟨⟨(R u94 Z716 94),Z6998,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2116,Z7817,Z2116,Z2116⟩,Z2997,(R (R Z4834 u8 8) u72 72)⟩,⟨⟨Z1006,Z7144,Z1006,Z1006⟩,Z2342,Z3217,(R (R Z5064 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6724,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z7276 u82 82),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,(R u113 Z2633 113),Z3620⟩,⟨⟨(R u79 Z544 79),(R Z6887 u88 88),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z7548 u88 88),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,(R u127 Z2840 127),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨(R u15 Z759 15),(R Z7044 u82 82),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2156,(R u127 Z3049 127),(R (R (R (R Z4874 u8 8) u38 38) u72 72) u102 102)⟩,⟨⟨(R Z1072 u81 81),Z7170,(R Z1072 u81 81),(R Z1072 u81 81)⟩,(R Z2374 u38 38),(R u127 Z3257 127),Z5195⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5243,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1079,(R Z7178 u82 82),Z1079,Z1079⟩,(R Z2396 u102 102),(R u63 Z3266 63)⟩,⟨⟨(R u65 Z232 65),Z6733,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1398 26),(R Z7282 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,Z2647,Z3641⟩,⟨⟨(R u79 Z556 79),Z6894,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1897 u33 33),(R Z7554 u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u127 Z2850 127),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z7050 u82 82),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,(R u108 Z2173 108),(R u127 Z3061 127),(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5411,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1130,(R (R Z7205 u82 82) u88 88),Z1130,Z1130⟩,(R u108 Z2493 108),Z3325⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z6758 u82 82),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1490,Z7397,Z1490,Z1490⟩,(R Z2696 u100 100),Z3719⟩,⟨⟨(R u15 Z621 15),(R Z6914 u82 82),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2016,Z7631,Z2016,Z2016⟩,Z2906,(R (R Z4768 u8 8) u72 72)⟩,⟨⟨Z961,(R Z7088 u88 88),Z961,Z961⟩,Z2241,(R Z3119 u92 92),Z4916⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5507,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1208 u8 8) u32 32),(R Z7226 u82 82),(R (R Z1208 u8 8) u32 32),(R (R Z1208 u8 8) u32 32)⟩,Z2541,Z3488⟩,⟨⟨(R u65 Z441 65),(R Z6800 u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1712,(R (R Z7489 u88 88) u92 92),Z1712,Z1712⟩,(R u113 Z2743 113),Z3823⟩,⟨⟨Z702,(R Z6956 u88 88),Z702,Z702⟩,⟨(R (R Z2081 u72 72) u100 100),Z7758,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,(R u113 Z2958 113),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z980,(R Z7114 u92 92),Z980,Z980⟩,(R u108 (R Z2294 u100 100) 108),Z3194,Z4988⟩⟩,⟨⟨⟨Z181,Z6140,Z181,Z181⟩,⟨(R u26 Z1304 26),(R Z7262 u82 82),(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R u113 Z2575 113),Z3572⟩,⟨⟨Z500,Z6854,Z500,Z500⟩,⟨(R Z1817 u97 97),(R Z7525 u88 88),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2797,Z3879⟩,⟨⟨(R u15 Z741 15),Z7019,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2135 u97 97),Z7839,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3012,(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z7151,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,Z2348,(R u94 Z3222 94),Z5087⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5281 u38 38) u102 102),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1086,(R (R Z7188 u82 82) u88 88),Z1086,Z1086⟩,(R u63 (R u15 Z2420 15) 63),(R u63 Z3272 63)⟩,⟨⟨(R u65 Z239 65),Z6742,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1409 26),(R Z7290 u82 82),(R u26 Z1409 26),(R u26 Z1409 26)⟩,(R u36 Z2666 36),Z3661⟩,⟨⟨Z579,Z6899,Z579,Z579⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z7563 u88 88),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,Z2871,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R Z887 u17 17),Z7067,(R Z887 u17 17),(R Z887 u17 17)⟩,(R u108 Z2177 108),Z3071,(R (R Z4894 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5450,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1168,(R (R Z7209 u82 82) u88 88),Z1168,Z1168⟩,(R u49 Z2510 49),Z3375⟩,⟨⟨(R u15 Z320 15),(R Z6763 u82 82),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 Z1534 94),(R Z7407 u88 88),(R u94 Z1534 94),(R u94 Z1534 94)⟩,Z2700,Z3759⟩,⟨⟨(R u79 Z646 79),(R Z6934 u92 92),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2029,(R Z7669 u92 92),Z2029,Z2029⟩,(R Z2910 u88 88),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨(R Z967 u81 81),(R Z7094 u88 88),(R Z967 u81 81),(R Z967 u81 81)⟩,(R u108 Z2274 108),(R u63 Z3128 63),Z4924⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5792 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z7231 u82 82) u92 92),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u49 Z2545 49),Z3496⟩,⟨⟨Z455,(R Z6806 u92 92),Z455,Z455⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R Z7502 u88 88) u92 92),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,(R Z2774 u38 38),Z3847⟩,⟨⟨Z706,Z6970,Z706,Z706⟩,⟨(R Z2105 u33 33),Z7767,(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z2977,(R (R Z4810 u8 8) u72 72)⟩,⟨⟨Z984,Z7133,Z984,Z984⟩,Z2327,Z3208,(R (R Z5026 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z6713,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1341,(R Z7268 u82 82),Z1341,Z1341⟩,(R u49 Z2598 49),Z3579⟩,⟨⟨(R Z508 u90 90),Z6873,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u36 Z1824 36),(R Z7530 u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R Z2803 u102 102),Z3884⟩,⟨⟨(R u79 Z746 79),Z7033,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2143,Z7851,Z2143,Z2143⟩,(R Z3016 u90 90),(R (R Z4848 u8 8) u72 72)⟩,⟨⟨(R Z1048 u17 17),Z7157,(R Z1048 u17 17),(R Z1048 u17 17)⟩,Z2358,(R u63 Z3247 63),Z5099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5350,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,(R Z7193 u82 82),Z1095,Z1095⟩,(R u127 (R u79 Z2446 79) 127),(R u127 Z3295 127)⟩,⟨⟨(R Z268 u8 8),(R Z6749 u82 82),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1468 u30 30),(R Z7310 u88 88),(R Z1468 u30 30),(R Z1468 u30 30)⟩,Z2680,Z3670⟩,⟨⟨(R u108 Z595 108),(R Z6904 u82 82),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1978,(R Z7577 u92 92),Z1978,Z1978⟩,Z2880,(R (R (R (R Z4759 u8 8) u38 38) u72 72) u102 102)⟩,⟨⟨(R Z940 u17 17),Z7072,(R Z940 u17 17),(R Z940 u17 17)⟩,Z2189,Z3093,(R (R Z4899 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5477 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z7214 u82 82) u88 88),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3432⟩,⟨⟨(R u79 Z344 79),Z6775,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z7432 u92 92),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,(R u49 Z2707 49),Z3764⟩,⟨⟨(R u79 Z660 79),Z6943,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2038,(R Z7682 u92 92),Z2038,Z2038⟩,(R u113 Z2940 113),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨Z972,Z7100,Z972,Z972⟩,(R u108 Z2281 108),(R u127 Z3153 127),Z4935⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5808 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1290 26),(R (R Z7237 u82 82) u92 92),(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R u49 Z2549 49),Z3525⟩,⟨⟨Z472,(R Z6826 u92 92),Z472,Z472⟩,⟨(R u36 Z1770 36),(R (R Z7506 u88 88) u92 92),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R Z2778 u38 38),Z3860⟩,⟨⟨Z712,Z6992,Z712,Z712⟩,⟨Z2110,Z7796,Z2110,Z2110⟩,Z2986,(R (R (R (R Z4829 u8 8) u38 38) u72 72) u102 102)⟩,⟨⟨Z988,Z7138,Z988,Z988⟩,Z2338,(R u94 Z3213 94),Z5050⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6718,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1366,(R Z7272 u82 82),Z1366,Z1366⟩,(R u113 Z2623 113),Z3595⟩,⟨⟨(R u15 Z531 15),Z6883,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u36 Z1831 36),(R Z7539 u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u63 Z2826 63),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨(R u79 Z751 79),(R (R Z7039 u82 82) u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2153,(R u63 Z3025 63),(R (R (R (R Z4871 u8 8) u38 38) u72 72) u102 102)⟩,⟨⟨Z1063,Z7162,Z1063,Z1063⟩,Z2367,(R u127 Z3251 127),(R (R Z5162 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5387 u38 38) u102 102),Z35,Z35⟩,⟨Z1112,(R Z7200 u82 82),Z1112,Z1112⟩,(R Z2477 u44 44),(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R Z272 u38 38),(R Z6754 u82 82),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u94 Z1478 94),(R Z7340 u92 92),(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2688,Z3701⟩,⟨⟨(R u108 Z609 108),(R Z6909 u82 82),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z2007,Z7617,Z2007,Z2007⟩,Z2896,(R (R Z4764 u8 8) u72 72)⟩,⟨⟨Z950,(R Z7082 u88 88),Z950,Z950⟩,(R u108 Z2223 108),(R u108 Z3105 108),(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5493,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1189,(R Z7219 u82 82),Z1189,Z1189⟩,(R u113 Z2530 113),Z3454⟩,⟨⟨(R u1 Z421 1),(R (R Z6794 u88 88) u92 92),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7460,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2732 113),Z3794⟩,⟨⟨Z689,(R (R Z6947 u88 88) u92 92),Z689,Z689⟩,⟨(R (R Z2077 u100 100) u102 102),Z7738,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u113 Z2952 113),(R (R Z4795 u8 8) u72 72)⟩,⟨⟨Z976,Z7106,Z976,Z976⟩,(R u108 (R Z2290 u100 100) 108),(R u127 Z3165 127),Z4945⟩⟩,⟨⟨⟨Z141,(R (R Z5813 u38 38) u102 102),Z141,Z141⟩,⟨(R u26 Z1297 26),(R Z7254 u82 82),(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u113 Z2569 113),Z3547⟩,⟨⟨Z486,Z6845,Z486,Z486⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z7511 u88 88) u92 92),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,Z2788,Z3873⟩,⟨⟨(R u94 Z717 94),Z6999,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2121,Z7821,Z2121,Z2121⟩,Z3002,(R (R Z4835 u8 8) u72 72)⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z7145,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,Z2343,(R u94 Z3218 94),(R (R Z5079 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6728,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z7277 u82 82),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,(R u113 Z2634 113),Z3632⟩,⟨⟨(R u79 Z545 79),Z6888,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z7549 u88 88),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R u127 Z2841 127),(R (R (R (R Z4742 u8 8) u38 38) u72 72) u102 102)⟩,⟨⟨(R u15 Z762 15),(R Z7045 u82 82),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u108 Z2163 108),(R u127 Z3050 127),(R (R (R (R Z4875 u8 8) u38 38) u72 72) u102 102)⟩,⟨⟨(R Z1074 u81 81),Z7171,(R Z1074 u81 81),(R Z1074 u81 81)⟩,Z2377,(R u127 Z3260 127),(R (R Z5199 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5245,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1080,(R Z7184 u82 82),Z1080,Z1080⟩,(R Z2398 u102 102),(R u63 Z3267 63)⟩,⟨⟨(R u65 Z233 65),Z6735,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1402,(R Z7287 u82 82),Z1402,Z1402⟩,(R u36 Z2653 36),Z3652⟩,⟨⟨(R u79 Z557 79),Z6895,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1911,(R Z7555 u88 88),Z1911,Z1911⟩,(R u127 Z2852 127),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R u79 Z791 79),(R Z7051 u82 82),(R u79 Z791 79),(R u79 Z791 79)⟩,(R u108 Z2174 108),(R u127 Z3062 127),(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5414,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1135,(R (R Z7206 u82 82) u88 88),Z1135,Z1135⟩,(R u108 Z2497 108),Z3326⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z6760 u82 82),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R (R Z7399 u88 88) u92 92),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,(R Z2697 u100 100),Z3746⟩,⟨⟨(R u15 Z622 15),(R Z6915 u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2024,Z7632,Z2024,Z2024⟩,(R Z2907 u88 88),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R Z964 u81 81),(R Z7089 u88 88),(R Z964 u81 81),(R Z964 u81 81)⟩,(R u108 Z2269 108),Z3124,Z4917⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5623 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1235,(R (R Z7228 u82 82) u92 92),Z1235,Z1235⟩,(R u49 Z2542 49),Z3489⟩,⟨⟨(R u65 Z449 65),(R Z6803 u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z7494 u88 88),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R u113 Z2744 113),Z3828⟩,⟨⟨(R u94 Z703 94),(R Z6957 u88 88),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z7764,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,Z2961,(R (R (R (R Z4804 u8 8) u38 38) u72 72) u102 102)⟩,⟨⟨Z981,(R Z7115 u92 92),Z981,Z981⟩,Z2295,(R Z3200 u30 30),Z4989⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6445,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u26 Z1308 26),(R Z7263 u82 82),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R Z2593 u82 82),Z3574⟩,⟨⟨Z503,Z6863,Z503,Z503⟩,⟨(R u36 Z1819 36),(R Z7527 u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2800 u102 102),Z3881⟩,⟨⟨(R u79 Z742 79),Z7020,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2136,Z7841,Z2136,Z2136⟩,(R Z3013 u90 90),(R (R Z4845 u8 8) u72 72)⟩,⟨⟨Z1023,Z7152,Z1023,Z1023⟩,Z2351,(R u94 Z3223 94),(R (R Z5093 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5283 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1088,(R Z7189 u82 82),Z1088,Z1088⟩,(R u63 (R u15 Z2421 15) 63),(R u127 Z3291 127)⟩,⟨⟨Z247,Z6746,Z247,Z247⟩,⟨(R u26 Z1410 26),(R Z7291 u82 82),(R u26 Z1410 26),(R u26 Z1410 26)⟩,(R u36 Z2667 36),Z3665⟩,⟨⟨(R Z588 u44 44),Z6900,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z7564 u88 88),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,Z2872,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z917,(R Z7068 u88 88),Z917,Z917⟩,(R u108 Z2178 108),Z3080,(R (R Z4895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5451,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1171,(R (R Z7211 u82 82) u88 88),Z1171,Z1171⟩,(R u49 Z2514 49),Z3378⟩,⟨⟨(R u79 Z340 79),(R Z6765 u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1535 94),(R Z7409 u88 88),(R u94 Z1535 94),(R u94 Z1535 94)⟩,(R u49 Z2701 49),Z3760⟩,⟨⟨(R u79 Z648 79),Z6936,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2030,(R Z7670 u92 92),Z2030,Z2030⟩,(R Z2911 u88 88),(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R Z969 u81 81),(R Z7095 u92 92),(R Z969 u81 81),(R Z969 u81 81)⟩,(R u108 Z2275 108),(R u63 Z3140 63),Z4925⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5800 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z7234 u82 82) u92 92),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u49 Z2546 49),Z3498⟩,⟨⟨Z459,Z6817,Z459,Z459⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R Z7503 u88 88) u92 92),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,Z2775,Z3854⟩,⟨⟨(R u94 Z707 94),(R Z6975 u92 92),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z2107 u33 33),Z7768,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u26 Z2978 26),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z985,Z7135,Z985,Z985⟩,Z2329,(R u94 Z3210 94),(R (R Z5027 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R Z6714 u82 82),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1343,(R Z7269 u82 82),Z1343,Z1343⟩,(R u49 Z2610 49),Z3589⟩,⟨⟨(R Z511 u90 90),Z6878,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u36 Z1825 36),(R Z7532 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R Z2804 u102 102),Z3886⟩,⟨⟨(R u79 Z747 79),Z7034,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2144,Z7852,Z2144,Z2144⟩,(R Z3017 u90 90),(R (R (R (R Z4868 u8 8) u38 38) u72 72) u102 102)⟩,⟨⟨Z1051,Z7159,Z1051,Z1051⟩,Z2360,(R u127 Z3248 127),Z5101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5354 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1101 u30 30),(R Z7195 u82 82),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u127 (R u79 Z2447 79) 127),(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z6750 u82 82) u88 88),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1469 u30 30),(R Z7317 u88 88),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2682,Z3683⟩,⟨⟨(R u108 Z600 108),(R (R Z6905 u82 82) u92 92),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z2002,Z7596,Z2002,Z2002⟩,Z2886,(R (R Z4760 u8 8) u72 72)⟩,⟨⟨(R Z941 u17 17),Z7079,(R Z941 u17 17),(R Z941 u17 17)⟩,(R Z2214 u44 44),(R Z3094 u44 44),(R (R Z4900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5478 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z7215 u82 82) u92 92),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R u113 Z2525 113),Z3434⟩,⟨⟨(R u79 Z346 79),Z6776,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z7446,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,(R u49 Z2719 49),Z3765⟩,⟨⟨Z669,Z6944,Z669,Z669⟩,⟨(R u36 Z2047 36),(R Z7686 u92 92),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u113 Z2943 113),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨Z973,Z7101,Z973,Z973⟩,(R u108 Z2284 108),(R u127 Z3162 127),Z4936⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5810 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1291 26),(R Z7248 u82 82),(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R u49 Z2550 49),Z3528⟩,⟨⟨(R u26 Z475 26),(R Z6828 u92 92),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u36 Z1774 36),(R (R Z7508 u88 88) u92 92),(R u36 Z1774 36),(R u36 Z1774 36)⟩,(R Z2779 u38 38),Z3861⟩,⟨⟨(R u94 Z713 94),Z6994,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z2112,Z7807,Z2112,Z2112⟩,Z2992,(R (R Z4831 u8 8) u72 72)⟩,⟨⟨Z989,Z7141,Z989,Z989⟩,Z2340,Z3214,Z5053⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6721,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1381,(R Z7274 u82 82),Z1381,Z1381⟩,(R u113 Z2624 113),Z3596⟩,⟨⟨(R u79 Z539 79),(R Z6884 u82 82),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u36 Z1834 36),(R Z7545 u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u127 Z2834 127),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z7041 u82 82) u92 92),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,Z2154,(R u63 Z3037 63),(R (R (R (R Z4872 u8 8) u38 38) u72 72) u102 102)⟩,⟨⟨(R Z1070 u81 81),Z7168,(R Z1070 u81 81),(R Z1070 u81 81)⟩,(R Z2369 u38 38),(R u127 Z3253 127),(R (R Z5163 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5388 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1122 94),(R Z7201 u82 82),(R u94 Z1122 94),(R u94 Z1122 94)⟩,Z2478,Z3317⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R Z6755 u82 82),(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R u94 Z1480 94),Z7380,(R u94 Z1480 94),(R u94 Z1480 94)⟩,Z2691,Z3703⟩,⟨⟨(R Z612 u92 92),(R Z6910 u82 82),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z2009,Z7622,Z2009,Z2009⟩,Z2897,(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z951,(R (R Z7083 u88 88) u92 92),Z951,Z951⟩,(R u108 Z2224 108),(R u108 Z3109 108),Z4904⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5499,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1195,(R Z7220 u82 82),Z1195,Z1195⟩,(R u113 Z2531 113),Z3456⟩,⟨⟨(R u1 Z426 1),(R Z6796 u88 88),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7472,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2733 113),Z3810⟩,⟨⟨(R Z692 u30 30),(R Z6949 u88 88),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z7739,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,(R u113 Z2953 113),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z977,(R Z7109 u92 92),Z977,Z977⟩,(R u108 Z2291 108),(R u127 Z3166 127),Z4950⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z5814 u38 38) u102 102),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u26 Z1298 26),(R Z7255 u82 82),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u113 Z2570 113),Z3563⟩,⟨⟨Z489,Z6846,Z489,Z489⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7522 u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,Z2790,Z3874⟩,⟨⟨Z719,Z7000,Z719,Z719⟩,⟨Z2125,Z7822,Z2125,Z2125⟩,Z3003,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z7146,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,Z2344,(R u94 Z3219 94),Z5081⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6729,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z7279 u82 82),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,(R u113 Z2635 113),Z3635⟩,⟨⟨(R u79 Z550 79),Z6891,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z7550 u88 88),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R u127 Z2846 127),(R (R Z4743 u8 8) u72 72)⟩,⟨⟨(R u15 Z765 15),(R Z7046 u82 82),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u108 Z2164 108),(R u127 Z3051 127),(R (R Z4881 u8 8) u72 72)⟩,⟨⟨(R Z1075 u81 81),Z7172,(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2380,(R u127 (R Z3263 u95 95) 127),(R (R Z5213 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5246,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1082,(R Z7185 u82 82),Z1082,Z1082⟩,(R Z2400 u102 102),(R u63 Z3269 63)⟩,⟨⟨(R u65 Z237 65),(R Z6736 u92 92),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1404,(R Z7288 u82 82),Z1404,Z1404⟩,(R u36 Z2655 36),Z3656⟩,⟨⟨Z562,Z6897,Z562,Z562⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z7556 u88 88),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,Z2855,(R (R Z4750 u8 8) u72 72)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z7052 u82 82),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,(R u108 Z2175 108),(R u127 Z3063 127),(R (R Z4890 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5439,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1155,(R (R Z7207 u82 82) u88 88),Z1155,Z1155⟩,(R u108 Z2498 108),Z3357⟩,⟨⟨(R Z298 u102 102),(R Z6761 u82 82),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z7401 u88 88),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,(R Z2698 u100 100),Z3756⟩,⟨⟨(R u15 Z634 15),(R Z6916 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2027,(R Z7659 u92 92),Z2027,Z2027⟩,(R Z2908 u88 88),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R Z965 u81 81),(R Z7091 u88 88),(R Z965 u81 81),(R Z965 u81 81)⟩,(R u108 Z2271 108),(R u63 Z3126 63),Z4920⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5650,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1236 26),(R (R Z7229 u82 82) u92 92),(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u49 Z2543 49),Z3491⟩,⟨⟨(R u65 Z450 65),(R Z6804 u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1758,(R Z7499 u88 88),Z1758,Z1758⟩,(R u113 Z2745 113),Z3829⟩,⟨⟨Z704,(R Z6958 u88 88),Z704,Z704⟩,⟨Z2083,Z7765,Z2083,Z2083⟩,Z2965,(R (R Z4808 u8 8) u72 72)⟩,⟨⟨Z982,(R Z7117 u92 92),Z982,Z982⟩,Z2300,(R Z3201 u30 30),(R (R Z4993 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z6447,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z7264 u82 82),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,Z2594,Z3575⟩,⟨⟨(R Z506 u90 90),Z6866,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u36 Z1821 36),(R Z7528 u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2801,Z3882⟩,⟨⟨(R u79 Z743 79),Z7026,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2141,Z7842,Z2141,Z2141⟩,(R Z3014 u90 90),(R (R Z4846 u8 8) u72 72)⟩,⟨⟨Z1025,Z7154,Z1025,Z1025⟩,Z2352,Z3224,Z5095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5284 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1089,(R (R Z7190 u82 82) u92 92),Z1089,Z1089⟩,(R u127 (R u79 Z2437 79) 127),(R u127 Z3292 127)⟩,⟨⟨Z255,Z6747,Z255,Z255⟩,⟨Z1414,(R Z7292 u82 82),Z1414,Z1414⟩,Z2669,Z3666⟩,⟨⟨(R Z590 u44 44),(R Z6902 u82 82),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1923 u97 97),(R Z7566 u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2875,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z925,Z7069,Z925,Z925⟩,Z2182,Z3086,(R (R Z4897 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5474 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z7212 u82 82) u88 88),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R u49 Z2515 49),Z3380⟩,⟨⟨(R u79 Z341 79),(R Z6767 u92 92),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1536 94),(R Z7410 u88 88),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u49 Z2705 49),Z3761⟩,⟨⟨(R u79 Z657 79),Z6937,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z2035 36),(R Z7671 u92 92),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u49 Z2920 49),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z970,Z7097,Z970,Z970⟩,(R u108 Z2278 108),(R u127 Z3151 127),(R (R Z4928 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5801 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z7235 u82 82) u92 92),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u49 Z2547 49),Z3517⟩,⟨⟨(R u26 Z465 26),(R Z6822 u92 92),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z7504 u88 88) u92 92),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R Z2776 u38 38),Z3858⟩,⟨⟨(R u94 Z709 94),(R Z6980 u92 92),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z2108 u33 33),Z7779,(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R u26 Z2981 26),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z986,Z7136,Z986,Z986⟩,Z2330,Z3211,(R (R Z5028 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z6716,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1362,(R Z7270 u82 82),Z1362,Z1362⟩,(R u113 Z2621 113),Z3591⟩,⟨⟨(R u15 Z518 15),Z6880,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u36 Z1828 36),(R Z7536 u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R Z2805 u102 102),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨(R u79 Z748 79),Z7036,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2145,Z3018,(R (R (R (R Z4869 u8 8) u38 38) u72 72) u102 102)⟩,⟨⟨Z1052,Z7160,Z1052,Z1052⟩,Z2361,(R u127 Z3249 127),(R (R Z5160 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5385 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 Z1110 94),(R Z7196 u82 82),(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2454,(R u127 Z3298 127)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z6751 u82 82),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1470 u30 30),Z7331,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2684,Z3694⟩,⟨⟨Z602,(R Z6907 u82 82),Z602,Z602⟩,⟨Z2004,Z7604,Z2004,Z2004⟩,Z2888,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z948,Z7080,Z948,Z948⟩,(R u108 Z2217 108),(R Z3096 u44 44),(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5484,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1183,(R Z7217 u82 82),Z1183,Z1183⟩,(R u113 Z2526 113),Z3437⟩,⟨⟨Z406,Z6777,Z406,Z406⟩,⟨(R u94 (R Z1551 u90 90) 94),Z7454,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,(R u113 Z2727 113),Z3767⟩,⟨⟨Z671,Z6945,Z671,Z671⟩,⟨(R (R Z2054 u8 8) u38 38),(R Z7687 u92 92),(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,(R u113 Z2946 113),(R (R Z4786 u8 8) u72 72)⟩,⟨⟨Z974,Z7104,Z974,Z974⟩,(R u108 Z2287 108),(R u127 Z3163 127),Z4939⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5811 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1292 26),(R Z7250 u82 82),(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R u49 Z2551 49),Z3530⟩,⟨⟨(R u26 Z478 26),Z6839,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1808,(R (R Z7509 u88 88) u92 92),Z1808,Z1808⟩,Z2781,Z3863⟩,⟨⟨(R u94 Z714 94),Z6995,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2115,Z7814,Z2115,Z2115⟩,Z2994,(R (R Z4832 u8 8) u72 72)⟩,⟨⟨Z990,Z7143,Z990,Z990⟩,Z2341,(R u94 Z3216 94),Z5054⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6722,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1382,(R Z7275 u82 82),Z1382,Z1382⟩,(R u113 Z2632 113),Z3613⟩,⟨⟨(R u79 Z543 79),Z6886,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u36 Z1837 36),(R Z7546 u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u127 Z2837 127),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z758,(R Z7043 u82 82),Z758,Z758⟩,Z2155,(R u127 Z3045 127),(R (R (R (R Z4873 u8 8) u38 38) u72 72) u102 102)⟩,⟨⟨(R Z1071 u81 81),Z7169,(R Z1071 u81 81),(R Z1071 u81 81)⟩,(R Z2373 u38 38),(R u127 Z3254 127),(R (R Z5164 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5389 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z7202 u82 82) u88 88),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,(R Z2479 u44 44),Z3320⟩,⟨⟨(R Z294 u72 72),(R Z6756 u82 82),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u94 Z1481 94),Z7392,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R Z2694 u100 100),Z3706⟩,⟨⟨Z618,(R Z6911 u82 82),Z618,Z618⟩,⟨Z2010,Z7627,Z2010,Z2010⟩,Z2899,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z952,(R Z7085 u88 88),Z952,Z952⟩,(R u108 Z2225 108),(R u108 Z3111 108),Z4905⟩⟩,⟨⟨⟨Z88,Z5503,Z88,Z88⟩,⟨(R (R Z1203 u8 8) u32 32),(R Z7224 u82 82),(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,(R u113 Z2534 113),Z3458⟩,⟨⟨(R u65 Z437 65),(R Z6797 u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 (R u94 Z1648 94) 96),Z7486,(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,(R u113 Z2738 113),Z3813⟩,⟨⟨(R Z694 u30 30),(R Z6952 u88 88),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z7751,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,(R u113 Z2955 113),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z978,(R Z7110 u92 92),Z978,Z978⟩,(R u108 (R Z2292 u100 100) 108),Z3175,(R (R Z4957 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5815 u38 38) u102 102),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u26 Z1302 26),(R Z7256 u82 82),(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R u113 Z2572 113),Z3564⟩,⟨⟨Z492,Z6849,Z492,Z492⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z7523 u88 88),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,Z2792,Z3875⟩,⟨⟨(R u15 Z731 15),Z7006,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2133 u97 97),Z7829,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3005,(R (R Z4837 u8 8) u72 72)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z7148,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,Z2345,Z3220,Z5083⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6730,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1396 26),(R Z7280 u82 82),(R u26 Z1396 26),(R u26 Z1396 26)⟩,(R u113 Z2636 113),Z3637⟩,⟨⟨(R u79 Z551 79),Z6892,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z7551 u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u127 Z2847 127),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u79 Z785 79),(R Z7047 u82 82),(R u79 Z785 79),(R u79 Z785 79)⟩,(R u108 Z2165 108),(R u127 Z3056 127),(R (R Z4885 u8 8) u72 72)⟩,⟨⟨Z1076,(R (R Z7174 u82 82) u88 88),Z1076,Z1076⟩,Z2381,Z3264,Z5235⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19667 ok19667)
