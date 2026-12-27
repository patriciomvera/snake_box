import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s23129 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837759151358033948) (lf 57349) (lf 57349)) (node (lf 303139) (lf 8855256906177794457646) (lf 303139) (lf 303139)) (node (lf 63228026216531) (lf 1098983324385181746) (lf 63228026216531) (lf 63228026216531)) (node (lf 135805928259766) (lf 1098987168514752548) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 9731907719) (lf 704547) (lf 9731907719) (lf 9731907719)) (node (lf 15839084684) (lf 131954281152576) (lf 15839084684) (lf 15839084684)) (node (lf 778327) (lf 666607514057605128) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 1062957271447273520) (lf 1958079) (lf 1958079))) (node (node (lf 44532435656713) (lf 102264245534736) (lf 44532435656713) (lf 44532435656713)) (node (lf 7010591510958326464662) (lf 122610311200831) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577781927) (lf 8117234002149041668108) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 9003002015344788996178) (lf 3326251) (lf 3326251))) (node (node (lf 1269787) (lf 10469670940) (lf 1269787) (lf 1269787)) (node (lf 47834057990151) (lf 105014769303588) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911055) (lf 882806691967041556) (lf 16040911055) (lf 16040911055)) (lf 3162467))) (node (node (node (lf 1597575) (lf 864783498371137576) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 11677728814) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734814781461) (lf 1044942878508122180) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599027) (lf 801731996492890150) (lf 16980599027) (lf 16980599027))) (node (node (lf 5033385995) (lf 131954482479188) (lf 5033385995) (lf 5033385995)) (node (lf 26941189333009) (lf 1080969471739166784) (lf 26941189333009) (lf 26941189333009)) (node (lf 106994141370981130044981282) (lf 936823494652755976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304157569216) (lf 9002893911361545863218) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 5570207763) (lf 131951059927056) (lf 5570207763) (lf 5570207763)) (node (lf 11585104751532957843482) (lf 1004413776705437704) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15638257833) (lf 1044912086343614476) (lf 15638257833) (lf 15638257833)) (lf 3408193)) (node (node (lf 51129505521677) (lf 95668786282536) (lf 51129505521677) (lf 51129505521677)) (node (lf 15638077637) (lf 127558314950692) (lf 15638077637) (lf 15638077637)) (node (lf 132507192074449) (lf 8560235087493820203028) (lf 132507192074449) (lf 132507192074449)) (lf 3457393))) (node (node (node (lf 4630683653) (lf 12215148598) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128487) (lf 1135002771931463726) (lf 57727649128487) (lf 57727649128487)) (node (lf 51133398212635) (lf 1004423676739420234) (lf 51133398212635) (lf 51133398212635)) (node (lf 14020102025499227553884) (lf 9002956955159259398182) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1206973497100812292) (lf 6198808649475800924176) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7718002739) (lf 14630469718) (lf 7718002739) (lf 7718002739)) (node (lf 1876069) (lf 990866690986606600) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 990906279579582544) (lf 3178765) (lf 3178765))) (node (node (lf 1946329093) (lf 79172891050000) (lf 1946329093) (lf 1946329093)) (node (lf 516155) (lf 1044957718492545036) (lf 516155) (lf 516155)) (node (lf 16040943787) (lf 81367081975828) (lf 16040943787) (lf 16040943787)) (lf 3162443)) (node (node (lf 8117288054694580748428) (lf 8855274917277769089064) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1053962173398212802) (lf 882810541734133802) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577896691) (lf 97859890708516) (lf 16577896691) (lf 16577896691)) (lf 3441021))) (node (node (node (lf 4764917767) (lf 105558753935395) (lf 4764917767) (lf 4764917767)) (node (lf 1400875) (lf 1080963973643943990) (lf 1400875) (lf 1400875)) (node (lf 51133398294557) (lf 1099000918718709842) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056879) (lf 1062947375842476080) (lf 1056879) (lf 1056879))) (node (node (lf 9731956871) (lf 8043537100045640073232) (lf 9731956871) (lf 9731956871)) (node (lf 169328146415636) (lf 981897974907617358) (lf 169328146415636) (lf 169328146415636)) (node (lf 16443547845) (lf 8117504215927661133832) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 9003056050843736145988) (lf 3473695) (lf 3473695))) (node (node (lf 12282159239) (lf 783712102841171996) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 909832138022010900) (lf 565315) (lf 565315)) (node (lf 16175177957) (lf 101165002260500) (lf 16175177957) (lf 16175177957)) (lf 3342675)) (node (node (lf 1564823) (lf 92365419872296) (lf 1564823) (lf 1564823)) (node (lf 8781650092566125265038) (lf 127556167467056) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389566565) (lf 1062947375842476068) (lf 8389566565) (lf 8389566565)) (lf 837759150552727568)))) (node (node (node (node (lf 155655) (lf 13087506460) (lf 155655) (lf 155655)) (node (lf 1368227) (lf 837765194645454894) (lf 1368227) (lf 1368227)) (node (lf 102158438002440724053245970) (lf 114362028589136) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259515496) (lf 1062963868517138468) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9731907717) (lf 1335392) (lf 9731907717) (lf 9731907717)) (node (lf 91277957943850287122137102) (lf 105559559405632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332555735073) (lf 828743704423596040) (lf 53332555735073) (lf 53332555735073)) (node (lf 8658067569) (lf 990906273405468720) (lf 8658067569) (lf 8658067569))) (node (node (lf 82209907429036952849072136) (lf 105562780467216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653868811560468630) (lf 1004384089891045384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66528037642343) (lf 76969035464716) (lf 66528037642343) (lf 66528037642343)) (lf 3424565)) (node (node (lf 3959644179) (lf 131951865233436) (lf 3959644179) (lf 3959644179)) (node (lf 1035941177349128326) (lf 14966784036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974385) (lf 1098979474081218580) (lf 1974385) (lf 1974385)) (lf 3342691))) (node (node (node (lf 1335443) (lf 1080956280485314600) (lf 1335443) (lf 1335443)) (node (lf 100617059360903) (lf 927837187193028654) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045589) (lf 1098986074036666436) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315707) (lf 990883183661023270) (lf 16846315707) (lf 16846315707))) (node (node (lf 11476770955) (lf 131954482479190) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688721) (lf 13825130574) (lf 62125695688721) (lf 62125695688721)) (node (lf 1876163) (lf 1098953083654012936) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 9002956961756329164850) (lf 3219847) (lf 3219847))) (node (node (lf 10134659219) (lf 927820693847523344) (lf 10134659219) (lf 10134659219)) (node (lf 16845856939) (lf 1044940126038065160) (lf 16845856939) (lf 16845856939)) (node (lf 16175145129) (lf 8707664920497642422284) (lf 16175145129) (lf 16175145129)) (lf 3522881)) (node (node (lf 10478164982626875817996) (lf 8855220874082240544808) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15637979273) (lf 1004400584578973734) (lf 15637979273) (lf 15637979273)) (node (lf 9445818464107210014928) (lf 8707908119275567382548) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3277173))) (node (node (node (lf 13221568645) (lf 864793393975787578) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 864791189650931766) (lf 57727112224777) (lf 57727112224777)) (node (lf 138003542139091) (lf 1099000918181838922) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599021) (lf 882798990016774186) (lf 16980599021) (lf 16980599021))) (node (node (lf 10537246859) (lf 7600761199080276983824) (lf 10537246859) (lf 10537246859)) (node (lf 133603213631667) (lf 14630518874) (lf 133603213631667) (lf 133603213631667)) (node (lf 7047258149) (lf 7231925392399170682888) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 1098999267706437724) (lf 3375377) (lf 3375377))) (node (node (lf 10537312389) (lf 6715371533333206204444) (lf 10537312389) (lf 10537312389)) (node (lf 1564859) (lf 860278798225293332) (lf 1564859) (lf 1564859)) (node (lf 9224444023324234301610) (lf 909808493555646484) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293515)) (node (node (lf 188431) (lf 864783493874843688) (lf 188431) (lf 188431)) (node (lf 8634058124478159274122) (lf 990896932791222314) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 111055640854564) (lf 16577880275) (lf 16577880275)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 981890282822516800) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380318601250) (lf 8855301948771138011194) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 68725987057693) (lf 1062977070374420584) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 111063023042608) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13892706443) (lf 9297915697060171284496) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 131948912312404) (lf 1499191) (lf 1499191)) (node (lf 7986815079) (lf 8707809033486695284744) (lf 7986815079) (lf 7986815079)) (node (lf 3195173) (lf 9003002008747719229510) (lf 3195173) (lf 3195173))) (node (node (lf 1237129) (lf 7084369465202851627036) (lf 1237129) (lf 1237129)) (node (lf 1614019) (lf 945860935041040404) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 990873288056373268) (lf 1957999) (lf 1957999)) (lf 3490135)) (node (node (lf 2214830097) (lf 92365419888680) (lf 2214830097) (lf 2214830097)) (node (lf 53331750412305) (lf 105015709941810) (lf 53331750412305) (lf 53331750412305)) (node (lf 138554908754148) (lf 114361557975076) (lf 138554908754148) (lf 138554908754148)) (lf 13087408144)))) (node (node (node (node (lf 1106053) (lf 981891931620196380) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 864786791604420654) (lf 1368103) (lf 1368103)) (node (lf 119860928987282) (lf 891820491177246788) (lf 119860928987282) (lf 119860928987282)) (node (lf 1693423836756607080) (lf 1062964968028782628) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 11342585993) (lf 16912769148) (lf 11342585993) (lf 11342585993)) (node (lf 131403384971407) (lf 105559559422016) (lf 131403384971407) (lf 131403384971407)) (node (lf 106390194929471084095471648) (lf 8559955857719852957704) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034785) (lf 1098993765584617520) (lf 8658034785) (lf 8658034785))) (node (node (lf 720655664502898824) (lf 8855301925681393827856) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12953526441) (lf 860285394489851912) (lf 12953526441) (lf 12953526441)) (node (lf 66528037642281) (lf 945832893064970252) (lf 66528037642281) (lf 66528037642281)) (lf 3506487)) (node (node (lf 14698127515) (lf 927827291588378652) (lf 14698127515) (lf 14698127515)) (node (lf 13356277897) (lf 122608834625572) (lf 13356277897) (lf 13356277897)) (node (lf 70926084153393) (lf 9002893894868871446548) (lf 70926084153393) (lf 70926084153393)) (lf 3309929))) (node (node (node (lf 872488965) (lf 864786790463569966) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 1080959575597416494) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834326425623) (lf 945864786217418822) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298289549712696230074) (lf 1044936279760633894) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11476885643) (lf 1135026963804553306) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446929) (lf 13825409102) (lf 62126769446929) (lf 62126769446929)) (node (lf 1892547) (lf 8117315064743311228936) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 9003074055346641010738) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 927820696129224720) (lf 12013723795) (lf 12013723795)) (node (lf 2072763) (lf 1099000913752653832) (lf 2072763) (lf 2072763)) (node (lf 7449960523) (lf 8117450174931155845132) (lf 7449960523) (lf 7449960523)) (lf 3227973)) (node (node (lf 14832345243) (lf 819747496795750440) (lf 14832345243) (lf 14832345243)) (node (lf 1908873) (lf 1004411579695415334) (lf 1908873) (lf 1908873)) (node (lf 1153054011731804368) (lf 801731996492808228) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3449251))) (node (node (node (lf 882786900221427845) (lf 102265520914490) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 128104447402121) (lf 864791192066850870) (lf 128104447402121) (lf 128104447402121)) (node (lf 9224371956933029675162) (lf 1044949475577888848) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050845) (lf 9002947950159027896362) (lf 17249050845) (lf 17249050845))) (node (node (lf 10537246853) (lf 8855139796094808195088) (lf 10537246853) (lf 10537246853)) (node (lf 1089973376620322978) (lf 983136) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7852564549) (lf 936849886690279432) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 8117477227315245695044) (lf 3522833) (lf 3522833))) (node (node (lf 5838659603) (lf 756690504942682140) (lf 5838659603) (lf 5838659603)) (node (lf 1441187619047604256) (lf 105013292957716) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13429788193594314408036) (lf 1044916484390027284) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3457359)) (node (node (lf 1319055) (lf 113260972589096) (lf 1319055) (lf 1319055)) (node (lf 43435743043599) (lf 1098983323848310826) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 127550328537124) (lf 16309182643) (lf 16309182643)) (lf 92369916026920))) (node (node (node (lf 7305658333200028598407) (lf 1080971125838446656) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 12483035194) (lf 11745452171) (lf 11745452171)) (node (lf 14832844956) (lf 5460866824533992112136) (lf 14832844956) (lf 14832844956)) (node (lf 2105567) (lf 129754720993328) (lf 2105567) (lf 2105567))) (node (node (lf 7600842263877932630150) (lf 783705505771405328) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11437512784544503578662) (lf 1135039055815180400) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7986798631) (lf 9003001974662858768392) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 8117513262709334491216) (lf 3162407) (lf 3162407))) (node (node (lf 12416360585) (lf 105563585773596) (lf 12416360585) (lf 12416360585)) (node (lf 1613893) (lf 1044940126843371540) (lf 1613893) (lf 1613893)) (node (lf 7449960527) (lf 828760197903564820) (lf 7449960527) (lf 7449960527)) (lf 3318163)) (node (node (lf 6509830161) (lf 1134999473396383784) (lf 6509830161) (lf 6509830161)) (node (lf 16174948559) (lf 909832140035276850) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 134152767569956) (lf 2023543) (lf 2023543)) (lf 89619862126608)))) (node (node (node (node (lf 1597573) (lf 1134996726765027356) (lf 1597573) (lf 1597573)) (node (lf 30239724199943) (lf 864786794020339758) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132995625029) (lf 936856487451033668) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332443) (lf 1098999263142838308) (lf 8255332443) (lf 8255332443))) (node (node (lf 1138699) (lf 113260637192270) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 981890279936835648) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 876647) (lf 74770012209160) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 1099005860212703280) (lf 8657838145) (lf 8657838145))) (node (node (lf 936836693155233928) (lf 9664364560) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 67623924949035) (lf 1004410478170505224) (lf 67623924949035) (lf 67623924949035)) (node (lf 13282196226605860044840) (lf 801717702841729036) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3506491)) (node (node (lf 14698111115) (lf 85769960816668) (lf 14698111115) (lf 14698111115)) (node (lf 1908935) (lf 122609640030244) (lf 1908935) (lf 1908935)) (node (lf 111225898279995991730552880) (lf 8560226080294565445652) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3309933))) (node (node (node (lf 1409392645) (lf 95663954616366) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 95665565466670) (lf 26940786663461) (lf 26940786663461)) (node (lf 1794139) (lf 1062972120894373958) (lf 1794139) (lf 1794139)) (node (lf 70926889558109) (lf 9002893904764476096550) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 15944059559947) (lf 138551552344160) (lf 15944059559947) (lf 15944059559947)) (node (lf 3959873587) (lf 786516) (lf 3959873587) (lf 3959873587)) (node (lf 1925283) (lf 101164196954120) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 990899682509815876) (lf 3211529) (lf 3211529))) (node (node (lf 14161436819) (lf 1134986279256752144) (lf 14161436819) (lf 14161436819)) (node (lf 2072733) (lf 105012756086796) (lf 2072733) (lf 2072733)) (node (lf 16846266603) (lf 9002956940865608237068) (lf 16846266603) (lf 16846266603)) (lf 3162439)) (node (node (lf 10537312397) (lf 102265856147496) (lf 10537312397) (lf 10537312397)) (node (lf 50033081278475) (lf 1062972118746890278) (lf 50033081278475) (lf 50033081278475)) (node (lf 7852679219) (lf 990883183660941348) (lf 7852679219) (lf 7852679219)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 1135014320964337722) (lf 2617319431) (lf 2617319431)) (node (lf 127554691580040) (lf 131953610063926) (lf 127554691580040) (lf 127554691580040)) (node (lf 53332555817045) (lf 1004423677276291154) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980484317) (lf 909824986230177840) (lf 16980484317) (lf 16980484317))) (node (node (lf 5301739535) (lf 7084306408210998558736) (lf 5301739535) (lf 5301739535)) (node (lf 3422855189) (lf 16912449656) (lf 3422855189) (lf 3422855189)) (node (lf 16443580645) (lf 7674728314962298044424) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 9002956971651933814852) (lf 3490077) (lf 3490077))) (node (node (lf 1237139) (lf 8855193845887406506012) (lf 1237139) (lf 1237139)) (node (lf 11806492703664705503264) (lf 105015709696020) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1639378441399517284) (lf 7231871355800711905300) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3244369)) (node (node (lf 1269903) (lf 11275272232) (lf 1269903) (lf 1269903)) (node (lf 131405666967695) (lf 111063492804656) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727597867093) (lf 882803388063301668) (lf 68727597867093) (lf 68727597867093)) (lf 734172510832263184))) (node (node (node (lf 1188972292462395396) (lf 688163) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8633913991695749628042) (lf 113262583201856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16913244316) (lf 828739306377019400) (lf 16913244316) (lf 16913244316)) (node (lf 2056415) (lf 936856480001851440) (lf 2056415) (lf 2056415))) (node (node (lf 18143082815497) (lf 100065222246416) (lf 18143082815497) (lf 18143082815497)) (node (lf 135802102669491) (lf 107764958093380) (lf 135802102669491) (lf 135802102669491)) (node (lf 15638257831) (lf 6567707499954620760076) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 9003002014245277368400) (lf 3326247) (lf 3326247))) (node (node (lf 1319049) (lf 8043645193033766928412) (lf 1319049) (lf 1319049)) (node (lf 11953940565910645915652) (lf 1098983322371915796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194319) (lf 7748434233061047418900) (lf 16175194319) (lf 16175194319)) (lf 3473761)) (node (node (lf 1319057) (lf 7084369475098456277038) (lf 1319057) (lf 1319057)) (node (lf 131955422773392) (lf 1004423675128807474) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986896951) (lf 1044942872669356068) (lf 7986896951) (lf 7986896951)) (lf 89619862323216))))) (node (node (node (node (node (lf 90117) (lf 878304192388087836) (lf 90117) (lf 90117)) (node (lf 319523) (lf 9297978763947629002798) (lf 319523) (lf 319523)) (node (lf 50033618214931) (lf 107764958822468) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440393833) (lf 990902974870536228) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11342520455) (lf 1597526) (lf 11342520455) (lf 11342520455)) (node (lf 1433647) (lf 12885884992) (lf 1433647) (lf 1433647)) (node (lf 778319) (lf 6124985639985762959368) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 1098986069003108400) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 44533509398537) (lf 837748701165731856) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653869361651925158) (lf 127558314950719) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15503777959) (lf 8559955859918876213260) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 9003056058540317540434) (lf 3359023) (lf 3359023))) (node (node (lf 1946378259) (lf 10469687324) (lf 1946378259) (lf 1946378259)) (node (lf 12027736546106338197510) (lf 12818186276) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911023) (lf 936849887495585812) (lf 16040911023) (lf 16040911023)) (lf 3195235))) (node (node (node (lf 1204363) (lf 11275624488) (lf 1204363) (lf 1204363)) (node (lf 96218610196615) (lf 131953073193006) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327135158293) (lf 1044957722250641476) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599019) (lf 101166210220070) (lf 16980599019) (lf 16980599019))) (node (node (lf 5033517067) (lf 13087211604) (lf 5033517067) (lf 5033517067)) (node (lf 62125695688745) (lf 9298239982621621616704) (lf 62125695688745) (lf 62125695688745)) (node (lf 1892581) (lf 945830694041714696) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 8707755013380910923826) (lf 3162371) (lf 3162371))) (node (node (lf 5570224147) (lf 9664659472) (lf 5570224147) (lf 5570224147)) (node (lf 12550824107) (lf 936853734980976648) (lf 12550824107) (lf 12550824107)) (node (lf 16175145189) (lf 1098955282677366796) (lf 16175145189) (lf 16175145189)) (lf 3440961)) (node (node (lf 51129237020685) (lf 7600842277067709333544) (lf 51129237020685) (lf 51129237020685)) (node (lf 14027366537) (lf 129755190755364) (lf 14027366537) (lf 14027366537)) (node (lf 141303419347177) (lf 9002956945263654748180) (lf 141303419347177) (lf 141303419347177)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 13087719478) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 7084387493895012302902) (lf 57727112241161) (lf 57727112241161)) (node (lf 67626072694859) (lf 1044957722653294666) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025498824900700) (lf 8560280133385698639910) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1206980094170578948) (lf 6420169578360718196752) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 63225610002451) (lf 786518) (lf 63225610002451) (lf 63225610002451)) (node (lf 7315726437) (lf 1044909887320358920) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 1098992670636671056) (lf 3244301) (lf 3244301))) (node (node (lf 5704491029) (lf 1134986279256850448) (lf 5704491029) (lf 5704491029)) (node (lf 516151) (lf 1098983321835044876) (lf 516151) (lf 516151)) (node (lf 16846250187) (lf 101165002162196) (lf 16846250187) (lf 16846250187)) (lf 3195211)) (node (node (lf 270359) (lf 837761897721184296) (lf 270359) (lf 270359)) (node (lf 981897982089117834) (lf 1004410480452206634) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846332147) (lf 12348424228) (lf 16846332147) (lf 16846332147)) (lf 3506557))) (node (node (node (lf 4765048839) (lf 105564055699520) (lf 4765048839) (lf 4765048839)) (node (lf 32438747488267) (lf 105565599039546) (lf 32438747488267) (lf 32438747488267)) (node (lf 68725718605853) (lf 1044957723861254236) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 1098976173398310960) (lf 1007735) (lf 1007735))) (node (node (lf 11745239183) (lf 756683908678221840) (lf 11745239183) (lf 11745239183)) (node (lf 169332575715364) (lf 113257751511118) (lf 169332575715364) (lf 169332575715364)) (node (lf 1099008067021611204) (lf 8560226073697495678984) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490079) (lf 9003074065242245660740) (lf 3490079) (lf 3490079))) (node (node (lf 12416376981) (lf 783712103512260636) (lf 12416376981) (lf 12416376981)) (node (lf 581699) (lf 1004413777510744084) (lf 581699) (lf 581699)) (node (lf 16980517101) (lf 882786895388868628) (lf 16980517101) (lf 16980517101)) (lf 3424597)) (node (node (lf 1564815) (lf 1080956277062533160) (lf 1564815) (lf 1564815)) (node (lf 8781650092016033906830) (lf 127558314950704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566549) (lf 1098976173398310948) (lf 8389566549) (lf 8389566549)) (lf 864780748316999696)))) (node (node (node (node (lf 155659) (lf 927831143905607708) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 8855274920576303972398) (lf 1400995) (lf 1400995)) (node (lf 102158438020455122562727954) (lf 122610311954524) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1693423836756623476) (lf 1098992666072973348) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 92918464454789) (lf 1597536) (lf 92918464454789) (lf 92918464454789)) (node (lf 91277957943849737030778894) (lf 1080969471202066496) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12987084341976450695248) (lf 7231790284410349322248) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067553) (lf 1044949469739221040) (lf 8658067553) (lf 8658067553))) (node (node (lf 79724190736521) (lf 864770298930003984) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115288719529) (lf 105012487553032) (lf 106115288719529) (lf 106115288719529)) (node (lf 62129454243881) (lf 801717702841630732) (lf 62129454243881) (lf 62129454243881)) (lf 3359031)) (node (node (lf 6107389979) (lf 10469965852) (lf 6107389979) (lf 6107389979)) (node (lf 14027382981) (lf 107764957872164) (lf 14027382981) (lf 14027382981)) (node (lf 62129722695761) (lf 7748515297854340235284) (lf 62129722695761) (lf 62129722695761)) (lf 3178857))) (node (node (node (lf 1597587) (lf 92369916461096) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 927837188803641390) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135043605) (lf 1099000917779185732) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250203) (lf 1044926379994775590) (lf 16846250203) (lf 16846250203))) (node (node (lf 13624254603) (lf 138551552344150) (lf 13624254603) (lf 13624254603)) (node (lf 35737416572945) (lf 119860592590926) (lf 35737416572945) (lf 35737416572945)) (node (lf 1876131) (lf 747672308155727880) (lf 1876131) (lf 1876131)) (node (lf 3227907) (lf 8560280139982768406578) (lf 3227907) (lf 3227907))) (node (node (lf 10403094675) (lf 8043708236831480463376) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 1044957718224109576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1080992019110461608) (lf 936849886958714892) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3547567)) (node (node (lf 86322065875085) (lf 6863008542915004121128) (lf 86322065875085) (lf 86322065875085)) (node (lf 1908945) (lf 105015709843494) (lf 1908945) (lf 1908945)) (node (lf 1153054011731837160) (lf 9003056024455457079316) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 12483584058) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 864791189785149494) (lf 57727649128457) (lf 57727649128457)) (node (lf 138003542139035) (lf 945870283775557712) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599005) (lf 936842186350526506) (lf 16980599005) (lf 16980599005))) (node (node (lf 86321394720901) (lf 702640712344371216) (lf 86321394720901) (lf 86321394720901)) (node (lf 133602945163411) (lf 131956025983066) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852630117) (lf 8560090965708674318344) (lf 7852630117) (lf 7852630117)) (node (lf 3408145) (lf 1062977067757174888) (lf 3408145) (lf 3408145))) (node (node (lf 85771907383428) (lf 6862945485923151052828) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564855) (lf 1004393986301149204) (lf 1564855) (lf 1564855)) (node (lf 1941613) (lf 936830091722522644) (lf 1941613) (lf 1941613)) (lf 3342667)) (node (node (lf 86441664369572614215221262) (lf 8855301938875533361192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695823) (lf 1004423674591936554) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 114354578391076) (lf 16577880243) (lf 16577880243)) (lf 3441023))) (node (node (node (lf 13355835527) (lf 105564055797824) (lf 13355835527) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 864793391090106426) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 68725718556701) (lf 1099005865245966440) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 114361557975088) (lf 2105595) (lf 2105595))) (node (node (lf 11745222791) (lf 7084333429808762830864) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 131949449314388) (lf 30239992635415) (lf 30239992635415)) (node (lf 7047274567) (lf 9002956938666584981512) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 8117513259410799607882) (lf 3227941) (lf 3227941))) (node (node (lf 1515671) (lf 100066027552796) (lf 1515671) (lf 1515671)) (node (lf 1630403) (lf 1004418175557320724) (lf 1630403) (lf 1630403)) (node (lf 7584211047) (lf 1044916484390125588) (lf 7584211047) (lf 7584211047)) (lf 3359067)) (node (node (lf 4362346525) (lf 981877084186689576) (lf 4362346525) (lf 4362346525)) (node (lf 62127843434513) (lf 882810542271004722) (lf 62127843434513) (lf 62127843434513)) (node (lf 16913441010) (lf 120958627840036) (lf 16913441010) (lf 16913441010)) (lf 927831143100301328)))) (node (node (node (node (lf 1138821) (lf 89620667432988) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 864786791738638382) (lf 30239724216359) (lf 30239724216359)) (node (lf 133055068520594) (lf 1004411581708681284) (lf 133055068520594) (lf 133055068520594)) (node (lf 2056315) (lf 1098993765584617508) (lf 2056315) (lf 2056315))) (node (node (lf 1187977) (lf 16913031292) (lf 1187977) (lf 1187977)) (node (lf 131403384938639) (lf 1080969471202082880) (lf 131403384938639) (lf 131403384938639)) (node (lf 12987084341976450596896) (lf 8707529810309797806088) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658034753) (lf 1044956066809086000) (lf 8658034753) (lf 8658034753))) (node (node (lf 7674566190327676371080) (lf 864770301345923088) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 105565532897448) (lf 105015709597704) (lf 105565532897448) (lf 105565532897448)) (node (lf 108807751488355205487820840) (lf 990868890009763852) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522871)) (node (node (lf 12550627475) (lf 8855364982673246896156) (lf 12550627475) (lf 12550627475)) (node (lf 1712327) (lf 111063492804644) (lf 1712327) (lf 1712327)) (node (lf 62129454063665) (lf 8707754996888236507156) (lf 62129454063665) (lf 62129454063665)) (lf 3342697))) (node (node (node (lf 1409359877) (lf 878307492130979886) (lf 1409359877) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 95663954772014) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12618104422856248672326) (lf 1004418178912763974) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2072701) (lf 1098979475289178150) (lf 2072701) (lf 2072701))) (node (node (lf 13624369291) (lf 1135026965952036954) (lf 13624369291) (lf 13624369291)) (node (lf 11215908654132681310224) (lf 138552290541646) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1892515) (lf 8560036922513145774088) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 891820490707484740) (lf 3326211) (lf 3326211))) (node (node (lf 14161207443) (lf 79171280338960) (lf 14161207443) (lf 14161207443)) (node (lf 16980074653) (lf 860268902083624972) (lf 16980074653) (lf 16980074653)) (node (lf 8255266891) (lf 9002893890470824935436) (lf 8255266891) (lf 8255266891)) (lf 3260741)) (node (node (lf 88521223348365) (lf 819747497601056808) (lf 88521223348365) (lf 88521223348365)) (node (lf 1044949476048404616) (lf 1004413778718703654) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1153054011597586640) (lf 101166210138148) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3506553))) (node (node (node (lf 1105927) (lf 107214866743354) (lf 1105927) (lf 1105927)) (node (lf 128105521160329) (lf 9298023804341949300790) (lf 128105521160329) (lf 128105521160329)) (node (lf 9224371956933029609626) (lf 1044957723055947856) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527069) (lf 101167015542832) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 702640716170477700) (lf 6420223621556246741008) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1089971177395601554) (lf 16912449632) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7852564517) (lf 990893082218823688) (lf 7852564517) (lf 7852564517)) (node (lf 3293461) (lf 9002920942854914785348) (lf 3293461) (lf 3293461))) (node (node (lf 3691175943) (lf 756690505076899868) (lf 3691175943) (lf 3691175943)) (node (lf 1441222253865320496) (lf 122605479002132) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 13429788193594314408036) (lf 1062930883167944724) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490127)) (node (node (lf 1564833) (lf 11274977320) (lf 1564833) (lf 1564833)) (node (lf 100949364644900102929465358) (lf 105015306240048) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 129749620228132) (lf 2007157) (lf 2007157)) (lf 105564055560256))) (node (node (node (lf 1122313) (lf 105564055994432) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 131953878499386) (lf 15772016811) (lf 15772016811)) (node (lf 138553297944732) (lf 630578717038575624) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105535) (lf 134152767569968) (lf 2105535) (lf 2105535))) (node (node (lf 1187857) (lf 783705506442493968) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 122605479125012) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6912794663) (lf 9003056017858387312648) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 9002956978249003581520) (lf 3211559) (lf 3211559))) (node (node (lf 1220745) (lf 7600923335263932383260) (lf 1220745) (lf 1220745)) (node (lf 1459221260487139394) (lf 1044957719029415956) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449731119) (lf 7231925398996240449556) (lf 7449731119) (lf 7449731119)) (lf 3375457)) (node (node (lf 6510092321) (lf 1080956277599633448) (lf 6510092321) (lf 6510092321)) (node (lf 14027448465) (lf 936853737799548978) (lf 14027448465) (lf 14027448465)) (node (lf 8121147479) (lf 936856480001851428) (lf 8121147479) (lf 8121147479)) (lf 107212048171024)))) (node (node (node (node (lf 1138823) (lf 1135014318951071772) (lf 1138823) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 9298023799943902789678) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 64327672045651) (lf 1004417079266902084) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255266907) (lf 1062977062656868388) (lf 8255266907) (lf 8255266907))) (node (node (lf 2885787659) (lf 1080977171206242382) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664227982) (lf 1080969471202164800) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 942183) (lf 801715503818375176) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 1099008059235991600) (lf 17249050865) (lf 17249050865))) (node (node (lf 936836693155217544) (lf 9664380944) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 67623924883483) (lf 891817738707189768) (lf 67623924883483) (lf 67623924883483)) (node (lf 13282196226605860028456) (lf 101164465389580) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3522875)) (node (node (lf 14698373275) (lf 6715398561528040243240) (lf 14698373275) (lf 14698373275)) (node (lf 1630345) (lf 120959097602084) (lf 1630345) (lf 1630345)) (node (lf 111225898279994892218925104) (lf 8707800032884510294036) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3342701))) (node (node (node (lf 2483134469) (lf 107214061436974) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 1135002771931267118) (lf 22542605918217) (lf 22542605918217)) (node (lf 51133398278219) (lf 1098987173548294214) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 8117504232420335550502) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15944059559941) (lf 131952335061104) (lf 15944059559941) (lf 15944059559941)) (node (lf 3691405331) (lf 16107044948) (lf 3691405331) (lf 3691405331)) (node (lf 1990851) (lf 882780298319101960) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 1062957276547874884) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 1080943082923016208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138551351525532) (lf 860285394758287372) (lf 138551351525532) (lf 138551351525532)) (node (lf 15906726091) (lf 8560280119092047478796) (lf 15906726091) (lf 15906726091)) (lf 3211591)) (node (node (lf 121506572181645) (lf 837761895305265192) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328513094792527882) (lf 1098983323579875366) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986896979) (lf 1044926379994693668) (lf 7986896979) (lf 7986896979)) (lf 3375485))) (node (node (node (lf 4764803079) (lf 12886237248) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962468488) (lf 12214796342) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 68725987057755) (lf 1044957723190165586) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 936846584397054000) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5301723147) (lf 92368640737296) (lf 5301723147) (lf 5301723147)) (node (lf 7852154917) (lf 113256140800078) (lf 7852154917) (lf 7852154917)) (node (lf 15638241477) (lf 7748515291257270468616) (lf 15638241477) (lf 15638241477)) (node (lf 3522845) (lf 8560280149878373056580) (lf 3522845) (lf 3522845))) (node (node (lf 1237127) (lf 9297915703657241051164) (lf 1237127) (lf 1237127)) (node (lf 12953526433) (lf 882810540257738772) (lf 12953526433) (lf 12953526433)) (node (lf 1639378441600868452) (lf 7748380189865518874644) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3162451)) (node (node (lf 1564827) (lf 138549740404776) (lf 1564827) (lf 1564827)) (node (lf 8781650092566125297862) (lf 114362027737136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389599349) (lf 891810587452260388) (lf 8389599349) (lf 8389599349)) (lf 756694357259911184))) (node (node (node (lf 1188972292932182022) (lf 1335380) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1400973) (lf 12885590080) (lf 1400973) (lf 1400973)) (node (lf 1826911) (lf 7231754255613330292744) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 945863679390810160) (lf 2056383) (lf 2056383))) (node (node (lf 26939175837705) (lf 819734302656217104) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107859607) (lf 122608834625599) (lf 101717107859607) (lf 101717107859607)) (node (lf 16040911047) (lf 7231790286609372577804) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 9003056057440805912656) (lf 3162411) (lf 3162411))) (node (node (lf 1515681) (lf 864776896805077020) (lf 1515681) (lf 1515681)) (node (lf 11953940565910645915652) (lf 1099000914557960212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194287) (lf 8560090972305744085012) (lf 16175194287) (lf 16175194287)) (lf 3490145)) (node (node (lf 1581217) (lf 100067235512366) (lf 1581217) (lf 1581217)) (node (lf 1728595) (lf 1044940128856637490) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1062957271447273508) (lf 7986667575) (lf 7986667575)) (lf 1134996725959720976))))) (node (node (node (node (node (lf 155653) (lf 864780749122306076) (lf 155653) (lf 155653)) (node (lf 352291) (lf 7084387489496965791790) (lf 352291) (lf 352291)) (node (lf 63227757748243) (lf 122608835559494) (lf 63227757748243) (lf 63227757748243)) (node (lf 70926621122665) (lf 990906273405468708) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1122439) (lf 14631067738) (lf 1122439) (lf 1122439)) (node (lf 26941189349415) (lf 138551351017536) (lf 26941189349415) (lf 26941189349415)) (node (lf 1827035) (lf 666607514862911496) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 1062958370958917680) (lf 2105473) (lf 2105473))) (node (node (lf 82208726765350394861289480) (lf 837748701971038224) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9076653869361651925142) (lf 860264503768612872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076870068535266164902) (lf 8707529812508821061644) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506479) (lf 9003056064037875679324) (lf 3506479) (lf 3506479))) (node (node (lf 3959660571) (lf 119857237147676) (lf 3959660571) (lf 3959660571)) (node (lf 12027736550504384708614) (lf 105015306240036) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040714415) (lf 945857086750343188) (lf 16040714415) (lf 16040714415)) (lf 3228003))) (node (node (node (lf 1335435) (lf 92369916166184) (lf 1335435) (lf 1335435)) (node (lf 127005338443943) (lf 11677925422) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327672045637) (lf 1062957277017636932) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599003) (lf 882796790993518630) (lf 16980599003) (lf 16980599003))) (node (node (lf 9597722763) (lf 138551552344148) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622097) (lf 1135012667536113728) (lf 35737416622097) (lf 35737416622097)) (node (lf 1925349) (lf 990866690986508296) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 9002902918560800620594) (lf 3187075) (lf 3187075))) (node (node (lf 5570256915) (lf 138548129792016) (lf 5570256915) (lf 5570256915)) (node (lf 12550824091) (lf 1004418174752014344) (lf 12550824091) (lf 12550824091)) (node (lf 132506789388457) (lf 7748434228663000907788) (lf 132506789388457) (lf 132506789388457)) (lf 3473729)) (node (node (lf 10477894764999764770828) (lf 783718699776720936) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1908933) (lf 134153237332004) (lf 1908933) (lf 1908933)) (node (lf 132507057856721) (lf 8560280123490093989908) (lf 132507057856721) (lf 132507057856721)) (lf 3506545))) (node (node (node (lf 9463472261) (lf 100066497658934) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 102266795671606) (lf 26940786647049) (lf 26940786647049)) (node (lf 104576584825608357357961242) (lf 1062960575552520266) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599029) (lf 9003001991155533185062) (lf 16980599029) (lf 16980599029))) (node (node (lf 86321394720907) (lf 7084252365015470014480) (lf 86321394720907) (lf 86321394720907)) (node (lf 63225878437907) (lf 16107044950) (lf 63225878437907) (lf 63225878437907)) (node (lf 7852597349) (lf 1062924286098276360) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 990907379091210322) (lf 3293453) (lf 3293453))) (node (node (lf 10182981046450943836164) (lf 1080943083460100112) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516143) (lf 105013292859412) (lf 516143) (lf 516143)) (node (lf 16846250155) (lf 882786895388770324) (lf 16846250155) (lf 16846250155)) (lf 3244363)) (node (node (lf 270351) (lf 105564391079976) (lf 270351) (lf 270351)) (node (lf 1053955576127045770) (lf 909832139498405930) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662547) (lf 107756703318052) (lf 16443662547) (lf 16443662547)) (lf 3539325))) (node (node (node (lf 11208302727) (lf 105558753960000) (lf 11208302727) (lf 11208302727)) (node (lf 58827831894059) (lf 864793388674187322) (lf 58827831894059) (lf 58827831894059)) (node (lf 68725987057749) (lf 1062972122370768988) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007727) (lf 107764488110128) (lf 1007727) (lf 1007727))) (node (node (lf 13892722831) (lf 8855193839290336739344) (lf 13892722831) (lf 13892722831)) (node (lf 169332575715348) (lf 1080977168320561230) (lf 169332575715348) (lf 169332575715348)) (node (lf 1892455) (lf 9002947931467330224136) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 8117513257211776352326) (lf 3522847) (lf 3522847))) (node (node (lf 1237141) (lf 8855220867485170778140) (lf 1237141) (lf 1237141)) (node (lf 614467) (lf 936853735786283028) (lf 614467) (lf 614467)) (node (lf 16980484325) (lf 936830091722620948) (lf 16980484325) (lf 16980484325)) (lf 3408215)) (node (node (lf 1826959) (lf 92367030485032) (lf 1826959) (lf 1826959)) (node (lf 1712209) (lf 129755190755376) (lf 1712209) (lf 1712209)) (node (lf 112434676557187077582389332) (lf 107764488110116) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 878307490117713936)))) (node (node (node (node (lf 286739) (lf 107212853379100) (lf 286739) (lf 286739)) (node (lf 1466531) (lf 105564793733166) (lf 1466531) (lf 1466531)) (node (lf 133605361344659) (lf 129755191378028) (lf 133605361344659) (lf 133605361344659)) (node (lf 1693419988264583272) (lf 990907372917112868) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1122437) (lf 16107462768) (lf 1122437) (lf 1122437)) (node (lf 96218744414351) (lf 105561170018368) (lf 96218744414351) (lf 96218744414351)) (node (lf 12986944728738600452128) (lf 7748299118475156291592) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658067521) (lf 1098992666072973360) (lf 8658067521) (lf 8658067521))) (node (node (lf 114908697059469) (lf 864770299064221712) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953526455) (lf 1004393985495842824) (lf 12953526455) (lf 12953526455)) (node (lf 66527500754985) (lf 882782497342259212) (lf 66527500754985) (lf 66527500754985)) (lf 3408183)) (node (node (lf 10537361555) (lf 138548935098396) (lf 10537361555) (lf 10537361555)) (node (lf 1630405) (lf 122608700391460) (lf 1630405) (lf 1630405)) (node (lf 62129722695729) (lf 8117450179329202356244) (lf 62129722695729) (lf 62129722695729)) (lf 3211625))) (node (node (node (lf 7158066364012550996100) (lf 1134999476013858856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 95663283666990) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12544308438262509764628) (lf 1004413780866187334) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16846250171) (lf 1062940778772693030) (lf 16846250171) (lf 16846250171))) (node (node (lf 11476787339) (lf 119859854442586) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446953) (lf 13825212494) (lf 62126769446953) (lf 62126769446953)) (node (lf 1925351) (lf 828753600028393480) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 8707908135768241799218) (lf 3285391) (lf 3285391))) (node (node (lf 12013707411) (lf 927820694518611984) (lf 12013707411) (lf 12013707411)) (node (lf 1581243) (lf 1062954524547579912) (lf 1581243) (lf 1581243)) (node (lf 7315742795) (lf 1098979473544347660) (lf 7315742795) (lf 7315742795)) (lf 3178821)) (node (node (lf 10537361557) (lf 7084369471799921393704) (lf 10537361557) (lf 10537361557)) (node (lf 1712265) (lf 122607895887910) (lf 1712265) (lf 1712265)) (node (lf 1085498367919587536) (lf 9003074038853966594068) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3375481))) (node (node (node (lf 13221601413) (lf 13087752250) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 864791190456238134) (lf 101716168335497) (lf 101716168335497)) (node (lf 9224371956933029675210) (lf 1004418179583852624) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050869) (lf 7674647268860702900266) (lf 17249050869) (lf 17249050869))) (node (node (lf 9731940485) (lf 8043483056850111528976) (lf 9731940485) (lf 9731940485)) (node (lf 133603213598867) (lf 138553095848026) (lf 133603213598867) (lf 133603213598867)) (node (lf 7315693637) (lf 9002812823478508863496) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 1099005864776204392) (lf 3457297) (lf 3457297))) (node (node (lf 1237015) (lf 7084306414808068325404) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 860280997248581652) (lf 1564847) (lf 1564847)) (node (lf 68727060930667) (lf 945837291111481364) (lf 68727060930667) (lf 68727060930667)) (lf 3359055)) (node (node (lf 1319067) (lf 864783495485456424) (lf 1319067) (lf 1319067)) (node (lf 44535523139655) (lf 1044957720505810986) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 115454224236580) (lf 16846315731) (lf 16846315731)) (lf 3506559))) (node (node (node (lf 11208417415) (lf 107215269396544) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 113262180548666) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 139103053766813) (lf 1099005867393450088) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 120958627840048) (lf 2105591) (lf 2105591))) (node (node (lf 13892706439) (lf 95667175669776) (lf 13892706439) (lf 13892706439)) (node (lf 65424633258023) (lf 131949449314400) (lf 65424633258023) (lf 65424633258023)) (node (lf 7047274535) (lf 8560280116893024223240) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 9002956974950468698186) (lf 3309861) (lf 3309861))) (node (node (lf 12416458901) (lf 819740900531290140) (lf 12416458901) (lf 12416458901)) (node (lf 1663171) (lf 990896931314827284) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 1062930883168043028) (lf 7584211023) (lf 7584211023)) (lf 3391835)) (node (node (lf 6509830173) (lf 1080956277062631464) (lf 6509830173) (lf 6509830173)) (node (lf 62128917192721) (lf 891817741525762098) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443654372) (lf 127555697704996) (lf 16443654372) (lf 16443654372)) (lf 89619862044688)))) (node (node (node (node (lf 1204357) (lf 107212853477404) (lf 1204357) (lf 1204357)) (node (lf 25841275035655) (lf 864786792409727022) (lf 25841275035655) (lf 25841275035655)) (node (lf 1089990970752647314) (lf 909834889686761540) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615707) (lf 1044956066809085988) (lf 8389615707) (lf 8389615707))) (node (node (lf 11342585993) (lf 113262784593998) (lf 11342585993) (lf 11342585993)) (node (lf 855780147877691534) (lf 105561170034752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 843877) (lf 9002677715489687502856) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 1098999263142838320) (lf 8657969249) (lf 8657969249))) (node (node (lf 936828446616682632) (lf 9298023783451228373008) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1531963) (lf 122607895642120) (lf 1531963) (lf 1531963)) (node (lf 13282160193960349040680) (lf 1044912086343516172) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359035)) (node (node (lf 14698111123) (lf 981870486714220572) (lf 14698111123) (lf 14698111123)) (node (lf 15638077639) (lf 122609103093796) (lf 15638077639) (lf 15638077639)) (node (lf 111225344864161882050265136) (lf 9002902902068126203924) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3178861))) (node (node (node (lf 2483101701) (lf 11678277678) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1080959575597432878) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12618104422856248672278) (lf 1004423676470984774) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727732084829) (lf 7674728331454972461094) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 13624500363) (lf 131952334995552) (lf 13624500363) (lf 13624500363)) (node (lf 11216124826914795094032) (lf 704596) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1990891) (lf 9002758780282980319240) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 936856486981271620) (lf 3350935) (lf 3350935))) (node (node (lf 12013756563) (lf 1080943082922999824) (lf 12013756563) (lf 12013756563)) (node (lf 1581213) (lf 1004384090159480844) (lf 1581213) (lf 1581213)) (node (lf 7181262891) (lf 8117504218126684389388) (lf 7181262891) (lf 7181262891)) (lf 3293509)) (node (node (lf 10805813389) (lf 9297978760649094119464) (lf 10805813389) (lf 10805813389)) (node (lf 1663051) (lf 1004418176765280294) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 882796790993436708) (lf 1990771) (lf 1990771)) (lf 3539321))) (node (node (node (lf 1006706695) (lf 102265521111098) (lf 1006706695) (lf 1006706695)) (node (lf 101166412513416) (lf 12214501430) (lf 101166412513416) (lf 101166412513416)) (node (lf 9224371956382669815962) (lf 1099000918584492112) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980549869) (lf 882803388063301680) (lf 16980549869) (lf 16980549869))) (node (node (lf 1171471) (lf 6715371526736136437776) (lf 1171471) (lf 1171471)) (node (lf 1089973376418857106) (lf 16107110512) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6778560549) (lf 1044936277747367944) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 8117513256112264724548) (lf 3326229) (lf 3326229))) (node (node (lf 5838659591) (lf 8043537106642709839900) (lf 5838659591) (lf 5838659591)) (node (lf 1441222253865320480) (lf 860285395295158292) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1639371844329750628) (lf 1098959680723779604) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3539279)) (node (node (lf 1826977) (lf 11275075624) (lf 1826977) (lf 1826977)) (node (lf 100949364644900102929432590) (lf 12819300400) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121131123) (lf 134148203610148) (lf 8121131123) (lf 8121131123)) (lf 113260637044803))) (node (node (node (lf 1188959098322862084) (lf 1135012670153392192) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12550758539) (lf 12483231802) (lf 12550758539) (lf 12550758539)) (node (lf 138553297944732) (lf 630578717843881992) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056439) (lf 891820483057057840) (lf 2056439) (lf 2056439))) (node (node (lf 9346855575561) (lf 8855220860888101011472) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437512784544503480342) (lf 122606687084582) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16040927463) (lf 666609713080860684) (lf 16040927463) (lf 16040927463)) (node (lf 3227943) (lf 8560280156475442823248) (lf 3227943) (lf 3227943))) (node (node (lf 1515669) (lf 864776895999770652) (lf 1515669) (lf 1515669)) (node (lf 1459212463387459588) (lf 1062954525352886292) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16175194347) (lf 7305712375291212873748) (lf 16175194347) (lf 16175194347)) (lf 3408225)) (node (node (lf 1319069) (lf 9298239969427482083368) (lf 1319069) (lf 1319069)) (node (lf 132505178595473) (lf 945860937054306354) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121147447) (lf 945863679390810148) (lf 8121147447) (lf 8121147447)) (lf 1080953530431176720)))) (node (node (node (node (lf 1204359) (lf 783718705078321192) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 113261375242286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132995624981) (lf 1004418178778546244) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255266875) (lf 1099005860212703268) (lf 8255266875) (lf 8255266875))) (node (node (lf 5033271307) (lf 1135020366734786638) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 105561170116672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 843811) (lf 101164196855816) (lf 843811) (lf 843811)) (node (lf 17249050817) (lf 882806693980307506) (lf 17249050817) (lf 17249050817))) (node (node (lf 1204243) (lf 119856431841296) (lf 1204243) (lf 1204243)) (node (lf 11584834533905444192282) (lf 1004411577682149384) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16175145191) (lf 882782497342357516) (lf 16175145191) (lf 16175145191)) (lf 3350935)) (node (node (lf 1286173) (lf 6862972514117985091624) (lf 1286173) (lf 1286173)) (node (lf 15637995657) (lf 122610311200804) (lf 15637995657) (lf 15637995657)) (node (lf 132507192107241) (lf 9002947938064399990804) (lf 132507192107241) (lf 132507192107241)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 1080971124630487086) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 1080959576134516782) (lf 57727112241189) (lf 57727112241189)) (node (lf 51133398278171) (lf 1099000917913403462) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658419804) (lf 8560226090190170095654) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 9887580933094851559428) (lf 1135039058432458864) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7717969971) (lf 983124) (lf 7717969971) (lf 7717969971)) (node (lf 1990819) (lf 909801896485978120) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 1098986073566904388) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 981863890047156240) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 882810539720867852) (lf 1564735) (lf 1564735)) (node (lf 15906726059) (lf 9003001976861882023948) (lf 15906726059) (lf 15906726059)) (lf 3293511)) (node (node (lf 14832345237) (lf 8043618178033072422952) (lf 14832345237) (lf 14832345237)) (node (lf 12175328519691862294538) (lf 1099000915765919782) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896947) (lf 93461709930532) (lf 7986896947) (lf 7986896947)) (lf 3391869))) (node (node (node (lf 2617368583) (lf 13087801408) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962468488) (lf 138550679928886) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53332555816989) (lf 1062972121699680338) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 990889780730806320) (lf 1056891) (lf 1056891))) (node (node (lf 5301985295) (lf 756683907872915472) (lf 5301985295) (lf 5301985295)) (node (lf 7852154901) (lf 1080977167783460942) (lf 7852154901) (lf 7852154901)) (node (lf 16443613413) (lf 8117450172732132589576) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 9003002007648207601732) (lf 3359007) (lf 3359007))) (node (node (lf 1499287) (lf 7084333436405832597532) (lf 1499287) (lf 1499287)) (node (lf 17248559289) (lf 1004410478975811604) (lf 17248559289) (lf 17248559289)) (node (lf 16175177963) (lf 9002758786880050085908) (lf 16175177963) (lf 16175177963)) (lf 3227987)) (node (node (lf 1826971) (lf 92364748783656) (lf 1826971) (lf 1826971)) (node (lf 8191291231262545068174) (lf 122609640030256) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121131109) (lf 936846584397053988) (lf 8121131109) (lf 8121131109)) (lf 878297594512916496))) (node (node (node (lf 1188972292932182020) (lf 688195) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1941675) (lf 12885606464) (lf 1941675) (lf 1941675)) (node (lf 794719) (lf 8117197971152999383048) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 990899676335603760) (lf 2023663) (lf 2023663))) (node (node (lf 44531361882121) (lf 819734303461523472) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669479) (lf 122609103093823) (lf 135802102669479) (lf 135802102669479)) (node (lf 16040911015) (lf 7305577262904345001996) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 9003074071839315427408) (lf 3195179) (lf 3195179))) (node (node (lf 1515657) (lf 8855301932278463594524) (lf 1515657) (lf 1515657)) (node (lf 125357547602052) (lf 105014500835364) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943823) (lf 8707664924895688933396) (lf 16040943823) (lf 16040943823)) (lf 3514795)) (node (node (lf 12953329809) (lf 819750795464851502) (lf 12953329809) (lf 12953329809)) (node (lf 50033618231379) (lf 1044957721042681906) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 1098986069003108388) (lf 16577880247) (lf 16577880247)) (lf 756694358065217564))))) (node (node (node (node (node (lf 90119) (lf 10940022812) (lf 90119) (lf 90119)) (node (lf 417827) (lf 102266258800686) (lf 417827) (lf 417827)) (node (lf 102158438020456222141603906) (lf 122609103994954) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259515496) (lf 1044949469739221028) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11342520455) (lf 14631329882) (lf 11342520455) (lf 11342520455)) (node (lf 91277957943850287122169870) (lf 927847081992372288) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1827023) (lf 6567707497755597504520) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 1098987168514752560) (lf 8658067577) (lf 8658067577))) (node (node (lf 82209907429036952849072140) (lf 8855274904083629555728) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651826838) (lf 860268901815189512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1908841) (lf 9002677717688710758412) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 9003074085033454960744) (lf 3244337) (lf 3244337))) (node (node (lf 6107144219) (lf 10469769244) (lf 6107144219) (lf 6107144219)) (node (lf 13893165191) (lf 12819300388) (lf 13893165191) (lf 13893165191)) (node (lf 8855513644349823500462) (lf 990893083024130068) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309923))) (node (node (node (lf 1597579) (lf 92369916264488) (lf 1597579) (lf 1597579)) (node (lf 100616656707719) (lf 138550143057966) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132995510293) (lf 1062972120760156228) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 936839987327270950) (lf 16846315739) (lf 16846315739))) (node (node (lf 10403029131) (lf 13087014998) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446959) (lf 13825114190) (lf 62126769446959) (lf 62126769446959)) (node (lf 1990885) (lf 1044909887320260616) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 9002947954557074407474) (lf 3195139) (lf 3195139))) (node (node (lf 5570453523) (lf 927820693713305616) (lf 5570453523) (lf 5570453523)) (node (lf 16845856947) (lf 1004423672310235144) (lf 16845856947) (lf 16845856947)) (node (lf 15638241449) (lf 8117369110137863028748) (lf 15638241449) (lf 15638241449)) (lf 3506497)) (node (node (lf 10478164982626875818004) (lf 783718700582027304) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1613961) (lf 860285396503117862) (lf 1613961) (lf 1613961)) (node (lf 141303419347153) (lf 9003001981259928535060) (lf 141303419347153) (lf 141303419347153)) (lf 3539313))) (node (node (node (lf 10000343173) (lf 1080963977066709046) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 105565330604086) (lf 57727649128485) (lf 57727649128485)) (node (lf 104576584825608357357895706) (lf 1098989372571549770) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180253) (lf 101166478655530) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 9731940491) (lf 85771570872336) (lf 9731940491) (lf 9731940491)) (node (lf 102816619585683) (lf 16912449622) (lf 102816619585683) (lf 102816619585683)) (node (lf 7047258181) (lf 1098953083654111240) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 1098993770148298834) (lf 3326221) (lf 3326221))) (node (node (lf 10537312403) (lf 1134986279257047056) (lf 10537312403) (lf 10537312403)) (node (lf 1581247) (lf 122605478903828) (lf 1581247) (lf 1581247)) (node (lf 15772246187) (lf 891794094777729044) (lf 15772246187) (lf 15772246187)) (lf 3260747)) (node (node (lf 221207) (lf 864783493069537320) (lf 221207) (lf 221207)) (node (lf 1053962173196812426) (lf 936853737262678058) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662515) (lf 108856349163556) (lf 16443662515) (lf 16443662515)) (lf 3359103))) (node (node (node (lf 13355786375) (lf 105564055715904) (lf 13355786375) (lf 13355786375)) (node (lf 10994520702000933650442) (lf 864793389479493690) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53332555767837) (lf 1099000919389798492) (lf 53332555767837) (lf 53332555767837)) (node (lf 974959) (lf 108863999754288) (lf 974959) (lf 974959))) (node (node (lf 11745222795) (lf 756683910288834576) (lf 11745222795) (lf 11745222795)) (node (lf 169332575600660) (lf 1135026961187029076) (lf 169332575600660) (lf 169332575600660)) (node (lf 7449944167) (lf 8117513223126915891208) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 9002956972751445442630) (lf 3178789) (lf 3178789))) (node (node (lf 12416376969) (lf 783712105122873372) (lf 12416376969) (lf 12416376969)) (node (lf 680003) (lf 1004417076045676564) (lf 680003) (lf 680003)) (node (lf 1135039063399416036) (lf 945837291111579668) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3424599)) (node (node (lf 8191210140627507527822) (lf 1134999473396285480) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 62128917192783) (lf 134153237332016) (lf 62128917192783) (lf 62128917192783)) (node (lf 138554908754148) (lf 108863999754276) (lf 138554908754148) (lf 138554908754148)) (lf 10939924496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981874339434151964) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 7600923345159537033262) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133055538421954) (lf 134153237889140) (lf 133055538421954) (lf 133055538421954)) (node (lf 1693423836756623464) (lf 1044950569250865188) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 11342520453) (lf 1597560) (lf 11342520453) (lf 11342520453)) (node (lf 131403384971431) (lf 1135012667535818816) (lf 131403384971431) (lf 131403384971431)) (node (lf 12987084341976450695200) (lf 8117233999950018412552) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 990907372917112880) (lf 8658034801) (lf 8658034801))) (node (node (lf 114909770817677) (lf 864770299735310352) (lf 114909770817677) (lf 114909770817677)) (node (lf 12416639145) (lf 105012487651336) (lf 12416639145) (lf 12416639145)) (node (lf 66528037642341) (lf 936825693676011532) (lf 66528037642341) (lf 66528037642341)) (lf 3424567)) (node (node (lf 10537361547) (lf 927827290917290012) (lf 10537361547) (lf 10537361547)) (node (lf 15637995717) (lf 108864469516324) (lf 15637995717) (lf 15637995717)) (node (lf 62129722499121) (lf 8560172037099036901396) (lf 62129722499121) (lf 62129722499121)) (lf 3228009))) (node (node (node (lf 1089541) (lf 864786790262095907) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447522) (lf 95663954755630) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 65426781003847) (lf 936857586962661446) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846119099) (lf 1098969576328527910) (lf 16846119099) (lf 16846119099))) (node (node (lf 13624270987) (lf 1080983770423492698) (lf 13624270987) (lf 13624270987)) (node (lf 62125695639569) (lf 131955220676686) (lf 62125695639569) (lf 62125695639569)) (node (lf 1990887) (lf 7231871349203642138632) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 9003056040948131495986) (lf 3293443) (lf 3293443))) (node (node (lf 14161191059) (lf 8855364976076177129488) (lf 14161191059) (lf 14161191059)) (node (lf 1532061) (lf 1098983321566609416) (lf 1532061) (lf 1532061)) (node (lf 7315742763) (lf 7748515293456293724172) (lf 7315742763) (lf 7315742763)) (lf 3195205)) (node (node (lf 10537361549) (lf 100066832859176) (lf 10537361549) (lf 10537361549)) (node (lf 15638077577) (lf 1004410480183771174) (lf 15638077577) (lf 15638077577)) (node (lf 1153054011731837136) (lf 91262686642212) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3424633))) (node (node (node (lf 13221666949) (lf 927848738104918074) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160359) (lf 8855301946572114755638) (lf 128105521160359) (lf 128105521160359)) (node (lf 8191345281055680184474) (lf 1004423677142073424) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050861) (lf 8117504234619358806058) (lf 17249050861) (lf 17249050861))) (node (node (lf 10537279629) (lf 702640713149677584) (lf 10537279629) (lf 10537279629)) (node (lf 837769598262853778) (lf 16107044960) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7315693605) (lf 882806691161735176) (lf 7315693605) (lf 7315693605)) (node (lf 3490065) (lf 8117459212916736180292) (lf 3490065) (lf 3490065))) (node (node (lf 3691175955) (lf 92369446043676) (lf 3691175955) (lf 3691175955)) (node (lf 1581121) (lf 1004396185324437524) (lf 1581121) (lf 1581121)) (node (lf 68727060930661) (lf 990873288056274964) (lf 68727060930661) (lf 68727060930661)) (lf 3408207)) (node (node (lf 1319063) (lf 9298023796645367906344) (lf 1319063) (lf 1319063)) (node (lf 61028197556295) (lf 1062954526829281322) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 120952453464100) (lf 16846315699) (lf 16846315699)) (lf 3539327))) (node (node (node (lf 13356032135) (lf 1080969474624847936) (lf 13356032135) (lf 13356032135)) (node (lf 12550791339) (lf 12482936890) (lf 12550791339) (lf 12550791339)) (node (lf 16913244378) (lf 1099008064269221996) (lf 16913244378) (lf 16913244378)) (node (lf 2105583) (lf 127555697705008) (lf 2105583) (lf 2105583))) (node (node (lf 13892968591) (lf 783705505637187600) (lf 13892968591) (lf 13892968591)) (node (lf 65424633159703) (lf 1135039055815114848) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986798663) (lf 8707854069482969071624) (lf 7986798663) (lf 7986798663)) (node (lf 3326245) (lf 9003002010946742485066) (lf 3326245) (lf 3326245))) (node (node (lf 1319061) (lf 102265050841116) (lf 1319061) (lf 1319061)) (node (lf 1728707) (lf 1004423673115541524) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 1098959680723877908) (lf 7584210991) (lf 7584210991)) (lf 3490139)) (node (node (lf 4362346513) (lf 92367030583336) (lf 4362346513) (lf 4362346513)) (node (lf 1513271052884099088) (lf 1004411580500721714) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16913440996) (lf 129754720993316) (lf 16913440996) (lf 16913440996)) (lf 981874338628845584)))) (node (node (node (node (lf 1335429) (lf 1080953531236483100) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 8855301942174068244526) (lf 56628003282983) (lf 56628003282983)) (node (lf 1089990970752647314) (lf 1004413780731969604) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615675) (lf 1062970465587003428) (lf 8389615675) (lf 8389615675))) (node (node (lf 1384585) (lf 981897981551394894) (lf 1384585) (lf 1384585)) (node (lf 1071961176664260774) (lf 1135012667535835200) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 876645) (lf 747672307484622856) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 1062977062656868400) (lf 8657969217) (lf 8657969217))) (node (node (lf 936836693155233932) (lf 113259361976336) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 32439015923739) (lf 882810539452432392) (lf 32439015923739) (lf 32439015923739)) (node (lf 13282196222757368004648) (lf 1098955282677268492) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3391803)) (node (node (lf 12550627467) (lf 1080949679992864796) (lf 12550627467) (lf 12550627467)) (node (lf 14027382921) (lf 114362027737124) (lf 14027382921) (lf 14027382921)) (node (lf 111225898279995991998988336) (lf 8117504222524730900500) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3244397))) (node (node (node (lf 4630585349) (lf 95663954444323) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 1080959575597514798) (lf 1384489) (lf 1384489)) (node (lf 12618104422856248573974) (lf 1044957722384859206) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732019293) (lf 7748515307749944885286) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1155085) (lf 138549404860512) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 14630469716) (lf 1466419) (lf 1466419)) (node (lf 1925315) (lf 801715503818473480) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 945863686236028996) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 79172890951696) (lf 14161240211) (lf 14161240211)) (node (lf 2072769) (lf 105012755988492) (lf 2072769) (lf 2072769)) (node (lf 16040960235) (lf 9002947933666353479692) (lf 16040960235) (lf 16040960235)) (lf 3342661)) (node (node (lf 14832378013) (lf 7084387486198430908456) (lf 14832378013) (lf 14832378013)) (node (lf 58829979639883) (lf 1004423674323501094) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679251) (lf 936839987327189028) (lf 7852679251) (lf 7852679251)) (lf 3187075))) (node (node (node (lf 1543577607) (lf 1135009371618508858) (lf 1543577607) (lf 1543577607)) (node (lf 127555698237606) (lf 12214599734) (lf 127555698237606) (lf 127555698237606)) (node (lf 1810525) (lf 990907379560972370) (lf 1810525) (lf 1810525)) (node (lf 16980549853) (lf 891810587452260400) (lf 16980549853) (lf 16980549853))) (node (node (lf 3154255887) (lf 6862945479326081286160) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 138554572243056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15906709733) (lf 1098979473275912200) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 8560235113882099269700) (lf 3391773) (lf 3391773))) (node (node (lf 5838921751) (lf 756690505747988508) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705503264) (lf 1004400583371014164) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1639378441600868458) (lf 747678905225494548) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3211601)) (node (node (lf 1269911) (lf 131952670539816) (lf 1269911) (lf 1269911)) (node (lf 100949364644899552838074382) (lf 107764957872176) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566579) (lf 101167015542820) (lf 8389566579) (lf 8389566579)) (lf 10939531331))) (node (node (node (lf 9740061023700435124228) (lf 13825761358) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15772115115) (lf 138550948364346) (lf 15772115115) (lf 15772115115)) (node (lf 138553297944732) (lf 6567671468958578475016) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056431) (lf 909834881834975280) (lf 2056431) (lf 2056431))) (node (node (lf 44531361898505) (lf 783705508053106704) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957927) (lf 122608700391487) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577798375) (lf 666609713886167052) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 8707854109065387671632) (lf 3309863) (lf 3309863))) (node (node (lf 12416458889) (lf 864776896133988380) (lf 12416458889) (lf 12416458889)) (node (lf 1459221259480481796) (lf 1062972117538930708) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194343) (lf 7674647256766074994708) (lf 16175194343) (lf 16175194343)) (lf 3440993)) (node (node (lf 10805813393) (lf 1134999473396580392) (lf 10805813393) (lf 10805813393)) (node (lf 16174948497) (lf 990896933328093234) (lf 16174948497) (lf 16174948497)) (node (lf 7986896983) (lf 990899676335603748) (lf 7986896983) (lf 7986896983)) (lf 1080971122617221136)))) (node (node (node (node (lf 1335431) (lf 837761900606865448) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 11677630510) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135158341) (lf 1004423676336767044) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255135803) (lf 1099008059235991588) (lf 8255135803) (lf 8255135803))) (node (node (lf 2885902347) (lf 13087014996) (lf 2885902347) (lf 2885902347)) (node (lf 35737416622121) (lf 1135012667535917120) (lf 35737416622121) (lf 35737416622121)) (node (lf 942187) (lf 882780298319003656) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 936849889508851762) (lf 17248952513) (lf 17248952513))) (node (node (lf 3422724115) (lf 9664462864) (lf 3422724115) (lf 3422724115)) (node (lf 11585104751532957909018) (lf 909832137216704520) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 132506789404841) (lf 990868890009862156) (lf 132506789404841) (lf 132506789404841)) (lf 3375425)) (node (node (lf 51129237069837) (lf 7084333443002902364200) (lf 51129237069837) (lf 51129237069837)) (node (lf 1712325) (lf 127556167467044) (lf 1712325) (lf 1712325)) (node (lf 132507192107217) (lf 8117513229723985657876) (lf 132507192107217) (lf 132507192107217)) (lf 3375473))) (node (node (node (lf 2483200005) (lf 864791194952532022) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 9298239972726016966702) (lf 26940786663433) (lf 26940786663433)) (node (lf 67626206978123) (lf 1004418179181199434) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227619420) (lf 9002947947960004640806) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 9887580933094851559428) (lf 138551552344184) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3959840787) (lf 16912449620) (lf 3959840787) (lf 3959840787)) (node (lf 8929278100447367282850) (lf 936823494652854280) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 945870283305795664) (lf 3326217) (lf 3326217))) (node (node (lf 1946329107) (lf 1080943082923098128) (lf 1946329107) (lf 1946329107)) (node (lf 532543) (lf 1004423672578670604) (lf 532543) (lf 532543)) (node (lf 16040943819) (lf 747678904554389524) (lf 16040943819) (lf 16040943819)) (lf 3342663)) (node (node (lf 14832345229) (lf 837761896110571560) (lf 14832345229) (lf 14832345229)) (node (lf 129207314800843) (lf 860285396771553322) (lf 129207314800843) (lf 129207314800843)) (node (lf 7718199347) (lf 990885382684229668) (lf 7718199347) (lf 7718199347)) (lf 3416479))) (node (node (node (lf 2617434119) (lf 927847087293972544) (lf 2617434119) (lf 2617434119)) (node (lf 127555698237576) (lf 100062001283126) (lf 127555698237576) (lf 127555698237576)) (node (lf 68725718605909) (lf 1098993770618060882) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056887) (lf 1044932977064558640) (lf 1056887) (lf 1056887))) (node (node (lf 9731956875) (lf 756683908007133200) (lf 9731956875) (lf 9731956875)) (node (lf 7852040213) (lf 113256140816462) (lf 7852040213) (lf 7852040213)) (node (lf 15906676933) (lf 9002893888271801679880) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 8707908145663846449220) (lf 3440927) (lf 3440927))) (node (node (lf 12282159251) (lf 95667980976156) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231119008) (lf 1004411578487455764) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16980484331) (lf 801722100888240148) (lf 16980484331) (lf 16980484331)) (lf 3277139)) (node (node (lf 1237135) (lf 981877083783987240) (lf 1237135) (lf 1237135)) (node (lf 8781650092566125297806) (lf 122610311200816) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121131093) (lf 1044932977064558628) (lf 8121131093) (lf 8121131093)) (lf 819744752043212816))) (node (node (node (lf 9731907719) (lf 1597524) (lf 9731907719) (lf 9731907719)) (node (lf 1941645) (lf 12885688384) (lf 1941645) (lf 1941645)) (node (lf 778331) (lf 9002641686692668473352) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 1044942872669356080) (lf 1958111) (lf 1958111))) (node (node (lf 44533509398541) (lf 8855256889685120040976) (lf 44533509398541) (lf 44533509398541)) (node (lf 135801968418983) (lf 122609640030271) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577781959) (lf 7748299120674179547148) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 8560280157574954451026) (lf 3309867) (lf 3309867))) (node (node (lf 828750302433935496) (lf 864776898415689756) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1630279) (lf 122606686879780) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 9002812830075578630164) (lf 16040943791) (lf 16040943791)) (lf 3539297)) (node (node (lf 1335331) (lf 819750796135940142) (lf 1335331) (lf 1335331)) (node (lf 63228026200147) (lf 1062954527366152242) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577781943) (lf 990900775847247908) (lf 16577781943) (lf 16577781943)) (lf 878301993364799516))))))
set_option maxRecDepth 524288 in
private def p23129 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdf21e4c36d07910f0e1b683c287830db41e043dd890e0f721edc48707b50f8624383e086070d2c181430786960c1a184c34b0611103e1b7840e86570d241954233841208ca117c209045d08d61048234859f083416742d3841a0b4a208c36f082108b6104822c86030d2c180430586960c12073c0e70bdd0b5e10682d685a3083416842d5841a0b5213cc20b04f10e261b58388878b0db41e243c786da0f1a20ac36f08291156242845488a31214228444f890a113a229c48508a53fde1b58ff69fab0dbc7ea4f6d841a3db22adc2090ab5402602786fca00f13642f45005873e0452801c11900d208c2800cde5085637c27ffc4d90a5612bc2f447698efa1da2387c7b10e1d3ff603481e69ff715ec2d54d5d83f204626adcd5b1ab93fe626f837c9e23066478842938d060a4c0f34ff780de140c1c44ff581d6039c016437986c20de271bc47d0d32123a209c36f0825356e7fa8d5b085638da7fac423083e35627f9c4671fb13fc62118ed49daf10ac2118ed69fdf1a44240818b07fa1dac3b687c90f7e1dcc3b2848f038610d27f6c69108ce3f7c3bfc1ed0efe069c36dc72b0db53f660f98fd88317062c30f83fd08893fae0498fe983f205fa706ce0d1bea351420e8df6892711f42494fe78aee15d425f4fe5869605741804fe383da119c23e8691091e181c7f0c7770f5f1ec43d74fdf88fa07b4233848e9fbb13e42954edd9b4e3b742108f009c8319b433a865a882717442094d5d9aba39042108e389fb73a0c6b784211d21104e09c84129ee31a6c7b88fd3097d3f6623e8699091e3ddc1ab4fd7839a075c0bf47018e3a1c027eac485081d3f4e28084fd0d053f460fa817e9f9f0aa450c4fcd86de04bc2094e0d9c1a353420c8d4e9c1b109c2108e0c9ee31a6c7b84f2d86de104a3c8c7910d7b1dc435e4703841213e411746b59e5a1c0a2dec0d7051113c627885bd05da128410f86b50f113f2e34385db0c7d3f260fb80cf022d0a6e1a6829a9f8f131c28b4267840a026c1334583852e15fe2c1857f097d0dd61b083749f8b081404d826c9f87131c1bc4c7998f232e407e8d1a98f303fc0818c789f830d242e185c706553efe01e837a9f7b0814051826c86f713341bd47358ee21cd2369c7710da53eee26e8fb98caa17a27dbc6570bd53ed639b86d58e3a1b523fbc5030fed3ece0a181a6845719ec33b867504560c240ef829c9f6315bc1a282a901ae0a1a7d7c68d06a93eb623e869507da12420d9c0cf019206cc034802c9f570d8426683769f530dac24383888237028c13541158236074408a48eb85460ab44754ee39f52134c2678ee29f5337ec2658dfc9b6b091411f8db49f4f371411d8e24882f04e420b42f386860bca7d2c03706ee01d47d1c6b90e5d0d6619f83589f4300dc1bb406b86d601ac07783889f3f08141038e4c9f3b0bdc3fb4f9b805a3c6c16583049f3302ac1e14f9787da0f9c48b4f958e3e3e4e3e487029f23074c0f181129f1f350411d8d569f1b1dd47c5c7bf0dad18863118621097d3e260fe8f8781c604627c2cdcb1c4e08ec65f4231841208c27c1c0ab07891fde10487f69f03150c1e283c1004a189c25f435f868e0d7a7bfc1fd02353df60c384469ef715bc151859887bf121c07783de9ef302ac1e34f778e4e1dee3be877a86b307cc1ac4f758c3e062c18f4f73869218b47b8c5750d053dbe24283490c5e1a0a7b6c5d102720b4a7b5c0e303fa04427b4c5c10bd93d362508f4d0ab13d9e279806307093d9611d8f63841e3d8603b8f5f8dd21ae63dc86b89ebb15ec2d74f5b8d36196a7acc7970dd53d5e124820e9eab18ec2ac4f53806203f40604f518d4a1cb27a7c247041d3d363ca87b70f013d2e29685549e9314bc2aa4f4786ee15647a2c7310f2f1eac3cb46fb9e8a1bea3a0c7411e8b1edc3964f4389a20104215837a9e8312ec253837c9e7f168c2ce86829e7b173c31782d49e7707b40e5848f0dba1f243b94f3981861d043db86c09e6f15e42d74f3583a2073c14d867d060d3cce2bd829a9e63183c797c70b0f921eb2788c62508a116ce1b68f108ab713e412782fb00da08ca2abc55b092e155a2d6c5ad0cde16ca795c52d0ab13c462a380b5078904ae24c8514825304ac09481e68de33cac37843df8b0a0f7a14cc34d053106ce0d581b30192079c094820901a600b40d581b31e211be624383de8d6b1ad437c473d8ee21cf2796c7c90f3d1ce63db87408d4b1a9439c4f2b8f6e1e2a37ec3690df93ca63db86fa9e4f1cec3a1475f8a5e3c9a356c6ad0ebd1e3627583828d531aa43c6473b8d521cea793c7950ab13c9635886fe9e471d043db87948e9315642aa86890b311bf6270837c852b0d3414a46b18d621d22379c6f30f721bf2790c7b70de13c7e097814a9e3b1de4366c7a30d993c6e0b0815f00593c660ad8159005921c6312819108a120f606b82a5021120ce2d784d70b611fde037823286af0cfc1ab45ef8ce619bc13882988bd717bc25385ea841f080410742c9841212bc16482348fcb221c1fe88828fbb1f7443887e5055220ca3eec7dd107a0a943fb4f17825a00b425d82d48fbb0a9c15887dc9e2b19cc3388f1380d23c4603681e691ef0a9c15888f69e1f01341be4f0d8096052a785cf0b1e1a00c401a8cf49e1b3c2c640803b18e13c2e0198039007e31ca784c1f306a9) (q (ReplayFast.packedGroup 6 0x3eca847c785211d437e78e8106a1bb055c2fd81cb0e220bca370c6e1020d3cf679e8195059d436e02c821ea187161486150d9852a077c1844f3d9eda3cf416850d78552165a86ac2db198d1b5e34586d69e7b173c22843018cea3cf4182415f82be0c02869c3d30ea31d443bc50d185723d9a867c12d059d43367de90cb9fde18fa864c0d901ae28aa805c68b2015431e7fa829aa18b0dbc1b6844ea18703bc14d50c18bf60bca85fc5e30286369a36fc6df0ea942f6336866f0e9142ee36d81a88daf11a436b50b984e20a6285bc3410e2a1acc18f814d056e0c123c1c6a90f0542d61ea83d309d641f683e83bc8e93088414d81df060d15ae36086c50f021e642b5874909d21e12809c0ef202542ce06090b18d8e1cda0c1c13f030542be1de87450d5542b6354872ea15701347d650a99fde3ef2853c1d9023142962b185aea04f07cc81350a381be045a850c4a5096a17b2848c2752121427e3b68774a13b0d5c84dc1a921331b64393509781b2041a84ad06b06f1424e34d85631eb94246163802c831b06340c7802c8dc31b34370474f8eda1d3a847c79f0b2d423627085eca117030c2ac90898d8e1e6a843c5611ff542162b983d2a107172c34150818ae60a1a83fc6a90dd141f635886e2a0f714a47fd507988d21a2c2484f7b8ef21e8436687731f260abc06b856f1ef616f41218108a0ef1a7c2d8507586ae19043d48720a0e705240a3802c8f0f1e1c3b38436a0e3084412c506f830a41b60d48f8b0eea1232835c6ef0e6d41a67c986c8a0cf02440fc905520cb077c0bf408b8116033408a506381ba0f52830c62f08a9417e0fd831106bd060e0c181a6a0bb16b413f8114a0b7158425f5059819a031c016505788f2114a82ac09120a707e4088505187da0ac4813504f82ba0c12812c56d2049413615280d72091412e02580d2a0930d5c8188106859b18a4166504781c20462166c193059a0caa3e2c26f05311b6e36d87c4a08b0f94821c5290b59410613c82809f93038c7e4503f82ba0c1a81ec0931ab940ee0328230a0733d441c1500ba016124281bc4f9046140762b683d28cc340742cb459b8f4a16622cac59b0cc21652816d02d206b1c9c3bd8492a0671a5c1ab50318d9e1c9a817c0e3053140b634c8356a0573e340d4502981c64052813c69906ae3ddc248502581b20f4a811c7a10b3140860c281a88e571a64395501f8c4a114a3d3c7290f4d407680c8492a037061c30a83fd088940663bd87a4a02f038c13790158af60a62809c585053140462b98288a01f10ac642500d8c2a1112805c6411fdf1ea43ba4fc39f323ebe78e81089f4f090c6e84fa58e021b927d0c7850ee53e6e35786e29f03135c2954f7d83f60d7a7b8c1cb0f113d962bc85a89eab37142688dd49e9f107c6b14f4787ee16b279dc57b052d3cd609c85d105a93c5e008801d02953c261048f708367012c0d94293869a0a4a6dac34b1f3523ae23e8f3a907b0d847a347cf8be63fba278c20309e1160e1a685828f9b0d847d247cb806a3d923e4cdb51f4d123e348848e8f8f132c7aa447f841a3c5a0c5c47f03151efe01b8fc28b7b0d142de47bd855e23aa3dcc33f1f5d0dee1b0837a8f6f0d847d0411b8a6a046a3d8c69f0b5d1eae23f8f7c8f47074c79a478d86c61e323bec36d1f011dc62648f4e850f0d141434269840a09a2136c20504d909ae102826a8edf07bc41e449188fa12421c2c36307090bd61a182f4843f080c10f421d8406087210dc20304350a261a2828887770d941dd42f186860bc2145c34505151cae19f8f0886ab0cfc1aa4353867e0d4a1a8c33f06a10dde1b0837686e70d841b9440986ce10221c1c3630705101e1b38406888f11fc22343d389060f4a36fc72b0dbd1ca639587288e371cac38d47138e561c4a368c72b0da1072e3be81ca8db31df436c47538efa1d4a38ec77d0edd1b3e3be86ce801f1c7400746ef8e3a1bba363c71d0d8d1afe38e86be8d5f1dc435746c58ee21b123d0c7a30f411d463d187508ec71ec43b147098f621c223b3c7b10ecd1ea63df87bc8edb1efc3b647178f7e1c5a3c2c7c90f091ace3e486b28ed71f243b5474d8f921d3238ac7c90e291c2e3e4870a8f3b1e743d447598f561d623a2c7ab0e891c1e3d587068d871eac36147578f721d5a3c0c7b70f011a8e3db86a28eb71edc3ad46698f9e19a23c4c7cd0cd11e1e3e586688f0b1f1c33444a18f0a12823c1c78309411e063c084a08dcb1e2425046e38f0e12820e5c6e303951b8637081ca8dbf1b940e546dd8dbe072a359c6dd0395003e359800e8d5f1abc00746ab8d56003a353c6a7001d1a8e351800e8daf07b423e84910eea1efc36b8185034e1ef430b863f0ee61f2438a82dd063d3fe6027837c863b0d0418e431f86820c7a190c3410641111623f8444886712042194435890210d221bc481086d0f5e24183d687ab120c1ea43bd86ca0ef2205c36708153ef623e848e891711f4245448d88fa12327d6c3691ff13c462428f109c6f07cc71b4f0f86d23c3a7cec5031f393e660f88fac86b31a641ac4f838a6a3ef27bcc36d1f31105e2e884169eeb0db47bc4f4386c23d0a79ec20d1e793d9e1a08f749e830db47c14f3386c63d9a438c04d1e8117be1a68f3288db11b44384297869a0a5a14ec34d05390f8e24383e2889b1214226437d86d2) (ReplayFast.packedGroup 6 0x16f215ec2b10552284208fc11f05792c7e02d80789623159c162c4b50bd1047e58f811f058a2e4c614411f963e44bc5918b8f170a2e1c5968b0b006e016c08f8ba505ba2d145888237165219645cd8425172e0de2594c349068e0cec0ce81bd037209f45cd8b37170210945948378823f44bc5918b8f163e2e145c38b2d1616016c01b820706c20d241a38175168a047c32a833b033a09f413f8b8317022cdc04d80fb0d461b0405e4b29a1622eea591cb2316522e4e32a85ea965b09348884b299652010c8978c3b181e2c441268bf1165d2ca61a5834d046e08bc88884a3095e3ee46358249165d2c8e0218b1f225e0b6c5f48bed17f62c4411b820f0dda1ba439a86a906f2177c7e34b1186960b0e1a38312857b0af458f82c505862e7c16d8bfa858744bc1a5834716222e3c1618b8716162fcc11b831296232c7c897834b069a0b6c0218bed16222ffa162cb8b05b62faa161d111049a2e1a15ec2bd058644bc1a5834d058a291458f8b8517fe010c588cb11045a08dc107823709d61ba435485150b1a2f4a588c04300ca2c441248c2e963f0d241a5834d16370b4416784af003a08d2522c349069630a45be8bea858b0d241a58bed16fa30ea161c349069631ac5be8bfa857b0af46108b9f05862ca45cf804317c2091461742c38086444411b8c308583026c06042bd85860b1415e8b172222093460142bd857a2cb4888824d18190af615e8043188a08dc16086a50f1f1cb41bb42c1a25e0d2c1a6822d045e4444029801b095a2c6c58f83c507961e3215ec04306c21e3c103852d057a0b04371478fa25e0d2c1a684e509d608d40328b1a85831cd41bb42bd86920d2c16082bd14890b16161912f16162e3c5d1911109d608dc5c1858d0a2a1e3c3cb82c51e962e4a162cbc71e922e02161d12f06920d2c1a68b23046e0924116822f17162e3c5d18053003612b4272803704f22e041618b93078a0f2c3c686a50e5a1eda161c52f06c2081c1a4834b01460ddc39687810d460b141618a44964744bc5918c11171e31160218c31a0d60dda617cbdb041d2c8e5918b8b17e700dc5f8c05b177d2f6e37687350f6d2c8e01a8b22979f1bbc1074bc786920d345e2c547016a09e25dfc7b7172f1cdc35f80789647016c260c20f0dda1af403c402f969244bc1a4834b069a00bc25184c1094a129c26d84e109be08bc11a823700a6006c00e806504f20b5c5918b97187631ac6008ba518de2f441b184eb040e00d4297820f0dce1e042df8f2d18bd2e5e1a4834b05ae0d3413c8b9717da2e145fd8bbf17fe0d8c2758201006a14bc10786e70f0216dc5f84b9797b62e5c16d8b9e972f0d8c2dc820706920d3413c84eb172e1a943c08bc70f1a2f3c1e5852d078a2f125cbc78b0a2a0b6c5d1839f0b162e5a5e3c4eb06c62f1a5edc2db171d2f1e35287810f1a14d429783cb078a3112591cb2f16160b6c588402f874a00bc1d38b29073e2c8c340867306fa01347c88b05161e16c42c980ff12412d9615882a914192d8650f82a514f5246e79686e5802a0df20edc90911da0a9c490402f969244bc34081e306960d341cf83e1005e0df40088013046a12b41e2402f969244bc0f18681073e0f841d2891b00e619ec1a481db06960d341be801100260054017804f009a08d47c884ad095e139413c82d71e5a44c422a8b61013a0d94617805b17b62d947cf8c5118962e5c5e38bf30242003c26485350b7e1b92617cc2f186203f448c83fd1239246e0398b4906920d2c1a6837d00220054027804d073e08d47c884af05ae246c89851358cae179a5edc0fd079a245a48dc91b01f603f45ed51339ebe083a5fac48301ba072a5f9c39f17e52d961cf8b6497e33cb45fa4b6196c22e4c16c8bf0a2632ccc59d82d9166d44be1a5834d225b140c03782349eeb14ec7ba512b8036034a894c09d0dda1b140615127814614d41de512589c23c3a891c349069604e42e882d6a24314ec2b3511f89b63c3a5bec5c705a12d265a48b7ca23b42240614bbb8136030a5d5c4cd10792e9e36186ea96932eec5d382d9169205d45d5511b89b217b20ddc1bb1e194466275805b07093f1e2758fc6a22f13848894bbb86920d2c16890cf0b8e2d2416f8bbaa22b18cc0ce833aa22701241be511186960d34887c0650459435e2b790d6a21b0d0430b8784a0931a5c0f782b12091442e021910986e641ae835820ea20f082c1048296a20b1a7c82f50838b9e420a881c5f505720bc2320c6170c8144066c18ec305be37a287fc5db1d8542e60168ff521710a6e14c829b04e6089425f508581ba421287ec66d0cfa16aa87dc45b0c2a1a2c0f690cb20f1434e0f880d921a6124a1bac059006e01e47d18374a1f3066c3178450a19b1a2c86650f781be038401650f5811201fc0165031a0620d5a879c1850c2e0c7a878c68b08b6124278ac66f1e2a0a6a84bc1f107d2425a877c5fb02ae0bd20d4c469035143b623489e69fdf3fbc32150e9a1d243ae8758ded048a39ba875c24b0492370a874ccb919aa091c64e502b8756097a805d02b1f792b962f981370f661dec3b48493038610d2571c615201504de2f9860a826704dc09981e6926324c4576894507d22b92498c93107da0fac571493192820f9c49850e78b0a03bc1f050c182ae4302872c92315a20fb456a50e38b8e17b2870c18708c2))) (q (ReplayFast.packedGroup 6 0x1cec03a838301e6040407b849d1262003c30680a10f5e1b723e3c39f18a60f04621838d186e0f341e88b59224a2d021e8c48507a2316c1b784171f3e3e445fe43d198d20f4463d8c6287a30f4463683c1188610ec20d879a87a331a41e886c398c60f04621843b0f36107420c86c316e51e6e2428ab68ca703f41e6892a87a3194c1e843c98cf22e8a1e0c3c918b6121424383c30782008c25a84148793121424383c91ef22d021e4c3c91741151e3198c69033a422a1e8c48508dd0f2601d83d116e6326c63484cf016a2f3404d852f079206740de80c318c61b1c3cd85590f8e18cc2f58c6c879300ec64d8c69099e02d45e6809b0a5e3efc36086c70d8a3ca43cd86ed04d6155410782a317c502d62428487016a151c1e44fbf80760f445b98c9b18d20b047df8c2302e62cac07e90889f7f0d9c2428fbf0832107c8888c629f7f026c297803b099e3efc39687371e521bbc135820f05422f8a7dac5c705a90f461e88c9b18d10f461e88fb5219e308a7dac03902420d9c2108fb51f7d4446636865708e90f460d18c63033a121423843cf886210bc1e883cf1ee144267ea84131f3e17145fecbfd16e60b7463650db837e2d02867c485090e0f0c1e08013094a0df2858c7af0c1d3ee61588fb8a10303748404ac1956a42b45618c63090a116456050ad890a4276237833908e1425624281bd08e142261cf8c529f6b3ed40a246c3a012308a35dc6c30d753ee634b856d03de0fac7dc83569fc717d47f150758d2a0fb47cc906ba0321662811c09302253f1e34b83529f73408c3924fa5806203ec899807c9f3f12147c14f918b8a3f527c1c12f08213dd61b78416993712142438c878a760f0263dc4850cb211ba637c68d0c2a41d2369c52d099a1b4a62fc20904ad315e1f883e098a311f423285d9091e312e7f0860a988f0c3c1834c3b86e630a68568514980304cc79642c985ee0b241694bf780c608725f4c4f916892f4604e8c3a97932f2416d82dd19012f2664382df19350e16204800907091c0629a809b077a1d2c38086c70dde09ac06082a1041d2e8e1fd845717452e96312844c9747113421d8ab6973712bc1194b858a760f125c0c4c3185241fc1074b79849637525bac09d01812db60bd816b03cd2da6237819108f12d6e0c8845496b3027429683ba96ab13ac02d8382969b14bc7e24b4585ee08ca59dc4ed21b52cde17b82d2966700ec01a8c7a8deb087415a87070de92cbe4fd860a8b7f1e6416b85bf17d60b645ad45bf8f320b5c2df8b3b05b22cca41ec6b30e3d16fe2df883d16aa109c2158bf7165e300241ec5bf166e0b6441e8b6d05b62cbc5bc483d884a10645bc8b690b8a135402185eb1f7618cc5ba852f10792d0e0f5909c966f09ec5a6842708562f245978bd08b7f13540218b37212a2d0a093c1270b7d2d0e26a804306960d1c107823706262d6259bc2d909aa010c1a5834706f21cdc377820f046e0c4c5f44b2f86920d1c0df8657067516fe2df840a948b1a4c305835713f71ca43da479985ae2e1459b802f06920d3413d8b8117060a14503802f04f62e045c1828506960d3415c89fa85af0b5c5228b3717160d241a5834d068e0b3c86782d100462d1425a85c704f22e945c08b2f067606fc13f8799173618ec5d14b2f974a2e2c5a286330f3309fc5d1852f165e1e642ac4b2f8e6a3d0a583cf210439291616b8a4509a22e2a522c2d71eb22e9216bc2b705ae13542698a4485af311c6288c4b160e0b5c5978f5916852cbe6258c51188e2c1c16b82df16650b5e63782d705be3d6463542d7a2460b5c21084270856317c62b84d90b8e44d216bc2d705be2cba607c0150046034a597c3490696303a369c3791e8a155216bc34b068e0b7c18982d71eb2010c017823704a62cbc02c820f06c200bc101834906961b9c37686a30da602640a2819d059e00540694c6fa2462da47ac8b79083e2d44021802f0472442216bc11d05ad2c1e6258c5118de2c1c7c182df1eb203cc891802f18be2cbc2108f749f072c1c1a4834b02fa0b7c607cb7d181d2c1e5ac8f8302fa2c1a7c1d12316d23d645bc841f01e600bc7bac05917c13d661a4834b16f93c9e01182ce98df00bc11d8239161e05f45ea4c5186920d2c8674c4786920d2c8678c4b22460d241a58c4716d2314420f8b7d16f1314602183790e6e1bbc3b88b50988f312c021802f09da448c1a4834b069a0b7c16782d1023a008c2da84b50b8e09e45a18bd118be1084623877117cd311e1b0802f04061b9c3ad8781081614bc29a843918de3dd46234c4b856e0d241a590cf148a0b7c5ad4c3b88760ef2617cf590aa930a6275858b0a29303606184631e5530262758bff8b261452582cb05006e00c459e4b05962e00f45824bf189d614525c7c0c321123caa497c5b1022e164c07f892e96933c9c1dd411f8dfe1b145dd402f969200bc5c7811e85af04841a4834b22460b5c2e38c5e97db3e8c1bc4bc7813602745e08bc718292f8601b83791f4601da5c7c34b069a1c0c1278c0306960d34381824f17aa09445898b87008608dc27c823500a6135410786ed0d7a01dc08183ab18112cb629a8fa51f051bee37d8376965300dc35f873706ed047e017811f165213242638b8a9653308426a8b9e823f00bc08f8b48964712b42b345138d52144a588c4dd16211ad615490d70d6a) (q (ReplayFast.packedGroup 6 0x16dc1bc872d01b61e041008b9481b7121c27684eb17663fdc616400b807a000c26383611f3e121c04e80db18c2002c21287bf0e6e1afc07a8b1f18663fdc1ba8bb481eb092c5ee40db807a10645e8874106f1002e00184c71f3e3184592842507360de4619872d0e72036c1dd400980a60e0400680031f3e12640048c3f18c202742988533001605cc59240db879a0eb4626400b9f3e002c07d8bdc80171094005803d098e0de439b86c701f21cbc3548aff08f602fc0cf8b990492139c5f086030c0a015c7b8400b807a131c1bc87370d8e03d2004c49f0932014c1c0800d007a000c263847b090e10641bc872d0e6e1d6c363810115fa31240b98b2101b6049c203840b0016002409181250d7615c40e28bb31fee072c07c81a101eb03d406041a18dbe0f4a07cc03d034203e405f41cb87ca0eca0e2c72d1e4200f41218b3b043a18d406e90dc81b700f4263841906f21cb4352848701b62d546168ff71766090c1ba40db95fa106423d8ab90ae210f430d803d098e10641bc87330f3a1cdc363872d0eb61a9424f845b0bca180c30287850f121dcc3a980db07ae072c218838481b7071406d837f0925072e3a981cb09120f4a1c2c49f09320e121bfc03d08ba0fa405f4101893e0e04029800d083200f400184c706f21cb43ad843b08160024080817306fd139e26382490a2d0dfe26383790e6e1afc0ba8b15049201e2080c175171100367cf8003182e30ac60e84c50b6e10ec20d84e702020f3c006837f1719003621d836517a21d1c35886ad0dc6003420543cf890e13b42758baf1fee304a080cc17090a121c1cd83ad1826040460d437f95ee000c30186050076106c2db84c5163209241bf8bcf0ec10dfe298847b0a661e243b4877b087602742428487080e102c0048151024a10dc1bf83b307ca18d424983cf15c118d60d080f90a8e02fa273cc2b1f3e30740018af708f62e3410084e70a5a14d4613827d1785139e20d843b0b6e13141b28bd10e8e1ac43ce86ad0dc61794203840b09ce13a427586350c7205443c3456b890e2ef47fb8c3c88073e7c62c40538702014a200c0f30b120fe2029c05300762e72029cc671f3e31642db8003098a310404e84010ad618f460f841f090a121c55a8ab7154e0de420183b700a61cb231ec04f1f5910067cf8c59013a0d9463380030cfe19c42428c650802313c2d4858b15962b141fe8aba88033e7c62c84c5090a0e7c1d68c1f164e107c3db8ab5156e21e4200872c8ad708045ce4443976e3fdc61a43818006233480489290cf20e0460f440188061a8c2008c3500b60eb45934401890e3fdc5db839700b22c9a029c73906ca014c1dd4381807a000c2638f9118b202741b28485090e110c55a8ab7154e21e41bc840108060edc39680538d461e0402983810eb9110e01e8003098e3e4462c809d0cfe19c431e8c650dba110c1fe83ff158622042b585ab158915ae2968b0106ca11ec24385890b161a542c68c4f09160fe43b9877901e61e842b58b748dbb14b426383bd0e721e3a31ecf9118b2174c05b854b0dba18f43808b9c8c7b110c1fe8ac3158e1a2c31e87c30ef63f7c71b8983066a29f2380c27d17961c045ef46dd9f2231640f281d5090a121c2b1893107fa2b2455586dd159524c60f281d5090e2b0c5548ac50dbb0f9c62783ad02220fe233cc929013a19e456084c7007a2b9c36e83770e6e1b1c061883d890a118441e46dd9f221b744988c5c95cf10645d14ac19f2219e42428c1d08762e8c564846508ce2b3419c8984932b40642cb4931890a2adc55c845b0caa2afa494cf91187e310460b8419090a2adc55c845b08ba2afc19c8980919b3e4405b81e503aa07742428b6f16c607045b5843b1252265420c8b5d222e2c241cf8b67022603f4466492996c62dbc7c88b6b087619e45d18485107b119c56447c7848e2d4a36ec03d06f21cb439b87310e721b1c3cb86dc8ebb13947d48c348e97171c372c12d05a91b7604e852d077a027460646c3890a121c7bc46bb890a121c55545478d7601da24ec06309e60e0a1e8c83d06a90f0624284111faa00742578fa886f7044c07e891681431214243892907fa24aa007cfe10c1d00163b386dc80070f0462183d10a5a003c61180a118c6442462d843b0832000c24e8c6d0b6e102c0058005077a1d041bd449da212316c05086c2800714b43ae86ad0e8a1ccc1de800306f5019e0338fa881ef3ce41de40a1890a11c486d848508e211bc1e8800f184613341e08c430a5a152c04e803d0a8d003e1e08c4307a214b42a58485001e31b426580f7085e2d04050809d074611bc2388b2b0062151a217c485037e11c2050c67f07a2152c33885a918a6028462d8ac1085e0ff41e08c4303ca0754243849d15b62ba41e683eb186e1b94499449d8cfe0f442a586710b52314c0508c5b158210bc1fe83c1188607940ea849d079a0f9c1f48c37126a1b961c88112893b07940ea848715ba0fb48118926885f0f046218485090e0e341cf8c3718a604061e68aaa81ef028462d800f18da0f442a583c1188619e4338848518c6196c20d843b0c762b9a050c48508223f5425386e4801f003c7c88c5a801f13842e983d10a960f04621836515822c0c33f867108f6121c8898b2b20122dcc0908033073e0e3462985a9186e10c421783cd00b61f1c3a587430d7e) (ReplayFast.packedGroup 6 0xb746ed478f88d219e23c3c19b06551dc603782308ed3325c1208ca68ec33e8c03e46f18de214523aecbc919511d1e2ed87468eb7177c3a3cc4b09251d062fa850a8e7f0c9416a473d932e2ba424d8aee8e770ae42ef81431afd1cce77d858d1df91c0638085930b1e36a2380cd9b0b1a366237bc6870bb6182a37acd0f01f63282379c2dd1b610876379821c8dc71bdc39e8f328dbf1b8c2c786de8dc7386c2c98e088dbf163470346dd80b62f8217ac033193d070e3d687b50e161ca417a81c306a91b5634981ef0da70d5435dd0b10e451ad62fa860a8d6307cc32946ad83be044233cce370ce33ddc39546538d3240d4395463b8f2201da0fec1fd06bd18e61f981188c6b025c12f461b8d8a2dd2302c5f50c1d180e01b8b2900ed17967f084928b7b038c14a45b98bb62b522dbc1cd03b204422becc2906ed15c60fb8110836708240d9456b9f2230022a9c3651659154688390b8853715fc14d45318902437228bc4bb1b690f060f783c08a1b09147d2450b8d0e3142274c4cd17b5139e22d8ae289cb0fa486944a18ade1ad20d4c1ed0351127e0f7904c893711ac85f420183da0802092c1f10249123e01d820e891300f41bc447b899a3caa236c34517e910f60758f14887707c4828443788c2406a219c47d091d075626a81d4844f0584113443184862cea217c15d188d105e2bc8c568817010c599440983da41e2203c3610f7d046e102811a880312142364117839a076408b43ff898e1eda1ebc9d107d22752094c12902950f3e27a84f70d050f262fa82f2815302a40528298860f12443a883d4844f089c18343c1854a0d447ca85bc87770eec16c82df1d4d0eee6ce82db1aed0e161c282db05b236521c2cd7505be3a921c1c3831d5e0b7c6bd438385b60b646d54381805e08ec11c8b0e86ff3f4c789823286f7420c16a4375890e03940f3420188ba3ef20f2c2b905c907762d882590aee08d20e5cd971c0a0b7c77c41458afa12fa092c2a901ae0fb486f8f9881b703641f5856d07a9032e33786770cb503162b69074812307d4833809101960314050cf1902fd019e348813680af171c2f4405595ba2ba41f4893480a704b40a5400d806a036a002c50709ca13b4275800503ba019c006812502ea072a006c4ed09d600140ee84e51762003416c805306ea072a002c507070a0dfc27584ed000a0e0c2b54053890e0802002c4eb09da0e140ba805307020f3c01b837b09d2125424d849908f63e442f581e50c66108409083790e5a1cdc398875b0daa1afc3cb8409081605140c380050a16143457585630aa60282002c07d00f207a402b8055000a10da1c2c4eb09da072a1c0c4eb09da072c1c0838d09d613b41c1856b09c217b42e38bef05b200321c1c2df00190e06283837f82ea04921bdc48715f63fdc57a4375849a01945a242078e621e5c2a8420197de3fdc5d441e5890e2ed47fb8c3283bb121c58e8ff71619072e2438c051fee2eb2006c487001907160dc8f0c824f1afc39f41258012000c59a8b47024a049c5bb41a185ee0b42093c4c92156049a0cfc4c9048e2ffa092c009166a121424381a1168e08040e2819f16f60494001805309920d94371873500122cd40e58b67073e2d740eac04306ed072e0e2805316f604941b284a10f2e162c2a8863b085e2dba0cfc003168e13240cf84e1024f049c5ae41c58a5a14bc5b180b5169d067e5a38009166a000c0cf8f0f16b906867bc8b62833f1324093c04306ee1cdc37787c7041d049624285b70b722dac7ba8b5682470a1437a40a1890e13b427580a0823b01643e540098012326c00480b5020302dc14040f980761dc207ac3cd0939002e53482a91409002600590950011036e2648f568187132410740a198723fdc5dc400d89da13ac5bf8ff71721002e0048b63001600345b383cd16ce02dc001867f03ca19c40ea8487125e2d4a006c00d16ba00f400184c706ee1cc43cb87370d8e0274242848708e211bc63d819d0c662ddc05f852d08021542006c39f16ce0f345b3800d074e2c22006c0b703ca0754243807306f5002e5af800b071a2d72005c00916c6002c2438b5f1fee2d2c10183650006014c263803d06ee1cd463d8b770a5a1b8c2da8fd516d60ffc5b18003007a1b4c2c68b5280172d7c2438ff71696080c04e83650006014c24283c116d611bc63d865716ee2dec261852d0b6e41f2004c003070200245b78b6300162dec5b78b5d016e07540ee81c1001a2dec5b78b5d084a1e6a006c053084a131401e83790e661e7439b86c70e5a1a9404e836515e611ec242843b087e2dac1b7841716ae081c2dc800d0c0618143c08531076e1e243b480a1086610d403083828143121c56f845d131d014e24384ed09d62d2c7fb8b5e801b16e42f284630185002e001800b16d610ec1cf8b67016e07940ea8485090e0e341d38b5f1612044c329400b86d202741b28485082e2d5c7ea8411040e12bc253811d003a444c7d4839f16122d7c5b38031079a016c353873b16a9002605b81e503aa1214243805300123e7c005839f071a0e9c089800d189a30cc59283cd01fa249c4968459125500361c080530012002c1cf800d0836315405b81e503aa0e341d38c3d02262cc41e680fd0141003602983c9001705d4603400980a60e040018f9f001a0d84263803d0012002c61f8c490832)))) (q (q (ReplayFast.packedGroup 6 0x2e8e163833a8c8311a43204ba19b4a385416c8eaa971302c44754b738d260d525a7c5ed0cb52d2e01582d4871313ec1c44aed854e2892570cd5305ba3782356d0910d5a23aa54cc4d518892a362e382d2951303941ee4a678d221a4c54d4a6185b635f2369c6930da5297e07080709457016c4bbc0351ec525860368b8c91d7150413c473d8026410239dc1f7019e0442356c02305a9161e0e786ac89eb128c5d144b7844e145a23fc1cf169d0776105828082af077449881570a6e161c27a84fd04b1055e498866f03ba417c0ab861108fe2b541538a3907ce28aa23fc9310cde417c0ee8aed02ae18440fc83e50232038433e80cd018e12dc340867f0cee299c1e785870972077c87b847f0a0e033c39d8ba10d262d9c39187af0c0a183c2f98a5e8e7724c4337905f03ba2bb40ab861103f20f9408c80e10cfa033406384b70d0219fc33b8a67079e161c25c81df21ee11fc06786930a0e1cac39187af0c0a183c2f98961054e2982308ca8114fe0f9c53c415783ba24c425b830315da031c33780cd019e07e482f86810cee19fc33e873b079e0eac2938587023212e40ef80e121ee11fc0ab8977171a19bc82f825502ea17b41dd82b705a20cc439e41578cfa2bb406680c703ba24c425b866f0d0219fc33b873b079e161c25c81f9075604640ef80e121ee11fc0ec80d50a7e033c82f8a8915422a7454a8a19151a25fc528869502ae0d147ef85fb11d61ddc54c87670c2111fe187904f058e11fc7f54a8983ba24c457681f90e760eac08c866f0d0219fc33b83cf0b0e03840ec85410a4e0c0c0678b8d0a0e19bc82f85ed15021a3c52386050f661dec5a58a8915c228525a5c68f0cee29f42458b7308ae032a39dc66f03ba2bb482f873b12ee2bb40ee873b0d0207e433f867d019e2ea454b8a67021a079c0c080b70d261ac45d08b8902862ae239dca670cde417c39d8a8294cf07e408c80e1168d1cee0fc80cf0cfa2ea454b8ba70cde417c523817512620c0c34086770cfe04340f38b4704b200741088fd305a6161c25285ed0e762da4533473b8bea0cc439d8a7d169643ba5d4c30f02ba413c0bf812d1e192e9e0bf825d171a00747864ba19742265a5d1c4a50b0d2e86153896283bb2ddc0fc86810cee19fc337867d1e7e167c12f830f03b92e6602d8603899a180a5c4c1eb16ce42640d24b538bea2d4a5bfc1eb21362d9a533ca67150a2d044b84a9782b605ac54b4aeda0aa038408a83ab168d25de3588b7f15d91cf623c89770e7a0a9c3588a2f1476126c4b1473d8d621cf24bbc4791712291c4bb8a6795122a7c24d897a92ef299c4bb4b8997121cf225bc4b1096d2d1e34086770cfe19bc5a34b8d8d0219dc33f866f17192bb657686b1154114fe29f83c496e70cec19582b714cf4304388870b0ef61eb4555806703da2dca39dca8912f6293439d8a6696ff0a9c51c4b4784be09641878b8c952f2dfc5a34977952e2d044bb4b958d0219fc516c0a7014a079a4fec17d06bd0f5e1eb88da864b04d419282ce92c328b44fe89610bbe3f8a5c8c38907652e367e9823497132a8c5a0897c96971a445a54b7f89ea13f412e4b7b9e1e04525bbc3f7208507360e690a696eb14fc7a04b738bbe25d208bc1f7022e0702583c20b041a21a43c388488c73039404a8638958f176c3488b0691d711740c388ea835311a456381a896971c44385877b0f5a122c30584571695003e57385f3001d2dae1058209041a43625b3c1eb06a92d8e104825496bf14a412f4b5d83e20fa42494b5788ca19e25a9c1eb0f7227ec5954303895e12d42c34161860a0c0c0b08230969f077c08c4b4b8ba6032a36dc46b0db52d063438b40968f08d412e4b4183da2cca25bc4b70b0d2cee0c28fb2966b08241068302966711a42ed8b07960e3ef23ddc7bb0c7d2cc627a852a965b025412f4581806a3d8400641458b020512595c6870bb2182a594c22300e12c961d582588f231e443ae4b03841608242de465f8b8a17b2308cb0308691836308865f0c192c862f9860e963b0c3c11a4b1983220702570c5df15c12c5607881e6961f07b44624b0d87ee024c08a4b098bbe176c4f34b078eee1dd43d787a90c16198c7e54b0387f61152580c5df15b11b6e31f86db034d1906854864083bb046407081dc95fb091c11c8cb295ef2bdc57e4aff87ee148c2d64afd9c0e08e471e4afba076400a57bc247048236da57ac24b047e09146dd47838f062fc2579ca2115d70fa450e4ae78d22124a571c023003a03c2570ce51050a38fa56ec6910bb62b72498c09312612b7e0ab843495bb11a47f784088eff1dfc2484acb8442095a563cf8d1f791e4612582450f210e0e1c187918f222b1c70e43bb8776382c6a582dd1bb91d763e5875c958f0b7416f8dde958b1a2c2328fbc95832b04125824719411a9e35c86a6889b114c22681951e592b06703824519c519c634c867095571a542494aa98d2a122a3c8c3831aa10e161c2879094d3177c305498f80b618ec5f8493181ca0fcc6ae40a1895612a4050492f806a003402d8f60925b2c1c373492b89e62fda494cf3121dd1cfe09a873e8ce319c424848cd80760b045d3820e91033ab416c8da88f972f2464a82d919991f0e3e18c908f8f0b7c65a47c385b2332a3dfc1850f3b050c7f6406b9fee01ac14a479b80da08ca3c8ce011a8e) (q (ReplayFast.packedGroup 6 0x89c35684b700463ed432d84570af210bc79a8339056e084482f86910ca628ec3b987751f1625847c9869103e215a414587bf03e203642b483070e2a3d9c04c86770cfa13941da8061107625e2030c3630e2a3d9c1a081f108fa060c8378185017642dc359831d0c3a018410290ae8f7f25cc59d8a868517281406b828b04c20a02356c4a90d591eb633f866f20be243233fc00f0a660f543898339001615d439e830f0cfa413c113842f0cde417c0ab86810cee19fc49f886d0fe6243c48288cf0d5a3c2434981eb0b8e0d5432d872708ae1b6459d89328d5b077425386ad05010f56337905f0f5a0f544ff88f314fe17d415281ef0d260d5439187af14d228ba1eac7ad001615e4337905f12c2002c38987ad11e614cc329866f20be08dc2bc85890ad20ce4417834501ae0f545218a490f7e25a21eac69103e2124c3bb87af0bea182c2ef886110ca0f54543482f905e20c45078a0513f203641a083d48ca707c42bc82a515d6194a479c7ad0e2614cc00585790cde417c0ab8941144a43240f886b114d629441a082b911e614c454a48f3830a0ce44bf47ad8e2619bc82f8157127e21b448788f311fa241434985f5057224cc2ef860b0bea1a4c3d681c30e161c5414283c9038e0c72436c15711ee19bc82f89088e270cc4299c00f0cde417c389853314a51d6e3588a850bb61d6a41dc19908a91d6e66b80fb1a590af62ed82bd1486292430b8946857b1a4423e8741057a29920d9c69103e215e4337905f036621b42fa875b151d14ce007867d127614ca37bc6f70f7114ce337905f12ce29fc337905f122a259c2998577054a20ea4b3c533122a002c2bc866f20be259c54b896103e219bc82f8a9f14961d1e2fa86910e8d2a7e2ed81f10bc92a5e48a800b0c6b15e4337905f0c69259e337905f150a15e443686b08a672454005857902ae19bc82f8533128228943588a950cde417c0058579144a2944197896708121ddc38790ef0a52025c83849158e2619bc82f800f122a294e140833b03ea150248ac00f0cfa245449dc30f0e36413a48ac93f0cde417c0ab893b121e19bc82f8915065e2d04462493b82ae24fc47b894311fa17d42ed8693065e233c5978b6691ef1ac4822800a8e370c8c1404713801614a454b45e58d22179403342bd8c2e19a2005c1570cde417c47b8bc9153e1c4c19c81570cde417c47b8bc9153e24ec38d8bcf001606143ce82bc8e370a941588a0b12ca06143ce8a308e2719bc82f893b03e2294c551800b0c2e27ec15ec2bd15151506340867f0a8209e45c480ad03cd19a61a085f5057219a4389871b168f0f24599c1c7063d2a8e0f882a50562282c30b89fb14612a7e19783310cde417c0ab88f712762f245298a9f03e22cca54fc2a505622d044b24a5397620ac45514a3b83e225842484a0388d2231a4fdc5d9128f119486648f1854a2882306c9fb0c191bde4fd86f68f07231c4b882a512bd175669580fb19a114ce478894687ab1a445ae87730e9a0f543bb87af09ca11f42fa86050f0a182c27585330baa17743c1486d87d22aca10fc063043d18d64b08bd08aef2a7c1528a3a8367294c1528a02801f055c5ee86350cde417c3f98b47001e025c0d981f5019206bc2bb483b97c228ca3f9c7f310760a944364ba78d262e9a51cc0d901ae28a24ffca4d054a27fa4a0ca3912812fbe02280d285f7097c17d825897c7164c2c78f06952f05740b48a9697c3176c34381ef0f7227ec09b4bdd82ae19bc82f863512752b9e15e8ae715152f6e3d686f697632a8c1528a3e95cf0a945184aa5921624d415388ee949f14dc2b34a418cde417a50ec1f115cd25861f48a1d054a29e22bbc30f0af215dc340867f12c20964041816716291f7604b82588c6b003c31a87dd001e29040fa830f0aee025c12c81af12c12906007815702fa29023eec00f149e055c337905f0fba2d1c04b81b381a2317c0648f190d0219fc0d94a4f8cde417c5de800f02ae0c3c5e48a4f0bea07c4337905f0d222a945d884930eee1ebc37b8bd106722a8a5e8c1f10ca52f260ab866f20be076a5a3c157168d2ed62b284be949f293c1588bb496671a445e78b33154506ce5e88fd104ba00740d94bbd82ae19bc82f8bb3921a248a5a3c00f154b025c520cbad168d2586340867f12c23ff411a4a2587d22ac2486c90d1505259e4bf82a512cd24fe0ab8922921b0a9451248f194820a94552400f8cde417c29488f102ae23dc49d85290a0e24340f88bcd127e1a44007490d85620a9451148f182ae14a447b8507127623c45de890d0be6183c3da872917662f244844bd1819241cc7e84bc996ce230e15388c2949f2f245274bcf92fa2576154895c95472a8c1548a1a979b0fb45404bc9855227e25e1c68b060d2ef6349868f12212ee63fa82a70fc52ed61528a0097672344549891097630fb45d7ca23054a2a02478c335121207cc19a88f10be61b4a549c1eb0da5243649f88f1921a23c249dcbaf127524fe49f82a9054a2a4a5d7cbaf05622eca49fca13056228d249dcbb1127d243648682a7127528e651c82a515392ebe54d82a5146d23de5d788f715420a9451e48f791ee3f3a5d7cbaf12892ece1548a14976323cc153890e975f23dc4894b4b802e009406944b78cfa12dc1828b4b1fcd2eb6008912a9753303c16a4157812a055a5d3c687153d) (ReplayFast.packedGroup 6 0xe7461a84d500860f341bb8c450e5a08dc352849d176e019427c8c0b02e22d1454b8b6e80132cfc01d8009152a151c59383af189e2a8c60f84d508060de439b86c709120304160809d179602d46204aa38a8e2c9c00483a91529122607f8bde80132cfc2a38b270912307c004911705be319a54fc3a9000500261d480088913151c5938b3f0076135410786ed0e6a1224201c40318ce3e4462c842107620022201c42b083e100c5b74a9ba1661eda466c24517bd151e59f803b17be091407d88cd1882027406084430a8d23362428487016a2f2c46684cf190e3192221c48700b2016c2214a9785b22fe254ac003048e2f7a547ca8f1afe107c6bc4a8f88561084754449789be4482135c09b043b2a3c24b8495043a09aa547c20f125a1b9c24c8f2904d524b6496820e940b0ae42fa8617140a2f6a543c69f0b5528163858715168d1db64728f7714091d963b6876494d731dc63f82db18e51d5e0f6900a833306643ab4a69a17618fa533c47921f11d5e0ca802c8c57066c83046278c4e18ac25f474395da2b52240c48108fa2b0a059c0b3078d09b602680ab01a506263ab8742813f3ca404f826d03121a8a1dec52d07792996377800c94a711a421d467183e619c2528c55d20b5292e78982349493292416f82db1ae529266a282dd1bb122fe84182d0914b0b746e048a3914622942ef88be9147178c2ed88a2948717342e48682947710942158d4e946f2afc2ed8abc9467364416c8ea08eb313e411947318eb21cc22e0c5c30b821a0a518c68b08ca178c30b90cb091528be06e9010811307e404480cd0ed128a62b185ac944b157c5da4a0f84f640a22cbc56d07d6165a504c1ef2062042215dc2bb05e52816158903291cb1a5447249a98d1e0fb447287770ef21ebc3d086070ccf199c2cc48e583e20fb4249440d99ea0b74685407d881a115203dc07d000201ea469c8d31352239415289ca94072b9c55244ff89fe1a0a311c4a5096a188a4fccb0913f127fe07e8d2291a727fc15882a711a527fe4cf82a911b1063e0a48147069a3fd40f3818f20e5188e3118b4e93f327942f189f693e7273447382b113e526f611c8e30853b082414e49a783de055a041c083165126560f7835692ff05740bf49799cf23a242138d648c87190c770486d90da39f474a842b1ad125d62138e7a915f39bc4578dc28d771aec1ab49739cfa3a3c2108d6892d31c8c38f870f0e2a2ccc17949678cee19ac2d549618a3a148c31049478cee19ac2d7452582ba0c2228fc51f0a4a18824a0c9eb13e2118c4ab483188ce20c225bc4e5096d1f3e22c87ce8eb713543ad433f8a960cfa49fc691174d24ee3478a66922b15cc831490d899e123a3b8c5030ee122be11e8e2291530ab415389a086e73d141b948a1915222bc1fe88a090c32bdc43048f7853e288a479c4231a5d190e78184211b55183630686431aa9183620f842b1a99055630681551fb51e9e3d389d690db21b46b784251ac521b621484271d05219614f82ad146121866e58e8b047a389a41dc3f7022920de0c381851379209634a899515511da6071811089fb20dc41282490476390a117c4fd045d1396272829f055a28da2cac7690b2912de25b89c88f4f27541f389d082af40cc3d3815690733c445c248379962329411e8cec906311644aa482f80c63e6a412ce15048636e205fc09b034602fa3f9cf191fd11da657a8afd0ed11efe4d289c7054e278a3dcc4d11c391eb66c08d89083e36123b0c4c91e0d1ace3b08c9d0d6633523b0c7611b66090c6f64761849208ec718475b899a131c70d47418992133c26a8ede8e7b038c57d47139d3610ac6b646b3847a32b2356cf5509a61354741467f8cfe10ac2108ec68cff3af42118eb68cc3016c3e646538ca6322c646841f1929194e329842b084233aa329ccdf0846336a321c4211c2518d62c58cc48b2b187466185951931187630e8fa71b5d1876124823b1c5518367ed8423085639ea2cac249047a32aa2bbcdf51a8a108c6fe453383da41b2272ca9b0546285225bc9ed054e269a217c4c902390f56412882710423fcc3fe43b58f6e00dc3b04341807e322a19fc4cd1dc50c1e22e8ab6857b06145a1428b8d2618341ab42279b3e107c6c641b38bea0bc20abc6970b2d05567a78d6682a32aa480c859481331a54330406183e61a64816400f832a415a005c0610cde417c00781570cfa002c2cf85630ac202640a8830f209e2cd45de81550fe615dc7f385c70bb643fc07f8103012e31fa0aac061001605441878bbd0cfa15e42b0904f0132158c337905f001e258402b80970eb5054604c806100162ef40a888f10cde417c53f41518ac615e42a5866f20be15a40f889610c6a06cc56e8151065e0af20a8c9690e8225d204cc0610016167404b8099061e097a04cc93f00c2002c0ab891f0cde417c484869108fa158c2a5856903e60264197892511f21ee42fa871f221a240204cc6910e561c843d489250bb6280c3214061801615e42ba800f03ba19bc82f86770cfa14cc1ea830f02ba413c11387130e7a0ce433f87ad0d5a12dc04c80231f6a196c22b806114fe28e42b4867d067e0a940f78693141220dc41c8a2912c628cc5b38483030a1c9c38f90b70d662dfc3a9861d0c3e05440aa80ff017642bc1e940618cde19dc187867d209e07740ae85750e7a))) (q (ReplayFast.packedGroup 6 0x223c42e887f11162a7c00c802b0602223c42e8a0510852a7e30b81f313f51dd6200885d0c2e1dd242ec40111251dd6447888b10fe07b44fd8892880321741b784010eea2022353c6a700f11dd642e8a9f08ae223c43f888b0d2207b47ef87751f162cea42ec8871116217433c8aeb88b221fa56fc3fd15bd04de22e813695cf07cc2f242018d22080256ec1f7019e1da2554c3ab0b5d229e2f988a6915718ac42c406780ce22aa258c56d09612a966e188b995323992457c697054e166240dc6150d1a18fa23bc62b08ed06a634581a8902313541074803899a15547a287b6843f13cc10f4241848222ba3ffc36b06da2a2a013c803103628143ff4021902222e440d401980560084013801905652a8e0b88382926b07ec186815d126a0c12180c30d02ba0c0242ec33710b9122e348848a917322e422e88b29543397474a82db1b9d2a7e1b6836f17492046408846308d222b2408c81508b6204244fca9f08d611a444f4a9f901a119440a47ab9a7a33c407d8e948e9f40743a787aa8db73d741d58ffa8bc7050c2f186da84370da41b5821b07652a5e2c2836b06da03bc1f14a959dfe10846d24a8b8af20f6a3ddc1912189069e84b9069210104de0c281ed0d2208043bb87730eea1ebc38a8f8b1ece069c16e8136886f185421b86870bb21dac3dd4a1194222752534c919055629ea524c1fb0d3e0c341af4a3783ea2c62506c91f055629fa4cdc46b130d25064cd89d6906320c44a047318e620fba3dcc7b9141a0a844844a3385ae1eb225cc69f097126864d088da9423253c3c789da94170c347f2475788ce1d5a3bfc1ed08ba1dfa2a2c545065209e2318c4490c61126e4e989db0936253a134ca4904d12076414881d054e208229bc5370a721a0a4d0c9c5054a2682500c46513b527f641087db054a20724f9ca2d162926f62518b22933b1354885499b8b1220bc15888da92cb19e447149358cda0d7a497c2ad121515fe2bf84bf0a7a0a623add0c30a7e1d6a495c2ad05562482417c909105e2712489c8d1054a25923adc5b3052d1d063a0875b1bf6130c6fc48f787da1b5a47ac0ff14d123be4f988ef055e0ab448948ef928a0aac55048cd926a278c1558a8a91530abc15889c690cb2ebc490419f807a0dda07cc19f20fe03e23dec86514220a8c54547ad8f5a0a8414f890a8f5b284415588ee8f371ef43d6879a905f0abc54047b985560a7c47647ad85420a7c488479b91ea0aac50b40e581ca037c1e2478d898e13b42be42418f1a36cc1208dec8f1b091c4de478b8af6002a3a8cd15034635421cbc3970b591bbe2bc83888d871d44472449183da117424846a38d363fea33fc15d0f35199e73182d91add09a61348dfc823f047c5a6461b83f625fa202c2770c5a0caa1b3c05b06ce1a9435184052231049e0938b1e8b2308cc38180690531160679183bc858b12941624547802601148204515849224ba25cc1fb13f912ce253856689630ac41f581568913061418e44878d1e1c8c39287af0f42199c3074447805e2c2c11f8b828887124484f84468807198c18f43d185ba37521d7c69f03f90e8611d8cb8867b0aa42b7869511ca0fb483542e58892103a16bc67f0f590b0651b85e316010ace42e885b00590a7629d83c6850b0a144e28a0d05462a02142c8a911ee275a135c0c103b909a65248a3284cf131c3dc425389ae159c10ec4ad094a14aa10dc4b1095214aa080c4b3095614aa060c4b90956159a05ac20b053901de2ed82e480bb2f5c017821d02022c5c11f805901820b5c5f5805d184a02d45e0852f00ee2e2c2678035041e1b9c7948f2104d20ae410d421d81820b5c5f58bd7016a01dc02e8c2506921a04339834b069a30842d5858d14160ae4500410184ce2f5c05a807706920d346018253133a02d406082d717d62f5c03b834b069a0ae44cd40c1816a017408040b597162f5c13d8b3d016a03ec58b8267043a0d341a48bc5182a0174612852d005e243405e86e70b1a3c84610892b018102d605a826797ae00bc11c8b8a843b2f5c017834b068e087414f8213148d08761a68349178a305402e8c2504f62cf42968bd7016a0aa45c580bd899e30bc48640b584f62cf41a68349178a305402e8c251716243401d861b0dd901765eb802f04fa2f0403b805d162e016411f827f167a2c141358b8a80bb2f5c02e827d005e09fc59e8b8b178e00ec10e405d97ae09f403b8bc1005e2be419e8c21048209fc59e8b8b178e00ec07c80b50dce1bb4375806300be017479486c50e0e3044133828505660ad405e859103d606141e8428581fe0e5c60c421d816a018c060c39d182102d65e0802f00ee08e410e4077805e0a145e0400993022afc2348ab8800300045ce4005840a026c3514003840620ba000c0090006132454a8001000a313c2c98bde800b002454a8003000a02d460f848707460fe459380f308861602004c0b5074a307a002c0b5183e001426483a5000500162c480b5183e030400080030742313c0028b27006a110c10786ed0d7a01dc0818bde800b02d460f858901822a7c000c009016a307c3618c41000a14543c587930d4a1bbc107800d00022c9c1c88c350f1a0f341cf8c4e81832a5405a8c1f0752233459340b5816a2c9c26a88cd188902d626a8043016a2a5461840b5875e121c0048485016a3de462040b5989e) (q (ReplayFast.packedGroup 6 0x1b243658f930e2a1d347c59081145e43cc8429021034a098c02f82bf08c605043558745224d1b8e37189fd053e1f8a41ac563105f034c0ee46e3816a0a0c15089fc8c770ce4135462b831a0702302c0ed005915fe0f889fa8633185c18c4443830e07b4221451b87da07c47e14519848e132401a805b020618ec60441c3933225b434986050bea070a27fcf410c5513ee371821e892b146c24a8518831713ec27f402b831600aa00cc0190afd20b600c8a24903f006486346278032189a0ccc0190331063600c818c8a3f006428f418f8032063a40ec01912c1206e00c8a508fe700643f9414580320512048c0190121154600c8550902b006487b429b80320a6a409c01920e5204600c9058901f00647f345838032160a310c0190c41203600c8f1a9013006478c402d803200b225fc019097d100e391871f0e1e1c54201440d881a345a3ffc28f05011fa616d8e2e8fcb0f446e047cd84121f062ca817d04811eee198833910011bce106820905be1bca369c7f103e61b4a243c511090d1db626687cc8c3719dc2d8456b83da15aa0d4c1ed035116f62b788ae8a2f16f440e43a184720e8215dc1f30ed9053e0a782ba810703ac04142c7897a145a0c9c193058d111e021881085cb173417243818702111a133c4d504cd0656186861a80fb065403e464180320a0c05a8ff48ad71a2c32045538b8a15aa102c2050aa51e6e3488ae48a2f17f428b461d95ea18723b2c1eb21c11816349860480d7404c0354669816a19a415282a910dd19a65dc80b48bc700a400b814a8b7b02d414f82a310dd14c618d880f08b6204a278c6130c2a185c5834265863e099419043438a52096218dc46311090c660c285e2862f08341048a0a84cb0994278420b816e1e6a05ac8350412082c2de80b485db1a5401342eb84120eb459240b585d620d405a87c107f10bae41a82eb062e2c0c3b282ed07d21f043fa431785d61eec41a83171606441c3ed866f20be1ac43f14317862e0bac3dd8835041a08241059107052a19dc0ec832b0632207c4108335066e1ff436b882c863320d418b91070cfa2dac337831920be20fa18cc835220e08241058f3b062e0bac18c886f041a19dc14a81d90656212434a82b91c9a0d0c06a856903e211f44398669063614c443347cf841215b604b82548633290488343178d620baa176c0b50412082c79d889a85d720d405a88990f76209c3e088b50ada120c106820904162c0c88382950fe21d9433e866f0cee03540ec8b6b0656211442882eb20be21aa175c343041a082410582b10d2e07bc72d8e4b1c4e0c5c18c82eb05da3dc23e0c20904163cea3ddc8350412082c79d8835016a2c0c3e087bb0eca1fd41f4889a8f77082411b87ba8f8320d45818237041222d43b287bb820221823b2c835016a1eec3b287f08f7720d405a83ed07d6226221dc43b204e1d961f387ea896307bc25840b581de161405a418b8eca062a3cecd6d1ba60b64730479b8a9607723bacf8b0e420d423b3c5630c7f2d2c0ee460788c6206a2f3c4bd095617b225dc0b703b912a608082408807100c179436d83360db223bc693141101fe00c81f908ee01fc87a9059214511de00c81151aba038482c42c7858e0caa21acad115620f9c56a42078932081a219c42708423b12200ce8d1aca0b7c6e543fd83a2076406881c086df07b40f581e9121d0db6106820b0c5e0caa1b5c1eb03d21f8a1b4c79b11a50cce22a844f0c4a11e210dc9e112a2271c3c789e684032334454892f11b9071e417892b1281019e26b8566805717ec56f402781b20fa47d78b5c80430e847114019911e21fc445821b15d6220c01585f300421fa40f884330eee1d9c00c84351012071c013402180ce006600c884d06660082033c09301e6223c44185f30056222c10d8aeb0d220dbc1b68019109a18ac1b4836b101211c41008ee51daa339c3bb805b0f9a1ebc26884c70c0d00ae015887e8043224c010887f08be086a010c87f111e1764343802100320db41b78853114e18ac45686150c7e1f043d78b2a8043019c0108615043500864478067004221fc232848b0d22228c86543018bea2caa033c8a310fe008400c888f06da0dbc42c862b1166116424587770f5e019a10dc01906da0dbc426862b110d00ae3ba87e4804321fc3dd8477111e1e743dd84bb0952179c010836f00563c02010c01906da0dbc010889f115500ae1f28401060212ec25485e70f9e0f3400c836d06de1064015884f0c560ff2015c36b06d20dbc76e817306da2a5c3ff83db0436002c01547cf86d60dbc3e78425083e3b923e7c36b06de3b9c20c8ee88f77222c40688930f9e1eec18083e5097612a42f3836b06da0dbc2328ee91e020f341fe87ff151222841f687e887fb22541fe8896901b1dd4237440180320db41b78401111e1e7425d84a90bce0da41b787e51db111de00c836d06de11dc4264301897612a42f3888f06d20db4180879d1da50c0600c836d06de100425d84a90bce0db43e7836f1dda106423783008f9f223c3cec5d911251dd600c836d06de1006315884c86030da41b6836f1da23bac20f8eee80570da41b78e951d1e107c73e40278f3a223a00cc85d0eea100418a888f097600ac1808815101a2a7c00c82d5126a009a180c88b06021eec447887f110e1f3c441430186da0dbc200846f16b6) (ReplayFast.packedGroup 6 0x3dc1d48171073a1ab413483852072067a06ec107004a02ec10682090cda1a7c06e413f820e000c01285790176083410485b120ee19b406ec1250a4a0372092c0b505061b8a083c0250412026629487dc80530b7c6b84025817600943fa87f9005202643ed8101020d026610487dd004a1fd404c80290ff20c443f18fc70e461ebc347850716421fb204cc029004a1fe4334830b0fbe0cdc19687fb140a1f82014c0250f9e082425487da804b0094092820d041202647f2830f02021f34410882700520182083c20d0412144455185948133009405d8125020e02d4104883f108e03740f783510e4a025c3d082590132141c2de4125816a19a415488bb066e0cd445e8817168222d2083c107004b009419b826a804b009400b833501a504261068e5b1d1a0b6c6e5410781760ba433480dd016a017c10c821300060f2c1068209012e03dc12c81070212370405b82b910960cc4135411f841a342468c82db1a45042605d805f00060f2c10681071baa370468482dd1a8206e45a54107806a01e435b86bf0d4a1cdc24e81d5020e0b6c72b838f1ca9041e743838f1d05037618980dc80bf0834104805e81ef083403140dd841a036e7398dc305b6394a062c3f11e6d02ee25e84ab0bd2195419c863e813f07c40834099911a1f9c1f68888805320a43ed83ed104d000e00180290fcd018e64c90d5196d017e71087e91b5d00a643b83e91111009e50287f8800702d4001802901ba0aa436180610006018c06e80f7005207c405a82a90ade409406d805f013202d405d83b707720d9406b82a903fe009c7cc851b024a03143b9803100b6130c275876b0ab23d343ca8619013e0d9c2224027816a02ec0f882a908ba10fc2208027212e1b343bc8aaa804f0d940f880b501ae0aa434a847d0ade0d1419e8aab004e130c3b98f7b0062016c7c987150f0a047c132828881770ee40f880d705521a542b78fb1034e1c147c9877b0d9e1e7c248810921ae166401884c3171d017e06e800300c603dc8128029016a0aa434a856f00be1c143d28fb121ae166426180ba81ef227419b885e81bb018c3fd80dd066e1f8a06ec0630ff61fac01480b5000615bc153843b06b207cc0ab87270e3e1c943a98f930f42421484085bd09860ce43ec845d0177449c39c875e80c7000c01480b500c602ec153806081771f8c19a87d9069e1b5c3f04063800600a405a856f055207c409f809900c6152c05a846909760492031c0b5055215bc06b8695017603742cd80b50552035c2b781f101ba1c141448fb10a9a153c34a847d0412141c03187550da2042408380730486016407b82590fa1018e05a82a901ae15bc06e870505123ec42a6854f0d2a11f41a281ff204a036c1b280a300c6053412180f7212e0494364845b0c6e1e1485a85f90bee13ea0a6c0b5055207c417640f78e3202d41a281ff0062090c08f8bbb0c2e1b043c4809f04c903762a681f10ef61b3c3a990f10212041c0189025013a03da05dc80b066a217a02fc77b11c900a6001802500be1f9c014801f002e0374159405f80be000c19a8589169609aa02fc05f0672201a02fc7f100be0cdc05a8003055206741068025002e03742f180bb1abe350416d86670caa20ba05dc14310c5017e00180bb10ee22dc24181e9016a0aa42b78345041a08243448851030a185c3eb805f016e07742a584a10b2e423c3d285f108da053417783091089060e6b78d5f05b6350209fc00301bb02d415480d70ade269c1059048817702ec19888908177000c344836d062a02d42b78589068a0cb4334836b01761fac3f787e3090603740c3861508c631bc1ab874f0a9e1c9c38f871d0ea63e4c3c2900d122a4204277813e81770db418d83150052007c012801701760aca09fc5bb040902ee05a80d70d1215bc0ff89a7209226542a680b901761c9c38f86d90d9e1d4c7c981830ede3ec414480591f8a1bfc357836301b61f52001c1a5057e04fc44481f10886127c0018337065a215c2348ac710a9000e0f8847d016a035c1a287d310be21242b9836d066221a443a818708ba102434584f10006139a24fc0b5054a409c234845d10960db419888b0888702d440087bb06da0cb440c88050a620a948134003978643ec3b984430efe14b43c285e1000504fe15f81a50fb21fc41a787e08007175c37983b9028204fc2778002869f0db43f7845d065a19c43f142bf834a1aac1a787d90fe20afc24f434f8d5606944468025002e2224365834f066e20bc30e86cd0ef2201c20488908c3b07c405a80d70212187437087448c3b01cc104861c8d970c540d286cb0675187630e85a51f091b2e0d2876711191aae0d2888d016a1aac15082a50e8a1b2c413910510d51d1640291050ff91b2e36583370dc31b5c44846cb816a1aac15281a5111a1d9c36b88748d5706944468025002e1f643f882bf0d5620d43fd46ab862a18cc19d42bf866e1b5c3fd41a5866a069415f87f1093f01843f142bf857e127c0308339116d127e19c8874857f02d4444847d0d16127c42f84f10ae60afa24fc68b033a02d41ac9027093e1c9c38f845b0d9e1d4c7c9876f10ee00c405a90852102028c79c9126834b02d419a81a5054a216a15fc0b5068a219c43985f31f4228720d2c7f10fc60ce43fd87ed0ff2176c573405f830a07a424180b501ae0d140ff81070dc2))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc4a387b1039a11e429f845302121d7a0e1c76b16ee1dd40be8b0d019e1cf413d90290a0e1c0c0e18a9d142a27245268a91127e0eda0e1c4790386084c569846b0d9d084e3af86e3136627c45a989ee838725b44ab89630426070a3bac76b1e8d1dce4d989f113de28144df476b84fe2c32343c6870bb6182239ec73d0ed61dbe13f8b7683c3203c0f0476d8e9e19e23b5c83b012a1cf639e8767866e0c4a3b2c5631e8d14ce299894c8eab262c56c86d714e91cf63aa851d0e7a2c34067809302ea11e42f5874f09361d7e2e08cc11c5208ec6e745979dba165c7f882268eab05f41fb905c8e9f0024232846713191d361228e148a3f147c10b4065842200bc03281cd06d510ee09e843a8e8b19fc0fc836b06f608c2010c0211b86327411f8db28e7b07e41fb873d20790e862bd822e804300841d0824519591cc65ea8239170d1c9619382d08e3b0dac11847198a4612fa2e0c5c1196208e46524705864e0bba1a9c69306a50dce26683730aa9186687c84130c3109ae017826a8dff19ac33b85a88de743b44a846f185be3a62371c9e10cf2271a370ca7b00c22ae236ec46708ca256a084c10915922ae423089868db3275436ac94f0da7119c4e9418b8766062c5c846d194222712367cabf14f626043c78ab88d9b1f2465d46cb9c8e39ac7118e690146399a364c04b02511b0e12184ed0de210c229ac04309da08f40bb43cd80b61db207ac7311f55028e29a80a3079a2d2407a460380b208ec30143ef869612fc277828702c106261e68b5903120fba360c4b50c011ade4ea80611389180627b86008d5f131c2618e808d5701046a04691812a20ea33ac3050cea19b433e88328d07119446e467589de0c1231bc4ef209d074e0b981d28a9317ac326863683c3152425f41d382ea09520bfc1d303c205fa2b9c57304a919a61d490528b83091411f8db8810302048234193a06e00b42e081928ccf1a3c307463f8d221a1c577433f89a2135419f8e1e8c6f0acc2f64531865618a4298462d89b20acc2f4462181560f8a30ec38504d21b743ae457389f20a82132c349042e09942b9461b8c520caa30cc62f0f0d185634d85aa8bff099c13445f98c020c2a2fbc2bf1e59178e0e981e302211786335861a8baf0acc2f684a30c0117463d383ba83ef0dac11641c183ee07022e0c675064e0c222dec26b054113c632584f0821f043c08681e68b7713bc10b423380d208ca2d8cdf11bae0b746a1459b8b3637dc2148dfc8b37109c2158e188b33109c1134597844e10ac76e457d84d2383411382d9151d15ce31484be8ab3232c48589330f1e24e22a7c3e914f1153649c893711f6281448145438eba0e0c4c783848a6f40bc33781fc8a6318b425f452b83f604a228dc92707ce24ca210c421085634e227dc1331e5913ce67d8d07083e33fa278c651042d13be2ff85fd097d13ae0cc845289cf03fc0818a6a881b03ec20644bb842e0cac14386008957192432782168953092c0bb44a1869a20241bd411983a6078c08c40f1815a03c224fc3ab02291246108802f050e0bfc18584be890b0ccc2384483849e3f7223ed01307f111b62758177898e15f20b3c17702ce0bb2231c4a3046911760b4817903cd116e135823488b306340f34445825a00b221dc43b0fc9110e310865a888312d4168443f8cda19f42d7443b85be199a204c52d01790ede2fa83b687eb189c2294197832e00b21e7cd8305b23a7a1e1c24515310ee61fa8f36876f084c49443a983a241921cec34b02ba079a1bfcedb074e33b21bdc1f901c6079a1b6c34f048a091c679436b80da01a40f343678272174459b4157806e055a07cc4ed01f10d96347851121823cbc3044227844e0d946d184251b150d9620c841b1b21089e1138da6816302c40f3434f9baa3a641248cc6867b0f141e1854308a1009614788ea80030004012418b8002062a18dc001117d0c5e00089f28617000429b430780022db2177c00106f5063e000818e85db000451642bf8002290a159c0010b810a860008a4a82530004094429380020dfa144c001079d0a1e000908282670004099427780020a4a135c0011fa509960008f72842f000434141e78002079a10ac1eb0eea1d9205fc03301fa02fa105cab112460fa4568420589e61e020ffc6e90d522fc2090c4a70a550016090800481ef12bc2f6400181ee42b400040799ebe00d402c823b00f1069e1278be8834b0a0413b833a830f0ba4169415781fa2a6a013c02715b504fe0f985f30ded03de07b8339027d0536492845b123904fe2428125824a2b24569845f15710496092846508b22b32092cabf08b62ada08fc11f15a62b242318986823f047c4c6845b1309047e22e8469159903de24280f70213042423383068213261422c8980820f29943c940f7930e20f455c40dd85aa0c2205dc0d90ae60a9414340b58d36429202fcae105be2982013c3e907d62ba2012c3470d3e290a001c107016a000c0928337065a0c5c01282a1104500963ef87fb004e1f82001c1070176017c00180b51082084c4114003804a000c1f8813f0a0e0834104831702ba0c242f880dd0fc61b4c3fc40dd841208340ae83090be20c5c012800307e204fc283810701ba208436a882a81bb08241068fe50176000c01283f10212017c2bc80dd0b5e04fc1e580b5042e085413f811f01fa) (q (ReplayFast.packedGroup 6 0x60c17b8312907344b41d948359baa2a6474148338b2a1dd2002c05b000920be684899d1a391f863f08dca90571a543c448298016060a413cac11b963a2c1248cbe904727e43d547899b9e2a6473e46959b9e3a4c1248cc08c8f205482940af815e2e1231fd0130c7e07e41fc463f8ed211f2268c56f0f11026e268809a800b001439646058c7e1a2c34a8af081d303a430243e787ce2322292c525062518c641c8c86885f356c21e8653085e15da2e6c6470b9a18c2276c4ed125920861448f8082af099c26984c91dc1026e04d8156903f00745a246f38de6278240ccab9157629ec15d8918902f25244a989550056252a181c2d106060c6a29dc793119e0fac4c840b38a7602ca0c7c22902ba063c7e8481390263f42321c1b108f10dde1bb85548a6b260455f8ab721f62ae221ec6431dae368420f8d8e80f310f419c80790d6609742c485eb13f23af47668e330a6a37c2279c9d51402274a210c4f3084223cc699480f8cf2247a21ec07904ba10f23a7ceb5083e3afa21ec74f0ac601e43a7843d035228a41f2869b1ff6019425086b68e9f06a403c825d0da210f603c86b2886f239c47488c111be237421b88e083c30fc47b241ab8e9e266c5694079875601e2058c2c11d9101e6032802104aa01e42ea88da80f3095403c81e104fe06a40328003016205bc8258813094206ac21e8f5c8bdf13bc81f41e18352095403283a90bde128403cc0211b86399465c8e2300f2111a058c16f02ca0782056c0ad01610bbe4bf812d05dd202e03284a0900f26c44d58a31136918860528620900b238c46088e90ad6235a083c10717e1200646c86b111c512364b288d888a30cdc19687f086ef3d141bb42d7815e079a103c2d70dc505de23c845081af0ddc103817680e30764038409f891a3c7404f909701ae268a369c951138e278436990268ffb0bb406947fb99ae0b7c64447f9857e103a3face9d1bca0b6c75e461b84f6186a3f8c9b9129e276c36b89d48fdf1c8c38791028fdb09ac38e47e98fd23a7a3f5c5df0bc903b61f080ed206d175663c85d51cd51c0e27782648b2313e42c8416182c21c0a03ac03700e91fa676182db1bd10dae1b590368c1b10a416a4145828a0f6a2d4c5a91eca14fa2bbc60d0aed1f9e57988ec80cf0c2c033437389320dca0d8c1b70362079a1dcc3b91cdd1e160cc84548eab06d40d781e68b2f271c3ee806113c110d621a87548547257c1518988885304c43c243b98b1639c2113c597044e10a41dc47d38fa60a023f2c24713391d563aa8ad08fc7358c20c8d668fc32a6473c47cd87da1dca0eac7cd03a91f7e18182b28fb714bc6de47cf8fb61f3a3eec9e113c60fb446e477d8a7e1df201cc039008200f467b47db9f2e24841f48aae8fb32a6409c47d782aa1f5620981828de31bc46e847d384de0cea3e8c71b05a91efe6b282df1d191bc63788d6a830710ec0c145bb869616ea3bec77d042d1ef63de87be8f9f247c55683eb159d1f367a8849c824312bc09047bb938e1ac44f047b99ce635842158e648f5b19c428b47a5957224641f68aba8f432b3c1568a7e8f3f242c7ec89328f27264c46883e9132d1e1e4ac89f513da15ac4e040399a3a00e46b1476f93ae236c1f689d48ed72624288898a8ecf2af44e98511157512ce25a84b28ecb1dc4392c50300d51b3e6b58dd105b2397a282c2f7050e14122fdc11b1e4a449a1b2c5fb06c903760ae80dc803319c400c418f83ea063a35ac6930d691a46883881e853719c414d45838ce2160a2e7c5cf0e4918fe347863e86f70d341bd415b87d64092041c15b010519c65818002812b023c0438095000600b2135c21104d510de23084368b3335846e182df1ce5153e484854f14fd14ce15580608a0b158403280031036203c28244a18f7226821fbcab9154e0fa448c43ef9ac6371416c8e5483c32e5417686730b5d070e032800303c106a634f8f7c80ff1eb403f41399d06371416f8d6280ff271c46e82a5134901f64f089e703522542032c3f703f201f40ae8b0d00fe070c13f827b0b5a10fc814830900ca40da09ac2810e3609e203fc3f700fd042e338853280ff01f452481f90ed608340e185ad00fe0054011801d059604b409a813909420e7481b8b0d019e042c1d285232236203c05a84790da21b3c160875f044e0ee620e85991db10ede2ce85a309f20fba1d7cde9133a3ad20e1c76f0d2101f603e852900fa070c596407d8ece1d941d78787074a1c0c06680c7019e158c34d83b903860fdc28e8aff07620e6405a894708fe15d429f8a5f0042208c25f802d00fa11c436c83b68f0f0fdc84947678ece20ea3c0c33104f11d9e1d887658eca0ebe1d78a0f0ecd0ede75c8deb1cda0f0c66943af8ece0edc06783ae876f0edc38181c30f011e1609a81e68f030ec4010477f805e2f5411f8b128ecf1d9c41d47799506176c542477593aa1ac44e247318e6200ba3b3c3b1076f0edc13f8f46876f20ec0e183b7202e443c12083b7065e0ebe0e183af0da10ede7a3827f076e20ea39ec7730d62114a1dbc1c3075e0edc19d41178cf21ac422b83e5022d114e4e689ad136e28144e743b783860fdc7e4910f0482084e4ed89af137228144ec412380b213b409141c38386158c5bb876703871dac5bb873d0eea070c34f832d0ee62c3450787030ed60ee40be80c7019e) (ReplayFast.packedGroup 6 0x12c487345d78c7a05cc1d9877100f1173680f8108824708fc091451b8cd6146a29cc5390b99111610684448a57000c032888c832720340c944bb869212ea290c66d0bad048e2c6812289230834248451b8cee1c12254c3470a55015601b84a8804f0154013851a897f148425f40bf817e129c7e645038a420ecc28182588a7720e412c4387870e02521f3c7930a760fb43c983e70a75009e1f6802689630e6c25846a1820603fc63e44b18732097a04dce651a36391c65c8e73013639aa16bc9c513a2275c25888da853b2f344844201840238ba059c0b305ae0a722c1c30f12fd15de1d7874f1d850f8e1608df115323af21cac39507c514f67ee81210b0505460a889ca8a1b43a47ee80208a0307c458744ab87f2125e3e7910088470e941d3825e88430eb4815440188520b3a1efc2df19310f764928a8505622b5a1b0c2b112b9006624f83a500310c2e127824d061e0f7c14b83db07ba01a45c642019aae0b7c6d74049874e096200cc361093e137c1be8049003210841a5820106d210042ca84230ace1a8418582f90305108e24f84df0ede0da41b080030abe0ce4198865904ce1b4c4ea8f350daa1312200c2f7030508061b0849f09be0df40248421003242ac211859521861dbc1fc840111de08042ef8efb19ca34dc70584c90a19108e1b0849f09be0df402490ab05ee1b7413e863f0ede0eea210c019062510162108ef10846365a00cc49f09be0df4024801500220d8412c8019061e0ce424b8a4f0ace26f425985390a7a08d4796829916b611bc1fe4019893e137c1be804904b200540088361061e12ac2b389bd096608d4169801903b2101419d44ab89be0df40248259042200bc0088577171a08d428084aa8aef137c1be8015073e09f41989013059e13da2a8ccc101fa347a262ce8f1ad2108c74a445f99e23ba470c85191e0910866ce8ef3083a3be20c8c2b112e102fe7c18191017d0f861118550829b053422f43618c7a127a133c3610625055e59b84af168903e60ab82671bfa13146fc40e982aa10842bb8d5b01f210f204ac0e907c1023e04780950c3b09c430e457d9cfe2a646e8449f82fa0012172c35d0d41078e1728a7e828b20c437940eb9baa38bc11d8cc6800b09fc002406781d6373a002c1e3000a094c1888005093e078c002825302ea00141cc83ab03c60c3c2f58067065e000c26b84b322420b440a284f78f9e0eea033c6a106760d24259860100cd078e19b827f000a127c19c833103c6001426b8f8116620c4c27b834b0955078e18780050c9e196432a827d0006148441683ab02ea173c3e790130732078c7b682271031078e0c1800b14060f842be81e3057d173e1dd81cb1e7a0422249c59505ee1b721b6c36d1c3a2de4654431983d20c62149ca3b1aa90016002834704fe0cdc196835b066a0c3418882931ed63dfc2db83e503ee1b8a149c00506220c3419a832d066e152c14983e507661fdc2ca87870f9a2012149c00506220c341ad835d066e0d1c249859502ea17ac36e83250b9e0a4a249c00506220c3419b8335065a152c3b9860509262012371c5950fe11b763c8818289271dcc24989f713ca28c44e144938ee607c424987770f5e27e430585f5100d1b1e4a5895112b628c44ab46ad8dba1bca30ec6410529117e22f89328bff235c46e88e91462238a22dc45b1ad1117e4a1845f1279165e12582471949161e6898d3b0fca34c22b7c94311fa2814482451794e2281456945119d1234d407d8ce088fb321416c8cb688b7323c07d8d008893194c217c0fb0841106e1588a7a87eb39ec741841b1cf90f664b9841d12e9032601b80411901001613e80048183030476d402d81920344016438985ee2c6a037c50300de0e22002c27f00090e263b2806b16390bee3ef85ec852f0a5c12c4151904a05442b78a190a22267a172ca21054e2b3a002cb93000906de4ce80c19d9e145466e4005800a0bec0ba81b720a603842c385b70bc60144060864706f603cc25986a107120cbc0e0845705ca3cd40d0859504b210bc37142e582760b941ec828487130cec23c8619081e04ec113832707b21ef20dbc11507ca12cc1c4832f08f206da1c4c11507ca060c79a81a102aa165412c87ba85f7001408a8659066205d417d864f0c92157c2b285870b6e178c0bd905306f603841ec87bd07123cd411343d984b20c3c22d43898a2e0c4c3f6836189de149217dc3e5036f21b437041b18bfe1872075c99d1cf900165c98005036203ac12c83b3036e0a5e187912c81d70da480983b3036e0a5414b80eb071106de39283b2836300140ba81b104b20bec108802f1e1611f41b0865908f226f45b481b7061e0a821b0c39304b2089c1b3838504d21d74133805b046e2efa17dc47d140506c6002847d06d102fe7e68f83095e0fd2002c175000a100405f8457036208dc12c818302720d9c0aa879f105e267407e8c988363060c1d981b10826055205fc4011e161ab4436882b030604e41d983790e6e1b1c0d88237105e26746de8c99017e35020d8c7dd1f3a1652002c1750b2e08dc12c8211005e00140aa886d0cb211e45b4846f07f226f40db844920260a8435082fb05fa085c1ec81b0800b3c2c356882f0726060c09c836706c226741bc8dcd1b7a32646a080051b8d165e2cb815510da196423c832f1e6a060a2cbc5970b2a))) (q (ReplayFast.packedGroup 6 0x1f7c846407580b601d401b8bec832f26740db8eda831f08345d18814831b0f3c6f441519ce23b2c1238dee829b127c14041358b2e11d2093c71b088204d207dcacf13aa2b4452b8ac314e20ae41b2407188aa01c43c240f98d36196c074c81d12cd027e0f8809e81671b343e48c9f047232ba051cc8507be331a00cc42508323a42002ce031b7236fc0518dfe8003006411780010846000400c822f016609f48098005066219542b182370f9e03a2059c0190006193c3248001045e15b4135882d042200bc25880050aca19642af8563046e02cc07c8211005e09ac2dd82bf046a18c4008801d070d02ce11b80b301f3002c55240b3857e0f6c12b40058032158c002406b94fe23c448f4019803201ac58840198002006405940e98aee3cd43f4401980d600042f583110031001600083ad08420e7c002406b800201ac2f580b3884608dc1f1406b81d2000418780970bd614a42b08589046e09fc13e817502f605ac785806b06fa0e3400a80f901660cbc51b82cf09ba150c1dd8183029a117c2ee892281670964108802f062217ac19d86190166047c208830b089215640e584c50416177c22f40f9802a3c2c18783110bd608dc22b8479065e0b3c07c83cb07060e143ae812716a903e600a82cf07761374105854f0cf215ba035c50300d60eca074c3f1000214a404b82591fee167c2d38211005e0c3c18885eb046e09fc13e8175073e03e4074832f146e0c6c3fc8227036103a6108802f0bd60cec07487f9023e089c41585870ab203ec3d5845b05be329207cc59f0b4e0844017858904fe000c23c832f063603e429c82bf0aa103e607c8f0b0eba060c0d8842f0a8503a6317819b04d612ea03fc1ff041d000613e800100fe03a42b183370c9e192426b853d10420da45ea40e980fe000413e800304a60eac1d883a509ae157428e85a30b3a01e42c883b7092240540ef867480ff03a40a886550c92193c03f800104fa05cc1d6818f048209ac0c6415182a203a403f800102e617ac0cb42079be2091c766419784fa26f40c6818f8ede44020c6c2412076404c24b4151875a03a603f800104fa152c874818f01d20ce40a8901305ad05463b7836913aa018436a815081d3063c000827f01d243a40c640e9831e0004874807f04fe09f41f2863f01d1063e00090e900fe09fc2a58335066e0cb40fd835f0d0a20140c785eb0f0e27e427387dd07da26fc4f8831912ad063e000833721d201fc588854b066a0cdc196880504fe0f9423c86c713f21eac35686f308d627c20c6c5d511d2238c341848c81d30da435b40af8ede1fc203fc5630bd601fc074855d0ac615840578003011a02140fa832f066a000413f83a702e618ac22b818d0c6e3cd4103418d88a619e43b940af81d200041208731000609f413f85610ac6157403f8335065e0eb42f0808d010a06340fa83a702e61174315845708de063c31b8f3516b602bc8098a330b31063e88785992202404c2a782ab101d03a600180010ac2158c2ae807f066a0cbc87481f501d209fc0cb85ef12fe063c2eb41978baa1442074c3e50b4e167c39e834b05de18da058d0e90ee901fe2b1800104fa000c0d4833b00fe021404680b11f760b340cb8fc0816300042b181a9067609f423c8619023e02c203fc0010ac606a419d827f04fa43a42f584790c32047c4118436800308bc03f8001066a03a47ff801881d3000419a807f09ae08bc13f80030aba14742d285a30b3a0b0c40d8313069616ec14382bf0c4e05d41d8846f074a089c26e8918800301fc117825300fe08bc001855d0586000c03f851d103616742d185a50aba135c117827f02ea1474001800106761c0c189400187620e9423c8347065a0c340008287044e13742a6407f845e08ac19a807f1622006203fc07f045e17aa03fc17500fe08bc11583350aba1584197827f04fa0c4c0be80e9071a0df41328457146e0ff40a6841709ba0bdc2ca83d7049509961898265064e0bdc79d8595091a12844fc89ff198d0c9e36e84dd0919099618983bb05ee1654246824b93f2139a074c00307661d9413385951e6a092c07489d28497092c3dd407f82ea000c2b0855d045e08ac19a831309de169c1a5859f042e0f940ae832f04fe05f41cf850500fe28dc20687f90bfd01fe0288b690c8614e409d8641049601fc0c1422f8ac618b2115c22b162208ac00c835d061a0d1c24f84df096626f42fc8566845717ac13f827d045605d40be822f08f20cec1898619023e1124249848c845f11e4196830d20ee15e42bd822f0b2a0f5c2e7422b8b3e169c2ae856104fa000c329833b062613bc2dd82651ede18a4193822b02ea0eba23ac74d19d90ebe0be8475073e0ebc20782268ca705d4186817d0b4e167c1a3832d06360f9436e87f08c5b0cdc32a801889cf339469b80fb1d1913760c184e70775103636e87ba836309a40c183830eba06c43f2840c875f002403f882a84af0fe43e783af07f21f3c26e408784be095c04385c384d608d226ecec11d6a106475f42c389ba401c2d1859d0b8618b42dd82c2820b07bc81881048aa309ac40d451191aa237447188d911d2239c2fa81f30a1514161a585a70b3e0e4c28244498a2210f6350855080d701ac29d441f9d1e107c74a424b887a05542248653049620022ffc43d02aa1124329824b0bfd03c614680f08c7b) (q (ReplayFast.packedGroup 6 0x3a0203ac743150501c653d8abb054e287a033caad21022882007c3830b1a017a002c093000a033c2f1800e8057048488d400f8126019c0078005019e19a2007c00f019e0012007c11502ea003c086800502d61d52007c00f073e019400285710056038c1f283350111003e007800516c6019c048400f801e0014067811480cf00140a38149000a0194067863b0c8d003e1f9839f001d00ae2db8fb70381003e0b5817507ca0c3c188800500ca033c1978add0ae218ec2db81c11f6e0ce41728303001e04ec0288814801f0fec00280650582003c0f18a7114ae0ae4731400f822e2a0c3cd8a7c800b024c0028119000a024c1cf800f0bc602dc3bf805d15321e62007c00506960d1c18983ab012641c401740059262003c002809303f20194079802b073e0e940e68067018e033413d90ab06fa43a425184a5094e02843d387451e823f3419984710212393c7448ce11dee3bd40918e3a80cf0e941cf800f000a024c0fc80650226037c1d48ff9094612942538745078a3f3435983330f4e11c40848ec0805724c40078005012607e40328067066e0cb40fe84790cd601d405b80c7019a09ec13f853700f6073481e808108fe0ea40458f0d088a3c7c080839906d6057c19e8071004200aa03dc0cd018e02dc00783370bd6001404981f90756043487484a900fa1fcc25e817e80eb003c4988067066e0cb400280931efe0f941d590e90fe1019e0078005012607e4032807504f609fc03d81cd1f0e022c1b5802100cd01ee0078093075643a408680cd018e00140fc80650d921fcc3d683d480eb024c08a83ab07ca024c00780050161003e03a816b03f2024c007839f039a0dd41bd83a502ea0014032807b061a090419681f70b2a1e9c2e7407b82d6024c007839f039a0dec00281f900f61c7404184a3019a0df203dc00f01260e7c0e6816b03f2079c1ba807506f60e940ba8005022a165406690ab06fa13840e680c100ca0c4c2e8807b031d030606f80e5067a129425a891a8107024c802800e80f7066c1988e41203e0c24084841309fa1e9c202813680eb019403d8fb702d607e4049800f073e07340f3837506f60e940ba800508f2192c3f6807501ca12945bd407588f2192c23881cd00ca115420985950ba1019e3d38774801f019c0b581f90126003c0e681e701c2037c1ba837b00ca127c0ba80050106033413d808b043a0dac1cc80e501820c3419b8241065a0d74181814500ea21b424d82c10546170423380fa81830404090911b0626064c19d81b10212103c3af8227026d022e049806501e60ecc3a087650b2a1e9c08e87e115321b7c4eb40838126003c08a407b8ca20b92033cfb708ae024c00781cd08e211e419b86250ca20014189800f00ca05ac0ba809303f20dec1ce837501c2062c10e80e508aa104c1dd87a70c2219e42728182801f0fcc1d583e500ca05ac0ba8005012607e400780cd021a043c13d81810106179c2f582411f6e1934322831300ce0a5417b8229033204243ba86950b2e2e82033c3130aa602dc17d84a509ea3d0410b8ba505fa04242ca807b00cd020e0b5800f021e00141d583e502ea024c045830d01060c9436e408b8626124c3ba400f87e60eac1f28065093e05d4002809303f21da42db81dd00a20a0432385b3001e022407b87451065003e04981f90ed2044406f82810a8a16dc0b58175061a0cdc196835d024e003c2a087f90275022614287d70dc1020e1f2845080f7042c25b40058126020c08a8005084609fc041903d01be024c0fc8081000a022c1d48053039a3e1c11b80f304be08bc29382c70bda05143fa8a99076a3272002c0930106045413f80c101120dc4187831102ea020c81e80df012607340fc8f87022a18e411b80f304f614ec105824f0a4e00147bc853f0c323cf42a481450eba0dc401b807b0d7e1ae439b86e906f2083c2cd8292800b01941258a9903da184400285cd0ed903060448371061e05d4049808303f23e1c81e863908f2037c0e680650ca20cc429d85030606149c06080e50d821df2060cfb708f211c419988290ca213c415f86008113030404180890a4e0e941878175207a037c049811503f218e413d81331ef214fc30c8f3d0a9209a2099c0c101060c4404981cd03f23e1c31c8065049607b4308876d0b9a19e2060c08301120e941878175012607e47c3863908f201947db865106620c0c1344089861e024c0fc8f870102022c044822b06f90226187809303f23e1c29d408388420bac1cf8393075607e411b809300ca03cc0ba816b093e094c14180e30112020c3b4837b10220664099847102121d0403380c104ae111c0cb86ed0dd62a5435e870700f60ad42c68cee84a7019418883e504a5095e1da8ca4818303046fb425383da092e55c8ad11586261c53f81e30be6177c0f58a4483db1ac453d8a8314fa07b44b8417f82fe13ec1134241866e17aa115c46304b1019e1158066845f15cc12f422b90da154c4b9420b87320a5a02fc05f1d62387c16c8dac823b37cc66c811d1c69051619f8ee280eb03cc134875d00ea0e1209bc9dd137627944f08951026e277a03ec07d137606144a8402b828a082c01588170c0a20dc3ab420b80fa20dc4a841ff8a42085a015c9e912ae26cc4f589bf08c200aa0f6c1ed0fd506de75c84331b0d03de25180f683631894226419b8c9a) (ReplayFast.packedGroup 6 0x3bc2f584aa80af3f7402b820683b706640ed8005038d076e0ed819901c60014186832d066e07fc1028a05041729cc1578900840b24941578ad683ff296415788f883b706640718005038e0cdc186832d13b626bc50289b88333076c34f806b0af601940cc808303b61a7c0f1806a83b707fc10280e303b60194506890903e21a6c5428a690a1617cc53e410d8a5a04320edc065141a1a6c15589250f1e231c19781db153e29a2102c0e313aa1a6c4ed89c50da20cbc4dc8a9f13a507fe03281ed80021b6c03541e387563d720edc1db14c5038e4ec80e303da019449182ab03c5038e4ec806b03fe0194071809315aa1cec1568a831f120cb41f9843483ff248c15782ab15aa034454141fd8d36158c2d541ed95aa276415681e3866e2a0a035c1e301a201aa0f1c06b000a078c49081ed15ae2b3c0fe8335131107f656a84690d1607a42ed832d14e6185c0c288f50dad07b619b806a83c701ac0f181ed03f30cdc51341ed83c60014476806b03da0cd44af41ed83da07ce1968a0683db23dc51041e3800a01ac15481e3118e0cb419b8901124a247c36b858f0ad5078e19a806a82670b042f5807e80d701ac0028132826f0f94095406b826e14a42c4852b026e002c03581718ac643f40c7406b83da04f4160806502e2078c5d98137046e00042d6806b07ca119424587770e121d8c2168a9905cd07b603281ed12122a0c0f182c10bd601fc0a1878303ea05c409b806b03e22b143bb87af0602291c04b858283db01940f1817116ae01aa0f1cb611231063e01785630d36147c2d5413790160a12091c5ad0f9d046e068831281db15e487380ec817b02f483f890c80bb133437d811a80930d14268403b805e01343fe402f80760e7c01d802f0422048c02e8048824707b43408673069a0d1c0028369000216ba02ec3a5007704dc5ea805d00ca127c0c7803a80bb063c000803b826e2f9402e8b390246131c0178349069a0d1c5c18281047a111c5e286eb17b21e5c01d911508f5063e05b81e2826f001400081230a0e0d343408673068e16ac0994123826e048c0f685bf016e063c1a6834702660d342df80b7031e0d1c29484a083db048c5a881ed1eb22f9c16f8b8283db2f4c16c8b82826f01740f68b9f026e2a620f6cb9f16e207b46358f5905b22fea0f6cb9f05be2dc20f1c1230b7d058627c816083bb090c3c641db855624020e9c3630409066e15c82e081e30bdc546401f803e066a034c06901e1073633d851a838307cc002850081af130c06b41b1846e14320cdc011070d066600085aa81a312e4882808301a2292454383a10b2a441406880830b5a0f9419b832d066a1fc2068c33701a1065e02581b90ff903461d584b90bd60e9404181a9028a03440ba839904d2060c1dd875d070a040c33040d1835205ac52483250106251c34f8f371eba16bc0fd8347065a15041678281003a03420c9c527097d063e04985e283170004049827f20090606002800082ff07d4315412b800216b2083c1070d2e1a3456b410795021a2454240fb8f020a0203fc07f01f60e646d540fb825636b40bf8d9100fe0e6c0c58c9480ff063c6ca812b1b5a05fc6c88d9d01f60ec46d58d550b1601fa07dc181025636b46ce8107192a35bc2c780fa830306040bf8093076506061d88c9502fe06046c8418f875a32540bf8d91025636b41d58dab031701546b7412b82fe36446aa804309aa04ac10786ed0e6a067c13f8d06825735546b78245048e04aa0bfc3a502fe0e9c64a417f9ade062c081817e831736ac0c585151aa9062e1c68d9482ff0e7c6ce41079aaa062c6c883a5010605fc64a85891b5616b4083838b1b29062e6b7817f078632520b8c171124905fe1d88065031e36540c5800102fd063e1d8806500020e5a0c5cd551b220ec46d5858900ff35bc02184c9048e01fa0c0cd55078635ba095cc95076236aa05ec4c90b1604ac05e417f874616b20bbc7511c2905c651382a51509057e0ef83050465015601b8054827725f41b088c48267076c5b288648247048c1a3834d005e0844099800503a60da209bc38102e21cc2099c6810ce604cc04185aa826700bc10883b1074a05d403c412382ea2f5208ec291050104667a5809d2239044634982ab0d75043e002816f02ca1ff2085ce6302223abc087858d1d62042c0798000821f378c73181111d5e091c264810f188a3a82087c1111d5e378c087810b1cc63a9c0818118821f04747528107021d047608e810b1cc60e2c75381030722333208ecde31cc6044475782470239042e7318de302223abc123810b023b2a64750410b821604661d38ccc8217378c0888eaf0a2a042a088ce63076233340888de3048a13541d583991d4e3a9408bc1031455041e2648249020d044e3628f5282230e94750410f87463332086c4cd06ed042e1c68ea480ab1634261805509320dda084c90d017a1ba424c851282033da410b40fb8206248207bc3950df1039614e8a7e81c3016411d808881bf12b425290a10885034603285bd062e05ac03c401987ea006420f403b807644a424740cf807600d463a40cd894e128c40f8b36818f004c0688177078d03062f5864503fd02c66f5899d1d7102862bc80b48123085c17c831a8117303c0e24089806a1302041c0650001020672f8cb70492370203ecd0918ea0924690407b8e26)))) (q (q (ReplayFast.packedGroup 6 0x29c052818e839700ec0c1416b874a0e7c85585ad1e1e01340b582290dfa083419c81b903961f0406686dc839713cc3b781ca841b01340b5820c845306fc106c17b03b1081e1eb8a8b0edd07b6326816680ef01dc3ad40bd849202f20e8c03b1ac1071e01e8037008631ca0dbc7fb1939044e0488c810472320a003c0fd099e123c4bb86ed000e044a098c0830b5904ae294825a818f0194063411187e215e403280010f610126098898b0092253c4c185f300ca231c0db8971130e00ec03083e503e20444283812a836f0344098c98b0092253c3b58989130617cc33381310f6501260248971130e071c4c482bb036d071e02489711316260c2f98987038200ec522869306b21c8c3d7860f0a0e01841f285d31fb2115c37b898d0ac607b20dbc005118d01264c3898b220a0c444c185f313121a3c0db8005118e07c41f68337131a417c3a3832d0cda19bc4b5896f0e92185c024895e836f44144c48131800a231c3bd88e5130d002e3ff800a823b00ec3c441178e360cea083c04b022d00d601a83408203041c3e840b1836e02c206fc36111850246122823f1a7d008e002822b0caa0894322864d0b8e1cfc198809105aa037c0e3811d00460a0407d88eb094a040208ec5c706620b5401186550f460bfc1408025040d037e32286550c9a171c39f822b044a0cc404882d50262195c79a874b045207441d480df045e00ec0b083b10f822b2c4e940df8662195432685c7044a0b540118657041a037c07d40918b8e0b540118091031e0a0408e88ea845f0bfc13b422b86622df2114c5c706620b5400a86fc844b0cc42e383391751085e135823084172a646e9404989020122103c64d0c8a039a102c5a107f1048e1f2812283ef07dc3558dc483ef010c01f8d62831b05d40b9825e80b301645cb416d800603a20b1c18305ee16620b0c3d90fc625ca0afc15f0532058208bc0d302c605b40c6405b8756175408b8e711972370c55284cf071e25dc02d8e66822f0e940fb8399022e37946f38b991bdd045e54c8ebb1d663ad4267811683ef333c54c8c9c83db1bfc7ad410b85b20b7c08541eb83de0442071c00500061904138880901c500a62d8802900fe0b64085402985b600a2087c5810aad00be017810e818300bc0604101805e0402048c02f012107a601786c883cf00bc11741db805e10020ecc02f0ff9072601785f6838f00bc21441b3805e13c20ccc02f08b9065e01781f6832300bc18d418f805e0c1a0c6c02f05d905c601782be82cf00bc1594153805e0a82094c02f025104de0178288820f00bc14340e7805e085a071c02f03cd02d60a185df00fd02b601780ad04f1015e017816717dd00ee02b82071506081c02b8a7f040e015c01d80051212039c542832f14c6185c2bf8a7a80d7004c01180e280af00ec19c820b00d6015c294803b065e02d40358065026e1ac205acad10a2e295a03bc01303b501ae0358057040e001411b82830416041c39187090e1e1ebc07383dd031e05c410282b1016a2b541e4807703660b8c2fa8153007e1a1c26484ec82e3081c0358057000a039c1ee818f020e1c8c3d7870f0e12082c11b82831246248447c85f5016a1a1c17982f100ee0b8c284850f02a600fc496410780760ce401d820b040e0014083835503de248c1ee88f9140a0cbc48040b580760ae419780b481cf0ce401dc005007502d60e389008077081c01d80b50321031e0009042807700bc035857b041607b4335869b01ce063413787c503b207440ef832b1eda05c41f285a70502303c0cb80d300762a341698479096a031c19982c1044e14d20b8c171025506360f682070d360cea0b8c52900ad02d605a86330bd6081c05a818d0c6605d40b8418f8c661de42ed85b90562248a0b8c2c10332050c03f40b583920cc400281c9040e02d402b806b0ce2298c53a890103d61a4c5b982b10e4629cc3d7857b02e2063c28385f10c12177c53741c9840e02d45428a7715b207ac5b987230e1e072400283dc839301ac13780570ce23cec80a8211044208940ec8a5d03660adc0c6832b0a62093c3359086838f0ac453940b5845202d410381c70416291a0e3c20700ae01ac3388005041623e452d82050af605c40c785070be22a4a05ac207016a03660f481eb02b502d61038005057206140358283016a03640ad89230bea0f245b9910312d20724393871f0422199430f87530e2a430c18e891704c217ec1e98f3b0f9d056e002890881b3061410380b5057201ac14180f301b21c9c38f84030ea61c540e4831d21a20c7c13085fb0cc6199480982f104223cec0ad82b1038d056e55787cf07a5036615c8185016a430406c872b16e62b4206cc20714f902d615c820700d60a0c388870d0e161d4c38b871f063a434418f82610bf61974332901306aa29e4002890902b6036454083d30af60f9405a4229862a081c19d420b80ae0c3c0c6420780ae0c440c64205948e0ac452c41c782b629e20c8c9890322231a0c6c057038e06345af41ff805e07d422c41c7838e00141fc87cf00ae108c11b8de915323ad20edc0230c3906660cc8aba838f01ac02b84210c79066620d8918831b025c02b40e387c21a42057d10116fa063202bc06b01c606640ed8005038e0cd4196833703f60d7c33680af0416081450285db03fe413c81f802f000a015c253860d0dca) (q (ReplayFast.packedGroup 6 0x22e79a852480ef010c7e8405b9a8209246b54053826a1a52013c053143e016c53d80f703de03cc0c0803b06a21c8c3878abd00ee2afc2f5802714aa281408a8a6f065e1f4c0458182804f009c187808281130e7c0634077804e020c044833114de0ce40248abd00b629ec01d80f703de0d4438f87150e461c3c0298a1f057243448818489042204542fd80771cb1014e029832f14de014c19c8abf004e020c55e8a0501130c3c52a405381ee016c53d81ef004e020c11b887910fa00ec02483510e461c7c3878715157a025c1878a550bea053c0298141022a022453791030572086465b848904c61a9a044c05b14f600ec07b81ef06a21c8c3878089022b020c013830f14aa0adc8608ab481130cc401d85eb0875014e041802701ee0c3c52a8097157a016c53d803b03de01241a887210f521c8c3878709046e04540088053029604bc0448a6f06622afc160860714ce2ada044d103057207940cd8219011232da08ac083004e03dc1878a55012e2af402d8a7b007607bc1a887230e1e1c2411b8c8502660cc45379103043207940cd80898bba022207bc0051231016e01383110105009e0138337066a002423c803b1cd9009e041812b143e001448c809714f6060411b887b0076045455d813b1f7239bc55390132186161407782710446009c07b8813154a09b402d413b807629ec002891903de020c0c08115157640cc391870f0256287c04b850704ba08441108a5521de2ad208ac2370076162429480a71cde39c47328373022904ae041809714f600ec09d87270e3e1dec7c98147018e04ac1f88211145e2a9a0a3cab9000a24644728aba827700ec1ac8ab88107274c09d80651232020c55c80d10a6629ea041c14702760f9403283f701063cda09dcabb1572001448c813b057629ea09dc00502760cdc55f4147829200140a3813b0d3a2afa0a4cab90d3e29ec35883e5029204c20a3ca7b157a1a4c01d8005123207bc1ab87270ef62ae43d28a1c82771d9c48c8abb15722af4319803b058226a2096c7cf0211037e31a8cc2803304ec06f891280030e9401d806d02920064000886d0b8a0582000c00507320e941d880010259006601d83a5028e3f3488d8018829300142838919157a2ad43d285f30a5203444e981eb14f5051e01d83a5223621b2096c03b008600bc0ba8e671cca32e473885d507990496267876081db32042158ca881c704b4021814a8197032c30a40ad99ee348c2158d1c8087010c0028001015902fe0698078815b06e41404043828e05240fa8043035a038a021c1bd035a0ce419781f5015a0b1402140ad865e00ec0fa80ad096a010a056c32f178a001400186e5017e113c0928aa0808705940564037806e010c64c40938a5203b202bc09300ad062e01b81dc82c7080c0e94035808600d200fc01d003d04760328162822f124c8744115898e30ea033c03b00cd040614b825e812302447c7402f809600ba074c39f00d9029e1d28015831600ec1cf806d0b5a029c1d3825f0029029e1cf8114801306ac00440a589c2438a023ca991cfd00ae01d8e6e804b024c5f780a5014e0662010cdd51d060d3c54c40118292004200bd0e915490056874876e802305d40258117000a000414083310076005400980110cae194406d87d102020b3c2e58025207d004602580050076011c027819300b6013c023803b0326012c08b80050002005c008811d004213e481b8759036a03a4015411d93aa1b5408e419384be43a436c882a822f06040ba804f0076012c02380150026045c0d481b0822f013c023847900960714140801700220cec3e98117034a0ca40e3904f0c6e19b42fe85eb09c6064c10b41c7845a08d412f84af0325071612a802109e604720d8c5eb0502036c38d87d1022e0b3c25a84a703f60d7c13c81b1217a27e441a40e98af61a6c35180e90a4616ea0dac28104e608c403c821c835f147438c4031838e102c64f80311a19068601d8cb882c715ec2bc8ae2827b0b64642411f82c60802084c03b00d902c62678108815f138432f406d823e01b46e587bf1aca02c47db897880db39ac03681751ac901b66e5813d0f7e372c03680af09c2136473c8827133905660668fdc823f05d473540b189c202be6e582d921c6396a036c17d1cd500b60e0836f12f5003e0078182804f068429380b10ab6075c0e7825102ba079c0ac80050a5201b40ef820900b60a6c016861b03d207441cc83ab015e439c013814307cd02c6058815d02b20cbc16740b1834209442ad815d02b20b4c25a82cf1eda075c0e781e7000a08dc13783312026016c27f81c5023e11cc1d280b080b708dc000805a834313e433f402b824200ac06d8001025a07143e840c980860322020c041007e0bd20b5c2a51329054e10b87c0822b034c1d3811482470e9409840d3874e001402680d3213a054c09181bf04d9054e00280d310e206fc6078f2c8247048c22581bf0909048e001878516b62eb2069c3a5073e04c409183a504be0014069826d06720e7c09183a521d21dbc0a940d382d60e341cf800502460e948748207009a1bf406981b9005d05ae09183a504bd034e85580d302a713cc76040d3809a0ce406580d30c2a18842554123800a0134106800101a60e940b582590dfa3c3c1cf84a3094e06e40d781b5065e0684187818f02a603bc09183ba841b) (ReplayFast.packedGroup 6 0x344c67a8027083a02bc688401380ba17ac32b84e122264024013801301fa3294640841d015e328a009c3e50bd6193432b86fd00260e341d28181010e38546ff858b031202ac2d48e02810f009c1f285eb0c9a195c37e8013071a0e9406981812012021c2d480ab0b16354420e80af1c1d021e19c8049034605dc6a481651a8d017601381812012354c2f586571c2e10740578e1080b30ce42f540579a4e340416c8d12808307bc07c4035819200d4020402594fe04bc568400f8076034c0078339037e06e42f5886d004d003e01d800f046e041c13d816d030200940008529049e034c0fb814500ae083c37386ed0d4a1cd41d5839900da06941e581411f5639d424e8e2480af00040c08dd31b7a35046ea8daf0a5e015a019c7d501990096069803b001e041c13d816d03020094141901300660964043879d050609ec809800f04b2021c01d810703ee08dc0c083ef011636f46a08dc100ba37247a084a5096a016431985e907a1022e083800f046e00ec12c808715320fba043c107007607dc007823704f605b40458b3706ce03c425a81551e8204e44ce8dbd00ba3722012c00f02da03dc043808f004a0962047c2c90711022e11b816d03023a046e9899d004a01ec0788258810f00ec0078237020e01241f78a991a82050c013405983ee014c1f78a990fb62eaa029c20b1d0100ce126808e801f00ec007401b97c61cca007c0530036041c069800f1f6e1f6200dc053020e09ec0b680f70302374c6de8d410a5e00cc000911f00b2006c6d740598002375402bc3991b8a06046e984cb1b8e3d0c16e872d1b823c840b1821f0b6a061a019c057020e3504029800f02da03dc0698c991b8a00cc215808a806737146e88033080e3edc6ea82dd1b82055c02c8dae80a7003c029808701173edc6ea4087820e014c6a0816d01ee021c3e082dd02ae3702043c0530ba6015c0838d4101ee022c64c911f010e009a045c1a71149014e083800f1f6e014a043c091016610ac075405381ee015c0518249013e1bc400dc1a70305003e029808b020e015c00d800f06760c4c026811703321dd2007c01b00a6022c083805702da0604068800f061a0b3a007c6dd001e275a00dc0530116041c0b6801b01a20484043401b83020cec189804d1c82048406e801b0905014e045810701a6015c13d816d01ee0cc4196805301e6089c30c841081e7002410d875f206e404c0d880f280a70024029849a800b00140a740e5800a039207dc00501f5000e00181ae805b00140164107800a041a0d9c00303fd0066002801882ff000c0bf41b1800a0fda034c00500d106b600281d88357000c1334095800602520d4c0051001069600287ce8337000c2dd4199800a1dba0c9c0030c5505c6002904a82db0014607416b800a43920b0c005120d057600288ec82a700144884137800a245a09ac00511f104ae002891e81f3001446740cb800a2512062c00511fd02ae002892081330014480408b81160cc42f5408b800a00042e9810701a609ec6078bad1f6a17ac02683370c8a1934045901306d2085c3e0852513b2275c2f8867d026a1a3c30581610f6a287c46e89c70e5205aa045c04d000a04aa043c2d50395000e002800280cb01940b6404d81320cdc043869b0302078c34d804d0672021c198864b04f6022a04fc0eb01460b7c048408b8302148c04585751551022e0c0808b015603141e2408ba23e019460781bb175a04dc0c081c3011600ec066408b8a5240dc03285c902e21bbc2bc820502121f9c1eb854f01160a7c36540998cae0132043c08703021a6c7fd8339013201945d6818112ce170c04b830f16bd021e0c0869b1ff60ce40328bad010e06044b38152810f060403280b7009a115c34d8ffb03c204c41f2803b13aa027c46d404d81960134294869b030201944b390fd1eb60894827808681970134294869b030201940658645067218546078bad020e188c2bc878b16ea0cc407c9125019503e60c0907b00ca000c01381610b8a1054275854706860c3c2e140cb809a14a40c080ca809b01940c0804d0672303c5d6833702ba03e47ad8e41039a149207cc06506722eb40ae8337009a06041128001032501360af80650006060419c8bad02ba01e402686fd01f1057634d8181033219140ae821683330194001818101f1064e87e852482bb00047fd407782ba057c03b41658b1606220a7c03b15a2053c48f415f87620eb4098414f947211da043c18120f614a44b38086829306041404147876204c2027c04f01c500f668d8e65007a399c737846d1cc90506742849d1c5904ee11b8a98824b134c0924127824e0a0413a8f26826b19b40e440ed81da04d409d8239047605f465d413b81da08e43dc413581da08e411d82110f7205f480780ea81db04d40be80ed04221f240be80ed047e37540be80ed042210ac0484135a0020742076c0ed193d04ce01d8a4700c2295a097c3530e461ebc35a402f808600ba020c0411a8904b664582d91991045621f815e80033edc00040fb8076248c145890881e700ec1d5806c819b0554013401b8672129426b80f3049e033481b801b01ee03ea066c0f3049e033419b84db0672148c002831305fa04540d9800187560002095c3f9025904562c2828f029a041c1fc84f681ef00145d640f38662129c07986e50076036a079c03b0b31))) (q (ReplayFast.packedGroup 6 0x50c02480591f6e1ee2009c3ad021205f403583cb0076060402280b7074e0ec4039806502e605a404b808502f206b403483350366020c03380d502a20ee40fb810501ea022a006c64d018100260be8004800f0ec41d58008800b0604002806d000e004c0068c991b8a374401b858b031636bc01782371f3a00942e981750db900966e28dd502ea35047db80251b9d00be6e88dc502ea00fa006c02f02ea004c0c080070e82003454c82370f8209247ce847c801b0604002806d0b1632ec05e800d1a3a1bac13d87971e92392201fc181000a162c7d580d70e5e18cc35484950bb617ac00e402f82ea1b3c3788023804617aa009c3b3000f01b4009818101a600bc64c8cc7000e01da017c18102ea034c0178d091a460b7c67b402f80da03f403c8dd1005e00fa03cc06d000a02f4378407787be3212001c00313ad01d6001814c80e3000c3d0406b80060692034c0030331019e001893a80cb000c0b540638006058202ec003142d015e001899680a7000c51a40518006054a027c0031479013600180ca8097000c062403f800602aa01ec003144500e60018a3e80630b7c00e402f830200862c58004803b008400e8599106a05f41b64021803a3a0c6ea813b000616640c080051baa060c00e8e8302fa331c1d5839900da3a1c00f8e2f01d6180c0ea83eb13ad007e0018158803b0e940c0800500fe375401f8e99071a0e7c1d38e8700da0db45c0401985ee007200bc003003201c405a80748023002c0f6400980760024025800101c605d406d4009830200140368399074a001c64c8dc51a12371c07e83cc800f001c0ba8d1a800f001c16d85d3000a002400b804f1cbe00440314017801205d400b400987560e9400284cf001224343768735033e05d47324009800608dc1d280070ba605d406d809b0646048437240078012001c0ba8e72802302f4074400782ea000c002800121d2097c4eb8011073e01b400380de8023000487488b88013000c0678005099e31d4691800102ea01f4690825f041e275c2c5806d073e13a468e40059ce205d40028e9700023a6c6b682df1ba500160088009198a374c002800c8023374c6b682df0f3a029474d400982fa39c2002c6ed0e6a0ffc740400382be00bc00481810b1200ec06880830006331465e8c75193214b404e80cf099e155408c87950e720ef410a80268007000c024805102620ce401d839f0bd60b04010400381a200240c08281010600ec06c83510e3e3e4c38a8031066200e41308011003e000c033800508ce009a002c6990076409c07e83e9057a29b2001c0650d3600142bd807904e6039c08d85fd000500e634d8261007602640c2848906420ae43098135003e023c2bd807904e6148c0cd4031807600240c080d1010603641a8871f1f26067414082610fa600c400f808e806300ec04180d906a21c7c7c980310076020c06c83510e3e3e4c0ce8009003e019c358846908f210f2018ca270176007c5594011814e00ec008802f030216240d08e691cca015c7384011875a029c01d8131000200443dc8026805f007c2d98149001300241d68131076200260078008804b109c0134009804a00bc7eb80310076013423c80091cd900c6002807703ea065c05f40258af602a4012803b009a17ac2cc4025808605c2002c15f16be003c00f803b02be022401880050af608dc0c0858900d60a0413983c500a600946e2810d1b91009654c8d1d081239da002c0c7073e007c00285b3029100160c0803b01261abc01e80c707ca14a411b8589004a18cc19c833703fa0124041856900c22884095800508e2009c21c8fb702ea0f0401c80ad00f61e3405c810f1ced001606383e50b120cdc04180610256288429481fd0ad2007c02e809300d2001456885d3025e1b0c1e04025818e0f9401e803b220a0c3c04182c100c2009201ec0c707260e7c01d8529046e162401e4093807614a404482370af9023e0ae9081026d022e045803b1cc9022e1d381a0810f0b7c0e84083804e29fc53e815b03e22a0c2ef808314f2007c07285e48107056c1f48a7d03e21faa008c181002101e60c086a280cb0604032406983023d6a02ec18112cd0166021817e80a300ec02840578a5a200a028c0430002060c00083a500860142020c28100ae049a012c025026500b606c81c1008200b200fc3f1003d007616782d1003a2e6a02bc1db05220642028c4130199007e050801f02620e64049401f807604c41cc8a8b028e048c03c817b000204440c0904300ae15e400f800f00a2025402e819301061b44004805901da391202ec523022211bc1df800306260b2c0d540598ef23f6456885d915a5015e0c085ad00230ec41d2817500f205bc021801109f214a478b814b0252038c11880ef023a01a408a40138bd6138488983a520120dc42e986570026015c02e803b004e01640248087017a050c6424087810e0dfc0d18c90810f03f419b80d901f5017600985eb004640241c683a50302021c02e8880810f17ac32b84e1222606048048cef1926009c057841d19d1017602e8ea305b2364a02ec5190f39015e00985eb00464024069818100ae341416c8d2880af034c1d280130bd6195c01184e122260e34804808700ba015a043cf0b19fa31c468182491701017601380d3002617ac011841d015e0b6469240138bd6195c06990090026) (q (ReplayFast.packedGroup 5 0x25c12c830f001606340048041001a0ecc022806f04f6000a006c0d30006004400b400384220a0400a802d0006012c028804d00c61fbc5b940038006040c07f801e801700141c9839f001e06043a0818d061e025c12c82370062006c0058037001a17aa01bc26900be0e0c02a875c803700dc00d8bf3007d0016002802f80760022002c3e501061ac4002802f00e206a2002c007000a00e200bc283002d000e00186f4808b0a0c080404180061b7a01fc0031b8900f60018dee8073000c6a040378006326201ac0031b8500860018dd4803f000c639401b8006371a00ac26f00710016041802d06a20f9403086b7004e050c02b84871331000e01d8003000e006a001c005002a000c19b832d126a084a001c007000a000c00f80210ee9006e01a8001006e0914123801a806f00d400080150026007c0408249027900d600a8013030609143e540058026001412f8001002a042c01f4005800e001401d801f802a060c00086ce802306042f580112119001611b80050026001c01a80c30dda1cd401b8a99003d00de26487b7000e005401d83ee800b001c009850704b2060411b80d3006e17ac846864d02ce0e7c0058004806f004c78580c30dd61e5c00a810b00be060c03f858d05b633e405885db0aad007e00a80130259006e00a80130f85005600f83a5002a007c069800700360d6c1ae818100260cb40ca80408037007c069801f014a007c1d28015030200f400f83a50026001c1898f0b022e00dc00186e71e4201141cf801a808b0ba400f83a50026028c3788431023d00f600f83a50026097c007801f074a004c12f825900630bdc1928181024e011c14040238b1a000a00fc0070046007c007803c803f0124022803d153208dc00f804f01220914018404f8026028c11c87c702250126022803b002600c4051805b1531011601e8181028a011417b832505ee060403a8127008f0a340c74045808a038471c82df1ab101160098c8b05be337a01ec03d00262a640db82450b3100f60438ebc8037006c16f8700807300f401c8082807b011401e4039866e2884024815d008e286c15d8038809307e4023c15d008e0cd40248a190576013a024c04900a60fb40f885db0bca0aec509405380ba04fc0294049866a011e024803d008e294c0414047808e23dc0f940479682013a022c15d0576288201fc00703a100de092820e805f0aac1588002800f00ec0098175005e001c12f90e900060084036839f154900be0098007005e37440ba90e9073e011a017c007000a39ba010c181004100a601483a903b5009600981a08043164c0104013807605f400983a702e60234042802703a2) (ReplayFast.packedGroup 2 0x3800300020e9401d80328007001c00980050482000a002c003000a0cb40fd897f0051001601d80050622000a002c003065a0cdc2f5801d030627e400c87c080070604002802f03020014001803b00860e7c19c803f0072009c21585eb004100160128013006a00f401590eb04be008a001c181000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23129 : (runProg 6 (evenMask 217) (s23129,get4 s23129 0) p23129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h76 h82 h86 h88 h90 h94 h100 h102 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23129 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4142,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5440,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2095,Z6446,Z2095,Z2095⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z7264 u82 82),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u100 Z174 100),(R (R (R Z4597 u38 38) u102 102) u107 107),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z5722 u38 38) u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6731 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7529 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z371,(R (R Z4840 u38 38) u102 102),Z371,Z371⟩,⟨Z1388,Z5938,Z1388,Z1388⟩,⟨(R u113 Z2635 113),Z6897,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,Z7839,Z3525,Z3525⟩⟩,⟨⟨Z618,(R (R (R Z5158 u38 38) u102 102) u106 106),Z618,Z618⟩,⟨Z1783,(R Z6174 u82 82),Z1783,Z1783⟩,⟨(R u127 Z2849 127),(R Z7108 u28 28),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4210,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z948,(R (R (R Z5477 u38 38) u102 102) u112 112),Z948,Z948⟩,⟨Z2145,Z6558,Z2145,Z2145⟩,⟨(R u127 Z3151 127),(R Z7307 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4664 u106 106),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1188,(R Z5750 u124 124),Z1188,Z1188⟩,⟨(R u49 Z2524 49),(R Z6757 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3316 u112 112) u124 124),Z7596,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4873 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1471 u30 30),Z6000,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u100 Z2683 100),(R Z6956 u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3615⟩,⟨⟨Z686,(R (R Z5213 u38 38) u102 102),Z686,Z686⟩,⟨(R u100 Z1856 100),(R Z6224 u82 82),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2891,Z7160,Z2891,Z2891⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4434 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z977,(R Z5508 u124 124),Z977,Z977⟩,⟨Z2304,Z6616,Z2304,Z2304⟩,⟨(R Z3201 u30 30),Z7387,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4751,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1242 26),(R (R (R Z5802 u38 38) u102 102) u107 107),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2541,(R Z6802 u88 88),Z2541,Z2541⟩,⟨Z3372,(R Z7669 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4899 u112 112) u124 124),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6092,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2739 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3661⟩,⟨⟨Z719,Z5255,Z719,Z719⟩,⟨(R Z1918 u102 102),Z6310,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2940 113),(R (R Z7202 u82 82) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4525 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1023,(R Z5640 u107 107),Z1023,Z1023⟩,⟨Z2355,Z6672,Z2355,Z2355⟩,⟨(R u63 Z3234 63),(R Z7499 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4779,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R Z5828 u112 112),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u113 Z2575 113),Z6865,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3464,Z7767,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z555 79),(R Z5096 u107 107),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6138,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u86 Z2792 86),(R (R Z7083 u28 28) u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3706⟩,⟨⟨(R u79 Z752 79),(R (R Z5294 u106 106) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2028,(R Z6390 u88 88),Z2028,Z2028⟩,⟨(R u26 Z2983 26),(R Z7225 u82 82),(R u26 Z2983 26),(R u26 Z2983 26)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4156 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5450 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2107,(R Z6466 u28 28),Z2107,Z2107⟩,⟨(R Z3093 u28 28),(R Z7276 u82 82),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z4606 u38 38) u102 102) u112 112),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1154,(R (R Z5734 u106 106) u112 112),Z1154,Z1154⟩,⟨Z2469,(R Z6736 u28 28),Z2469,Z2469⟩,⟨(R u63 Z3266 63),(R Z7548 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z378,(R (R Z4850 u38 38) u102 102),Z378,Z378⟩,⟨Z1393,Z5960,Z1393,Z1393⟩,⟨Z2652,(R (R Z6903 u82 82) u88 88),Z2652,Z2652⟩,Z3566⟩,⟨⟨(R u15 Z630 15),(R (R Z5162 u38 38) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1817 u107 107),(R (R Z6188 u28 28) u82 82),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2859,(R Z7117 u28 28),Z2859,Z2859⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4242,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,(R Z5484 u112 112),Z960,Z960⟩,⟨Z2155,Z6566,Z2155,Z2155⟩,⟨(R u127 Z3163 127),(R Z7316 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4684 u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1192,(R (R (R Z5790 u38 38) u102 102) u107 107),Z1192,Z1192⟩,⟨(R u113 Z2528 113),(R Z6763 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,Z7622,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z434 65),(R Z4877 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1482 94),Z6018,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u100 Z2692 100),Z6969,(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3619⟩,⟨⟨(R Z695 u30 30),Z5219,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u100 Z1860 100),Z6244,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2906,Z7170,Z2906,Z2906⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4470,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z986,(R Z5601 u106 106),Z986,Z986⟩,⟨Z2327,Z6628,Z2327,Z2327⟩,⟨(R u94 Z3212 94),(R Z7401 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u86 Z281 86),Z4760,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1274,(R (R (R Z5807 u38 38) u102 102) u112 112),Z1274,Z1274⟩,⟨(R u49 Z2545 49),Z6808,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3392,(R Z7684 u28 28),Z3392,Z3392⟩⟩,⟨⟨(R u76 Z496 76),Z5060,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6106,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2750,(R Z7045 u82 82),Z2750,Z2750⟩,Z3668⟩,⟨⟨(R u15 Z735 15),(R Z5264 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1923,Z6334,Z1923,Z1923⟩,⟨(R u113 Z2952 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4534,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1045 u22 22),Z5660,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2364,Z6704,Z2364,Z2364⟩,⟨(R u63 Z3247 63),(R (R Z7504 u28 28) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4783,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R (R Z5847 u106 106) u112 112),Z1341,Z1341⟩,⟨(R u49 Z2596 49),Z6872,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3489,Z7793,Z3489,Z3489⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5116,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6146,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2806,(R Z7091 u88 88),Z2806,Z2806⟩,Z3722⟩,⟨⟨(R u15 Z760 15),(R (R Z5299 u107 107) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2039,(R Z6402 u28 28),Z2039,Z2039⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z7231 u28 28) u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4172,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z5457 u106 106),Z917,Z917⟩,⟨(R (R Z2131 u106 106) u107 107),Z6534,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7281 u82 82),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z4618 u38 38) u102 102),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1171,(R (R Z5739 u107 107) u112 112),Z1171,Z1171⟩,⟨Z2478,Z6745,Z2478,Z2478⟩,⟨(R u63 Z3270 63),(R Z7556 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4856,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u76 Z1437 76),Z5978,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2665,(R Z6911 u82 82),Z2665,Z2665⟩,Z3578⟩,⟨⟨(R u79 Z648 79),(R Z5168 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1848 100),(R Z6200 u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2877,Z7136,Z2877,Z2877⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4327,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z966,(R Z5491 u106 106),Z966,Z966⟩,⟨Z2204,Z6578,Z2204,Z2204⟩,⟨Z3175,(R Z7340 u28 28),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z237 65),Z4706,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1202,(R (R (R Z5794 u38 38) u102 102) u124 124),Z1202,Z1202⟩,⟨(R u113 Z2532 113),Z6775,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,Z7632,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z446 65),(R Z4881 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z6028,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2712 49),Z6997,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3635⟩,⟨⟨(R u94 Z707 94),(R Z5240 u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6260,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2910 u88 88),(R Z7175 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3861⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4498 u112 112),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1006,(R Z5606 u124 124),Z1006,Z1006⟩,⟨Z2344,Z6642,Z2344,Z2344⟩,⟨(R u94 Z3219 94),Z7473,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u86 Z290 86),Z4765,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1283 u90 90),(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2549 49),(R Z6822 u28 28),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3399,Z7744,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z525 15),(R Z5066 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z6114 u88 88),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2774 u38 38),(R Z7050 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3684⟩,⟨⟨(R u79 Z744 79),(R (R Z5277 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1990,Z6346,Z1990,Z1990⟩,⟨(R u113 Z2958 113),(R (R Z7212 u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3907⟩⟩,⟨⟨⟨Z139,Z4544,Z139,Z139⟩,⟨(R u86 Z1052 86),(R (R (R Z5676 u38 38) u102 102) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6713,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3251 127),(R (R Z7510 u28 28) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z349,(R Z4807 u107 107),Z349,Z349⟩,⟨(R Z1363 u28 28),(R Z5872 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2609 49),Z6880,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3498,Z7819,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z5139 u38 38) u102 102),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1712,Z6158,Z1712,Z1712⟩,⟨(R u63 Z2820 63),(R Z7095 u28 28),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3756⟩,⟨⟨(R u15 Z767 15),(R Z5309 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z2062 100),Z6418,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3018,(R (R Z7237 u28 28) u82 82),Z3018,Z3018⟩,(R Z4034 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4186,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,(R Z5462 u124 124),Z934,Z934⟩,⟨Z2141,Z6542,Z2141,Z2141⟩,⟨(R u63 Z3136 63),(R Z7289 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z194,(R Z4634 u112 112),Z194,Z194⟩,⟨(R Z1179 u88 88),(R Z5745 u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2514 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),(R Z7565 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4869 u38 38) u102 102) u106 106),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1465,Z5992,Z1465,Z1465⟩,⟨(R Z2672 u36 36),(R Z6946 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3595⟩,⟨⟨(R u79 Z659 79),(R (R Z5188 u112 112) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6212 u82 82),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2884,Z7155,Z2884,Z2884⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4355 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,(R (R Z5504 u112 112) u124 124),Z971,Z971⟩,⟨Z2295,Z6596,Z2295,Z2295⟩,⟨Z3189,Z7361,Z3189,Z3189⟩⟩,⟨⟨Z249,(R Z4720 u112 112),Z249,Z249⟩,⟨(R u26 Z1236 26),(R (R (R (R Z5798 u38 38) u102 102) u106 106) u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u113 Z2536 113),(R (R Z6794 u28 28) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3352,(R Z7648 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z452 65),(R Z4888 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z6046 u88 88),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2731 113),Z7026,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3642⟩,⟨⟨(R u94 Z714 94),(R (R Z5249 u38 38) u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1886,Z6288,Z1886,Z1886⟩,⟨(R u49 Z2921 49),(R Z7184 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4512,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5622 u38 38) u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2349,Z6660,Z2349,Z2349⟩,⟨(R u94 Z3223 94),(R Z7493 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z309 15),Z4773,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1296 26),(R (R (R Z5816 u38 38) u102 102) u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2569 113),Z6841,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3456,Z7758,Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5070,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1631 u28 28),(R Z6122 u28 28),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7058,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3691⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5283 u38 38) u102 102) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2013,(R Z6370 u88 88),Z2013,Z2013⟩,⟨Z2977,(R Z7217 u82 82),Z2977,Z2977⟩,Z3978⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R (R Z4593 u38 38) u102 102) u106 106),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1075,(R (R Z5717 u38 38) u102 102),Z1075,Z1075⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z6719 u28 28),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3255 127),(R Z7524 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z364,(R (R Z4829 u38 38) u102 102),Z364,Z364⟩,⟨Z1371,Z5915,Z1371,Z1371⟩,⟨(R u113 Z2624 113),Z6888,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3506,Z7829,Z3506,Z3506⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z5143,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R Z1736 u36 36),Z6166,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2840 127),Z7101,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3761⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5432,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6436,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u63 Z3031 63),(R Z7254 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4042 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4144,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5442,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2096,(R Z6454 u28 28),Z2096,Z2096⟩,⟨Z3073,(R Z7268 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z4600 u38 38) u102 102) u107 107),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1129,(R (R (R Z5723 u38 38) u102 102) u124 124),Z1129,Z1129⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6732,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7530 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z372,(R Z4842 u106 106),Z372,Z372⟩,⟨Z1389,Z5942,Z1389,Z1389⟩,⟨(R u113 Z2636 113),Z6898,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,Z7841,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5159 u38 38) u102 102) u107 107),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1788 u36 36),(R (R Z6178 u82 82) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2850 127),(R Z7111 u28 28),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4218 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z949,(R (R Z5478 u38 38) u102 102),Z949,Z949⟩,⟨Z2146,Z6560,Z2146,Z2146⟩,⟨(R u127 Z3152 127),(R (R Z7308 u28 28) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4668 u106 106) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1189,Z5751,Z1189,Z1189⟩,⟨(R u113 Z2525 113),(R Z6758 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,Z7603,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u94 Z1478 94),Z6002,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u100 Z2685 100),(R Z6958 u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3616⟩,⟨⟨Z689,Z5214,Z689,Z689⟩,⟨(R u100 Z1857 100),(R Z6226 u82 82),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2896,Z7162,Z2896,Z2896⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4436 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z980,Z5587,Z980,Z980⟩,⟨Z2312,Z6620,Z2312,Z2312⟩,⟨(R Z3203 u30 30),Z7392,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4753,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1251,(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),Z1251,Z1251⟩,⟨(R u49 Z2542 49),(R Z6803 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,(R Z7672 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u26 Z478 26),(R Z4900 u112 112),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6098,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2743 113),(R (R Z7041 u28 28) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3663⟩,⟨⟨(R u15 Z727 15),(R Z5256 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1919 u102 102),Z6312,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2943 113),(R (R (R Z7203 u28 28) u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4526 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1037,(R (R Z5654 u38 38) u102 102),Z1037,Z1037⟩,⟨Z2358,Z6692,Z2358,Z2358⟩,⟨(R u63 Z3237 63),(R Z7500 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4780 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R Z5833 u112 112) u124 124),(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨(R Z2593 u82 82),Z6866,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3465,Z7768,Z3465,Z3465⟩⟩,⟨⟨(R u76 Z594 76),(R Z5098 u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6140,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u86 Z2794 86),(R Z7085 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3710⟩,⟨⟨(R u79 Z754 79),(R Z5295 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2029,(R Z6392 u88 88),Z2029,Z2029⟩,⟨(R u26 Z2984 26),(R Z7226 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4158,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5451,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2108,(R Z6480 u28 28),Z2108,Z2108⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7277 u82 82),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z179,(R (R (R Z4608 u38 38) u102 102) u112 112),Z179,Z179⟩,⟨Z1155,(R Z5735 u106 106),Z1155,Z1155⟩,⟨(R Z2475 u44 44),Z6738,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3267 63),(R Z7549 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z380,(R Z4852 u106 106),Z380,Z380⟩,⟨Z1425,(R Z5962 u82 82),Z1425,Z1425⟩,⟨Z2654,(R Z6904 u82 82),Z2654,Z2654⟩,Z3572⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1845 100),(R Z6194 u82 82),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2871,Z7131,Z2871,Z2871⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4246 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R Z5486 u124 124),Z961,Z961⟩,⟨Z2156,Z6568,Z2156,Z2156⟩,⟨(R u127 Z3164 127),(R Z7317 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4692 u107 107),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1199,(R (R Z5791 u38 38) u102 102),Z1199,Z1199⟩,⟨(R u113 Z2529 113),(R Z6765 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3321,Z7627,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z437 65),Z4878,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1499,Z6020,Z1499,Z1499⟩,⟨(R Z2695 u124 124),(R Z6975 u28 28),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3620⟩,⟨⟨Z702,Z5235,Z702,Z702⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z6246 u28 28),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R Z2907 u88 88),Z7171,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4478 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,(R Z5602 u107 107),Z989,Z989⟩,⟨Z2331,Z6630,Z2331,Z2331⟩,⟨(R u94 Z3213 94),(R Z7404 u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z284,(R Z4761 u106 106),Z284,Z284⟩,⟨Z1277,(R (R Z5808 u38 38) u102 102),Z1277,Z1277⟩,⟨(R u49 Z2546 49),Z6815,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3393,(R Z7685 u28 28),Z3393,Z3393⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5061,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6108,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2753,(R Z7046 u82 82),Z2753,Z2753⟩,Z3670⟩,⟨⟨(R u15 Z741 15),Z5265,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1977,Z6336,Z1977,Z1977⟩,⟨(R u113 Z2953 113),(R (R Z7208 u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4538 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),(R Z5661 u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2367,Z6706,Z2367,Z2367⟩,⟨(R u127 Z3248 127),(R (R Z7505 u28 28) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4802,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1355,(R (R Z5850 u106 106) u124 124),Z1355,Z1355⟩,⟨(R u49 Z2597 49),Z6873,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,Z7804,Z3491,Z3491⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z5118 u38 38) u102 102),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6148,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2811 63),(R Z7092 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3733⟩,⟨⟨(R u15 Z761 15),(R Z5303 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2040,Z6410,Z2040,Z2040⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R Z7234 u28 28) u82 82),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4174 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R Z5458 u107 107),Z922,Z922⟩,⟨(R (R Z2133 u106 106) u107 107),Z6536,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z3124,(R Z7282 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4620 u38 38) u102 102),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1174,(R Z5740 u107 107),Z1174,Z1174⟩,⟨(R Z2479 u44 44),Z6746,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3271 63),(R Z7561 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z401,(R Z4857 u124 124),Z401,Z401⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5982 u28 28),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2669,(R Z6913 u82 82),Z2669,Z2669⟩,Z3579⟩,⟨⟨(R u79 Z656 79),Z5169,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z6202 u82 82),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2878,Z7143,Z2878,Z2878⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4328,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z967,(R (R Z5495 u107 107) u112 112),Z967,Z967⟩,⟨(R Z2210 u44 44),Z6580,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3177,(R Z7342 u28 28),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z238 65),Z4708,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1203 u22 22),(R (R Z5795 u38 38) u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u113 Z2533 113),Z6776,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3327,(R Z7643 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4885 u106 106) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1536 94),Z6030,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2717 49),Z7000,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3637⟩,⟨⟨Z708,(R Z5243 u112 112),Z708,Z708⟩,⟨(R u100 Z1867 100),Z6264,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2911 u88 88),(R (R Z7176 u28 28) u82 82),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3863⟩⟩,⟨⟨⟨Z88,(R Z4500 u112 112),Z88,Z88⟩,⟨Z1016,Z5607,Z1016,Z1016⟩,⟨Z2345,Z6644,Z2345,Z2345⟩,⟨Z3220,(R (R Z7489 u28 28) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R Z295 u102 102),Z4769,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1285 u90 90),(R (R (R Z5813 u38 38) u102 102) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2550 49),(R Z6825 u28 28),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3418,Z7747,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z529 15),(R Z5067 u107 107),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1628 u28 28) u30 30),(R Z6116 u88 88),(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩,⟨(R Z2775 u22 22),(R Z7051 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3686⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5278 u38 38) u102 102) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2001,(R Z6350 u88 88),Z2001,Z2001⟩,⟨Z2965,(R (R Z7213 u82 82) u88 88),Z2965,Z2965⟩,Z3931⟩⟩,⟨⟨⟨Z141,(R Z4546 u124 124),Z141,Z141⟩,⟨(R u86 Z1053 86),(R (R Z5677 u38 38) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6714 u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3252 127),(R (R Z7511 u28 28) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z353,(R Z4809 u112 112),Z353,Z353⟩,⟨(R Z1364 u28 28),Z5882,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2610 49),Z6882,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,Z7822,Z3500,Z3500⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z5140,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6160,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),Z7097,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3758⟩,⟨⟨(R u15 Z768 15),(R Z5310 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z2063 100),Z6422,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3024 63),(R Z7250 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4036 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4188,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z938,Z5463,Z938,Z938⟩,⟨Z2142,Z6544,Z2142,Z2142⟩,⟨(R u63 Z3138 63),(R Z7290 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4638,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1180 u88 88),(R Z5747 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2515 49),(R Z6751 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R Z7566 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z405 u88 88),(R (R (R Z4870 u38 38) u102 102) u107 107),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1467,Z5994,Z1467,Z1467⟩,⟨(R Z2673 u36 36),(R (R Z6947 u28 28) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3596⟩,⟨⟨(R u79 Z660 79),Z5209,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6218 u82 82),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2885,Z7156,Z2885,Z2885⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4356 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R Z5505 u112 112),Z973,Z973⟩,⟨Z2300,Z6598,Z2300,Z2300⟩,⟨Z3194,Z7379,Z3194,Z3194⟩⟩,⟨⟨Z258,(R Z4722 u124 124),Z258,Z258⟩,⟨(R u26 Z1238 26),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u113 Z2537 113),(R Z6796 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3353,(R Z7650 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z455,(R Z4891 u107 107),Z455,Z455⟩,⟨(R u94 (R Z1549 u90 90) 94),Z6050,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2732 113),Z7031,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3644⟩,⟨⟨Z715,(R Z5251 u106 106),Z715,Z715⟩,⟨(R Z1894 u38 38),Z6290,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2926 49),(R Z7185 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4518 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1020 u82 82),(R (R (R Z5623 u38 38) u102 102) u124 124),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2351,Z6664,Z2351,Z2351⟩,⟨Z3224,(R Z7494 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4775 u38 38) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1297 26),(R (R Z5819 u106 106) u112 112),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2570 113),Z6842,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3458,Z7763,Z3458,Z3458⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5072,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 Z1644 94),Z6130,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7062,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3697⟩,⟨⟨(R u79 Z749 79),(R (R Z5284 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2024,(R Z6374 u88 88),Z2024,Z2024⟩,⟨(R u26 Z2978 26),(R Z7218 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3982⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R (R Z4594 u38 38) u102 102) u106 106),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R (R Z5718 u38 38) u102 102) u106 106),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2401,Z6721,Z2401,Z2401⟩,⟨(R u127 Z3256 127),(R Z7525 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z365,(R Z4831 u106 106),Z365,Z365⟩,⟨Z1375,Z5918,Z1375,Z1375⟩,⟨(R u113 Z2632 113),Z6891,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,Z7831,Z3517,Z3517⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z5144 u112 112),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R Z1737 u38 38),Z6168,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2841 127),Z7104,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3762⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5434 u38 38) u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2083,Z6438,Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z7255 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4146,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5443,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2099,(R Z6460 u28 28),Z2099,Z2099⟩,⟨Z3082,(R Z7274 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R (R Z4602 u38 38) u102 102),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1130,(R (R Z5724 u38 38) u102 102),Z1130,Z1130⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6734 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R Z7537 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z374,(R Z4845 u112 112),Z374,Z374⟩,⟨Z1390,Z5954,Z1390,Z1390⟩,⟨Z2645,Z6899,Z2645,Z2645⟩,⟨Z3542,Z7850,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5160 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1789 u36 36),(R Z6182 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2852 127),(R Z7112 u28 28),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4226 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z950,(R (R (R Z5479 u38 38) u102 102) u124 124),Z950,Z950⟩,⟨Z2153,Z6562,Z2153,Z2153⟩,⟨(R u127 Z3153 127),(R Z7310 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4672 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1190,(R Z5752 u124 124),Z1190,Z1190⟩,⟨(R u113 Z2526 113),(R Z6760 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,Z7604,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4875 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 Z1479 94),Z6008,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2686,Z6965,Z2686,Z2686⟩,Z3617⟩,⟨⟨(R Z692 u30 30),(R Z5215 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6230 u82 82),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2897,Z7167,Z2897,Z2897⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4454 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,(R (R Z5589 u38 38) u102 102),Z982,Z982⟩,⟨Z2318,Z6622,Z2318,Z2318⟩,⟨(R u94 Z3210 94),Z7394,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z275,Z4757,Z275,Z275⟩,⟨Z1254,(R (R (R Z5804 u38 38) u102 102) u107 107),Z1254,Z1254⟩,⟨(R u49 Z2543 49),(R Z6804 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,(R Z7674 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z481 u12 12),(R Z4901 u124 124),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6102 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2744 113),(R Z7043 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3665⟩,⟨⟨(R u15 Z728 15),(R (R Z5259 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1920 u102 102),Z6318,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2946 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4527 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,(R Z5656 u106 106),Z1038,Z1038⟩,⟨Z2360,Z6696,Z2360,Z2360⟩,⟨(R u63 Z3238 63),(R (R Z7502 u28 28) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4781,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R Z5835 u124 124),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨Z2594,Z6868,Z2594,Z2594⟩,⟨Z3467,Z7783,Z3467,Z3467⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5099,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6142,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u86 Z2797 86),(R Z7088 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3718⟩,⟨⟨(R u79 Z755 79),(R (R Z5296 u106 106) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2030,(R Z6394 u88 88),Z2030,Z2030⟩,⟨Z2986,(R (R Z7228 u28 28) u82 82),Z2986,Z2986⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4164 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5455 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2128,(R Z6486 u28 28),Z2128,Z2128⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7279 u82 82),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z4610 u38 38) u102 102),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1167,(R (R Z5736 u106 106) u124 124),Z1167,Z1167⟩,⟨(R Z2476 u44 44),Z6742,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3268 63),(R Z7551 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z383,(R Z4853 u107 107),Z383,Z383⟩,⟨(R u76 Z1426 76),Z5968,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2656,(R Z6907 u82 82),Z2656,Z2656⟩,Z3574⟩,⟨⟨(R u79 Z645 79),(R (R Z5164 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z6196 u82 82),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2872,Z7133,Z2872,Z2872⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4250,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z964,(R (R Z5488 u106 106) u107 107),Z964,Z964⟩,⟨(R Z2162 u44 44),Z6572,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3165 127),(R Z7318 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4696 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1200,(R (R (R Z5792 u38 38) u102 102) u112 112),Z1200,Z1200⟩,⟨(R u113 Z2530 113),(R Z6767 u28 28),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,Z7630,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z440 65),(R Z4879 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z6022,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2706 49),(R Z6981 u28 28),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3632⟩,⟨⟨(R u94 Z703 94),Z5236,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z6248 u28 28),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R Z2908 u88 88),Z7172,(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4480 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,(R Z5604 u112 112),Z1004,Z1004⟩,⟨Z2342,Z6632,Z2342,Z2342⟩,⟨(R u94 Z3216 94),Z7416,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u86 Z285 86),Z4763,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1280,(R (R Z5810 u38 38) u102 102),Z1280,Z1280⟩,⟨(R u49 Z2547 49),Z6817,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,(R Z7686 u28 28),Z3395,Z3395⟩⟩,⟨⟨Z512,Z5062,Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6110,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2755,(R Z7047 u82 82),Z2755,Z2755⟩,Z3680⟩,⟨⟨(R u79 Z742 79),(R Z5266 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1978,Z6340,Z1978,Z1978⟩,⟨(R u113 Z2955 113),(R (R Z7209 u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4540 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),(R (R Z5672 u38 38) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2384,Z6708,Z2384,Z2384⟩,⟨(R u127 Z3249 127),(R (R Z7508 u28 28) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4804 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1356,(R (R Z5869 u112 112) u124 124),Z1356,Z1356⟩,⟨(R u49 Z2598 49),Z6878,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,Z7807,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z603 76),(R Z5123 u112 112),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6154,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2814 63),(R Z7093 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3735⟩,⟨⟨(R u15 Z762 15),(R Z5307 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2050,Z6414,Z2050,Z2050⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R Z7235 u28 28) u82 82),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩,(R Z4026 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4176 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,(R Z5460 u112 112),Z923,Z923⟩,⟨(R Z2134 u106 106),Z6538,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3127 63),(R Z7287 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4628 u107 107),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1176 u88 88),(R (R Z5741 u107 107) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2509 49),Z6747,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),(R Z7563 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z402 u88 88),Z4858,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1447,(R Z5984 u28 28),Z1447,Z1447⟩,⟨(R Z2670 u36 36),(R Z6914 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3589⟩,⟨⟨(R u79 Z657 79),(R Z5173 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1850 100),(R Z6204 u82 82),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2882,Z7144,Z2882,Z2882⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4334 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R Z5496 u107 107),Z969,Z969⟩,⟨(R Z2212 u44 44),Z6588,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3183,Z7355,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z239 65),(R Z4710 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1205 u22 22),(R (R (R (R Z5796 u38 38) u102 102) u106 106) u107 107),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u113 Z2534 113),Z6778,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3328,(R Z7645 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z449 65),(R Z4886 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z6032,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2719 49),Z7018,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3639⟩,⟨⟨(R u94 Z711 94),Z5246,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1871,Z6272,Z1871,Z1871⟩,⟨Z2912,(R Z7178 u82 82),Z2912,Z2912⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4506 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5618 u38 38) u102 102) u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2347,Z6652,Z2347,Z2347⟩,⟨(R u94 Z3221 94),(R Z7491 u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z300,Z4771,Z300,Z300⟩,⟨(R Z1286 u90 90),(R (R (R Z5814 u38 38) u102 102) u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2551 49),(R Z6826 u28 28),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,Z7755,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z530 15),Z5068,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1629 u28 28) u30 30),Z6118,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7052 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3688⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5281 u38 38) u102 102) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2002,(R (R Z6354 u28 28) u88 88),Z2002,Z2002⟩,⟨(R u26 Z2969 26),(R (R Z7214 u82 82) u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3943⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4550,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u86 Z1057 86),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6717 u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3253 127),(R Z7522 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z354,Z4810,Z354,Z354⟩,⟨(R Z1366 u28 28),Z5890,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2621 113),(R Z6884 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3501,Z7827,Z3501,Z3501⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z5141 u106 106),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6162,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),Z7098,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3759⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5311,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2066,Z6426,Z2066,Z2066⟩,⟨(R u63 Z3025 63),(R Z7251 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4194,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,(R (R Z5473 u38 38) u102 102),Z940,Z940⟩,⟨Z2143,Z6548,Z2143,Z2143⟩,⟨(R u63 Z3139 63),(R Z7291 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4646,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1181,(R (R Z5748 u112 112) u124 124),Z1181,Z1181⟩,⟨(R u49 Z2517 49),(R (R Z6752 u28 28) u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3294 127),(R Z7568 u28 28),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z406,(R (R Z4871 u38 38) u102 102),Z406,Z406⟩,⟨(R Z1468 u30 30),Z5996,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u100 Z2679 100),(R Z6949 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3613⟩,⟨⟨Z671,Z5210,Z671,Z671⟩,⟨(R u100 Z1854 100),(R Z6220 u82 82),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2886,Z7157,Z2886,Z2886⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4360,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z974,(R Z5506 u124 124),Z974,Z974⟩,⟨Z2302,Z6600,Z2302,Z2302⟩,⟨Z3198,Z7380,Z3198,Z3198⟩⟩,⟨⟨(R Z268 u22 22),Z4726,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u26 Z1239 26),(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u113 Z2538 113),(R Z6798 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,(R Z7651 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z459,(R Z4894 u112 112),Z459,Z459⟩,⟨Z1553,Z6062,Z1553,Z1553⟩,⟨(R u113 Z2733 113),Z7033,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3649⟩,⟨⟨(R u94 Z716 94),Z5253,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1896 u38 38),Z6292,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2927 49),(R (R Z7188 u82 82) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4520 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1021 u88 88),(R (R Z5624 u38 38) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2352,Z6668,Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R Z7497 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4777 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1298 26),(R Z5820 u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2572 113),Z6844,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3460,Z7765,Z3460,Z3460⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5091,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 Z1645 94),Z6132,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u86 Z2783 86),Z7067,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3701⟩,⟨⟨(R u79 Z750 79),(R (R Z5292 u106 106) u107 107),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2025,(R Z6380 u88 88),Z2025,Z2025⟩,⟨(R u26 Z2980 26),(R Z7220 u82 82),(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3992⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R (R Z4595 u38 38) u102 102) u106 106),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6727,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7527 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z366,(R Z4834 u112 112),Z366,Z366⟩,⟨Z1376,Z5922,Z1376,Z1376⟩,⟨(R u113 Z2633 113),Z6892,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3519,Z7832,Z3519,Z3519⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5145,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6170 u82 82),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u127 Z2846 127),Z7105,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3763⟩,⟨⟨(R u79 Z792 79),(R Z5437 u107 107),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2084,Z6440,Z2084,Z2084⟩,⟨(R u127 Z3057 127),(R Z7256 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4154 u38 38) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5445 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2104,(R Z6464 u28 28),Z2104,Z2104⟩,⟨(R Z3092 u44 44),(R Z7275 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z4604 u38 38) u102 102),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1153,(R Z5725 u106 106),Z1153,Z1153⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6735,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7538 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z377,Z4846,Z377,Z377⟩,⟨Z1392,Z5958,Z1392,Z1392⟩,⟨Z2647,Z6900,Z2647,Z2647⟩,⟨Z3547,Z7852,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1798 100),(R (R Z6186 u28 28) u82 82),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2855,(R Z7114 u28 28),Z2855,Z2855⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4238 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z951,(R (R Z5480 u38 38) u102 102),Z951,Z951⟩,⟨Z2154,Z6564,Z2154,Z2154⟩,⟨(R u127 Z3162 127),(R Z7313 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4680 u107 107) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1191,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1191,Z1191⟩,⟨(R u113 Z2527 113),(R Z6761 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,Z7617,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z426 1),(R Z4876 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1480 94),Z6016,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u100 Z2689 100),Z6967,(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3618⟩,⟨⟨(R Z694 u30 30),(R Z5218 u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6242,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2899,Z7169,Z2899,Z2899⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4458,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z983,(R (R Z5599 u38 38) u102 102),Z983,Z983⟩,⟨Z2319,Z6626,Z2319,Z2319⟩,⟨Z3211,(R (R Z7399 u28 28) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4759 u38 38) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1273,(R (R (R Z5806 u38 38) u102 102) u107 107),Z1273,Z1273⟩,⟨(R u49 Z2544 49),(R Z6805 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,(R Z7677 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z486 76),(R Z4903 u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6104 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2745 113),(R Z7044 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3666⟩,⟨⟨(R u15 Z731 15),(R Z5261 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1922 u102 102),Z6322,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2947 113),(R (R Z7206 u82 82) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4530 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1044 u22 22),(R Z5659 u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2361,Z6700,Z2361,Z2361⟩,⟨(R u63 Z3241 63),(R (R Z7503 u28 28) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4782 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),(R Z5846 u106 106),(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R u49 Z2595 49),Z6870,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3488,Z7786,Z3488,Z3488⟩⟩,⟨⟨(R u76 Z599 76),(R Z5100 u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6144,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2800 u102 102),(R Z7089 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3719⟩,⟨⟨(R u79 Z757 79),(R Z5297 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2038,(R Z6398 u88 88),Z2038,Z2038⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z7229 u28 28) u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,(R (R Z4014 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4170,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z887 u22 22),Z5456,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z6490 u28 28),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7280 u82 82),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1168,(R Z5737 u106 106),Z1168,Z1168⟩,⟨(R Z2477 u44 44),Z6744,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3269 63),(R Z7553 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z394,(R Z4855 u112 112),Z394,Z394⟩,⟨(R u76 Z1428 76),(R Z5974 u88 88),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2658,(R Z6910 u82 82),Z2658,Z2658⟩,Z3575⟩,⟨⟨(R u79 Z646 79),(R Z5166 u107 107),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1847 100),(R Z6198 u82 82),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2875,Z7134,Z2875,Z2875⟩,Z3795⟩⟩,⟨⟨⟨Z35,Z4325,Z35,Z35⟩,⟨Z965,(R (R Z5490 u106 106) u112 112),Z965,Z965⟩,⟨Z2203,Z6574,Z2203,Z2203⟩,⟨(R u127 Z3166 127),(R Z7319 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4700,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1201,(R (R Z5793 u38 38) u102 102),Z1201,Z1201⟩,⟨(R u113 Z2531 113),Z6769,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,Z7631,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z441 65),Z4880,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z6026,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2707 49),Z6995,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3633⟩,⟨⟨(R u94 Z705 94),(R (R Z5238 u38 38) u102 102),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u100 Z1863 100),Z6256,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2909 u88 88),(R (R Z7174 u82 82) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4484,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,Z5605,Z1005,Z1005⟩,⟨Z2343,Z6640,Z2343,Z2343⟩,⟨(R u94 Z3218 94),Z7470,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4764 u112 112),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1282 u90 90),(R (R (R Z5811 u38 38) u102 102) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2548 49),(R Z6819 u28 28),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3397,Z7737,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5064 u38 38) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1606,Z6112,Z1606,Z1606⟩,⟨Z2764,(R Z7049 u82 82),Z2764,Z2764⟩,Z3682⟩,⟨⟨(R u79 Z743 79),Z5267,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1989,Z6342,Z1989,Z1989⟩,⟨(R u113 Z2956 113),(R (R Z7211 u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4542,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1051 86),(R (R (R Z5673 u38 38) u102 102) u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6710,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3250 127),(R (R Z7509 u28 28) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4806 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1361,(R Z5870 u112 112),Z1361,Z1361⟩,⟨(R u49 Z2608 49),Z6879,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3496,Z7814,Z3496,Z3496⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z5129 u38 38) u102 102),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6156,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2815 63),(R Z7094 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3739⟩,⟨⟨(R u15 Z766 15),(R (R Z5308 u112 112) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6416,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R Z7236 u28 28) u82 82),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4178,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,Z5461,Z924,Z924⟩,⟨(R Z2135 u107 107),Z6540,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u63 Z3128 63),(R Z7288 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4632,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R Z1177 u88 88),(R Z5742 u107 107),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2510 49),(R Z6748 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),(R Z7564 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4868 u38 38) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1464,Z5990,Z1464,Z1464⟩,⟨(R Z2671 u36 36),(R Z6916 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3591⟩,⟨⟨(R u79 Z658 79),(R Z5187 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1851 100),(R Z6206 u82 82),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2883,Z7154,Z2883,Z2883⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4353 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z970,(R Z5503 u112 112),Z970,Z970⟩,⟨(R Z2214 u44 44),Z6592,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3185,Z7356,Z3185,Z3185⟩⟩,⟨⟨Z247,(R Z4718 u112 112),Z247,Z247⟩,⟨Z1235,(R (R (R Z5797 u38 38) u102 102) u106 106),Z1235,Z1235⟩,⟨(R u113 Z2535 113),(R Z6793 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3351,(R Z7646 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4887 u106 106) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z6034 u82 82),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2727 113),Z7021,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3641⟩,⟨⟨(R u94 Z713 94),Z5247,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1885,Z6280,Z1885,Z1885⟩,⟨(R u49 Z2920 49),(R Z7181 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4510,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z5621 u38 38) u102 102) u112 112),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2348,Z6658,Z2348,Z2348⟩,⟨(R u94 Z3222 94),(R Z7492 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z308 15),Z4772,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1287,(R (R Z5815 u38 38) u102 102),Z1287,Z1287⟩,⟨(R u113 Z2568 113),(R Z6828 u28 28),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3452,Z7756,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z531 15),(R Z5069 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1630 u30 30),Z6120,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7054 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3690⟩,⟨⟨(R u79 Z747 79),(R (R Z5282 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2003,(R Z6362 u88 88),Z2003,Z2003⟩,⟨(R u26 Z2972 26),(R (R Z7215 u28 28) u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩,(R Z3959 u112 112)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4590 u38 38) u102 102),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u86 Z1058 86),(R (R Z5679 u38 38) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6718,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3254 127),(R Z7523 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z360,(R Z4811 u124 124),Z360,Z360⟩,⟨Z1369,Z5914,Z1369,Z1369⟩,⟨(R u113 Z2622 113),(R Z6887 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3505,Z7828,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z608 76),(R Z5142 u107 107),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6164,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),Z7100,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3760⟩,⟨⟨(R u79 Z786 79),(R Z5312 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z2075 100),Z6434,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u63 Z3030 63),(R Z7253 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4206,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z941,(R (R (R Z5474 u38 38) u102 102) u106 106),Z941,Z941⟩,⟨Z2144,Z6556,Z2144,Z2144⟩,⟨(R u63 Z3140 63),(R Z7292 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4660 u106 106) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1187,(R Z5749 u112 112),Z1187,Z1187⟩,⟨(R u49 Z2518 49),(R Z6754 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),(R Z7571 u28 28),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1470 u30 30),Z5998,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2680,(R Z6955 u88 88),Z2680,Z2680⟩,Z3614⟩,⟨⟨Z680,Z5211,Z680,Z680⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z6222 u82 82),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2888,Z7159,Z2888,Z2888⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4426,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z976,Z5507,Z976,Z976⟩,⟨Z2303,Z6608,Z2303,Z2303⟩,⟨(R Z3200 u30 30),Z7382,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4732 u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1241 26),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u113 Z2540 113),(R Z6799 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,(R Z7667 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u26 Z465 26),(R Z4898 u112 112),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6088,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2738 113),(R Z7037 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3651⟩,⟨⟨(R u94 Z717 94),(R Z5254 u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1911,Z6298,Z1911,Z1911⟩,⟨(R u49 Z2932 49),(R Z7198 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4522,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5639 u107 107) u112 112),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2354,Z6670,Z2354,Z2354⟩,⟨(R u63 Z3233 63),(R Z7498 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4778 u107 107),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1308 26),(R (R Z5824 u107 107) u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2573 113),Z6847,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3463,Z7766,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5093 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1657 u88 88),Z6136,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u86 Z2788 86),(R Z7082 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3703⟩,⟨⟨(R u79 Z751 79),(R Z5293 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2027,(R Z6388 u88 88),Z2027,Z2027⟩,⟨(R u26 Z2981 26),(R Z7224 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3998⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R (R (R Z5721 u38 38) u102 102) u112 112),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6730,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7528 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z369,Z4835,Z369,Z369⟩,⟨Z1382,Z5930,Z1382,Z1382⟩,⟨(R u113 Z2634 113),Z6895,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,Z7837,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z612 76),(R Z5146 u124 124),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1765,(R Z6172 u82 82),Z1765,Z1765⟩,⟨(R u127 Z2847 127),Z7106,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3764⟩,⟨⟨Z811,(R Z5439 u112 112),Z811,Z811⟩,⟨Z2089,Z6442,Z2089,Z2089⟩,⟨(R u127 Z3062 127),(R Z7261 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4140⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23129 ok23129)
