import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s33945 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 891803992932794406) (lf 57349)) (node (lf 1319069) (lf 963882483530252364) (lf 1319069) (lf 1319069)) (node (lf 42336231399437) (lf 8265123241897275113548) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 9002839845076273135624) (lf 7315742797) (lf 7315742797))) (node (node (lf 9731907719) (lf 3506545) (lf 8117540267814424346674) (lf 9731907719)) (node (lf 164933992218636) (lf 9298275985030361579536) (lf 164933992218636) (lf 164933992218636)) (node (lf 7852302357) (lf 860280997248581652) (lf 7852302357) (lf 7852302357)) (node (lf 1117027414004498612) (lf 101164465455116) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10805715081) (lf 1008895937198424092) (lf 9002983993249698086980) (lf 10805715081)) (node (lf 101717107957927) (lf 112155286831144) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605901) (lf 1098983324385181746) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846119099) (lf 891794097328144404) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 878304194132918326) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 8043708256622689763380) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 5460866824533992112136) (lf 1925315) (lf 1925315)) (node (lf 3482023) (lf 972885277557686308) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335431) (lf 3457357) (lf 1098969576329019430) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 981902379597906006) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 990904631520952460) (lf 9298276029010826690656) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943823) (lf 115457848393736) (lf 16040943823) (lf 16040943823))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 891813888537444408) (lf 7453250302387237781643)) (node (lf 16107552912) (lf 1116978477548437532) (lf 16107552912) (lf 16107552912)) (node (lf 135804116066455) (lf 1004421474092253204) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 118756651761676) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220629) (lf 113260637044776) (lf 118760812511306) (lf 1220629)) (node (lf 66524279136309) (lf 963882476215304232) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766861) (lf 14966882372) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153060609606975708) (lf 8560280123490093989908) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10478164982626875817996) (lf 1135014320695902262) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1630279) (lf 918834384642506806) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 7748299118475156291592) (lf 6778560549) (lf 6778560549)) (node (lf 3440925) (lf 14764703780) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 120957688315946) (lf 4630683653)) (node (lf 22542605918217) (lf 1135030264486920288) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 14966390792) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 1044909887589253128) (lf 7852679251) (lf 7852679251))) (node (node (lf 702640716170477700) (lf 79169334018064) (lf 8560262128882793775160) (lf 702640716170477700)) (node (lf 133603213631667) (lf 9298140883638609985564) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769417) (lf 122610042732580) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775456441) (lf 945837291111481364) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1499287) (lf 95668450885678) (lf 134154915053656) (lf 1499287)) (node (lf 11585104751532957843482) (lf 1117024657037197352) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 778319) (lf 14966931530) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 828755793682972708) (lf 2056383) (lf 2056383))) (node (node (lf 14832345229) (lf 1135014320964337722) (lf 14832345229) (lf 14832345229)) (node (lf 40136939708425) (lf 131948912115776) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 74774038741000) (lf 16577781927) (lf 16577781927)) (node (lf 3424553) (lf 127550597431332) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355786375) (lf 3195235) (lf 8560118010396182773810) (lf 13355786375)) (node (lf 102816082649227) (lf 1116971880478474256) (lf 102816082649227) (lf 102816082649227)) (node (lf 5973368853) (lf 891817738975625228) (lf 5973368853) (lf 5973368853)) (node (lf 8389599349) (lf 6789149493632830849036) (lf 8389599349) (lf 8389599349))) (node (node (lf 13892706443) (lf 107212853018652) (lf 8117477227315245695044) (lf 13892706443)) (node (lf 64324987297813) (lf 1080962874132037672) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003542139035) (lf 122606955888682) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302006923448) (lf 7969795161945964691476) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12416360585) (lf 819754099167117364) (lf 9003056061838852423768) (lf 12416360585)) (node (lf 16912957620) (lf 981883680853590068) (lf 16912957620) (lf 16912957620)) (node (lf 1153045214564909216) (lf 1826924) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657969217) (lf 990889780730806308) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269903) (lf 138549404860480) (lf 1269903) (lf 1269903)) (node (lf 99739700883462732043010058) (lf 1135019264605519944) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117024664621465828) (lf 8560054936911655288840) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359031) (lf 7231952430489609371686) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 90119) (lf 3227973) (lf 127554489745446) (lf 90119)) (node (lf 1843361) (lf 1080976071694614604) (lf 1843361) (lf 1843361)) (node (lf 59929625468997) (lf 9150666036628746534988) (lf 59929625468997) (lf 59929625468997)) (node (lf 8389501029) (lf 7969876220142187741192) (lf 8389501029) (lf 8389501029))) (node (node (lf 2885787659) (lf 3375481) (lf 7453367412465659838520) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 918820090991149084) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 882810540257738772) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 7453367388276404027404) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 1116999920441557020) (lf 1044942872938086468) (lf 5570207763)) (node (lf 135802102669479) (lf 131948912050216) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 12819300408) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658419804) (lf 127553281785876) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361547) (lf 107214598111286) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 8265105214304626065460) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 7231754255613330292744) (lf 1597603) (lf 1597603)) (node (lf 3293449) (lf 1098986069003108388) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3440975) (lf 828755797172748330) (lf 1597579)) (node (lf 56628540153895) (lf 1135024766928781398) (lf 56628540153895) (lf 56628540153895)) (node (lf 120960037978252) (lf 122604673597448) (lf 120960037978252) (lf 120960037978252)) (node (lf 16040714415) (lf 9127690248) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946296333) (lf 3383707) (lf 909828287046959160) (lf 1946296333)) (node (lf 1466419) (lf 1008892084880998428) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 1099000914557960212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077753) (lf 134149814779916) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312403) (lf 119857706909736) (lf 134153975529546) (lf 10537312403)) (node (lf 35737953542185) (lf 1117004865827602472) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709890863261) (lf 1004421477313478724) (lf 123709890863261) (lf 123709890863261)) (node (lf 1007735) (lf 1098959680724369428) (lf 1007735) (lf 1007735))) (node (node (lf 10537361557) (lf 107214866546746) (lf 10537361557) (lf 10537361557)) (node (lf 98530627489893313900199942) (lf 918834384642572342) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134155989721284) (lf 747672307484622856) (lf 134155989721284) (lf 134155989721284)) (node (lf 3359007) (lf 972892974139195428) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 8117513241818613563434) (lf 13221568645)) (node (lf 57727112241161) (lf 1135043458626453624) (lf 57727112241161) (lf 57727112241161)) (node (lf 7718264915) (lf 122604674187272) (lf 7718264915) (lf 7718264915)) (node (lf 16846332147) (lf 81373255860236) (lf 16846332147) (lf 16846332147))) (node (node (lf 918820095354028164) (lf 918841536031588368) (lf 990893080339775544) (lf 918820095354028164)) (node (lf 8929061900174174208146) (lf 9298275991627431346204) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16711950553) (lf 1004410480183771174) (lf 16711950553) (lf 16711950553)) (node (lf 141303956283577) (lf 81371108507668) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159239) (lf 918841538044854318) (lf 15570141288) (lf 12282159239)) (node (lf 12550758555) (lf 9150395804158429397038) (lf 12550758555) (lf 12550758555)) (node (lf 1827023) (lf 1099000918181838922) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 11408850980) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 112163272884288) (lf 270351) (lf 270351)) (node (lf 57730333745221) (lf 1008919572671742016) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 91268592222216) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391789) (lf 7231889380094826070054) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 8117459203021131530290) (lf 13355901063)) (node (lf 837765199679471754) (lf 8043591143241168617488) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7852417093) (lf 9396019212) (lf 7852417093) (lf 7852417093)) (node (lf 8389566517) (lf 747674511205515276) (lf 8389566517) (lf 8389566517))) (node (node (lf 7600842263877932630150) (lf 819744752848519196) (lf 120959433146436) (lf 7600842263877932630150)) (node (lf 134702591025331) (lf 100059853537320) (lf 134702591025331) (lf 134702591025331)) (node (lf 8191345281055680184474) (lf 882810542271004722) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 7969822183543728963604) (lf 8389615675) (lf 8389615675))) (node (node (lf 14563942537) (lf 107214463828020) (lf 14563942537) (lf 14563942537)) (node (lf 532543) (lf 963869282075738164) (lf 532543) (lf 532543)) (node (lf 942187) (lf 16376389748) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 891813885987192868) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564823) (lf 117658683621448) (lf 1564823) (lf 1564823)) (node (lf 120410416455883) (lf 1117010363385823304) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549880548) (lf 97865662087176) (lf 136355549880548) (lf 136355549880548)) (node (lf 3277113) (lf 8117396146029278461990) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 9002956955159259398182) (lf 77978150488493595035746308)) (node (lf 352291) (lf 963883583041880142) (lf 352291) (lf 352291)) (node (lf 12249052438445024641036) (lf 9298167932724164952142) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584211023) (lf 108860778528776) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 3473785) (lf 8117450199120411656248) (lf 10403029131)) (node (lf 11745419407) (lf 1116978477548240924) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038939215052822) (lf 909832138022010900) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130791) (lf 108861046964236) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 100066497314856) (lf 115462009143366) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 113254932742184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 972882535221231672) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025498824900700) (lf 8117513229723985657876) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14698111123) (lf 963877534855512118) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 9298140896832749518900) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 630578721870413832) (lf 7852597349) (lf 7852597349)) (node (lf 3440913) (lf 1044943972181000228) (lf 3440913) (lf 3440913)))) (node (node (node (lf 872488965) (lf 3195219) (lf 8560172049193664806954) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 1080983770423492698) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920488879339913230) (lf 1004403881100640264) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171752) (lf 8560235080896750436360) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 127555697705016) (lf 81000833945388945089052676)) (node (lf 63225878470707) (lf 7896125283639350624284) (lf 63225878470707) (lf 63225878470707)) (node (lf 5973401673) (lf 122607894986788) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445950812216) (lf 9002983962463372509196) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12147925125) (lf 131952334995496) (lf 118761349382226) (lf 12147925125)) (node (lf 11511308765289750364200) (lf 1117005965339246632) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1008927827197264028) (lf 1098986074036666436) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105595) (lf 882796790993436708) (lf 2105595) (lf 2105595))) (node (node (lf 14832345243) (lf 963872585778118714) (lf 14832345243) (lf 14832345243)) (node (lf 118211393151111) (lf 8855401025763917086774) (lf 118211393151111) (lf 118211393151111)) (node (lf 6912794663) (lf 882780298319003656) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 1098993765584617508) (lf 3227941) (lf 3227941)))) (node (node (node (lf 882786900221427845) (lf 3375457) (lf 9002983978956046925866) (lf 882786900221427845)) (node (lf 57728185999369) (lf 7526974222785304559632) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089990970954113218) (lf 122604942032908) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880243) (lf 891789696731217932) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 981891930814890000) (lf 1098979471933669432) (lf 3154255887)) (node (lf 31339638579221) (lf 1008901980485435432) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626072694859) (lf 1099000915765919782) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956185305) (lf 91269397528596) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416376981) (lf 981891932828155950) (lf 972892975481421906) (lf 12416376981)) (node (lf 138001260109979) (lf 918829986596061230) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095537184) (lf 14496292952) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067577) (lf 93465736462372) (lf 8658067577) (lf 8658067577))) (node (node (lf 516111) (lf 119857706909760) (lf 516111) (lf 516111)) (node (lf 12101532535098123534344) (lf 1117024657037197376) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 108807751488355205487820840) (lf 747672312182259720) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440943) (lf 765703203366191142) (lf 3440943) (lf 3440943)))) (node (node (node (lf 40134925950981) (lf 3178861) (lf 118759201898546) (lf 40134925950981)) (node (lf 8633913991695749628042) (lf 8264961079325340647440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852499033) (lf 972882532268441612) (lf 7852499033) (lf 7852499033)) (node (lf 139104664576181) (lf 7453250294686092181516) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1224996691971784712) (lf 107212853215260) (lf 7969939303522319876164) (lf 1224996691971784712)) (node (lf 12416622741) (lf 1080963973643681832) (lf 12416622741) (lf 12416622741)) (node (lf 1810525) (lf 12819251250) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 107762072190996) (lf 16980599027) (lf 16980599027))) (node (node (lf 972865490509791368) (lf 963877534721294388) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1564859) (lf 1116991671688036404) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 1098993770618060882) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281824) (lf 990893079265738788) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 8191210140627507527822) (lf 123156241842248) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 1080987063388209224) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7181262891) (lf 8560090965708674318344) (lf 7181262891) (lf 7181262891)) (node (lf 3440955) (lf 7305793449980110340134) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 8560280133385698639910) (lf 1335429)) (node (lf 1466531) (lf 1008919579315667022) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 9298167939321234718810) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194347) (lf 891787500258377736) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624270987) (lf 3219847) (lf 108863999754296) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 819740898383806492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415303) (lf 14966489108) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880247) (lf 7748542315054057996300) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 13086752808) (lf 134153707094086) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 131948912115752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718491165) (lf 1099000916973879352) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224719069) (lf 8117540251321749930004) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8043618171440365453450) (lf 1008913531129298998) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112163408068740) (lf 9298276004821570879540) (lf 112163408068740) (lf 112163408068740)) (node (lf 7315693637) (lf 6567707497755597504520) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 972888576092618788) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 891806191956049962) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1080987066810892384) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 999912930287337614) (lf 1004411577682149384) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194345) (lf 972852293551194120) (lf 16175194345) (lf 16175194345))) (node (node (lf 86321394720901) (lf 783715955024183312) (lf 8117513249515194957880) (lf 86321394720901)) (node (lf 92487031319405306755432466) (lf 9150503880653881835548) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526426882121) (lf 1564708) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775554793) (lf 801722100888141844) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838659603) (lf 138551552344104) (lf 134154512400466) (lf 5838659603)) (node (lf 16711622837) (lf 1117012562409111592) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232406172) (lf 14966898758) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2105535) (lf 972868784883023908) (lf 2105535) (lf 2105535))) (node (node (lf 14832378013) (lf 1008913531397734458) (lf 14832378013) (lf 14832378013)) (node (lf 1035945575395639430) (lf 918836583665827898) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 945830694041714696) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 1098997064119549988) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 101167015591986) (lf 4765048839)) (node (lf 3959808043) (lf 79169669365776) (lf 3959808043) (lf 3959808043)) (node (lf 8929206034056095482002) (lf 860288693293219852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 972854491231846412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 1116999919636250640) (lf 8560181070686570725444) (lf 9731956871)) (node (lf 64324987412501) (lf 918833285130780712) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139091) (lf 12819185706) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812360920) (lf 93468420816916) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14564139159) (lf 1080971124630487086) (lf 1044950569519480914) (lf 14564139159)) (node (lf 16980074677) (lf 7527091336166825705524) (lf 16980074677) (lf 16980074677)) (node (lf 1153045214564942040) (lf 15570108511) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658034801) (lf 909824986230177828) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319055) (lf 123158389325888) (lf 1319055) (lf 1319055)) (node (lf 43435877294091) (lf 981896874993221704) (lf 43435877294091) (lf 43435877294091)) (node (lf 108807751488355205353373736) (lf 7305676339897124077576) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3195187) (lf 7748434242956652068902) (lf 3195187) (lf 3195187)))) (node (node (node (lf 79791760605864921497911300) (lf 3375473) (lf 134152364916786) (lf 79791760605864921497911300)) (node (lf 7315169293) (lf 1116971880478670864) (lf 7315169293) (lf 7315169293)) (node (lf 7852466197) (lf 1098983321835044876) (lf 7852466197) (lf 7852466197)) (node (lf 139104664461493) (lf 8560054939110678544396) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956873) (lf 927848736091652124) (lf 9002956971651933814852) (lf 9731956873)) (node (lf 1499191) (lf 102259413696552) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 1004421476105519154) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 8560172037099036901396) (lf 16846315739) (lf 16846315739))) (node (node (lf 972878685320413320) (lf 1008905283517022260) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1441222253865320504) (lf 8043699249423435006004) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1990887) (lf 1099000919121363032) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 891820483057057828) (lf 3219847) (lf 3219847))) (node (node (lf 6509830173) (lf 136352529055816) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 1135039055815114824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 7969822176946659196936) (lf 16846250155) (lf 16846250155)) (node (lf 3408193) (lf 882796793678037030) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 111061815083046) (lf 90117)) (node (lf 10805813393) (lf 981896882039767116) (lf 10805813393) (lf 10805813393)) (node (lf 59929625469003) (lf 9298140910026889052236) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 7305793433487435923464) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731907717) (lf 3539313) (lf 8560262125584258891826) (lf 9731907717)) (node (lf 1433647) (lf 819740897712603164) (lf 1433647) (lf 1433647)) (node (lf 12544308438262711205956) (lf 860285395295158292) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1135041812513980596) (lf 7969822179145682452492) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 720655664502898824) (lf 1008913529384468508) (lf 8560280149878373056580) (lf 720655664502898824)) (node (lf 101717107957911) (lf 113254932676648) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398229021) (lf 1099000916571226162) (lf 51133398229021) (lf 51133398229021)) (node (lf 9298289549712696230074) (lf 111060607123476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959644171) (lf 100066497396790) (lf 3959644171) (lf 3959644171)) (node (lf 581699) (lf 8265069185507607035956) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 630578717038575624) (lf 1925283) (lf 1925283)) (node (lf 3383707) (lf 990899676335603748) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597575) (lf 3490125) (lf 7231952432688632627242) (lf 1597575)) (node (lf 1368103) (lf 1008923977362178134) (lf 1368103) (lf 1368103)) (node (lf 112713499443340) (lf 860268901815189512) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040943791) (lf 118756383326216) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155085) (lf 3506557) (lf 9002902921859335503928) (lf 1155085)) (node (lf 16107552912) (lf 918820090991411228) (lf 16107552912) (lf 16107552912)) (node (lf 9076798002144061571270) (lf 990896931314827284) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 120955675049996) (lf 2039929) (lf 2039929))) (node (node (lf 3556941843) (lf 113262784528424) (lf 120959835799626) (lf 3556941843)) (node (lf 35737953558569) (lf 981896874993221672) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733389981) (lf 945863686705791044) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056891) (lf 9003001981259928535060) (lf 1056891) (lf 1056891))) (node (node (lf 10478164980977407000588) (lf 102265520652346) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 47834058006599) (lf 927841584031465526) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 7969660047360073564168) (lf 16443580645) (lf 16443580645)) (node (lf 3473693) (lf 15570108452) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 127554758180906) (lf 4630814725)) (node (lf 57727112241189) (lf 1117024662070427760) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107619411) (lf 945860934235734024) (lf 6107619411) (lf 6107619411)) (node (lf 7852679219) (lf 9003056017858387312648) (lf 7852679219) (lf 7852679219))) (node (node (lf 7526974222789667537028) (lf 107212047908880) (lf 972878681830260792) (lf 7526974222789667537028)) (node (lf 6863008549520194945170) (lf 9150593952646429409308) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136904298930391) (lf 122610311200804) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775325369) (lf 972858889278357524) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1761431) (lf 107214061174830) (lf 127558113624156) (lf 1761431)) (node (lf 12550824107) (lf 1135039055815114792) (lf 12550824107) (lf 12550824107)) (node (lf 1843423) (lf 1004421477716131914) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 882798990016725028) (lf 2023663) (lf 2023663))) (node (node (lf 8117288054694580748428) (lf 10939334720) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57730333745223) (lf 136347495497792) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 1098953083654012936) (lf 15503777959) (lf 15503777959)) (node (lf 3457321) (lf 1099005860212703268) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208351879) (lf 3260771) (lf 107764085456946) (lf 11208351879)) (node (lf 129205167055019) (lf 810727102059282448) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241804357) (lf 909832137485139980) (lf 6241804357) (lf 6241804357)) (node (lf 68727597867061) (lf 7305658327697637818380) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222791) (lf 783715955829489692) (lf 909834884116725828) (lf 11745222791)) (node (lf 11363716797751741415444) (lf 1116991671687872552) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 138003407855819) (lf 1098983323848310826) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854496202495295672) (lf 7231952420594004721684) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14563844233) (lf 878301994975412276) (lf 1098997064119713880) (lf 14563844233)) (node (lf 138550948823196) (lf 1008905279020466228) (lf 138550948823196) (lf 138550948823196)) (node (lf 843877) (lf 16375513151) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 1044932977064558628) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564827) (lf 138551552344128) (lf 1564827) (lf 1564827)) (node (lf 99740291179273090748661770) (lf 1080977167783411784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957033582820) (lf 765686710691774472) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408183) (lf 7305739406784581795878) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 11140956198) (lf 155655)) (node (lf 15100813457) (lf 1080976073842098252) (lf 15100813457) (lf 15100813457)) (node (lf 51132458639373) (lf 9298276018015710412876) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501005) (lf 8560172030501967134728) (lf 8389501005) (lf 8389501005))) (node (node (lf 5033271307) (lf 3408249) (lf 107764488110136) (lf 5033271307)) (node (lf 11745452199) (lf 981870486713860124) (lf 11745452199) (lf 11745452199)) (node (lf 48934106587207) (lf 1004410478975811604) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 107761535320076) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 1134996726765027356) (lf 9003056050843736145988) (lf 5570453523)) (node (lf 100617327796375) (lf 136347495432232) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 12348809272) (lf 6510321693) (lf 6510321693)) (node (lf 14020102025499227619420) (lf 9932996628) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12550643867) (lf 918841538581725238) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 9150548929844295155764) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 7305541231908302716936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 13288128548) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3457359) (lf 9002839863767970807850) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 1008926174237950042) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 1004393985495842824) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 134149546344456) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42333143965709) (lf 3408255) (lf 115461069619256) (lf 42333143965709)) (node (lf 32439284441139) (lf 1080949679992668188) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 122606955348004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305946681) (lf 8117513225325939146764) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12147925139) (lf 119859854393384) (lf 8117513259410799607882) (lf 12147925139)) (node (lf 66524816023605) (lf 1135019264605519912) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218653) (lf 1004423676336767044) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007727) (lf 765703198936973348) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230805) (lf 918841538850160698) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217785703672605851654) (lf 1008906378532159542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 765686706262540296) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 990907372917112868) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 9002956957358282653738) (lf 10000375941)) (node (lf 31338833158153) (lf 702640709391581200) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438020456222074355730) (lf 1098983321566609416) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 747674506507878412) (lf 16443662547) (lf 16443662547))) (node (node (lf 918820095555379332) (lf 927848735286345744) (lf 9003002001051137835064) (lf 918820095555379332)) (node (lf 8929061901273685835922) (lf 95661806960680) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354476007638) (lf 12819152934) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905641238745) (lf 1098959680723779604) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429642887) (lf 927848737299611694) (lf 134155988795496) (lf 14429642887)) (node (lf 16845856939) (lf 819750793988456494) (lf 16845856939) (lf 16845856939)) (node (lf 1843297) (lf 14094426194) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 945849385739436068) (lf 1958079) (lf 1958079))) (node (node (lf 516129) (lf 113260637044800) (lf 516129) (lf 516129)) (node (lf 48933166948361) (lf 1117005965339246656) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642281) (lf 7969741112153366380552) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522861) (lf 93469628776486) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 8560181060790966075442) (lf 13356032135)) (node (lf 1053944579064422562) (lf 8264952072126085890064) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5570600981) (lf 14966423564) (lf 5570600981) (lf 5570600981)) (node (lf 112434676557187077582389300) (lf 6789167508031340363788) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1187857) (lf 878301993364799516) (lf 127556503011396) (lf 1187857)) (node (lf 12148170901) (lf 100060390408232) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956933029675162) (lf 1004410480989077554) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332411) (lf 8117396136133673811988) (lf 8255332411) (lf 8255332411))) (node (node (lf 14564139169) (lf 107214463893556) (lf 14564139169) (lf 14564139169)) (node (lf 516155) (lf 981883680853655604) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 1004421478253002834) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 12348489764) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826967) (lf 117660831105096) (lf 1826967) (lf 1826967)) (node (lf 113813212455051) (lf 1008926169741606984) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925227) (lf 7748434226463977652232) (lf 1925227) (lf 1925227)) (node (lf 3326265) (lf 8560118003799113007142) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 8117540261217354580006) (lf 1106053)) (node (lf 417827) (lf 981897979403911246) (lf 417827) (lf 417827)) (node (lf 12249124504285601153036) (lf 9298276019115222040654) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584210991) (lf 7748524298456525225992) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 3506553) (lf 8560172056890246201400) (lf 11476770955)) (node (lf 16040452263) (lf 1134992876326158364) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748167) (lf 1004413777510744084) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 8560181039900245147660) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 107214597963816) (lf 118760544075846) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 117653516124200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369933) (lf 1004421476508172344) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245789) (lf 8560235087493820203028) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627467) (lf 981884785264377910) (lf 12550627467) (lf 12550627467)) (node (lf 5167980613) (lf 9150593965840568942644) (lf 5167980613) (lf 5167980613)) (node (lf 7047258181) (lf 9002641686692668473352) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 108858899480612) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3293523) (lf 882798992701292586) (lf 1409359877)) (node (lf 100617059360903) (lf 1117012567442522202) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 882810539452432392) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200723052) (lf 9002956938666584981512) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 86321394720907) (lf 878287698908119056) (lf 12348915768) (lf 86321394720907)) (node (lf 92484965266054652776169490) (lf 8043699236229295472668) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8120901719) (lf 107764957872164) (lf 8120901719) (lf 8120901719)) (node (lf 113643491687329514818043960) (lf 990868891083964428) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 810733704834072708) (lf 131954482479144) (lf 120960372670546) (lf 810733704834072708)) (node (lf 12416639157) (lf 1008923970718318632) (lf 12416639157) (lf 12416639157)) (node (lf 1135030266232520860) (lf 1099000917779185732) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 891803990382395428) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 963877535123947578) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035945575865442498) (lf 9150593966940080570422) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040927463) (lf 891787497707962376) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 990910671452045348) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3408225) (lf 9003001993354556440618) (lf 1105927)) (node (lf 10920940896786378440712) (lf 810727101253877776) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 981902380672499858) (lf 860280996711710732) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315731) (lf 909804095509135372) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 1008895936393117712) (lf 7453376426261984362564) (lf 5301739535)) (node (lf 64325255864371) (lf 819754091852234792) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961242) (lf 1004403883382341674) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 7748380189865518874644) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14563860629) (lf 1008901984982138926) (lf 9002984000946279481426) (lf 14563860629)) (node (lf 138001260044443) (lf 1008901980485648430) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450695200) (lf 14967046232) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 828760191729549348) (lf 8658067569) (lf 8658067569))) (node (node (lf 86441664369572614215221262) (lf 119859854393408) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12101532535098123517960) (lf 1135043453861691456) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 108807456308923179341512744) (lf 9002758780282980319240) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457327) (lf 9002776811174164250662) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40134926016521) (lf 3195245) (lf 120958225186866) (lf 40134926016521)) (node (lf 2885984269) (lf 837748699823554576) (lf 2885984269) (lf 2885984269)) (node (lf 6241853461) (lf 1004421473555382284) (lf 6241853461) (lf 6241853461)) (node (lf 139104933028069) (lf 93467883945996) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224996691971768328) (lf 89620667236380) (lf 8117513256112264724548) (lf 1224996691971768328)) (node (lf 16443187381) (lf 1116992771199516712) (lf 16443187381) (lf 16443187381)) (node (lf 6510321755) (lf 11946156082) (lf 6510321755) (lf 6510321755)) (node (lf 16980599019) (lf 7748515297854340235284) (lf 16980599019) (lf 16980599019))) (node (node (lf 972878685320429716) (lf 981883680853491747) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1564855) (lf 1135006070465953844) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 1099000918718709842) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 1044936275599491108) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 123158389325896) (lf 1318945) (lf 1318945)) (node (lf 8043708269824413548682) (lf 1117015860944044104) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943819) (lf 9002812823478508863496) (lf 16040943819) (lf 16040943819)) (node (lf 3473723) (lf 107763280150566) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 990883184735125542) (lf 1597573)) (node (lf 3557105701) (lf 1080977173353726030) (lf 3557105701) (lf 3557105701)) (node (lf 121509793849485) (lf 9150666044325327929434) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194343) (lf 9002902895471056437256) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 3375485) (lf 7748524324844804292664) (lf 11476885643)) (node (lf 16174669969) (lf 819740898920677404) (lf 16174669969) (lf 16174669969)) (node (lf 119311441649815) (lf 945860935041040404) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 8117477196528920117260) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 10939334696) (lf 8560262136579375169606) (lf 14161240211)) (node (lf 1515577) (lf 136347495497768) (lf 1515577) (lf 1515577)) (node (lf 123709890977997) (lf 1004411581708681284) (lf 123709890977997) (lf 123709890977997)) (node (lf 17249050869) (lf 8560262109091584475156) (lf 17249050869) (lf 17249050869))) (node (node (lf 1286173) (lf 1080971125167358006) (lf 1286173) (lf 1286173)) (node (lf 1026932878448541828) (lf 837769590544482358) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693605) (lf 6789068426640514777096) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 111057922768932) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 111062083518506) (lf 2483134469)) (node (lf 1035927981061849222) (lf 1080987068958376032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998050958) (lf 1004413776705437704) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17248952553) (lf 9002983960264349253640) (lf 17248952553) (lf 17248952553))) (node (node (lf 112709673787525) (lf 878297594512916496) (lf 8560235107285029503032) (lf 112709673787525)) (node (lf 102816619602099) (lf 9298077833243826683932) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510288969) (lf 778276) (lf 6510288969) (lf 6510288969)) (node (lf 136905775554777) (lf 828743699055018004) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5838921751) (lf 878300895061114926) (lf 120960775323736) (lf 5838921751)) (node (lf 136351858475188) (lf 1080987063388209192) (lf 136351858475188) (lf 136351858475188)) (node (lf 794719) (lf 1004418178912763974) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 990883183660941348) (lf 2056439) (lf 2056439))) (node (node (lf 10537312397) (lf 1080971125435793466) (lf 10537312397) (lf 10537312397)) (node (lf 8486466157489704943750) (lf 1080966172667084858) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 972852292208590856) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 1044956066809085988) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 7748461271151486107698) (lf 9597689991)) (node (lf 3959775243) (lf 918813493921382416) (lf 3959775243) (lf 3959775243)) (node (lf 6241853523) (lf 1004403881369075724) (lf 6241853523) (lf 6241853523)) (node (lf 2007157) (lf 1044912086343516172) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 1134996725959720976) (lf 891820485607211076) (lf 11745239183)) (node (lf 31339638464533) (lf 963869282075574312) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439131) (lf 1004421475568648234) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360888) (lf 6789203541226405904404) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805747849) (lf 1116999921649516590) (lf 9003056058540317540434) (lf 10805747849)) (node (lf 16980074653) (lf 9150404814656219037748) (lf 16980074653) (lf 16980074653)) (node (lf 1013431976714764448) (lf 15571083368) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658034785) (lf 11945787428) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564833) (lf 131952334995520) (lf 1564833) (lf 1564833)) (node (lf 58829979639883) (lf 1008918473160097864) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803303) (lf 93467615510536) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277107) (lf 7969795171841569341478) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740205152082650513412) (lf 3408241) (lf 7969939293626715226162) (lf 9740205152082650513412)) (node (lf 164929563033612) (lf 1134986279256588304) (lf 164929563033612) (lf 164929563033612)) (node (lf 7852499013) (lf 1099000914021089292) (lf 7852499013) (lf 7852499013)) (node (lf 1135043461982863588) (lf 97865930522636) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 88520417976457) (lf 963877533110681628) (lf 8117540277710028996676) (lf 88520417976457)) (node (lf 31339772796967) (lf 1008908577555300392) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869901) (lf 990896933328093234) (lf 6241869901) (lf 6241869901)) (node (lf 16846315707) (lf 882786898073387028) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 1008913530995081268) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705568800) (lf 8265060178308352278580) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892547) (lf 120959097733212) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 909834881834975268) (lf 3285391) (lf 3285391))) (node (node (lf 4362346513) (lf 138551552344136) (lf 4362346513) (lf 4362346513)) (node (lf 1679437) (lf 1135043453861691464) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 8117396129536604045320) (lf 15772246187) (lf 15772246187)) (node (lf 3440961) (lf 9002893904764476096550) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 118758396592166) (lf 155653)) (node (lf 15100813469) (lf 1008918477656555596) (lf 15100813469) (lf 15100813469)) (node (lf 51132458688525) (lf 9150593979034708475980) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389533805) (lf 107761266884616) (lf 8389533805) (lf 8389533805))) (node (node (lf 79174032212100) (lf 3277173) (lf 9002983983354093436978) (lf 79174032212100)) (node (lf 11142112669538808283150) (lf 85766202261532) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12544308438262711205908) (lf 1004400583371014164) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1135043461982748852) (lf 8560117989505461846028) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1204243) (lf 1080953531236483100) (lf 990899677409542212) (lf 1204243)) (node (lf 135802102669491) (lf 119852807749672) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 882810542673657912) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 115458653700116) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 107214598045750) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 9150512901047276126260) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 6124949611188743929864) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 1044942872669356068) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3359055) (lf 101166478721066) (lf 1204363)) (node (lf 30239724216359) (lf 1080981571400237142) (lf 30239724216359) (lf 30239724216359)) (node (lf 120960038027404) (lf 1004384089891045384) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040911055) (lf 120955406614536) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140957195) (lf 3539325) (lf 111063023042616) (lf 1140957195)) (node (lf 16107552912) (lf 963856087936204828) (lf 16107552912) (lf 16107552912)) (node (lf 8191327264458147414166) (lf 105013293449236) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440295481) (lf 127552744914956) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3557007381) (lf 117658683621416) (lf 127556905664586) (lf 3557007381)) (node (lf 66524816023607) (lf 1008918473160097832) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766813) (lf 1004418178778546244) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056887) (lf 1044916484659019796) (lf 1056887) (lf 1056887))) (node (node (lf 10478164982626875768844) (lf 107214866481210) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 56630687948871) (lf 1008906378532094006) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241477) (lf 666607518889443336) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 884772) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 11409391658) (lf 9463472261)) (node (lf 31338833174537) (lf 1135039058432458864) (lf 31338833174537) (lf 31338833174537)) (node (lf 7718232147) (lf 1004418174752014344) (lf 7718232147) (lf 7718232147)) (node (lf 7718199347) (lf 1098953083654602760) (lf 7718199347) (lf 7718199347))) (node (node (lf 918813498284261508) (lf 89619861930000) (lf 9002983986652628320312) (lf 918813498284261508)) (node (lf 8929061901273753084066) (lf 9298167905236374257692) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15101272279) (lf 14966161444) (lf 15101272279) (lf 15101272279)) (node (lf 141303956283625) (lf 990873288056274964) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159251) (lf 107214061240366) (lf 14764834908) (lf 12282159251)) (node (lf 12550824091) (lf 1135043453861691432) (lf 12550824091) (lf 12550824091)) (node (lf 1827035) (lf 122609103372362) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 891806189405683748) (lf 2023647) (lf 2023647))) (node (node (lf 270363) (lf 13086818368) (lf 270363) (lf 270363)) (node (lf 48933166964745) (lf 1008918473160097856) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 6272640657369000624136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506473) (lf 134148204101668) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 882803390747803698) (lf 13355835527)) (node (lf 129204361715851) (lf 7527082309176361648144) (lf 129204361715851) (lf 129204361715851)) (node (lf 7852499027) (lf 1004413776973873164) (lf 7852499027) (lf 7852499027)) (node (lf 8121131109) (lf 91268860657676) (lf 8121131109) (lf 8121131109))) (node (node (lf 13892706439) (lf 878297595318222876) (lf 115461874925636) (lf 13892706439)) (node (lf 12416622771) (lf 1135006070465789992) (lf 12416622771) (lf 12416622771)) (node (lf 138003407790235) (lf 1099000916034355242) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056315) (lf 101165002326036) (lf 2056315) (lf 2056315))) (node (node (lf 14564139157) (lf 878304193998700596) (lf 9003056064037875679324) (lf 14564139157)) (node (lf 16912957596) (lf 1116991671687970868) (lf 16912957596) (lf 16912957596)) (node (lf 876647) (lf 16376127604) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 97863783039012) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826971) (lf 112163272884296) (lf 1826971) (lf 1826971)) (node (lf 99740291233316286277107722) (lf 981902372551442504) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136355080093924) (lf 9002776794681489833992) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424567) (lf 101166210285606) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286727) (lf 3162439) (lf 134151559610406) (lf 286727)) (node (lf 303139) (lf 1117004870861127756) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 8265123242996786741326) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630988) (lf 882780301003620360) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5033517067) (lf 3424633) (lf 7748515317645549535288) (lf 5033517067)) (node (lf 11745452175) (lf 1008892084880736284) (lf 11745452175) (lf 11745452175)) (node (lf 65426781003847) (lf 891817739512496148) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986667575) (lf 8117450174931155845132) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 1135014318951071772) (lf 1098986069003436100) (lf 10134659219)) (node (lf 135801968418983) (lf 138546787123240) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057741) (lf 14966784056) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020102025499227553884) (lf 134150351650836) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14698127515) (lf 927841589735833654) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 8265123228703135580212) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 76974940848136) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 972886377069330468) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3490127) (lf 7305793452179133595690) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 1008926176385433690) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 61028197556295) (lf 1004400582565707784) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 7969939270536971042824) (lf 1974385) (lf 1974385))) (node (node (lf 5167521805) (lf 3441023) (lf 118759604551736) (lf 5167521805)) (node (lf 30240126951443) (lf 1116978477548503068) (lf 30240126951443) (lf 30240126951443)) (node (lf 1777753) (lf 122607492284452) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 8117540246923703418892) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537312389) (lf 123156241842216) (lf 9002983996548232970314) (lf 10537312389)) (node (lf 66524279119913) (lf 981897974504865832) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103053652125) (lf 107764958199876) (lf 139103053652125) (lf 139103053652125)) (node (lf 974959) (lf 801731996492808228) (lf 974959) (lf 974959))) (node (node (lf 10537361549) (lf 927843788759089210) (lf 10537361549) (lf 10537361549)) (node (lf 98531217821732469624815622) (lf 1116992771199664182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 801715503818375176) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 1044950569250865188) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 8117540263416377835562) (lf 13221601413)) (node (lf 57728185999397) (lf 702640711002193936) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361377491) (lf 1099000913752653832) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 828739301008506892) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 963859940119330832) (lf 1044936275868319800) (lf 1171471)) (node (lf 1482805) (lf 95662343831592) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 11140849702) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 6272640663966070390804) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429905047) (lf 963877534318641198) (lf 16375513196) (lf 14429905047)) (node (lf 16845856923) (lf 1008901980485582894) (lf 16845856923) (lf 16845856923)) (node (lf 12987084341976450695256) (lf 14093639762) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 9445859000902036996286) (lf 972870983906312228) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 113262784528448) (lf 221207) (lf 221207)) (node (lf 57729259970569) (lf 1117015860944044096) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 8117315064743311228936) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359023) (lf 8117333095634495160358) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 891810590002561074) (lf 7305658333200028598407)) (node (lf 1053937981793255562) (lf 9150395787665754980368) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7852417045) (lf 945860934504169484) (lf 7852417045) (lf 7852417045)) (node (lf 139104933028083) (lf 7231889365801174908940) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224988445433233416) (lf 878304192388087836) (lf 13154222148) (lf 1224988445433233416)) (node (lf 16443154611) (lf 918834384642424872) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956933029609626) (lf 1004411580500721714) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255266875) (lf 8560117993903508357140) (lf 8255266875) (lf 8255266875))) (node (node (lf 14564139145) (lf 927840490224205876) (lf 14564139145) (lf 14564139145)) (node (lf 516151) (lf 1008905279020531764) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 1004423677276291154) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 945857082320945188) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564815) (lf 119857706909768) (lf 1564815) (lf 1564815)) (node (lf 129207314784459) (lf 1080983764853276744) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742795) (lf 7969795155348894924808) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 828753598149492774) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 8560262118987189125158) (lf 1138821)) (node (lf 1368227) (lf 981897981551394894) (lf 1368227) (lf 1368227)) (node (lf 12249124504285601103884) (lf 9150593984532266614870) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449960527) (lf 7969885227341442498568) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624254603) (lf 3539321) (lf 882806689282687032) (lf 13624254603)) (node (lf 16040452239) (lf 783712101901647900) (lf 16040452239) (lf 16040452239)) (node (lf 135804250415315) (lf 12819005460) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130743) (lf 891789699281633292) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 107214866432040) (lf 127556637229126) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 119852807815208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241755165) (lf 1004423675531460664) (lf 6241755165) (lf 6241755165)) (node (lf 16980599029) (lf 945837292856688660) (lf 16980599029) (lf 16980599029))) (node (node (lf 14698111115) (lf 981891933365026870) (lf 14698111115) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 9298167918430513791028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 666607514057605128) (lf 7047258149) (lf 7047258149)) (node (lf 3490065) (lf 1098987168514752548) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 108863060230186) (lf 2483101701)) (node (lf 819750800901554310) (lf 1135026963804553306) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113813078204559) (lf 882780300131205128) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200723048) (lf 8117540244724680163336) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 112709673787531) (lf 89619861667856) (lf 134152767569976) (lf 112709673787531)) (node (lf 92487031319406406334308386) (lf 8265060165114212745244) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53332287348809) (lf 122608700391460) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445145505848) (lf 1044912086612508684) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 136350381572136) (lf 127557442535506) (lf 1237015)) (node (lf 136901614297269) (lf 1117010363385823272) (lf 136901614297269) (lf 136901614297269)) (node (lf 9298167940976811278492) (lf 13289119814) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2105583) (lf 11140382756) (lf 2105583) (lf 2105583))) (node (node (lf 10805813397) (lf 981891933633462330) (lf 10805813397) (lf 10805813397)) (node (lf 963883583311200390) (lf 1008908577555349562) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577798375) (lf 909801896485879816) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 1044953867785797668) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 1044928579286925354) (lf 2617319431)) (node (lf 10920940896786378424328) (lf 819734300642836496) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1089988771729391762) (lf 1004396184787566604) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315699) (lf 9395535884) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 1008913528579162128) (lf 108864805060676) (lf 5301985295)) (node (lf 29140480991253) (lf 98960341893160) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357895706) (lf 882810541734133802) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956054201) (lf 747678909252026388) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12416376969) (lf 1008913530592428078) (lf 990907373990936658) (lf 12416376969)) (node (lf 9224227823600260169882) (lf 9150593962542034059310) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450662432) (lf 14764728412) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067553) (lf 882803388063301668) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319067) (lf 123156241842240) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 927853678659469384) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 6789167505832317108232) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506479) (lf 6789203551122010554406) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740061023700435124228) (lf 3244397) (lf 127555295051826) (lf 9740061023700435124228)) (node (lf 7315218469) (lf 981863889644290064) (lf 7315218469) (lf 7315218469)) (node (lf 7852466245) (lf 990896930777956364) (lf 7852466245) (lf 7852466245)) (node (lf 139104933028021) (lf 7748398199865981878284) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 79724190736521) (lf 107212853280796) (lf 8560235113882099269700) (lf 79724190736521)) (node (lf 16443154581) (lf 1135007169977434152) (lf 16443154581) (lf 16443154581)) (node (lf 53332555817037) (lf 14966734898) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599003) (lf 7969876226739257507860) (lf 16980599003) (lf 16980599003))) (node (node (lf 972878684649324680) (lf 981883685752750132) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564847) (lf 7600977391653600460852) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 122610042896472) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 101162317971492) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 131954482479176) (lf 2214830097) (lf 2214830097)) (node (lf 8634004080183119200394) (lf 1135030259721961544) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 101164197019656) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 7748515307749944885286) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 9003001991155533185062) (lf 1138823)) (node (lf 2751766533) (lf 1117005970372755534) (lf 2751766533) (lf 2751766533)) (node (lf 121509793800333) (lf 9298276025712291807322) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 111059801817096) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 3391869) (lf 7969885253729721565240) (lf 13624369291)) (node (lf 1425552) (lf 9150404801462079504412) (lf 1425552) (lf 1425552)) (node (lf 135804116164807) (lf 1004418175557320724) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 909804097791148044) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 13086818344) (lf 1044943972449714246) (lf 14161436819)) (node (lf 35737953558581) (lf 138546787188776) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103322218715) (lf 1004413780731969604) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050845) (lf 972858890620960788) (lf 17249050845) (lf 17249050845))) (node (node (lf 85837127537679366701088780) (lf 1116992774085738550) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125357547602052) (lf 8264979114614571089974) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852564549) (lf 7231790284410349322248) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 14093533220) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 115460130095146) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1117015865977405536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998018190) (lf 12818907144) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663541480) (lf 8560280116893024223240) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 112710479126669) (lf 878301992559493136) (lf 945857084065988664) (lf 112710479126669)) (node (lf 133602945179827) (lf 8265123215508996046876) (lf 133602945179827) (lf 133602945179827)) (node (lf 8120967257) (lf 1826852) (lf 8120967257) (lf 8120967257)) (node (lf 136905775554745) (lf 882786895388770324) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237139) (lf 878301994572759086) (lf 127557845188696) (lf 1237139)) (node (lf 1531963) (lf 1117015860944044072) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 1099000917913403462) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 91266713174052) (lf 2056431) (lf 2056431))) (node (node (lf 121506572181645) (lf 1116994973108994106) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166964805) (lf 8265069188806141919290) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 990866690986508296) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 120953527566372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 7969822200036403380274) (lf 10134560903)) (node (lf 7181131819) (lf 981863889644093456) (lf 7181131819) (lf 7181131819)) (node (lf 5973368901) (lf 882810539720867852) (lf 5973368901) (lf 5973368901)) (node (lf 68727597867123) (lf 76973061996556) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892722831) (lf 1135014318145765392) (lf 111063828348996) (lf 13892722831)) (node (lf 64325255864357) (lf 981883680853491752) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003542139083) (lf 990896932791222314) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812229816) (lf 7231925398996240449556) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12416458901) (lf 1135002774548742190) (lf 1098993765584830546) (lf 12416458901)) (node (lf 16980025501) (lf 98960878862388) (lf 16980025501) (lf 16980025501)) (node (lf 9445746397716005191840) (lf 1564780) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658034753) (lf 945853783786012708) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826977) (lf 131954482479168) (lf 1826977) (lf 1826977)) (node (lf 58829174300683) (lf 1080976068271767624) (lf 58829174300683) (lf 58829174300683)) (node (lf 136905372803301) (lf 7969759126551875895304) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326259) (lf 8117369124431514189862) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740205152083120300038) (lf 3457393) (lf 8117513246216660074546) (lf 9740205152083120300038)) (node (lf 164933992267812) (lf 918813493921644560) (lf 164933992267812) (lf 164933992267812)) (node (lf 6241689621) (lf 122605478903828) (lf 6241689621) (lf 6241689621)) (node (lf 9298276040563618513076) (lf 7231952416195958210572) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9731940489) (lf 981874339434151964) (lf 8560262135479863541828) (lf 9731940489)) (node (lf 93696104730989123407855638) (lf 1116994970222805032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369947) (lf 1004423675128807474) (lf 8389369947) (lf 8389369947)) (node (lf 16846250203) (lf 9002893894868871446548) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378251) (lf 1135014320561684532) (lf 1946378251) (lf 1946378251)) (node (lf 1441222253865320480) (lf 9150503893848021368884) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892515) (lf 127550597431391) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 13153894436) (lf 3293443) (lf 3293443))) (node (node (lf 6509830161) (lf 927853684363739212) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688581) (lf 8265105227498765598796) (lf 51132458688581) (lf 51132458688581)) (node (lf 1126030764498567338) (lf 8560117987306438590472) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3473729) (lf 108862791794726) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 120957419880486) (lf 286725)) (node (lf 1319057) (lf 1008918479804039244) (lf 1319057) (lf 1319057)) (node (lf 59928551710733) (lf 9298167931624653324364) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194637) (lf 7748515291257270468616) (lf 7584194637) (lf 7584194637))) (node (node (lf 1138699) (lf 3252619) (lf 8560280139982768406578) (lf 1138699)) (node (lf 11142328850567594852366) (lf 85766739132444) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544308438262711091220) (lf 1004403881905946644) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 2023543) (lf 828739304498331660) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 1080971123422527516) (lf 9003002007648207601732) (lf 3422724115)) (node (lf 101717107859607) (lf 123151745286184) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321741) (lf 1004410481391730744) (lf 6510321741) (lf 6510321741)) (node (lf 68727329366109) (lf 118757188632596) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 100066497462326) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 8043744285419708792884) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 6272523563778688778248) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 107759387836452) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3408207) (lf 8560118005998136262698) (lf 1335435)) (node (lf 30239321546759) (lf 1117010368419266646) (lf 30239321546759) (lf 30239321546759)) (node (lf 990904631520952460) (lf 105012487553032) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911023) (lf 127552476479496) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957189) (lf 3359103) (lf 8117477220718175928376) (lf 1140957189)) (node (lf 1966224) (lf 981870486714122268) (lf 1966224) (lf 1966224)) (node (lf 9076798002144061571222) (lf 1098983322371915796) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077785) (lf 9396125708) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182836931262867980292) (lf 117660831105064) (lf 13556875338) (lf 10182836931262867980292)) (node (lf 66524279136297) (lf 1080976068271767592) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218701) (lf 972885278027612228) (lf 139103322218701) (lf 139103322218701)) (node (lf 1056879) (lf 9003056024455457079316) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 102265520717882) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 1116992771199598646) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443547845) (lf 9002677715489687502856) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 16375513124) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 134151828045866) (lf 10000343173)) (node (lf 57728185999399) (lf 1135039060579942512) (lf 57728185999399) (lf 57728185999399)) (node (lf 5839151123) (lf 972852292678778888) (lf 5839151123) (lf 5839151123)) (node (lf 16577896691) (lf 666609713080860684) (lf 16577896691) (lf 16577896691))) (node (node (lf 918820095555379338) (lf 107212047974416) (lf 8560280143281303289912) (lf 918820095555379338)) (node (lf 8929043885775664726162) (lf 9150666010240467468316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711885015) (lf 134155384815652) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283609) (lf 1044916484390027284) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429642899) (lf 918829992434565166) (lf 134155183489116) (lf 14429642899)) (node (lf 16845856947) (lf 7527082325669036064814) (lf 16845856947) (lf 16845856947)) (node (lf 1827031) (lf 1098989372571549770) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 909820588183601188) (lf 2023615) (lf 2023615))) (node (node (lf 270359) (lf 112161125400640) (lf 270359) (lf 270359)) (node (lf 57729259986953) (lf 1117004865827602496) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 6789149491433807593480) (lf 1908841) (lf 1908841)) (node (lf 3522857) (lf 6789167522324991524902) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 9002893911361545863218) (lf 11208417415)) (node (lf 129205167022219) (lf 7896017190651223769104) (lf 129205167022219) (lf 129205167022219)) (node (lf 6241804309) (lf 12818939916) (lf 6241804309) (lf 6241804309)) (node (lf 8121131061) (lf 8560036924712169029644) (lf 8121131061) (lf 8121131061))) (node (node (lf 13892968591) (lf 810737553593761820) (lf 118760409858116) (lf 13892968591)) (node (lf 101716973740181) (lf 837769590141796392) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029675210) (lf 1004403883919212594) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 7748461254658811691028) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416458889) (lf 98966985769012) (lf 1098999263142969436) (lf 12416458889)) (node (lf 16912908444) (lf 918833285130944564) (lf 16912908444) (lf 16912908444)) (node (lf 942183) (lf 16375513183) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 882806686598234148) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237135) (lf 113262784528456) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 1008923970718318664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549880550) (lf 7305712368694143107080) (lf 136355549880550) (lf 136355549880550)) (node (lf 3178809) (lf 7969822193439333613606) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 7969939287029645459494) (lf 155659)) (node (lf 319523) (lf 1135019269370642508) (lf 319523) (lf 319523)) (node (lf 59929625468941) (lf 9150593980134220103758) (lf 59929625468941) (lf 59929625468941)) (node (lf 1957999) (lf 9002893888271801679880) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 3449251) (lf 7969876246530466807864) (lf 9597722763)) (node (lf 16040452267) (lf 1080949679992406044) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 1004411578487455764) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130803) (lf 882782500026875916) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 107214061027368) (lf 111063962566726) (lf 10403094675)) (node (lf 135801968418967) (lf 112155286896680) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555702301) (lf 1004418177973239864) (lf 53332555702301) (lf 53332555702301)) (node (lf 14020088513050675347548) (lf 7969939277134040809492) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550627475) (lf 927848737836482614) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 9150566944242804670516) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 8559919828922833928200) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 990900775847247908) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 107763548586026) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 1080983768276009050) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920488879339945998) (lf 860288693024784392) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 8117513223126915891208) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5167620109) (lf 3473791) (lf 120958627840056) (lf 5167620109)) (node (lf 32439284424723) (lf 1134992876326420508) (lf 32439284424723) (lf 32439284424723)) (node (lf 6510288983) (lf 105015708942372) (lf 6510288983) (lf 6510288983)) (node (lf 113643749955258445950943320) (lf 972854492574449676) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12147990677) (lf 123158389325864) (lf 990902975944425546) (lf 12147990677)) (node (lf 66524816023593) (lf 1008919572671741992) (lf 66524816023593) (lf 66524816023593)) (node (lf 1135030266232520908) (lf 122608700719172) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 115457138689183988937637950) (lf 828753594659684388) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572230797) (lf 927848738104918074) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768159698950) (lf 9150503894947532996662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 828737101985251336) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 115455969345572) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 972870985248866346) (lf 13221666949)) (node (lf 57727112224777) (lf 702640711539064848) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605092909203) (lf 860268902083624972) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 882782497342259212) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973579) (lf 963877532305375248) (lf 9003056044246666379320) (lf 1140973579)) (node (lf 31339638579237) (lf 918829986595848232) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398278219) (lf 14966636582) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641107641) (lf 7231871355800711905300) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10134659209) (lf 981880387217866798) (lf 8117540285406610391122) (lf 10134659209)) (node (lf 102816351084699) (lf 1116988373153087534) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600517664) (lf 14966997074) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105473) (lf 1044928579017981988) (lf 2105473) (lf 2105473))) (node (node (lf 221199) (lf 117660831105088) (lf 221199) (lf 221199)) (node (lf 57730333745161) (lf 1135030259721961536) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 8560036922513145774088) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408175) (lf 8560054953404329705510) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1122313) (lf 3342697) (lf 115460666966066) (lf 1122313)) (node (lf 1053944578863022218) (lf 819734301314039824) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241853509) (lf 1004418175020449804) (lf 6241853509) (lf 6241853509)) (node (lf 136905641320629) (lf 7305676342096147333132) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1224996691971784716) (lf 89620667170844) (lf 134153572876356) (lf 1224996691971784716)) (node (lf 134702322573461) (lf 1008906378532012072) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956382669815962) (lf 1004413779524010034) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 9002839851673342902292) (lf 8255135803) (lf 8255135803))) (node (node (lf 828750302433935496) (lf 927848737702264884) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 516143) (lf 1080962874132201524) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 122609640243282) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 972878680487821348) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826959) (lf 119859854393416) (lf 1826959) (lf 1826959)) (node (lf 120410282221707) (lf 1135026961187029064) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742763) (lf 8117369107938839773192) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 9002839861568947552294) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 9002983976757023670310) (lf 1204357)) (node (lf 1400995) (lf 1008919577168183374) (lf 1400995) (lf 1400995)) (node (lf 121509793849541) (lf 9150593986731289870426) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 8560181037701221892104) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 3187075) (lf 9002893914660080746552) (lf 11476787339)) (node (lf 131403384938639) (lf 9150395794262824747036) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 9932890132) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880279) (lf 111060070252556) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 10939269160) (lf 13288439878) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 123151745351720) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 122607895412792) (lf 8389369885) (lf 8389369885)) (node (lf 16980599005) (lf 9002956945263654748180) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698373275) (lf 1008906383028650038) (lf 14698373275) (lf 14698373275)) (node (lf 125358017388738) (lf 9150666023434607001652) (lf 125358017388738) (lf 125358017388738)) (node (lf 7852630117) (lf 6272559592575707807752) (lf 7852630117) (lf 7852630117)) (node (lf 3522833) (lf 13556596772) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630585349) (lf 3490133) (lf 8560181056392919564330) (lf 4630585349)) (node (lf 1035927981531652258) (lf 1135026965952036954) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998051014) (lf 1004410478170505224) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200706664) (lf 8560262102494514708488) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 112710479093899) (lf 107212047712272) (lf 7969939296925250109496) (lf 112710479093899)) (node (lf 92487031301390908245950482) (lf 8855355975473992138780) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526963769431) (lf 122609103093796) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955257345633878072) (lf 747678904554389524) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3691175955) (lf 138549404860456) (lf 14093746258) (lf 3691175955)) (node (lf 16711622839) (lf 1008926169741606952) (lf 16711622839) (lf 16711622839)) (node (lf 1135028616763637916) (lf 13288333382) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105567) (lf 945847186716147748) (lf 2105567) (lf 2105567))) (node (node (lf 10805813389) (lf 1008908582051905594) (lf 10805813389) (lf 10805813389)) (node (lf 1035941177349128326) (lf 1116994970222854202) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257863) (lf 9127100424) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 118754504278052) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 9003056036550084984874) (lf 4764803079)) (node (lf 1400875) (lf 79169132494864) (lf 1400875) (lf 1400875)) (node (lf 1089990970752647314) (lf 860285394758287372) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16309182643) (lf 945832893064970252) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 1080971122617221136) (lf 7969885260326791331908) (lf 9731956875)) (node (lf 64324987412517) (lf 98960878764072) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733439179) (lf 1004410480452206634) (lf 121510733439179) (lf 121510733439179)) (node (lf 136904835801273) (lf 9002758786880050085908) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563860617) (lf 1080959579020197934) (lf 9003002015344788996178) (lf 14563860617)) (node (lf 12550840477) (lf 819754092523339828) (lf 12550840477) (lf 12550840477)) (node (lf 141302345474265) (lf 14967079004) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067521) (lf 891810587452260388) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319063) (lf 123151745310784) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 963882476215304264) (lf 50033081294923) (lf 50033081294923)) (node (lf 108807751488355205487591464) (lf 7231889363602151653384) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162419) (lf 97867675353126) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 11946262578) (lf 9740205138888510980100)) (node (lf 7315218445) (lf 1008885487811166224) (lf 7315218445) (lf 7315218445)) (node (lf 5973254165) (lf 122604942622732) (lf 5973254165) (lf 5973254165)) (node (lf 136905641205941) (lf 7969759128750899150860) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956877) (lf 918841536836894748) (lf 945863681135755332) (lf 9731956877)) (node (lf 1098979476296319124) (lf 102258876825640) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057755) (lf 1004418177570586674) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 8117450179329202356244) (lf 16980598971) (lf 16980598971))) (node (node (lf 972878685320429704) (lf 981891933230809140) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1441187619047669792) (lf 7896125296833490157620) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1925351) (lf 1098997069152944216) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 1098979471933243428) (lf 3195139) (lf 3195139))) (node (node (lf 4362346525) (lf 136350381572168) (lf 4362346525) (lf 4362346525)) (node (lf 8634058123378647646346) (lf 1117024657037197384) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250187) (lf 7748461248061741924360) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 8560172046994641551398) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 1044926380263669798) (lf 1204359)) (node (lf 6778331173) (lf 1135020368882270286) (lf 6778331173) (lf 6778331173)) (node (lf 120960038027460) (lf 9150666047623862812768) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194287) (lf 909801898767892488) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624500363) (lf 3416479) (lf 8560181064089500958776) (lf 13624500363)) (node (lf 1966254) (lf 918820090991345692) (lf 1966254) (lf 1966254)) (node (lf 118211661586583) (lf 972882532805312532) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 115458116829196) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 112161125400616) (lf 115462277578826) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 927853678659469352) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709890977949) (lf 13154115652) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980549853) (lf 9002983966861419020308) (lf 16980549853) (lf 16980549853))) (node (node (lf 10478164982626875818004) (lf 1135007172595253302) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1026932878448541828) (lf 100060390490166) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564517) (lf 81372987424776) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 14496235556) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3473751) (lf 118758665027626) (lf 2483200005)) (node (lf 31338833174565) (lf 1135030262339436640) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092016033906830) (lf 9127583752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 9003001974662858768392) (lf 1990771) (lf 1990771))) (node (node (lf 112710479093893) (lf 89619861864464) (lf 9002956965054864048184) (lf 112710479093893)) (node (lf 102816485367955) (lf 9150566931048665137180) (lf 102816485367955) (lf 102816485367955)) (node (lf 8120901705) (lf 122609640030244) (lf 8120901705) (lf 8120901705)) (node (lf 136905775456473) (lf 9932406804) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1237127) (lf 837765199141748782) (lf 14496399448) (lf 1237127)) (node (lf 11585104751532957909018) (lf 1135030259721961512) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778327) (lf 13556768842) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 1098969576328445988) (lf 2056415) (lf 2056415))) (node (node (lf 14832345237) (lf 1116999922454822970) (lf 14832345237) (lf 14832345237)) (node (lf 57729259987013) (lf 112155286896704) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 1044909887320260616) (lf 16577781959) (lf 16577781959)) (node (lf 3326247) (lf 1098999263142838308) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 8117396152626348228658) (lf 11208302727)) (node (lf 32438747488267) (lf 1008885487810969616) (lf 32438747488267) (lf 32438747488267)) (node (lf 7852466259) (lf 1004410478438940684) (lf 7852466259) (lf 7852466259)) (node (lf 8121131123) (lf 6272640659568023879692) (lf 8121131123) (lf 8121131123))) (node (node (lf 11745222795) (lf 89620666974236) (lf 7748542345840383574084) (lf 11745222795)) (node (lf 64325255864341) (lf 1008905279020367912) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733373595) (lf 105014769844266) (lf 121510733373595) (lf 121510733373595)) (node (lf 9187586568371679461560) (lf 97866467393556) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14563942549) (lf 1135014320159031342) (lf 9003002018643323879512) (lf 14563942549)) (node (lf 12483723420) (lf 918833285130879028) (lf 12483723420) (lf 12483723420)) (node (lf 1153045214564941984) (lf 884831) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969249) (lf 972875381952888868) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269911) (lf 136352529055808) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385855918146) (lf 1117004865827602504) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1117024664621465828) (lf 8117333079141820743688) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424565) (lf 8560090982201348735014) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205152083120300036) (lf 3482023) (lf 8560235103986494619698) (lf 9740205152083120300036)) (node (lf 164933992267788) (lf 9150593946049359642640) (lf 164933992267788) (lf 164933992267788)) (node (lf 7852498965) (lf 747678908379611156) (lf 7852498965) (lf 7852498965)) (node (lf 1135043461982863540) (lf 7453313345080875483148) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10805715085) (lf 981891931620196380) (lf 972885278900027460) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 4832362536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869853) (lf 122607492759602) (lf 6241869853) (lf 6241869853)) (node (lf 16846250171) (lf 108861583835156) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 837769597188259894) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 9298077846437966217268) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 134155384815724) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 945863679390810148) (lf 3350935) (lf 3350935))) (node (node (lf 6510092321) (lf 927853686511222860) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710789) (lf 9150548943038434689100) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930667) (lf 828737105475076104) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506497) (lf 8560181054193896308774) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p33945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a861b9869502820c527fac53b0ec61542787cf0f08be11e423a8ef29e1f3c3c23684691de93c3e787848121e111561c784549da74a8476984811fe94a8623684691d9d4a7e2859272a53b07dc0bf819ea53711b487950f5890211b487a5299832a035c0f852978eb614fc949844310862114454889f10a220ec91681c7091d4a563ad84bd0a164a040fc885d033e1e9e40187a6a4e707fc9395293830a1bbc22184d2a523081c0b74f839d8a3dfc75e84671f05155629d8554a51f12f42598b32873b01241ce528d8a8e150c265528b8b721792944c61b0c32162a943c37302820c42942c187005d4a0e42a888d911e2232940c53b03f2142c2a8527f8b72178293ec28b04d549ee1498639053d49e677e910108c243e2808cf23220e11ac8ab4ffb8e661cec39044558cae115276bced7202211ac7fd5277995235cc2358d3288ab047422a52758ece4774930858aa4e714ec3b1855123d21e02938c38d0bf6162a937c04b235949b62bd802304750e7e026839ea4d707540ef816ea4d307740f5816ea4cf044c22b526580be08ea931c5450a8e1142930c5c10b7a1d3215bc213056d497e230846b1c114976100816ea4b70e3c08984549d8b496c76084631d89496e23e846b1f5547763b391dca4b30e3c22a52578b5a015c2ea925580f6494e4368789909e1e22928c20702ed493e0a08316a49b0e2c2db83b6a49708542dc8236a493034414452478bf6027c13752458b261752921c6270c46162a2b0c76f0ac1446e53e80a915453ace75990fd078e435a759c3cd0782446a74dcb97171e48a45cc4e899d123a6c74683ff1d653a6e7448e9b07fa3a3a74dc4031d133a7474d84091d11490639d87310dc148fe0a184a6a47b0dc4324864d06a910162028401220948ee0ea81df02e148e60ea81df02ed1e664278798a46f18ec31c874ca46b1c7c33f479b8fea1e6a919d23308fe119c71952339c5e11b471f52318aee15e438151818b864602917c125033d48b625e85508877150c06e843aa457184c1b780d1050d48a63a986e70c0614043868633113a227c43d52278eaa0df61b481ff06f9489630986050c65488e3ab837aa44314ec3af8552a43f48143b2874c8da71b04369874c8faf225c3eb521d840e165e06e810282f305e4876859d229905e62cb859921dd05d60ba81d702f1486e08e845885fb0db417e5219806e0e5403b92178f0e201a8b4c36922d1485601b8394a42702541f95211831a06241f9520f8a8e462c017818703e148363fb87cd91521f32905c1db03da040a0cec53b0aa60674904c8530f3f227c3cf5207828605da902c6f30de2162a065c5f30c55031e0638015019508e610a8238a40702541fa5181842a4602900d1ff21da47d486e51ffa3fe10041ff8ea6a3ff449c2068e96a3fb09047d251fb9c0a387671483ff1c3947e62d186cd0bc147de0e780eea3eb101c1ff8e8aa347152407391a2a3e702541fb51f19c0a38a42068d8ca3df47bc876840b1d4d47be204840f1d1547b67519145081a43a28f5c53b03fe45a42a991e98ffe216642d8858a3cf0db41919168a3cb081c0818171012a478e025810d005d47863778185067d477e1b886ff23bb18643a651db8a8a0dc4380874c8737013c1cd51d98cae047416351d78b2a08828eac5b100b20eb28e9c2070205474603c88998f5e1e1e44c8786a39f04448e6c04b037604ca8e5c05700f51b8e37b874c8dbf1b8c39986dea3931d9c39051c78dea1c828e2c7751009470e02280fd0189470606081a7036607c243ac88710e903ee0db80fb018146fe34f814d0629206640c8897100946f600e8015010946ee40c88970f5946e60148015073946de0ad814f03e10e7e20e839ea36b1a7c0a684a6a3671ae4362874ca36301341cd51af8dea13aa8d6c093018146ae10b8daaa353150c2b051a78d7e1b443a64007871a001a8d2c5b9060e019c11d51a182ba46660a881f0800f17ec04f83f4800b001c00291a0821f024c145826c821b043c08681f08f7346643dc51a38c5210ea1ccc389073145fe10c82ef22fd468632182b6a33f0504199816e8f7f152421d477f8efe1efa8cec28b0541466e44b8818901b0e241cf47758eea20328ccc89710d1208643f8820a32f0e248cb4f478bde17b47a3481b901e206a435c14303e11fae3bf87ea8fb71f9c19847798ef221aa3bdc77b0fb5203e3bc880e8fb30e241ce47bb8f7622643ec51978b4e0e7a8cac1110265464e44b87b8a323044c099518f81e6463642b879390fe1e4a8c5c147029600ba8c4c149028a00ba8c3c13f027a00ba8c2c6f5031a13aa8c1c0d101e1104e30580ad08254606035823a83a307440e786e906821c343c1c7ed1152226a3c0c36906f91a16309875f0a7a03440fe855310a2215c3c1878110861e4c43e84d501de101c319467f8d0a15c433f4af3a3020cac18e832915e546068c08ba7063e2c2a8c0c321065a2ba28bfc1110c9a0b1a8bec201028205da8bdc189031a0fda8bcd179215210348445179880e100484a5173831606248b94e15877e0f341e48e14a2ef280c8bac443140145ce088802f0b0a0b228b8c7390e6e45be031806703e145ae026916aa2db012c0994e4788ba11bc7884d81a2da360401880351c8d36068b68d95007636028b6c033007200fc6c1516b88320e7a8b4c1ff06f5) (ReplayFast.packedGroup 6 0x2164972d2e516e14bc612c8286a5df1e543ff52eda4324b445b292df25d22e4a13ec1ff0ec61e043fc87c904f609f420792dca5d72d94974c1ff0a0e4b72973c1ff0ec61e043ff885925cb12ec2aa52df8a564b22968ca9725a22e4c28592dea5c71d8c3c052e1a412068296fca9725a22e4c0fc8b6525bb1d8c3c091e90aa54b6e2d185e4a5b321f431a52d782fe068296ac09501914b4654b820924ae4b42969c611074610c23d1c1f50a4e14745be8b8f015606040d087a30f262dc403980f2a5a308242af92190a4e2df428e8b8f030208248d484c51716110c0578b6503ee06843ce879f10861fe426987230f014b364008882a55f082c2af52199732486496692aea59f4b042aa52cda43213c41b392c9840a157a90ccb7116ca48645c984bb24e548661b38b7116ca0d840c5837117321d5c1008543221e29b40fd92190f024b2402e87f9010a221409681c30a3e14a45c78b7d0dce182c386510f8a86080490e910f01f246a40ab81f0a43b07042af510f8402157c100851f0a522e3c5be91a90206487426280d901ae2e141f983b517160f5c1d1910ea597073c1a052c9835a0114963c05d010948665b88ae300e648641b352c583021b9c22184d2a587154c960c85911014afe30b8288a57b16e493252bb8b4a16dc2f2524981e2492431a52b98f261e8a95bc1e702ed4a664428852a52f08248d45293817a070a93ec205235149e64318850a4eb1df4428405d80b601740f8525789e2157a927c0110f5148666de81c10a5248646c147cb8f9622928c7d18f256549263cb8882a45b187421e52258c3a18f2911c0d301e148660568b7ca42b047432b82c8a3df004c00f8132a3cb0e348f251ed842a49d214bc375052d470602591c08d0b13d434251eb8d124a5a8f3c373249d47761e39256833b07e40ce51d7870248628b9cf0f24f122c63ad922c915f1d4c91248ad86d247aa455d1ef23d922a610c9172913f151494c489d8a7a4a4a202c4070809225e37991dc911f085493e488786de492243fc3692445216e1c09214909f08348eb484b8ec6479a07dc04501f5043e10b810e8567084c159428786de0a1a1f3c38507cd200e0fd91828aa714ec2a943a787060e9a1d6c38307590bfe1b682fe8463083c118422d841e08b2117c20f045d08ae107822a85130dbc144428586de0a121f1c38507c5088610682208573084c15c42b584260ad21bdc36906f50de61b4837886ef0da41bb439587020e521d4c38307510eae1c183aa875f0e0c1d7444b870e112a26ac53d09a910be2a0842e83a7200c0e94801900620023e5c8030f951f1e40187c68f2f200c3cb483790b620da3d2c85b0f49208e42d8822905b216c416481790b6212a3cac85b0f291fd642d88168f6f1fd43db478d8fea1e323c5c7f50f151f763fa87dc8023213c0084833909e20ca43ec87f10f920ae43f882a8fa721fc3e947c390fe1f0a41ac88f10691f7e44787de907b223c41e4815911e2052442c89f1139211644f88448fdf227c3f747c9913e1f22431c8a910c51df6454877c908722a44214839915220e2412c8a910491fb645487ec8fc322a43f0487790ee22123f4c8770fd12076443881c90bf225c42f4773912e1dca397c8af0e5d229e455872e90cf22c43974865915a1cba431c8a70e5d15ae431856a90c321842b5485f90be15aa3d5c8670ad51ea6432856a83a71eac0e9477d8f52074a008c77d00211dde3bb80108ee71dcc00852b588520fda19fc36b067d0d061b5834089a714f4269448f8a7e123a248c53f092110c62a0843087c30e141f043e5870a0f921efc38507bd154629d85508a9b14ec2a6454f8a76153a723c4771c8d4aae10b92aa9feb07fc7fa439d87120e728d7c545235d15862a18560a4cb0854932439f87120e7a91fc547247d49c610b9270a4cf0e3c93352b383fa4882958c76322d148461c69210a4270e34909521b8cae486a8f9c38d23e547861b591e0a4070e3490151d5870647521cdc389073546c61c491b0a54f16943ec51858a4a461214cc375053110fe2a4843e84d3085c134426d842e09b2135c21704d545ae1c6916a89cf1514273439787120e5a1fcc38d07f10fce1c683f287e30e341f844398a9210e221bc549086d10f62a4843c86270dcc189431786e60c5a18cc373063111461c7845086ab0dc41aa423b842a08ea11bc215046d08f610a823c84df085c13742c384320b0a163c219058d11661c7845888a70e3c2294235842a08d21dcc38b077112ae2a384aa8953151c25444a78a8e129a188c37306210c561b983148597086416542c584320b12164c219059109c610b827087770e2c1dd43b787160eda1d9c38b07650ed61c583b487eb0e341fa43f7871a0fda22bc38f08ad128e2a384a2894b151c252455d8a861572277c54509dd13ae2a284ea89d3151427444ed8a8a13b28bdc38d22f5156e2a1855a8ab3150c2ac455f8a86157a950c38b254d49b619b92a0a4c70e3c9315247842e491a2c4c58924d946d62a391b4a3b308648ec51bf86e646fa8d2c2152349465e0279196a55f14245c952ad8b4617842bc867c8f83223c3e0484190b621023f2c88f0fc93b5e7698ed6a5570a3404b826ca55317042dc86da852f1d3414b81f0a54f01ac2e183ba8de3086437b86f105954a9607180df005d4a8e2bd80230471)) (q (ReplayFast.packedGroup 6 0x12aa9e8c38f139227344e789d308860f5c27d912aa65f1954997470d8dd21c329e7cee5216a0b847b553cd8ede4aba9e5c2090286157439984a8a793082c2b0533181aa4cc29bcc14302e120fe0fe80d326f2155241cc0d3107e20e4415885108621c9c9d453c7806a092c2cf82dd278b01ec9e1c89904414f060cb870109d54db63aa936ca77f1db436e53bd81ae036401753bb8eda4eba0c3c189030e4ee60418081005d4ede104934b8ed24d2a977d2ef06f54ed60bf86e9067d4ece3aa84f70aa54ec627a83d722454ebe102855ca75b082c8d453ab8ec64ea29a0c1fd26814ea60fe8554a74f1a3409d82fea74b096498d53a38a2206829d0c7ef114d478e049821723c54e7e0fc818109f24b869708550a73b17245a2539b829a12aa9ccc6890d614e5e744840521c2103489741178236045c0f853958a1a143c27a8ac0a7274ae40a082eb02e54e463ab86e70a024c3a9c7c371031607c29aec26d0c424d729c6c62901ce10f25c7c259171d4b8e0ff82590dde0614971834127171fbc3fc5389a41a0a1a97fc1ff25c548be29092fe8bd3060427f922e8bcf179c2b685e8a70f034c0fa9385a63a4e0e8c680eea7030114060537f80aa08c29bec5f904dd4dee373870ca6f310bc9bbc82b10ad4dd615591e0a6e704441615371829a12a29b7c14309514db62a89299a5321c2a0e8c25903a14da61c7838d09d120a61f4936889231244414536b832207c29b4c7310e6a13b40f087bea6cf39cc0d0536580960302269c18109a54d8e3bc8806a62f081498b5361808e0174017535f80920e629aec5fb0f7d4d6e2df83b8a6b31dbc97d5357828205ca9aac56f0afe1a029a9ce271b6e090c6e453518b461a029a7d247083d4d36278876925f54d2e293855ea69321144295347840a14a498b53458f0206849a1c7a50ffd4d0606980eea5bf1da496f533f828612aa907c0b9241d4cf60c38189005d4cee3038632a673134c22f8708a657192c92d4827908a209a924c5cd00e64922915c61301a2214442b87cd0f2621f4915932b01dd1a160c286ef0d094cde412842ea66b1a5c3a6533387ae4cc630b842ea65f19443a6532d8c2e0a1a995c2770c654ca62ea93278ef21eba992c64310bd4c8e3ff88590aa94c8606880eea63f1d0c14c531d8a221d542a9531b82fe4c663748340a62f1dbc2af531587264372989c5a70fb121ae2a3886aa6231d5c987c7810e1a22143fc4b49825a2d22248c83d09214c362629206a5ff1bd40c692fea5bb07fc96e52cfa59e18ca985c04d07314c263b48527255d4c1e3db880aa60b46342aa52fd8f9a1e3a979c1e702dd4b9637783d709a94b4e06a8430a5a31c0427752c9896a0e8c346813b09214ae60a08314a433012c06151f78f024bbc077510fa59a18ca73bc6030ea614640c086e707ae1c3496884d48f3b210c3ce4e738f4e22925ccc2791ce52e3e0c286ef06812df673b8279209d105620a92f296e306845b2d2b901dd2d26094802e95c707640f38170952f16e4536c05f047120560f381728f4307f43aa85110aa6214c42b879f0f2602a48fb81a08c6307141a04415882a2b8c3b7921916921e8453692df152e082431847a196ca1dbc57192df152e07dc105855f23522dc427885270a3a12b45be8b8f0726060405781a10f421e7c40a87f906ee093412583d2969310543b78ae317322d943ab8367040a157c8d48529095a2df45b88393221e29b403981fb0f021fec3ff88150f2a0f4c40185c71692495e30f863ca21f0d9c10284150ede157c5b881b106c20dc48874b978b7208e25c9d2ef0f011e8e3ab87808c63157c92b87a2882b2d943188b9303fe10543a792e4971706342764b858c2210ba5adc07301e118c696484150e6a1ccc3a78b9715c61da45cc8b6525fa08142948b710b9a156c256863114da07ec03987810ff61ffc40a879507a603cc1c880a3085118c6294820516e2156c2e680bd0c622204441882d10024bb41bc81c906360c8c5ad84c502820c5c5c592d3170a037421e859700c24c0e2e183b88c631814318530183c2040a97ec4150ed20d9a975c6e709a94b265be92c925d62e4a97cc24f1c514b265718b97082a1d3c5be876925922d945cc860316e21734318888310020de418d832316b6050497c851322894be610281bf0aae05ca968c81711454b265b28b990c062a5c28c92f50ff24b443fe4415972e105497c92fd0a5a2d949648761172607fc972c7810ffe21645b281ff172e1d8497252fd952e2d940fb92fd1726142c96e52ff87d213b297ed2f9082a149c97dc2090abd4be620a8b9906ce208c5c98b6525ef07fc28492dca5cf073c965c27306813a6e1f491a2915f1ba4457861304b221e43e687ed25960a1a0e8c6e90e1a074444d87cd050d208e10285290abd18de0cb870109d910565b884150c6e2a5c5b292e725be2e4a31bcae3172e2dc42e68b7d16ca4bd43fe887d0c0e18c631b87270c6110565718b9716e217345be8b990ea6180c31b888110b210545c9850d0aa607fc5b2441596fa2dc45718b970b9a2e6430187530c6e2204411887b110a105454b85130e1a1cac74d851f228910565cb8b990c061464057839308294bd60fb92eca5a3221443e92d0a5db1d843c052d18e1a1cac3195219a4324b449768b7d0a5a4b24979cb9316ca07fc3b187810ffe) (ReplayFast.packedGroup 6 0x50c61e69430a91309e465e54878d16218aa42c2f106cd520e1e683bf1a72519c620548183fe1d8c1bd91e91fe951fe1e6824900f551b639b874528d951f60b18c44a8f7034c0fe9305a60a03c2a3cd39b1a4951de08882c8a8eb150c2a284ff0a163002960d2c10c6551ce326811105de0b22a38c6af10cb22344325283a5061ad2a37c5430a8a10740e08530a8db059436d928ca8d751a493486cf251951a62d393daa8cf151c2a49300a8cb06fc29854638a8a1524a30c09f0bf60fe2a2fc64d0591517620b9456a8b71c7c2995459803a0302a2bc5450a920fcc1f880150ade2032a2ac7270aa5514e1a18360a8a3151c2a2930ea89f0d0c1af544d85e61c82996c0d52659512e0fc93a10aa545a63b191692713035430b9388a82b4b641bd54118ebe4acc9d0d2c10c694dd637793a126e9502e3b08378a5b34b643fe540988ba31bc9cdc5470a8a4e6a9fcc46918dd4ebe3259262a737044c229530f871e486a981c2e104414c0603083b49e8b1da429593ae9bc71d5c373930e9b5b01ac9814d998a76142433088b11b2b4a0c3584d898ed61b82371c7670dc535ee9b185d29aef07549804d718fde0cfa6a3c2731bc5340668082d705b23652680cd9905c236b267dc57f04dd338e13c8db699ab31d41cb4ca78e8618f2652c6f509cd328e1ac826e993709b42bb8238992317ec1fb4c75809a013c2d38c751922326a64fc28b0471326e2368ea8992331d42368fa718ea11b413c914c991b05ac0ac81f0990714bc0c68538990306342774c759c9231d47854c7986860b2263ac2791d7d31c616b8ede98db16b41e380570755318e13b8f4498c30c0411d4c5d8b5e4dfa62ccea9229a09e47d34c5786020b1a629c1430949313e34f939a986700ec01a8d889847012c0998569804a032212ec4d724cd0236046825c8acf167c3218221056e0f9e3eb87ac84bb32e412dcc5d27ee3352116c25d04b6089a046ccb9186621dc0f481db008616840468c57189e0b54083822d18a60f9c62c82fb047e08843d691930fae0adc2b3863f0c8a08c4636805300b231840b9837106ea124c1dc92590aee009413843e788fa11dc2408c7518e20acc63c422985e619fa113c20f044e08a4927422d820e0b542d0804308d611f423b848118da31d46388c790c9608b462c82b385e6097e3679234845b21dc17d823f04421eb48c987d723360adc15985690ace08b4118825f00a601646308493076a114421584cd09ae0f9c631408d86e20234641847d090233eca0a8d00811b3204046847d194902366408c23011a338a625c1f70eba4d12046c48108ee11ac08382d519021684021838110ee083c3a581ed0382323411087ad281635c46bb8c9102da312c02a8773011a351c20d84d70fba484c2bf8451092610f2648c37105ee0d7a646c1c110ee0dc4120940927f2312a611c8771946502ca088ca7191a09049fc8c22991b11d464f8469193616840218877044235ec3d685650b5616c48cd8c8d09260ecc1dc842b003e114c26684d7192202341f34d7b8b42010c1c08877041e190c16b84690442326c3d6885f0bd617c43ee8c9099c709d46bd4cdd83ee4d12640d3f706e2320423e848119ba338ca0ac1c12811504616b82d5194d329613a8ca4a803041c0934d6585f60cc26a5c6cf0cfd34c640088948fbb106ca0847ab85721f743d54d238eba0dea682c56f0afe19ea619ccb9186616842cd8d2c986730cca0a4ce9802e00940624c95803a0312644c5790ae21792621c017004a030a619d44b192a21dc644823f01d630cc021940105b608843da8789289e33a423580fd188533a6a00846b18d93226a259401192a3424644846d1a9532266b2837106e6193417482c49867512ca008c5d1a463224a0a846d01d60aa4a26803f10ee33a469882e91a0a08fc11087b50f12513c07e8c32a89f015403a544d859a0b84674544b86e20dcc1759372a8934fdc66c53f986ea4fe2665c7e50f2121de3a58739199621daa23c079288b494c2e94cd599aa09d469654438b5a174aa20c63d054950fe00987d8a87b192c92c530784424c1c1ca543b878234d2a1cc1bb019150de36585dea86b0b7411054338f1201d2a18c251006e50be405878b00f5505e135941704d150b63c491caa857135c228542580865094110542780ae509aa14c03f04964f12a13c24f2789174699385d0a84b1ebc3bc93ea99d30dc41b98d3127ea33a244cc037078e015c44c542386e20dd4a10c5fb013e09c2a0fc03505ae213aa0ed3270ba550662f7885e9997506466553298b2a4ca4427541b8b3e0b5c1104899913201ea419c8330f6950661b983752495505e2bb801d047950561ba829ca827013c1cc43a78b5a0e9aa08c4d723e5503e249940d80c20ee2a05c1c106e2502638f8364a7bf169c1cf487786ea4f7a335c7b310ee19aaa03c1e903b605baa02c64b0cf5500e2d28396a8030dc41b993ff823a195c16553fd809220329fdc5a523614fe607e829ca7ef0dc41ba93eea7eb193416253f3837a45b29f8c37106c14fbe0498268a7db0f1c2d6805707594fae1df85ad24894fa6249925aa7cf124c9f2c5b707714f8e2568170a7c3169c1ce53df8c7a0a7a9eec5a527b7013c3ec53d98b4a0e729ebc4bb15ad4f561b9837500be08d29e9c36b0dd2218a8fbc1fb23ed113e2bc83b7089e))) (q (q (ReplayFast.packedGroup 6 0x10ca4f53718d3e4dc2a66c5a30d964a2aa65c5b30b6a1d32a64c64d05d21a026b2c23f059e359264fc5b9193d531e2d293fc9b3312f46cc42fd8d160bf2a62c51f262d530e2a99377086153060c684eaa97f08142ad54bd8e861cf432c9288a97715ec2b985dea97301a41da54b783be075c0e14147803e051c22754b38be60fe2a55c52308ad524e2dd83b6a8fb1d2c3a18547029612a4a2ec06503e1509e10180d903e13c8623d84811e415096a12942727d60f1c8755427a7ae3812a12d42527ae380aa12d3eb21a950261df8f8aa7f344641df914a99c7338c7144c7198e20b54170907898e331c478653eb879a0f0488a53d79c4e0efc7084fff879a0f047ff536ba7ae2b7a8b7d26122de08ea9a2c1e503c64a8699782c8a4c7152406e81f0a43713e42a84aa5896e2a92414c6210b150fa628d83e91052157c0ea81d909da1cf43df51cf81a24e0c9594d6d83f21d8c9a248ad8ec622b26a4c6050ea618ca6a1c64d0cf534ae04e84df07ed3496049826e9a3b1cd439e87209a2b1d9436c489f840e227c9dc854526d5343610180bd0b2d33fe308941099fb461c0b7497388c211e423b89731a65335e0c08cc299a312bc44e93490a9d333e0fc819e999307f49d94cc383f20682636c1f725ad31269fc8c5e954b1d6c9cc48998c860ada2b5c2e105b232b2006c00d0891097e9d78d4e801b097c9d7800d27be355c22d8d4e801b00346a9425f801a4a841c1949d0a8a152463288990b26097ca448c99273631b42b58c73198235d46b58cf9041a010c3228aa510be20141ca83fb07fe484c6a14aa58bd617b4a0c8d428ad7097c64c94891132502412f8c992736003444c8c99254231946248161199232642c98043199e201c3bc856b0d4632642378cc3096606f45524ccf8a8615141ca83fb2946330a664c45d197d15ae2b593ea998711742378d6c98db4a84006825f1932333c8bf8301273631263a285c70e6e1b846328d530a8e34343568be90916353a61dc2e9058d30b616a8cc0970f04240838cf692e74ebc692489984be003469492a1193232d49cd8d250916165469492a118ca150c2a38899186e093c01a8be7097a477244ccd290e6e151c3a285c702c21b8468386ad049a2cd23bdc64d0cf90036006877b1a4120de0dd926e8ef7097c2f8d469193115ae65e824f188100360068449a91231aa006d2a1001a097c224448385b60882224c59319324e6c0b28cbf1a1e010ca49824d04422264a3e400da5420034224825f193205946628d17049a120c16791cf19fd120e1df85931932331402182210f6a1e240b191cb1891112612f82f5193111163ad939e801b00340b2825f19310036667800d1a1a09341288c2907bb011402f94aa801b4a8412f84631932012c1ee800d059a1114a2d8d15059e52cc67e4445a8b6330a1eec0370086058c614400d88c60efc2c98383293a15141ee84830eea111442f800d041a084c1d68cad08860bbc4b94445877e52742a38545088a112432283ad170e015c17781631859120e2a185450f5a2014110839519860feca5143dd8b2617ac2f69419196e088444c816318750e7e2a3854524c6114c2b880170fb1097e950839f09060f749d7856b059a0b6c12f8d251a0e17c4230816d1a51097e9d7847708fa11ac6b58d6d04be343a2f8d3af007e16546928c3708ce093c8ee8d2b0d4648d22b5c3dd090600fc2ca839f254215ac2f88c37078e509a2f8d3af007e165423583bf284e31122b5c3dd275e120c2ca92a10a86151c2b5847708d635ac0b68d0f049a509435184ca8ad70e7c69043dd890600fc2ca820d073e4a841c1949d0a8e15142a48837199234cc170846d1a4a0e3c90d845324c633ac0828025003e15e431f857f07f234741ee8c3724ca0be411c82b70ef615ac14585f119ad20de2418595041a0e7c09092a1070652742a385450a92120493b8cd1071e486c22992631a060414012801f0af218fc2bf82d507f2352441b82b705f208ea1eec595041a0e0c02b94a90f5a1dd43b9885f07ba31b241bc77b0ad617b46bf4483873e120c65a8481198d120e24193af197d120e1cf846b19690e7e1cf857124c6169c6a7846d1ad10e7e1ce92a1296e0e7c62081211b0251741c88cbd00ae0f1c2788383293a08342ca824f239647743c2878b0f0e1a8c3ba886f0f5e31b41d685d3295212cc3448759059a0b8416d81230d621dcc44988370906111442f83dd246a3522a5bd4b71aae119c6a754b7a75e355ca5ac47f1ad152ce0dd9194a54315242a38ccf254234e2a1fd43f076952c6180833aa7c707740f593e28f331ed43cc8126a95f06ec9b254ad808a52ae07e8084a953093c11054a79012529643a860ca94706f42984d3b88d234eaa50c12124d1527e1268220a93b16b42d58d392937151c2a483b2a83f093ca0f5499a3261e12615c243049e30aaa4bc09304d952560dd9484a9270b349cd81651a1e0b3c8e78cf6a9231e2c40953c580aa4f12a47c301058950662a28549012a0fe25f2c04d0fb12a96a4485430a8e15145f48aa517ca2f9c3ad8181033931961e183bf1a51315662a946318c9463e0fe918ea6c708442c794189adf0b1c1aa4d459a8a133c6b75245a6c64912670c27904e63382a46c10b0571522e1e6885a845f16bc02a8249045d5226a448d60a8b706fc2a1854528b5) (ReplayFast.packedGroup 6 0x1d0cab35511877e510aa86c17f2a212f3e3a88bcea13b427486083bf211d39fe3a587490e860c640f8950d0e961d2408a8e7eabd316ec1dd55e78c9a0b1aaf2c0dd0871578e3ae950eabc3036403651139c46444c1e3913c97631a243458bb0abbf388c87383c12225577671190e7079a44f2aedc5bb076518ae2b6862aabb3576caec95dd096e27aaaedd5db1479577626095d8abb7289c25a89f8abb3288c25c89f28c5715bc31555d78a32141460055d58b323deaae9c5f307e957463ae959aab9f1a2cacd55cd8e961d24ae5c091011e07c2ae4c04d0181571e009801501d1571608c83450585570e03283b6ab8317d413655bf967a12d459a54fba9c253eaadec09b03e156ee2859480ab47461cad1802e9b2b12f46ca55b9834e0322adbc58708ad5626009801d0191051e30e874b0e921d0c944918b028e56229d1c52b279949e600e83b6a43714ec93c921aa413144490493a2ab6b17d413555b387ae449aad8c6710cb156be10c8318ab5b13249e452d387464b4c2aa53778b66178a969d37725a556ae01083b6ab5305bc09581312779569e08893f2ab4b07dc1bd55a3825605ba15ec333057956862849480ab3f07dc43f8d312b0d56762bc857f0c55566e2a092e50dde562aacac74b0e7a1d243a1928923da085c10c9594ab330c5418981490471565e39e874305825656aca83189ce7145c739559583be0d52ac9c21504320c4aac8c5f5292d563e44d870aab1b14fc96286e72b1721144535589a77a07c2414c6251051561e3a886610d613c5678a845d1df5561600d80290191560e3368720ab0314a495753758ec24dd20a5c4a70946052c1db557f871e0e2c251557d802600740d780c8aaf70c94a74557982820cdc92842bd857a4ae2abbc2d91ebd1c967c883c11f091ade32586808d671adc39286b2aaeb0bcc91a556d8eaa55b2636c0af18d955ce0c681c2aae31ba4330870aaadf03a40f84a4d83f229326cac75b0cce141c6ca556d8a1a1532ab5c2251dad5446a88854e9817025c1364b7397f6199c5b94b7f9816199c5bf5569a27a439c1df9112904f4b944139332aacf13bc0ef84aa8923035409d84909ce71c2c739819eaacb19a420a449187461a342484ff79ffe3fdaab1d0b121320efc8454d959b2a15321e9c5cf07a555862219138971714945c5555f868609aaaaec75b0aa9556e1e38ea4aab3410c1e6902e829b053418c55578a1e55560558ea2aaa704ec247537586da4dd2904d2090aa131c66388fa71d7e0b647ad5511a412330aa48c05727da524403c4d019a025442aa8cd8d1d4a0f347454491892210c2870c4fb07ae4382a04d4091f45553e2889480a7f34fe48775409a8123df2aa6c45509dd1dde3c38776aa9707e496b44ed89da139c0c89258aa931d7c2aa55478ebe1532942c0910aea15cc05c92849d6714742764e099d663822aa2c3cd078e3de2aa1cdb71efa0f347d153c3a78601d2aa0c5ad2651494e02b9253288554bea978e28a2f30d3c0f84e7f823207c273ed1791d0e39f41ff8e7e99fb15d42b98cfc875f16c41d7553f808600ec747553d829a0c5aa9dc043044154e601a803b1b2154de7149149078e445aa9ac0931bb554ce234903caa63390488483c1223954be87683c1222d54b681790350782376aa95c7e105fd54a608c950ca9335264117552783ee21faa84c6d72a114d9e0c0936726f537ce36b85e69a0334046d382d51be506961a182f68347068c0e281a4aa4b00041ca552386860d92578cb09064a2bc2a90c067047531e61768c78aa3f10741cc55038122540a7cdcf871cba10047cd551d8eb64a0aa8dc6050c0e2f82a8cc5210e41545e7cf8f7d079636daa8ac19706a9544e0358238a9ff019ca7f47b98b5e08bc3dc85d2aa2334046e1550faa1e0deaa79cdb729e63df2a87cd310d6938563458d989c1338dc70a8e08893701a424d83b8aa1b0d141644bef955e11145f7550b9df23c8479355098d9e16a2a2cc01328b1541e7d382d31eb5541600994f8aa0706b4060550187fe216aa7fc307047536d61ff8db4a9fb0ef47c554fb82da055425454ed83fe53b2a7cc091035a0322a7bc4c526dd53d66e183c11f2953ce1e08f8aa9e30d2413754ef8382031a86dc3c7079a436aa76c76326464ac2929d25300f149e63779278a9d70094060528389824a0c2aa54e98d161ad27bdc0371ef5485e030924c9ef701e490b885a90cb219435a4e539ca63dec2038e4e9ca710341ff8e52a9cf3df42068e54984706f461154e5806e0f3402a822f293201e2a71c0450189538603083b68573190c08382b89af735ec1ca54df820e2262a6ec09b04d950a6092819ca56b17cc95a4cd189e633422b3c2d70acd36663a88d98889f007c22753eb85b650a29d1c1f927454e4e1999392a43b081490e51eb896e47aa9ebd3eb27ad4d1608c9344a43707e490d51cf83fa473a66bc4f919ad52a62ca94a8a9b703f49c04483807e120a371c3710dc54cce06a9332a5cb061497252c589fe4b12458c53b116153662d094d8a8eb1454a3a4c5d84923172619c04318654f2e26293ca8f4707dc3d1531d83f24c72986c209261948b606e922ca30b15148c254d980860e52a6bc36106ce53560c58354a9a7085479f8eb709023cc2a45c59329154b56026841925a9534626b83f6a99f0434099549f8b26)) (q (ReplayFast.packedGroup 6 0x270e2358fb0934f0904b1b4569802e15a233ccde104863712313ced704923f0c87a8ec6889f3dfc75e846d1f1106be1209634829712cc5f3414782961cf43a1874b0e9248dc4e180ff035e4c2439e8735028e1c84a26844e828f03dc07f81af261202f40a5873d0e861d2c3a4923705360d6430d8619017602d405184f10a42107438f85a9028e509457c867927264dbc11b96250c4e27a4b1889f913e6269c47a49e985e20b9454a95b10b1627e44f989a7abb211144f748f39bf23dbc1208fe68cf31d2c3a487430996113443581170331051e30e838b2bb6524c010801f0332051a313c9f713e2269c4f691eb13d1113699f84ca829703fc0d7963b017602d405e80f70e7a1cd43a1844d0296179c2d985e30cea15cc2ba872106b219e20a5c627089a03fc0d780b5017a4c2407b829f1386052c179844f85ea4b3a0a5c3590e7a1cd43a187210a4210742d4844f029634549b781752c4a58ac4794d158e860b949b796252b6223ca227c74b0e86132c4358143033200b4015844f2485189e22681af017602d405e80ff01ee1cf439a874306b20a7c31382931a2a179c2f186750ae615d439086798a4255f436b86792b46461c03646798e961d2433c924c9a2b0d640d780b5017a4c2407f80f71a2a0bcc17a86752bf53456313874b0e7a1d2439a87210a4210742d494250296524c33cc49b2c091136314829e835f11341ae96212b0a06bc338c6790ce106be226873d0e861d2c3a49237297a187430c92030c3603fc07b956b2c1a06bc68a556b889a1cf43a1874b0e9248dc14d861b2b9a0d74ac4823901460d6439a872109e24d4c57c51ed8e961cf43a48743254647b2a5ed5cd089a0a6c39e87430e961d2491b80ff01ee4f249d193cd2c425614278851d26161c7cab584c32c1a58941729509297955ae1ac873d0e861d2c3a492372be12a5654a956b153557c60518af90c36562411c935295f32c6c57f8a872c4e2be2338c67125115736226861d0e7a1d0c3a58749246e0d74ac4949326165092adfce23049e3e7a578caf116812ec64968935097a24b448b929f11bd113639a87431762113433a957d86721b72ab3ce231f3e09048024883ab7e12e42608b32889b0a7c1498bb111060d7498585e70c521d0cac49493284a4dbc22693532a9b4a3c58d444da6a611325d8c883053e188c313862924062ec28fdcdc92c912ec607f80f70e7a1cd40d795cd02de49acafd81430cea0d7439085312a9a0bda0d7c74b0e925134abe833902b2132c0f89567035e14c2441c0ff01ee1cd4307835d275a157c98584ad09e21474b21829f0c4618a414991f32c4256141ac871f1106573426284c92c4a179cb23929102822ec4af891fb2c97592c12882452011592e85882491fc957c65ef8ba915462efc2e595f0ac8f0b94b234dc9ac9637246db564b848a092c79a56499fca3dac1208df491072c3c58c86071105591ead885a9248559168588fe5049237d25d8cbb11781573e5878b1b159a2bfc5888af915d62c543ae836f2b9d590e39a80ff0abe4eb498580f7053e189c314957d284a13242f34dc9847e3722af5d08b1bea0f3485848f391e6576492189f7097a27c2479c8f32bd627cca3ed29f11e9113657f8b17253e2a1a0a5c6290c4e0e2c1d994930296008400f947d24861134b20c359033158fe58b850b150d270e19c960c91e7490c4f889c3253e23cab1ecb1b097a2c5ab1dc293053d4d4eb1c9352ab9b05940a9812f2b99220e57f8b192c2a2204441885910023fd497a8b1725be2a1aabec74b0e92126ca49957d03e130262e785cd18113f3e7e78249049e3caa7e7cf4f04823f3ab1cd6390492093c79a56399f4609048045559aab2376a6c3cd8704ea360a82ac2751cbd364613990549a8f36446a38dc0ac6f01548e84b7d84ea2df2b1ac0552c67166c8e8c03523a20882b18d18702ed58beb17845d08ea4572b17d16308d24542b16c05700aa4002afdc207259d574632b95faa047166c1104ffd806a01fa7b3cdd504ea36ba5fbd02304ea3d9a5f1c05700aa3ff25ddc32511592ec61b48bf717622f8c5ee8bed2ba22eeab15c2eb2b61513639e873528994b663b092d925e958a6a96952f04ea53caad4c2070206581cad456278eba05fc66e55f183ee57c2ab3c74b10d6136cab352cf82de05d40a184ca8fe71d7c96747d38fe61f4c99656258e961d24b11c11708a5588600c802701914b3e30392ceac3f0964996561d8b9218d20a5c7430b76052caed561b9e2211a477b561989f249caad8c73d0e8656c2b0bc76106f558563b08632ac271d7c967561183fe583e3b1855523d24bfa317c7610c5d583639a87432c1719d436d560984e63ecab03c1d703ce040aae6c16f2b9a04c4064560583e2007c0cc539783be079c05091868fc71f8c17e512d85ee15c416550e38cc212f4284936c9d133ac4203912c880b3a249cb8405081e102c871539987ae3a5a6b8c05904611f8e6b887e2979f1d745e7487f89f6566a331c6630ea207ec195887f1a6334c49cc5603a1621a9c85a5601a15a4504354913cabff07fc2aa55fd910a1c22afdc11d08ad57e628e8720abef38041e09096abeb43bc88c83c11c5557ce097925cabe31a2c19295e2875f01641d754c38eaa530aaf7c1fd2a3957b60ea855eabd70e24aef89c4a91b190ca4655678e7a) (q (ReplayFast.packedGroup 6 0x18d224fc7670c3a127c68686f30a5a18f49ec84288de718743b3863d01ba3434916849f071618743df85490ece16dca068c6719be1bcc2d185e50d2646cc44b921f0dea009c1fb4cdfa36e061c2c1917a8de7080c66f81c30e421bcc8bd4cdf8e2e06c43a684a103e1319e65c942318ce09e41398cde9a1b03f424fc0dd0c3a1efc91685490406040c686849f0a921874b2c87670c7a4fecb2b449f8e8e16fcb2d917b23e607c424f9184acb71cec3b3856f0c7a179435c81c10e4159663b388970e9a1bd48f95657814606ec046505da0ba431416b8f6eacab070c051808c893f127c03483b880ff1a4c254407d80fe000403e5653809a4a9ab27c3b32bb6592e2df874cac87532c2ef55f7a476070a851d5f721454cae8c286f526561c82b0ac12d02520dd495281f103122d22570c5c915c15606b0a8529040a150cb21964b01b65604081962b0e6a156c0b1815703864e3c0c481872c9e594610a8298ac9f491c137856f073a109ab26c01900420212b25d347054d59269238298a63f4c7c18c46638cc62c72b23c56d0fb1590e9a3829e8f0307ec3c0563ba68e0a82b0ec7592c3958de27e844322ad58d60a0816eaa27544c7844799807e1e64110562b871a0e2420f56278c96114263acc75221556ae2be95aa97272e4c07946638cc62b5ab12c08500b6018421e466396262c6c52c866315fd58569a380bd054d58361d983b900ca1efaafdc0610109576639e95cf8e6218f2998c5c70c794c8e3ae81ff25621304991482d8bba176c90247d5a65a4cc441687d4a7134e2497f400d801a356aae6c209099256a63b691a8a21f1d848878378aa7b16dc2f1544b8ebe512a755c47d08d63aaaa89cef1077e3bfaa54cb37167e14145464a8b8a162a2a8f5c4f323d53b1e2d08ec6979f1d6c5e74eb38dea3aca9e8c03529510af634c82bc97171bd45c551fd8d3e54f27f3c5c32a251eae10987aa97d30e349e8414b82962fcc2578be8975f47f45d78fe7178d2ebe191832f175d553604d8e6c9fcf0c9c5d04badabf62e7e5d68327065e2e7a441c8832a992fb68608f6f04863f9a5d6cbad06462f0a555c5cb0b9e2fc45f684f915555136a26824d048e3ce2a26cfb5047e4052822d0b11fca090c7b550299d0209dc8124fe9a1663a04206908a9e9b091c1268f3a9e87102c7404ad19fd2431c1218f70828f051c30f8f4d15a239b20a3c14701fa40a4736414b897a052a736cb99208a3a9c1398fa49c9f393c13c82771e85393e73682751c9d4e4e3e087faa60f28942218a30a2b717cc1f84d919f82364475a501d84863a927f5cfeb21aa0f0c8754feb87920ef488a4f2780c2524a767c15503e13b2e8b98f0f08ee117478b4ec180be371a757c5a100864c1a63ad15b08d63c9a4e1cc7513863b2a63ac46909023b02636cebd1d9e090c77c4afba2ca3efc121901c95a303f40a3cad1028e581c57d925096fb2df47574bb1abb23a1a57dc1472c0e2b44178820702e12b460a3933f0c72187c30e861b0c1e1d0c568960d1762082c98493cd0a3a040c278960701b2570c6e38359062e131457d8da92b9d2ec60a3933f0c722b44b06861f0c3a186c3a19607040e57cc08180d92b8611346e3838f1b522ec4ad44ad1828e4cfc31c861f0c3a186c307944d09e22b4410593090a3a040c1ac80d92b86371cad684c506662bec9a995ce95f73fac1cc8397002e15c463a9259226a44441e38e2095a30d7499f861f028e18e418d944d09e20cccb028f4d06b212b49c9935309e22bec0fb948106ee31b43fb85210fda2b4257dcacb15ee09648224ad195f62b445c78b3698db49cc1bb87ff0f4a39645928c6d15f54e4e9c98e599cb23902822cb9920894e4e546948115092eceae68323065e2eca960c75f2582551a6e6cdcd2726093c1209018ac0b16f411b52c38ebe4b0c31955fb95fe2c6c1928aea9ee73dcc13a9026abb33d0413b8e4c9733576413a8b98abb3395413b8f489fd7040c2cb95d9284939666c38e591fd63f3aaf8caff115a2c5aaecc0d929254bb62ca83c700ae47428fecb2916020c9457649f79bfe3fb484a89f7219940a6147829e9ba337447ba90291b8137468fe9029047e37428fecdff04823fb2814c24b048a3cf2743cf751d0e09cc8144e5984f2396282ace371b96090c6dd4feb84ee52f27a6c3592b69361e7f58d869cb3090482a4b7d96fa3d3413b8e58a09f402c8fe8e289fd709dc13c8daa9d5f413c75782731f6d39067f5901f1f8209047204feb9fd637041218dd09fd7093c7f552cda59a4bb2ae6cbcd064e2e92ad8cb0715de0c9459e52cda59a5852788c47908e2117c7884dcd9b9a36f41218e3caad7396c1208e66951713cc545533f828e4cfaa72c24b04823fba99fd33f053d493e02c924e9b0b36141218d8ea97b396c1248e4aa7273eec1248f3a8c4f3b5c1208626a67f036c8e95109a30e4a427f5cf3d04923f026e7cee31dde11a47734da9ac962f9c6df8da9048e36ba5f3cbe7049a08fc6e74be797ce37f27bfc24f04823faa763c5990b263f02707c5950b3616848844dc78b7a08e26d3cfa507fe3e5a68ac5bd052608e25f3c2431b8d2be62d78a9584864ca24fbc24929c927c64f8848108d642fa4f8d09708da42324f6cfed04ea3f1a4f4c9e91b3a36842348da693d327a4240846b1c6527a6707846d1c0d) (ReplayFast.packedGroup 6 0x3c1e873914109023c1ab86d0ef1e1a11ac89c570b8a420fe22dfc09d07f110ae2df869328190f8e21583e29e4f18747934ebd923e141c49644479d7a111aab7c20b2b5145e6ae5956e9dc33c7c76182d71dc10c2e1859178ae131d943705707823a46d2852c3ff214949f63b6927cae0b3e047d4846b1d855c0e3b28682ae03192c22b4f878e861cd43704ec79c1e3b1c7c3858f1f095bfe33686730b155bf6100961502e55bee1ba80df013a07c2b7cd08d08be425a794cefd08e23bda78ed6f91e3a11d479456f988ee12048b156f7837e04cab7ac693094d5bce0208394ade300f4b77c5930b5e35ea52aca57064a2952b76cfb905ea3b0aaf4c61d2bd1335666a8398add70374b5056e982861a4c26384a6aabb07e427c8552a48b16e443051e58a5a10a25abc32716ad30260fe955c887718a40738e8f06ea152421d938d00d636b4262886b028646a404e91e50e664ee408d84a690c30504a90414d8d3e05323d4c3cd248a522a223cc091f11004602b85ad070e00c42c78211011217bc43087a9101e004422393ecadcf17dc26e83f6adcb1774b2b56e3813e17ec13656e1acc2115a2efc5790ae2177ab6fc33d06c95b7632596db89ae115a686c6951a192e4e0fd80a917254efe9df82bb24d95b662829366876318741d8843ca84309a40709420a66b15bc2bf86829057151c99a44d5a65e0b2a0e4c3d70dde061497284d510920724415842eadaf0a4411c5679868a0b2a079c0472cf103b607681c901e518d63ac87fb0ffa223443e86350d695b56b6a847f08e63ee2b6acfbf08f23ecab69c7570302141466e56d189ea0f5c26ac55326921352b67cc7d0ad6331ab5dc56d0af21a0aadec269012e56f2b28c6130ebe4e84396522b8ebe48ac3964dcf89b211424f8c9f11b9d423e8478ea896ff55945bf55b7aba2313aa5fc9c9138e00ba8a8c38924010ade08582b6a11f43bc206914ca0671d0c7608316840b5aec10291a90e66020c81987390a86050c84750b78c0a378a847d57f094e12a4030915120cf046cadb933c98133af483382d51df92c9e6048b290b922c9a774d08f216e11ac7745211a27e44842038ea0a2a303e40f8503381fa52fc294820523521ce439a93c92d76150c8198c9122a20fcc90883f101ae07c42bb829f0282499414c5151a792037421e8dad05320a7a819d3c9297e14a496f935f040a46a439c87352d7656a42a1843b2402179c980935f2066114c07c8116a06740cc5eb8bdf17ba2f64259951b08864542819d569096212fc5ff4e8f842e5942727c57707ed34b672790331f0e09cc7474cb385f62b4a12dccb304b632cc13c8d2cad9b16bc2e9552b8d964b6a0d5c047299e06ac8db4f159e2a3c7487f846b22a13c5678a847708c243da9a2c14106e61d348f3831906660d449a244918c2e1242941c4c10eb6173c193822529d24a0c44481c72a5555f633a957cad9708440448772a49f083c92756c98a8e1524b5e56c78b72178ab62c04d26255b0e20c804d01855b0639691e92c2d211627e889c89a713fc269479d89fe17a43ce889c9077211441d56bf85ea0bcc0b952e183f24b82b5ec5b707655aee28f94be832306540c85685808a5a12b5cc20102e1156e105855aab3f0c94acf56b7883e2f9421256b58b6e5032b59c5a7072d5a962d1867a83230644017557d8eca55f21f6c3ed2d495ac630e9376ad5f179431e56ad894a128c0f3874308795aae1048560a6874d0c1bd56a986ba14c2b53c43708721d0c0f384aaad4b148420f56a38dea13ba968c19725a157b61ce84229d671da428e95ed1d651be637c86fd0b155a8630e87bead3f037421e46978b6a1a5c2c5569d8926135ca68857f08a15a6e1458fe68007150429e8002ad331db42ac5697898a14e29d6c76927595a5630e96938ed618f2b48c09523855a3e026951ead1b1ed43c4807cad171dbc31e5689886a570aa1ac24d28690f8604a80c4800720443ba881d100a0f840018394ad0f0b848115685812a00bab41c091236d5a0600f9258acff023c04a87be87bf150429e85ed07bd0e9e2a0853f074d59f60248084acf709342415679822600bab3bc76f0ab150bea178394856f191415b567589b6115c229869726dd59ce0409250ace317b41f2566f806201e2a18c055286159b6308850b289556d6263807ea84356d4a1087beacd719b43398828acd30dcc34a874c9923027c648566780d6599aaa2c2090ab540c62ee85db0b1540b63b7861d0abe076421e4edd8032009c0624ebd9d7a0b8416b8edc9b6340b481883c71bad1c966d895450e49599e2e183b69b6336fc6d883bf1b654df634d84a89eab0d2c9be4ebd9d7a0b647aa56658aee15bc2f25663a65e0b125b9d56516e525f6ab28a490cce25f2ab2c6612ac95986329864f0e994c6e2dc823a8f071e0c1a046498ea21ba498d87830e15191e32486470e99597e17986cd246934c60fd875d1a620deab2ec1f501520682b2dc6f706a94afe37384fd0e112d6e0fd8b5aa5334a642a64d1381aa4afa688cd131a2207c2443c617044a221ab2cc79f0ff20ddab2bc6910d1e162ab24c6110c65337e0fd8cdea18b42dc8628469211d4efe0a082090d2a49b419b817328e64efa977c3390bcd343619b91e699bf4bbc0784c678546039c314964923451cb63af93a88de71d9439046358e5a))))) (q (q (q (ReplayFast.packedGroup 6 0xdbc66184bd13be10bc3a88cff199e276473b8ed3114e1fbc9d24ed38a7a15044e983e9139939de66789d91cee273c4f7c14313dd39de25e89df0ea233fc09d894306de10bc1c7838d134a4b44ac689d29a930e341c786e92639333e67f84bd13be1d44217813b12860dbc1c6838f0a7607e42888ccf0aa2214442c886727a64c7267fc13b12860e2c1c6860f0c2e10dc4e64ccf8976271225ed5cd13b214440fc87550276008c1c4857b071a0e3c6a492d1134a05fc3748cff12d212f44e784af0aa24db442888530fda1e7c9da8ccf05520484236848124da0ce4846823d130a0bec7694d49ab9a27641c789d31a923896b7489ce9a9314440fc8755095e4b149a48550998727240cd8ca387120e34ac2920083970e2c1c6938a8277352465183651a92328c4f1813b13ba1d4c21f89cd0c221504478802d004600a41c4801b071a0e3c96889d303021b9c2828e77297e18149bd88a311361e9421180a319864d9c4ec81cb10c610bc712413b853604ea6a4c43f139a04ec6a49309139248a44e993b387ae27241c4838d262a2712914c51d0f2d35264ec8ca311e210fc4e6813b0536277448c966d0b9a2712651c13b053604ec9d989e313ba10fc4e6838d071e328c96889d327962724302838d2b65328e4f189dd0ea618444d293cb13923524914887b13a62214b9084f119454f2e1c4838d017a108a9d9c13b071a2e2c4e9843f139a0a6c4ee93a11392181cad953a187120e3405e852d084d4e661c4838d084e10144e452d787120e3421152bf861208ea93ac1fd2585492614881f093df0e2c1c784c5094926a61c6838f13524b444f75151a97a093cab54e9d9332313c5114e99989e262a738c38d22a1328e302870c919f22f462788ce970b172ca254b658eb6153426088c691674e842a648498a1613cc459972111a120864108a3d0ebe290a410c7590eb628ea40fc8eb189e23ea3cbc38d071e329228cc5170a12240a09dc13b0c3e1e5a09dc43f139a230c1c6838f170a272409d89a525a2274c1eb881f015a146240fcb850052006c0624519871a3a5a208d317018504ee09d89d9087e27345c284111992278a208c411027627644618b8513921e5c014801b262e23c406180ab0a323a8a208c13b13b2230c21f89cd170a27241c4838d1992278c20881f511e22fa44e989c508270f5c98a441189e210fc4e680d3082623c40558b650821104e278843f139a2fa44e983d725ca21244108412882302ac96b413b882210fc4e6813b085a230c011801b0716271448c808500e6384209dd2bf09e2230c21f89cd03fa04ec4f187550aa621441c7838d1946274c96889a501a61504a6193d3103e273c1d189c4903f10bc4ef84bd871e5ba2217c38b071e1a2c3448985189e273a09dc38f071a328c4e992d1134a0dac2a292bf09e2230c0fe843f139a2e144e4879701a615041ba8767230a1bd4478874d02fe04ec4ef875b097a5c4209dd6690d2626144e784af027649d42a744119946274c95f84f1118607f421f89cd170a2724069802900360e341c7881f1ce2104474e87270eaa10bc4f18825230a2144061854f08ba3a6274ec8c3087e273495f84f103fa39c492485529ce3230c5c280ad1391207e40f8821104a215ca2a842e994710fc4e68b8513920f5c46180290b020e2400d838d018a24640568e531d3a086c13a860b12d239c465189e2a57f10fc4e68b8511862724014801b071a4ec44e9972111e2030caab4b85871a0e245c2841ea493215c3c99340a31f5c844e94eb38a46274c33092be970b10fc4e688c30f2e463c4ec81fd01a63acc296852313c6274c9d988570f2603c44618b8512313ace014838900360e34759518f80520e2400d838d268e3ace06084229c4b57344ef4e21a68e387e014838900360e34060842099ff04943348e7299932724461802900360e3496f8eb311e2030c4e980ab27311e5e3cb891897d3147cb9044c38d26130cabf4797887e27344ee86111186034cb96879713c61d4c5f48cc913b233fc70f92491389387e0fa958111e133fe4ee89e30ea60e241c689c90c06383470f9649080222043ca80ec97d32e14461479793ba230c3cb89d3170a463a3cbd72d11861e5c5c2c073138920be2e58cfe8f2f13344ee843f139a034c1c5972b13b238845c2882f0f2e03c40fa88f10a5656049e58be89c4300b4011802900360f5ca5f852707120e3c7028e2108c63892b96c02300360212b95d18f13a607f4078879310ae13cc959518f871a0e3c5c586f511e2139c27885210a3a27244ec80ab231d5ca62919720ae4f180c319443f8c5210fa98ec9a50dce4b2696889d29993034c0fe80f10f26215c9598cc9263a13c44e9972111e120e61d192c9096a20e221fc38b071a039c21f5725a29e43ec234915eae470e3c25d84bf096228f49d5d6e9144547a63b193ab23d21e02870c39307120e341d190e114415c860c69368ae3f144c27d8a36a717187421b52fda6824bf499651e1a7164782b8ed45f242a04648d7571b8d2a0c4c9549598ab1f210cac75719a616504c0e15717866e4d5a7cdc201271d394e7298f9aaae70804ab9563dac7a12ec25f8b3cae2b52ac0e154a9802e00540d8819895172a2ca5444e38e9a138cb705713a81a13142b0554faa9e2a1a941c68b25055c460bf850f015e4b82b87d1b70385) (ReplayFast.packedGroup 6 0x4c4409d895b06de51c42938a490a3628cc373853d0ea60fec29484f11486229c1c5860526f6228c44d881710c64b1434394f7144d4c46a3885271492146c51986e707f614a42788a4303ee18149885471ac5651c2a5ec02900364b7c98480c0a8e300a400d8a0d28aa1da491492df255e28cc48480c311b213ecaaa54558b0a15cc33d8a0d14860e241c78a490a26180c9e9d155220a11a48b353cb8536256a9d9c5cf064e57ba217c38b071e1a24217522b83fa48aa9ccc32b25613c7e1c6838f10c64f4c3738f1e92cb0e341c786e90dce2594968897692c70e2c1c786890d16258a9c1c5730af61792969c61725a54db63458990a6cf0cbc0e853499d3a40546a48ed30b9251c274ec38b071e1a243458e9c8ea71d4c3a88a42944314fc29e8a20a6730fec6514aa587160e3c4c78c4f1421233e1c5838f119d1ac63ad8d4907160e3c3588aa5085f1a2c217531d87160e3c49e8c4f12994bf61c5838f124e313c489481f87160e3c344868b103d27766a482ab0052277296bca21189e2652964d27303a14b06afe88529d9711848794e7788b63bca6a4cd491cee12bc765517787120e2c07e94249d973b2c8bb52838ec61d5c5205275adf211d422e90bea31f183c21b5177ae4627ca80ac36906de04ec4aa4f1f945a4b444dc4ed38c22184c50c843f12a93ace3af86111d653b2e76584b1096657344fc4ecb895a2e4c73b4eb390ce2164aae4e838536235273bce77144627ac25f95cd144d39de25d89ea9c4b1e7c3fc92fe9ae3240c2968a068a5324242948a0c9a9312b45c94cff93664b445104cc98eae0de2661c6e70eae1c2a5c9c38b071e314a4f1c4230a6d277e0548cdc93bb536c5be49d992062e4c46a49d3853602124b8c1e50e99258e4b18c4f12e11f7e17a87de939f09e474149cd86364a1a4e4c5a12a7527162348fa8934b1a5418949859f1a0efc7da4943a45227bc2939176889714fc29e844a91e30214155458985364a8a171c75524110aae1c4838b2bbe0aac47885891c46250c2b9857b0bca388c19c82e29287250c48e8969a02a09047da4943923a246612782491e7123c671182ab06660b8e856891d04963e7a155c38912d60aac4788f80855725ac2c2802d07120e341c789191f323ea41718989058e3d7c15589a9099e3eccb8287df805a006cb7b42e3923225ac17181d106522472171c38f1f5211a47b7838f1f5225ac0e8846b05c61f7c4a187fb118e4bfca0589f3279227d24a1c38b071e313c4f583371a6227e248cc96b11e3086c48e48c38b325402457c6130c22252421f89fe914f184c3088a1d087e256a443c73b0e621b723bec5b11ae11c261c4838f1e1e4404334cf1f08d6454a217c9a1189e28a2209c4f5104d07464e2842f03a2278c1c4838b071a57944e6866913921c244788b8b0826274a384ccc30cd319a44ec89c5071610bc1c695e5139a04ec4a180d50c2e12ec29d81d113c60dbc1c78881110e4e844e988f109f207e42a78851104a1df421881350746273c62784ab130a1a4c384488783a2278c44089d303020614478835b13492206290879690f70e2c1c695e48cd307444f1922913a610bc98489c907160e34af288a6885f04ec152802d004600a41c4801b071a10bca5f866908451c264ef9283123119a646181d113c6008c00d802d005210bca5f86690a4e276429688f103ea13c409d894301a2028c0e589cd123203bc3c787930f9a215c443854f11622614440869513bd19a6011801b005a00a4217962b297d10be21788ae897b0e341c796a2885f10bc25e89d88c6712b476544bd918607f409d8943071a0e3c056932125fa1e3c12c8825134a4ccc964442f87f607444f181cb199227320e8c42f11e2074438484bd0a4618ca25ec66913a625a425e89d90eaa04ec4a1802d004600a400d88c303fa154c4288857104a1e4c4ee89cd266652fc43d92d693bb072c0e8860513b921ee068887a8e131c244b4c4bd13b210bc47884f109ee463a457c1cb139921ee05180ee8cd319a40e88389071a108c3194709897a27643aa813b12864e64051866910f6230a334c1d1085e23c405e86338c1627220e8c4bd13b210bc4788ed303a233fc31989dd097a27643aa853b085e23c46a4813b12860dbc1c784f10a46274c4578eb30e12277c32d866912d239dc428884310c638943b5813b0d1a21144c289a5066a0aecb8d4e7789e2352425e89d90eaa22bc3848389071e153423a845f21c922be2788cff097a27643aa853b1a9204ec4a1836f1146226c42c88630a9a1a1c440c4ad095e55fc4e741d1897a27644e4863313ba10bc47881d12e42274c1c681cb276227320e8c4bd0e0a0744266852e90f703440fe93830aa507464e9813b128610bc478838d071e320439e838b086e273430b92d1134a04ec25e89d9139214343aa81d1128518ce25e89d90276250c1c5838d071e49d42788e772bca273431989c92b66274c96888af134918ce25e89d924ea13c409d89430c261d5421788f11a92148c4e9863325864b04440887b038a205c4429338a4eb12f44ec842f11e23b4eb9089d309ee451273bc13b1286184c93a88c2999f14a4b1544bd885e23c45f489d32b02272425e81cb114f4ecc4e644bd885e23c4ac089c917d2274c1c5838d071e277430195b3139a5a9c4e78443226d10be6a4813b1286)) (q (ReplayFast.packedGroup 6 0xe2c1c788af10ce1a243458e9914010df640b894309a50a1e308959a83930044014838900360e3496f813514060324900413587120e3429394bd084100461b78011026a28b43ad8d4907120e340e48a030396285414388d108464e8420f80a311fe13c40bf92e0850f35249d4885110ba1f3440087810276587c4a841c98a0e4b2209ac011026a07240e884f31a923fd4428884306fa4b940e5828686fb13cc1b78d4907160e3c8f58a01189e104c4c5428786de35248f5854e839304d40088a07050e0dbc3ae84fb0396286497281c9109a185c40089550f023a0a143ca0709f604ec4aa81cb104e286209ac01106de04d41fd818507120e3420f842309e235c40518c4b03a104d61c4838d026a14b420f413589e60dbc8f5875b03961bbc29e836b1a920e2c1c78135103e23e447d8c4f11d6104c09d88e50c2e218c428854c826b352443f401186de0e2c1c6838f1042004409a8a3b146247ac2798a25189e266c143837d0276256430b96a714350df66a48412850f0e2c1c791eb144a313c4cd868b0dde14ec279836b1a92486c431890710a222c40fe93a111ad04d600888211a9204d45168287142a10fc43d895124562342143c2870f9a0df2342cd49253d0df630886851a9257fc42e880106f91a1609d895101aa4bc2143cd4910a24a0439688ff2742234209ac36b0dde04d429e882106de0a1c410836f071252ec4f985c9269211a487542878a7a3b4c74e8867102e134c1fd8d712c55074e2219552826b20841b78d49026a074c43d82870c22184c4a591eb09e604ec2a7caa508270c94a40428790421bbc29e836b06de35248f584f30a9a2144431868b050e172c97e42879a9222ca0e9c6ef0a7a0dac1b791eb09e6233c34581d310c621445b241d38c22184c465843f117504d60c286ef06d607f4668836f1a921cb4428853d09e604d40e9868b10c618443098a11087e25320e9cd490e5a21440fe854f10c6504435296c1245604ec98e41359a921cb442e885103fa0e2c1c782870a9e218c34384ab026a074c06880d30825153e308861308272a9421f931c850f3524396885103fa1a2c43186110c260a1c09d83252d810a1e1c5838d071e5a9c4a5401190420dac1b7838b071e1cac0088a07141622bc50188c923d614ec27986ef25661fcc500401186de0e2c1c6838f0826153c0088a3b146247acb538a248023104c2a7843f10420dac1b780110a7a1bbc1438e9d1da61cbc43e961d13e50a1e377853d087e20841b5836f1a920e2c1c684f50a9a2164143918f10cd0a1e344868b263a1a14467401186d60dbc6a4838907160e341c78a2d12a2229c46885070a76153406896510c2607f48e7885110ae4b0c3e688630f26101c20682870dd603c4869801121bd104e4108d4907121c3409d84130c220724516895111a2141c0fe883f239e4b0c05191f48e1b20846a4870d039228b451888d10a0e15340ff883f10ae4b0c3c9950090ff4a7c0e84413947628c420989588e5721ec2a7887f0e562364308861712b123664108d49039228b451885072a8e215c43e933a914f0e2c1c786890d164b5a43fc54110420dac1b78d4907160e3c5038a0b115e280c8f584f30dde28043f995468e5721ec2a7854110420dac1b7838b071e04ec3958a07141622bc50191eb03fe13cc3778a0111621fce6278851290e262a395c13b10f6153c4108d490e1a07245168a3103fe1fca0e4c72b09ea0722395c36b06de3a7443f470d8e56184451d8a3103fe0614b68454f90420dac1b78d491432286c50a853b23d613cc3778aa50a9a1a2c42c88670c26252c5dd813a86df0dbc2a789be86df1c34904836f071a0e3c96888a70a5e5152453c35b11b1153e6a4836f147a4824506870d1486141caa38851108623642a7838d114e29245c58a3325ca51c2453cd4906de28f49048a0d0e1a290c283954710ae21f445388212e4d1c3646c836f147a482450685071a920e341c7890914664b448c289bf14921d54ab68853110a1c3446c838f121228cc8c28a492412182c506490986de28f49048a0d0716153c9168a1d0a0e35240e88ff510a2209499993ca91b3153c9048a0d06de28f41c5838d11b214c45198909245a4ec450e490992120dbc51e81f9241228342838a432442217440092f503a123661c6838f25a226fc46c836f147a24240fc9209141a141c6a4950c91b3242490480af1419153e46c836f147a482450685071a9207f42a788570f2602b4990895b087e4d0450e4c83871a0e3c2778c8309cd54062039340a9ef14b4b1554c39a921532a38c87b143948261b78a3d1a920e241c6838f29864b4444089bf14921d54b158523121207e40bf94712411530e519836f147a52fe27992c99a924b22a38c0a308454c460979310944f0e241c790e5090244e24fcc1bd0845180e78684691de10dbe1b78603141a388428d8a3313de27e45134e21a79a38824fcc44313f14c461c78f0493f30dbc0e58a1d07160e3c4fc875387464442301c7530c0628cc5f493388c070dbc0e58a1d07120e341eb90dc815702ac745436f80520e2400d838d06de28343018a4925be4c440619200a6f711a475453118c0629249148a3306de28341c4838b071a579450e83d721ba1d4e1c989f88c070dbc5068a430b0a15cc1c4838f0e0a180c33d914d21da14a6234913686df) (q (ReplayFast.packedGroup 6 0xe4c87090d68347068c4bb4271945a0f5c50c41c980220e341c781c913764b44518837b260e0e241c5838d071e5a9c50d83d704e10dee1b781c9002226ec99c837d0b0a15cc1bd868106b219ea1bec66106b6291a1bdc38f22710a1e330913884e34c544fa41c9839239c211ec40121dd07561c4838f09a507261fd8029003603240e085850ae6072433d81d30c0e05fa0e9c3fb0e56144c0ea890c839307241fd8389071a10141ad958483931e5c00889b509f607241c4838d071e44ac87983ff22a907260088797136a13ec22189b30c0e0e34897838b071a0e3c1eb96a7135d068e1958d94830b141c27d8a2c82ff0e241c793d2811314341ff92c12ad900461b7801102fe02242c285730cf619841c4818521dd067e197892e830b0e3489483ff229902261b7817f0ea21ba42c28573002219ec1b58d4907160e3c0c2808917d2068c50186610a7a067c6278a010d1258dc221884522a6211c40b8557111a104c43386af1416183c998419f834605fc0c2808906de35245f48a0313161a2c0cf89ef1401068e0c28ccf011305fc1b780890cc216142b980110cf60e241c588f527064fe20c2c18501120dbc0bf89030cc214643a886e90346438c38581c50f05068e044836f02fe240c0d1813b04b223920c2c17f03925c840e98a2d09fa06120e9c1c903a60dbc0bf85850ae6004433d8389071a0e3c3308509202206ec21041d3ae4205fc2c28573002219ec19e836f0052160450184f30cc2068c09d82711292096482941c983920dbc0bf8a07034607420e4c4f10a460dbc0bf818509e21ba433087511a924a620d1c6e903fe438a0c2c17f06de198437485850ae6004433d838b1d3a28b429e818503464bac0e48a3b039628640e9842d2231074e3a886e906d6218c44d9570839319843a8934913e5068e33087510dd2563a0cfc1d3107621120bfc08900220dbc1c5838f121a067c6278a2902fe283c6678a4123d65ca451b417f80220e2c1c7819f189e28a429f8089121a05fc1b7842f06d60e340ea81a3146e47ac44e8a41102e1cb452387590392219c8c78a1e83470044044890d03aa0e2c1c7819f189e28a429f817f06de10bc1b58d4917d2068c5208a1f0eb61534428885d10c6200430b895f07d204ea0eac4f12e425c7a0e4c36b0eb20a1a0cfc01113420224486817f06de10bc1b58d49033e2fa4b908a4109e214ec3ad81a3143e1534428885d10c6200430b81c912bd068e0088089121a0e341c78c810e7a0e2c21b419f80222684044890d06de28dc0cf8a41034613c427d962b141d068e51b81a30eb21d74523813b268e072c4af8a0f104e287a0d1c1a312be0df429e817f085e0dac6a488671082074c0ea41a3885e0dac21f813b143e0c940d187f706f607ec46e829b2b02291c1438a0e834714f40bf836b1086218c9728611141e4d1c523419f802228dc29e89a1011224340bf836f085e0dac3ad84f3033e214442e8863034620040e4c13b064a4ac20d1c37d12bd067e3ad94c282ff0e341c786e50dde320451b40898b0a15cc008867b06de352401183890af60e3c0bf808903460724520875b03f21544429879f090a04ec4af8487134208f40cf81211dae089449c4487811200441b781a3039229040fc8d490eb61544429879f07160e3c627817f0b0a15cc33d819f0242132c384448586de004404481c9148207e46a4875b0346154442e880107d34ac4197893886fb185c3098a1f0396291a0e4c36f00221a9404483e906fa07221f4c38d071e1b943778a370a36139a0e4c36f06d600443528089034610bc1c5838d071e121450f843f03960fa44af8a472d4e288451b8613039228a2242c36f00221a9404481a3085e05fc2438a471c42146c51b848512be04ec14d89df11b912162a0836b0c2e219c40b8484890f15041b7836b00221a9404481a3085e184443388172c56146c51b8485913a07564f78a2883470e341c784f109fe142c51b81a31481022628b808883474da427381d50e62157a044c5850ae6004433d836f03360cf404483630ea21ba4330870b114a20040d1831b2a4e07420d1c6610ea21ba4385889b0fda4ed415482f6811316142b980110cf605fc374836f0ea21984324870b11361fb49da88a30f4a228441a8d49024239cc2438485034607d40858d490112058c1398fb8811300f4044821106fe0e2c1398dc31f2a0f0402b877700ed1a96008870d0dd21a94507470d80221cac386472d93de28a41c4838b0396287c4fd839307464352395c5150a2e283a386c01106de1a9450787510cc21c2c44d88a50fda20043d1813b274a2522352c19b267100461b780112452220425e817b0f2e13c43528d4903a21d7466e9273015e281a352c0110f2e13c41c7918524520dbc48188e10eb6207c6a4854d10aa223447a85cf26ce1ad22a7c46d144d0df63ae81d08393562c44e401180221da497d8011026a07240c286ef06de13c41be854f1416072c4ff86a5129209643e983408d4b4b7c09a88f702760a6c3ae89df1191153e008813525be328a1bec36f0eb213c4008813525be0724377853d06d60e2c1c6838f06fa23dc40f854f10ce566c40b88f9113a5a9c47d454f87160e343078611086e23e21bec011026a4b7c0e4836f07120e34ac2920106f9134e745937b1d3d0df609a86ef0a7a0dac1be84138eb2) (ReplayFast.packedGroup 6 0x10fc4018944833b0044ae6819c833f021426482aa833b0674011801b010a24744f981d11a920c6c194832312d626240a095f328f906760ce891d13120c8c0e8419d863600442b9857b0d2a06743b695ad0992178c370419d833a3524b0889f2833b004409d92a31a1906163b2960a82ff034c98241399b0e351a09ac3cd206d02263b582a2802304d4044801107160e341c7819f030a26ac503827125a213cc298817f028612ac3998138830b067c0ce81a311ea07240c289f4839321ec4f3861106de04d44f98011135213fc5c2891c834706740cf818529760e241c69177084504e609c86f70b0a15cc39083590d01061609a80290b020e2c1c781850e86187c226826d13b9061609c8767030906760ce819f82720224008819f06b626aa0cfd4f7027106760ce8139026a240c04488f7110252fc47f419d826a0224008836f00520e2400d838d071e067c4d58a0704e2232406192d109fe1d6c0c0853101523a34755819c82ff04d46a4838f099605fc8a7419f826a3524011801b033e132c478419f9726387c278819f297604d41b780230712006c1c58085284a07544f988c713ea20bc48e419f87160e3c0a184ab0e861ccc0c2c5730af65aba09ac9ef027202241c5838f026a28040bf818513fe1d4c4f24185827204d4044817f0396282c4f2836f071e1724a5d913482ff02248ba8270827305fc1c7838d002227049688a37027228a422181c907161d4c11e413982fe04e44f78a4082ff0e341c4817f09e213f420f827082ff16142b9867b06de19840c28d6302fe07240cf842d0ea215044f782870dce1c2c0d1889b10c61a249b642878392004414383a304790a1e1c6838f19fd068e0c289ef0b0a15cc33d836f0cc2358c0bf81c9033e10b43a8854101121c2c44d88a51002218c34481a314020c6cac081d12b4a207a0d1c9ef0b0a15cc33d808900220dbc016801b0d0e1a2495c89b314020aecac089630266207c0928f0c833f0e2c88c418586de19843a88139039215040088d49071a0e3c4dc90151d3a4b4451686e70e16228444d888d1e3e561c30b8955033e04ea09cc185027204ec6a4850924e504e609c82871a920dbc0c28509034621443ad81c90a8207441b4837d06360dec1bf89651276185c431437f86de04e41be81d1065e00449518915057627321bec1d11a9256840c2437b87160e3c627801106de1a1c344896313660aec95c41399a920dbc0c28509034621544468011027226043459587064e245209ccd4906de061428481a310aa223442c875b039215041c6838f25a204e41b6868b2b0e0c94193813b06f6219c373892a86f7185c4874139871e0e349688d4906de061428481a310a6221409c875b132a1b9c38542879a920dbc0c2850903462174400939903a1061609c836f1a920e3c1c6801113824b4451b84f30346215444686b10b0a15cc33d838b030a2684627956114510616193893882730dbc3ad854b039215040088d4907120e2c1c6838f0cc2199c332865f12fa270421792d1146e13cc0d1885510b220f40c283db027226841b6828708d2134486a842d10cd0a1e1c7838d0022270496885850ae619ec8998a27262214ca09cc38f071a27049688a371a920dfc1c58c4f057628a42219111091e41bc1d281390f5509c60448011071a0e3c4d592d1140507260e485850ae619ec0088389071a0e3c138828721de44e4231846b228e180c1be89af25a20dea1bec27107120e2c1c6838f087210dc0f0873d09de0dee4fc8532850f07241b78d490cc2287c520843f10f6072c4af88dd2456291a138c5850ae619ec044801106de0e341c789ab141e281c96886610a1214bc8a341c984e216142b9867b1a920e241c581c9039652eca1293f92ad2058c2a79512839316142b9867b00220dbc1c6838f143e26bc33092d1039244e2138c9ef047b16142b9867b00220dbc1c789fb03a60a1a0eac38b071a0e3c26596a713cd074e4f584431351072650a844313de28420d1c75b0a9902260448389071a0e3c86e911f030a11ac23191291e061f7c891418587120e341c790dd08d2447a0bfc38d22510226008836f0b0a15cc1c4838d071e02240bf84cd25a248a433d89c10cc209c4877417f811207240e583fb06de16142b9817f0cf6061433081a30052006c0e993cd0821074e1c4838f0a6e06f4b8641a3871208f40ea4185946e0f5c50f417f811205fc738852b07f656120bfd3590391022604484f1030a1e5c0e9408980220e341c7817f25a226e40d1808884e30e4c4d441a3871e0e349688011230a23b40fc84bd02f60dbc3ad8d490a9a214c3cf838f071a4b4447680af034102261b78011071e0e340bf92d113721d6c6a483fb0b0a15cc1c4867b190627043728661011243ba0bfc1c903960fec008827102fe26bc50a837d06de1d6c6a485850ae60e240d1867b143e19843738089220d068e00889af06de161401685730712006c1c783590d0225bc333835b026640420bfc36f00220f5c4da837b132a0fa40bf88ff0802229c1ac81a288030dbc4538d49146e567c0e8417f802226d42c2857306b619ec51b860b02fd0fa600889b507f60df6298835b0a5d0dee1eb837a8347068c0e8437b87160e3c6278011136a0fec1b785850ae60dec1ad867b0a5e28dc330914686f70fec29880111a920e241c589a90996)))) (q (q (ReplayFast.packedGroup 6 0xb41b2442d8032009c24280c112824c244a98e250032009c24280c12612254c47180a30859121605e829c887f25040ff81f712a65604471442f92ba253c4a080a3085e18144ab843f2da6238a21fc94f12821d5c2c3802b0376070405e93471172254c3c084f70ff249cc4428cc308ae3c42217c9410eae028cb6c88e3017a378c27b963b12a510b666b894f005a24fc285954a805b065c01644218c460a62209c75d19bd104638887230e1d1006008882d246d0fa631495d287b70f0401b82fb0efa50b43de43d7892636b21d2c28b053d0e3e35d86c70e990e360de809524310e2e2b294a6871347141ca437f97ea2aa42828bea86f711f423590b886df187c81942ab8e861cd436c42878d2217120eacf0f22e618cc33441c9abbe068e0e481a3077a38420e9c0110df61bfc81841d18b62493a0e5c8e712f213e44ba41c99c0a068e1e283cb21a9067e23a845f21e50676238846f08b643e209dc4ff0a2e142c60c412583f207dc0fa8a76805b086410b870106a900a607380dd0539008e27784e90dea14e200dc761282900460ea80290036008c316819d002215cc1c4857b071e13242f1892f13e625ec2e68339212642ec1b7846b1bfa058c77640298022352415580230c5a0e241c6802902760a9c08080fd2b52484421181cb140d00a6011862d053d006e00d885d1002008c0ce940b03a1006e00895cd034607240cd80231a9200a42c0838907163b4c00d89dd04da04ec96c85c72ad227ca00dc1a30336006c166802d026604940cf41c9804635240fc95488347068c0118605033a00440ea81d1221e573476941a3834606746a481c9148253b40e841a3804606740088d490346074c472843f027623e4a7686111206443c26496990a4e181c47b41d3834600440ce8d49071a2e2c0e981d129da0d6c0088585059a00b4164926d071e5ba451080231da625545118a2d1372266409d868d26e9068e011819d002235240148581071a0a0c13681d10ec253b41bc87f70fda068c5c5835b03a628b45c789b883a713247a241a38022240c26489dc833f06740088389071e3c1477286cf0c0505fe31389e880470dec0bf819f0346008c0e9801b03a20dfc143838b245a0a6c1d283d7039626621ebc3db044a0f5a1edc1cb12a90f5e0e58955033a00441c78a191a261f443f293a727550e96ad6801086ff0674008838b1312231c916829b13ce251406a8617044a0a243e887cd0fca1fdc9d3884b13d6130c4f9437b83a200440e595cd147505fe0d1837b03a2352400d802301d60214155801102fe13244f9437b8346006c01180eb050f02146a482ab033a00441c4838b284a1b5c6fa419f9266067c0ea892e8347074c0088d4907160e3c03782ab2dd213241438933123a244c493892f034648b414d89230922243a0d1c91d034622da143c02303a615ec11d828706f60f6c0088d4900de0aac264819d06fe27cc0e5813b128a08947f2437f833a352403983a511aa089445d813b290213c4424437b931201cc45e42879a9201bc155801109920e3cb74802303a615ec11d838b06f648b414d81d107b60dfc1eb89991322263c49e8763050d0f6e0088d4900de0aac1c4838f0d9e1b5c0b2862687af008c2bd823b05360e2c916819d06fe0e941208225129a252c1d18f6886f701bc01181d30af608ec2b98389071627d42f1837b04821c921d2c19d07120e2c7f183c11fc10dfe011857b04760a6c0ce80290b0224744c48945044a09b41bec9ed1e5d0dee7fb8fff078e3fc21b7c19d07160f041e6909e850f07fc969427185da1a0a11ecf671bfd074e0088d490046006c686828704e2074c15585890109074e0088695066e49b4686828707160e3c627819d1a92161401684c92546187c11e89f306de0dec164833d2b42074c4fd8d0f0dc50dee00883371a1a050414395f30d0a23d21b7c0111a1a4a8c011801b13a508f611e8011066e00440ce838907160e3c4f886cb2ac508f6008926d005a006c11e82eb026508f6008833702c608f40af8d0d2546187c34a926d0282088c1c58373033a161401680230712006caf988a905920dbc85184691a0e49221b7c0110b0a15cc365800d0dc61a0a143c13b254509c64fa827100220cdc1c5838f189e06746a48573071215ec143836f0bc642721b7c19d00220e241c5838f02c64c1c4f8909b211a1b2c1df90ba850f00449368585005a0e341c792d105920a1c0e58a3a850f13249df427182820044936833707160e3c627819d1a921614016838d055613244fa8a3b047a4c1c96882c92be656ec483423d833a0e241c5838f213642341e08df6833b09c40ea823d03a2067418d80110046006c0cf892f25060ca4191897b133234340a092a30536021446a95f300e62762138c1d5047a07440ce801100460e2400d838b071e5ba40cf892f14460ca4191897b133219d468692a3087e0a6c50c808511aa0e8c0398e031c3611a4709419f80223524011801b2b5a067a11ec1c9047a09c40ea8a4084e307242b9857b0bc607540e8831b002224bc194832312f6266434a8184847b07540e481d10eae15cc2bd819d0bc60da4008838b071e24bc51d96e90b9a3b4c3028a2322b218bc6be911d10f2123478f41d583a2072e6a496108393573400841a39072072c491417f918e07ec6a487630aaa05fc42b89e70f26) (ReplayFast.packedGroup 6 0x22b2155c2170432006c141829d053e09f41af83672cb6079437b83710aea15f415586278c721b4c2f245878b32475a155c0110436085c10c801b05060a7414f827d06be0d9cb2d81e503c2077c3b3802d06e2081c2c3802b0aea085400c82ab01fa18f4aca833b0e46059426386cf08b234043ec86268e47533c0b842ab80360a0c14e829f04fa0d9c1af8011042e0864b2d8767005a161c01585750afa489431e8d770e8656540b0816d29f60cec15584590e3e0e747c14709842a085c3968f2a8a3308546e88723042e146438482451c961d4e13b8f2a8ea325fc1ac899e8e93260c47496d313251cbe08386430f551cb610b8f41048a46aa395c21704ea365c6f2848108fe375c20e8dde8e47085410b8dd104ea1c44120824b13d91c4610a82171baa08fc6e244bd842e12f4387c215042e3f441398e688cf3085410b8fcf0cf236aa386c14709091c2e0fb85052da609dc6f14709842e2ec2373c01b042a085c112832306f910be21784228dcb396c7a782771f811aee73082431d091ac60f189708d5f15d42be85e48d4b085410b8e5885c707e4171419f88e2067a346c68b27651a1601f96868cfb1654a1a466981a62d6a2c4c58917cd199625a84908ca71d8caff46498ca6373a1d8c0e5076118ce08c96788c631654b3d462f827e59ca311c0952d85183e0498f548c070044141801b254917a630f91ec8bc30f1ca48458984963dfa2b9c24f25d915960fb85e8893f1d74abd448784ea3772217c4290a460fe213ec27d004e121c21781c1017a4f345028a3f0c16470c2b9448784fa10bc0dd81c1017a009c10a82170b12470c9a98dc923f615cc24394ed093e15942e2c2750b033f2c1208dda8acb12b4b6a8ebe893f161c2ba82f30d9a19f2243c9e10a1a271a13ec01b04fa09642a9849f274608641ad801b042a268c4db89ad03fe185c06a8289044a25fc0a689b12c1e12dc68689bc84fb006c141829d06b64e8c24f835d0aca121c00d8215042e086c795822504f9121e00d89b713aa285c194932d0f9e1f343f787f7090e0ddc391863084fb127c10187670036085c13e89cb265a1f3c3e485c504f509f610c835b0036161c015821525fe09f43fb87f90f9a1f24996827b135a27f44c680a325c614b40a68a13230a063499597148acb006c4bc8967271225b206ec0dd0f7d0a2697f920d0511154e00d82830539130e0a08318890f086410a837925fe0c6c4968323250e265a21fd44d17d910b61228f38819b050cada401b819a006c2168217087e22d414d80db1d1e245c498860f0e7a07fc24392cd0c0e2e64302891f01fa02f449b933f06bd121e01684c31252237c27c92dc887f10fc00d8916887f10b400d80cd087e034c2c0443f887e2482066c01b090e24b200dc487085a086410a82170036187c14c80cd03ce15942a989d503f617843c987fd06ee0c6c1918311132d178610b80ef0b8b028c73645538aca10b400d8553042a085c30f8299019a16063b182171cda028c8fb4553885a0dd400d82150536085c30f829903de15940fe843f0b0e00ac2ba80270032272c73680a31dba03049a0879310ae154c31d858113c214b42c484f313a22e2c8c286f506ba496427187210d261a022c4c2170b0b45147d08275208116060fe85808aa7187c31e84850e9e154c4f045818eaa154e28485528af7399480e8e548acb085410b842d0036187c14c81e70536121c21f88d3117e07fc2b288db2c1e1d9c31e84ad0aea15f4ad588c50bca12d403f88cc8acb0a6c97b88be891f009c2c184232e1610a2246d65b06bd12163b3863c803710b4246801b042a15f415380db1d1e159421780fd2c424d4c2b981c123f23474247401b891a121c2168a05090a282421f89fd0c2208544e38565085e07fc18d80fd0036171c9a94573842a413a2b2c21523f6154607e842e89a33d6c7b582d11d7d1236153842d06ea036c7478749091a00b42a88365017a080c29184d08aab3fb486682431ee915462468521085a036c7478147005a1d241ba835f017a080c268c18d2e1e040a261c219042e5352246c42d090e10fc10a848d014603f405e84c30a9e373426885c71396276c477966d13a9153e2a78a2b09fe24022a7c50b09e623f2268c48709a1130e21680db1d1e121c2788533028e130c268c4d11472241451781811ad91346243876125ba28ac2aa89008987121c4ed88ef13a227544b381810ebe50a2246c0270b0610b421f83f9084615d400c87d8890f10b421f8575004e160c24384c309a24c2410580db1d1e1cd49578823235213c428d83f90a9e1544081848d014615944ed860513c115962b28905148a5b4c51745658ec218144858a350aab060466e455181fa57b22a7c8df1262245c49b892903ee42da28cc217027113a60fd961689a310b424384c30aea15f42f1843f2b5615d410a80190fb25934a1293531235130e21f8575004e160c10a821700320a6c30f876f268e0a6406081d90abe146c1fc87d9084512f611f8e86891f181c3058a44891b15d410a857d1c82374436b85e0890f10b424280db1d1e1cd4217921d2c41121676e842e887f039c3148e8e885b0a7c217842d1282588476e81c1279a254c96e842d2c42070476e93cd12a6251c01385830a1a13d44ae894f093e0fd45c5442d885a10be10b8e6c885b10fc242842d085e)) (q (ReplayFast.packedGroup 6 0x17242e68a90874721e40b94289844630ac65e421ba7c251aa077c0ef0512086c23385f08513086c231845b08ce03bc0f58745191634a417a81651a0e058c61b82891ab600341248223196a0c5c8bf8ceb05f60b3c569428981de103c27885a30d961a042bf84292832107a12fcd5b001a50c4a45421b84be03be07784f10e7e1cdc39040ef81de150c2a2813b043613cc27e8ac4843715142a1813b1582142455e40ef997a133c2a1854501de142427e8b8d04362cda077c617099e103c27881e503ba0a240e180bd0146211c077854316c6086c58340ef8a8621fc2a1854703f6220406991f701de1c9c3c78793104a1ff4218837705b62e241d18b6c9103150c2a28549181a30445c1835b05b60b545de91e106ed21fe535821b14bd211e267840f09e207940ee8289038602f42a284f3108e29a410d8a5c908f13cc26785450a92211c5c0821b1659211e27881e503ba0a240e180a301a6211c27984cf0a8a2d8410d8b04908f1d8c8fb44cf908e07ac0ee96bf0512211c17693af059a066c43c8d5b19320034267887f0b2a090c3cc487f88ce32fa43ec03f152921e6365928c908f0a24a5a8ca908ca11ec64e839f1915185e1448c98899f151c2a2810508a62e1a144c1bb0891035606a86170511103e43f8543081e133c5bd887d06ba211a267c5450a8e133c9878543081e21fc60085491102484c43c44cf89e21cfc39b84cf0e4221f2267c5450a8e589c2a18545081e21fc60084cf11032274440946319c2331444fc277195522066a282791101133e42385430a8a103c43f8c010a92484c440889f099e33dc0dd82d51939227e67781bb05aa324a44ecc7718a231bc13a84cf18a921e643c8881996e133c65f487f881e1514423887b06ba1514207888110f6227444f88a110fd228e6628cab04ee3142450c5470a8a4e6ca2896272d9d227e278873f0e6e1c849d79197197e119c63e489d89e6086c591489b808a32540424885965613dc591488189e62de243ec40f0a86151443d887d180121fe65f8463196921f627e8c0690f714242798c0290f3086c592486790c62aec27b8ab290c713e42888c0290ab30b467c48539ae60b8465f456b8ad632a463e82d7190915ae2b58d0305aa331a423c40f0a8a211c428c50b09e62aca425c013192921262c88595198d103e2078d6108063502207c5450a92484ca2b88491a5e103c62f48498812102c63b48478a861514a3a8ab509f62af2422c399072e004c2b683b69087147495748418cde1b7241fc6750eca471a33bc09b02ce3b3a337c6770cde00b241ec1b7235920ee17682c68ef7168c366877a906b106ca77482f81524e12286c50d25b920b61708eda90531bd4a8c48278d261b72411cf191c8e3bda0f1c1e303b659523f7c27b02e1148e291818d0fdd20862d18682903f2da42578b6c902f01a4a2e47f98eae070a3f9c0ef0e4e4cdc3c747ef84064a4a303c6110c0e4b323f2c0e5005d1f7e19993568fa707f487147cf816602e413d47bd9fce468cb3347ab8b4a45aa3d2c019122d1e8e2ee81d30df206622ecc0912b71175e3a187350db5158e2ec85630bad1e7e019807a8b7716ecb25401180225bf23cbc0112dfd1e0e00896e48eef004483340f3802203ca21dc01108751db600896848df3004437c469780221a5a0c8c01103211d7e008920e8eaf004499e4753802220b23a8c0112cad1d2600896148e5b0044b35472b802240c2391c0112c611c4600891088ce30044338470f80224e5a385c0112b451c2600888288dcf0044aca46a58022227a33cc0112771061e00881868c4f00449de459780222d222c5c01123c5154600892428a3300449b044bd80224a2218fc011243d0aae008920484fb00448c4427b8022461a0d0c011231500be008802e805b00442c540278486452200cc01b0506009c00c81a10aa612f418d833905e20bcc199829f04fa0aac05180fd01920c7c112802d133a260c3ae83790ff21f2413d827f04821caa18fc0270032032410a8217063e146413a8ecd1fa611fc2408fcd083a3f2228cc2151daa408423f8481203610747fc431f842a3adc79f847f29a6107479d42ab80360a0c25e829f0aa6068410a82170a3208941558215042e0c7c387451986660ce418d8207003615f410b802d133a260c3ae83790fee1f34996898d0b2e48b40b69713130e2df42608996897b006c25e82250a3208542a980fd23f512f610c8215250e068410b84bd1e9200b600d825912fe1d441ab802d11d2264c3858982897b086410a92870342006c25e825904e625fc3a88357005a1d2225ec553042a085c25e8fc704961c4407e8518897b154c10b8241047e375407e84bd04f239aa28cc215042e0aac10a8217097a0c7e13a82791cbd068600d8283053a086410a81a1250e006c1418027042e0064313821b0aa214643848259063e25fc0168993053e260c13e8367019223a4b2d93b72472265c2569618863f006c10a8225063e3cba313c219042a068494389610dce259a155ce4b0ea63cf20e5c5750afa178a0d0c01b050608642ba857d042e0a7c14e827d06be0d9c1b8965b0dee0794313801b05060a7c14e827d06be00b41b382170432596c15589670e4605b418d88e703ee0ddc3ff87a502f6009c10a80190cf239043528277019206849db81ca8e470c6c9e489790396) (q (ReplayFast.packedGroup 6 0x159600691b28a9300348ef4547801a46822a2c00d23310436006810c8a8700343a641f1801a07c2245c1f726864a721cfc1f72cb21592154c7510db907968d1935c83bb003440b83b681df4e54433400d801a03bc24581e4801b07940068c9903ba21e4423400d83ba058c00641dd83ba354a0f5c64d18f103be0ee85430a8e03bc2658d5281df077400680ef02da354a077c00d0e8a1cdc07786dd02c6326442381e481df07740f2800d0e6e1d1407786e102c62122077d3af0552151c2a286cb1ad603bc5b4844316d507760f2839111421c9a077c0ef1aae07ac2a181dd0e8a1514abe83390a6604bc0b941e59a4207946a98549073e353a0f2cd2103ca003439b85430a8e1d1426593d902da1b6a2a4c1e508be35a2224c1c129b50a262bc85710bc5097e5b684b716d1086e5d5822516a507be2d8885e83cb34849f0800d8512150c2a384cb04be079418d92692736003436593dd0ad50036351844904be07bc0f2831b05521cdc3a28d5b0db60034a4e821b2652010c61b444984be150c2a384490512132c10d86cb186e122ea418d5a8893079418d81eb03ba05dc0f2831b0e6e150c3a284490a920e7c22686db27ba49a2224c25f0f5251b4b6486171871097e224828904be079418d87370a86151c3a284cb0db649a4b64939b27ba220424586171a35122e1e08d3a8893079418d80ef1aae150c2a284490a6206fc934444983ca07bc12582a907f63abc690825f0a9235a40f781e5049600d4154859f04421ed43c491cb1a71097e2458d530f52097c42a844884bf0fec0f287a928d221e412f8d208f5307740f581e5063605ba245c4ad051107be0f2831b03d607740f781768513079418d848a83df079418d81eb03ba07bc3d48c7d103e0a246ad86cb27ba20923d4c5430e8a1ea46ad96c910a631f49cd844c90a7079418d94a08f53079418d81eb03ba05bc144cc2903ca0944a4e85c701de355ca448c5128de215465a83fb0f52097c3548cc683cb32f40f28c6b04f235820f2c28910a6079242ac0ef1aae150c2a294a290a703bc6ab946f1a420594424cc9908d6353c9d78847890235a2218c0570b0d0a266a98431188100366ad82890019207e65f939b18f91c9e4b987271a6632a422e939b1ae51c9e4b9847508be51e464544318862079415485430a8e052c19c881e8bab10749fd4431879e0f146ad96c91a7107960f581dd03ca07be090816e83cb32c461881ef03d6150c2a381dd03ca10c468885d5099517c601a824127891756643939b1a1e1a8c2ea86cb27ba34642348d068bab00d415480ef1aae356ca44949d049e316c994946f079a341a2b5cc4d188a11a461b448b83d607740bb443183d607742568176874715e434042a987460aa40b28cbd08620b8464c443188620e84154856b09160e8c2a18745195200fc2f88d5b10921134351816d0baa093c8ee45f18a86151c36b84ca886315ac24584310be2326417092770a93151c2a487268863122c2188cc708da31f2393d49b0ada50fa2f8c48b191e0b8469e45d5891631341708c24855303bc6ab81eb03ba17c40b881bf0baa15ac15482cd108e1c9c0278133022233d2423c56b0916331c22f8cbe8e4f1c9c24582a91a06117c67b472781de355c0f581dd02e2122c166811127e61c9c13c8c4918f51c9eb178d2e8bab0aa416680ef1aae33e466085d5194204449f98d7504f231ca2f8c3a302c232642ea848b0ad6118442945d5891635e41708cc0891732f42ea848b01de355c38f945b07460acc15482cd0b4e1a0c32693e319f1175644f885501de355ca2d83a305664ebc2ea85f108ee31ca2f8c2791e29122e44f88a30916175662f82791a5d122e1d180ef1aae0acc4238d5b114617c400682430b2a527438f945b275e0aa416692350b4e519c35186830baa19344348cf719f21c9c3ba848a8be34f842f848a3913e03bc6ab871f07460acc15482cd114233e4639827328a6336a450c39112e6215244fc0ef1aae151438f8543038214ca42ac0ef1aae516c64c4847913e0e8a3fec03500aa090403d456b88824ebc9cd843087471ff41d18d190552339c16680ef1aae32c41708c87291204449f98c5a87471ff41548ce7059a07ac3a2864d074600341118317058a32c41a18cd304ea345a1d1c84703d607741d142a991420b543fe8cb111420b5409082a901de355c2b582b3275e21542308cbe9143326465e82d701de355ca2d8d68913f0b3444ec6cd19124d42440cc4d1a660f0469e4825913e331a3fec2cd01de355c440889d27361ff40888825197e331c0df8133009e227e2348cb4904b220444e87fd02220b3416e80ef1aae4fcc6bf827918f51ff63fe88251a052206440800d10f20c6c0f581dd108e05ca440c31b0e8a07ac1118317110203bc6ab889d0e3e0b342a185450a6632640e082db05a23144656864d058a33141a1889e913b227466382df18f9227616d82dd1951220618d874503d6088c18b82cd108e1ff444082dd1a064dcc1a18d7f04ea3392440c8470ffa03bc6ab82cd195a04449b993f30686228a43fc0470265211e077945b1aad0ade17d82b6904b0b7465647fd85a60b3c663473f8b6e0eea393cc8f05aa33b230bcd21078231022f8cc650a8e15246948d1b079e4c0461b44cfa8e6070a245c48b23a910c62a285470ad64c3c4298c9c881f) (ReplayFast.packedGroup 6 0xbda514cfb504a236ea513cb252c222c02512c817082a0cbc5ab4a2395ea2c341928b44944340a474349cfa186273c7b74a1f97b64b745df4a1dab2e39fa50dc5b50d412866119802e942f09ac134857724f128562ca9252929b511403e491d929a247416e8f0c94272204a5749019202111c1e58d0094231efcb334a0f83b2079c071817702e6011c0424a0d813653c2505c4290a365182504c343058a15fc6924a078bfa00b24f5c36713d60d92101c20306c9281604d826e92a3080c0d680b9103e2542501c7a923f12806025817483c7176c481831f06c903d605981c1037602e40f1871104f603d23acc7590d691bfe05d80b50e211bee1aa86fb0dfd27fe4c48f228e1704c438545d9809617624fec2bb06c927ee3a187350db927e64ef88ae938b3e044e296ec93eb5c1c8df49f38b6e4df2415c3710a86152441543e7a0ca443487b941b07ce52324f7d13f1c520f2c87649818e7626024b5c96b114d27b60ab89390692229a270c34d09c252a24f5c2e506a9279e77290b50902422a3afc36727e202cc3af49df8bf2277a4c0c5fd1301279608a890c8e031c04a8a49e19382214a064c88101910afe05a80bd005e0d940c782be93bf0d2c13549dd90f249624edc35506c92766291870293ab00341dc49d391ae08d24e8c20303852736345959e932b1c5c4ca44ed89da11424e5c5950f31271e4c0854293831cec1a38314937f018c11d49bd86ca051c1af49bb9eee3d4c16c8eba9373220c4dbcaff163a553c58b49b595fe53b458b43358506006c0d680b912c9061634a8335030926ce3b2885293630ccc95c49af8c2e08ea4d6c3090a8526ae23e84811f7d25de4bb9166935311f446249a3918a120480842bf857e0d52415c6fb00591a6e415869b005926164d0898492033b8448095771f7126864d08f7907863e124d0c3c9077a3e423e9c1fd0fa61ca46cc499f8f2e175a37fc6ff00591b262bb86c8933b4534354914893373c9477d83cd1b49266624a8450932f045c92c49958e3a150a4c9c1c1235926461a481ad06c9263e4c7847d08fe425a4c7d0910902432a4c6c47b1dd5262e240847f21f5262623b847908e6441a4c3c5bb076d260e6fa90b1078e42624c0c69d0d3200b24bfc28300360dd4130834904f607c24bec7150a8525ee2fb854292f33c7487f46c98afe1a8235ec6bd0d92150a4bbc48108fe441245ac201116925d67488e8b077e3a924b9cfb51f020efc7c6497185ae39ea4b7cf811d8611f47d9496d86920d7a4b5c34903e1259e36186d50a8525961ba827b11cd258e0ec81e711d205ba250c0690941258601e894092bf54c486d8e0d077e38624aec0370b26494a09acdb112ba04d46ec495d877e0f046f0495b815e02b4527495982a6057c0f84957800e48024aac0910181254e2e092be92a308ec3ab827d03e1253e39d87310db5253648e8ebe9297080443549498cfa4c9c2b149478b5a25024a2c751063d250e0218595288621b6a16886c9283164c6bd493f82ce0554440493d82ce05540f8493b80aa16bca23493982ae05a40f840c59102031249bc0ff01ee07c2499c9331cba163c72d49338b2a166c75a492f83c2079c08f42ab85561c82495c6f9120d24a61928414924f0d9ca9182f692470644275491f8e7a196632c8550923b0b6c16f8fa6922f167c01f93028e8f1d1c39c86dc84bf097c20a49159f3e450416b907092273a84487d13f04f23e7a486c745058d1e8e00f8021003a176c3d1490b89ca241a47dc8fb12163a541399038921709d413c8e6e921318e49bb49078bee0fe2452cd0d11d617942da88a4920b13941fc48e586460894472490386e2074c2a1425f84be130425c8b8887df06441f780a092033b8417082d5210923fe47f82db059e3b7a47fcee505aa416247ece65047e3a0247dce5118c63e4a47cd05f020e3baa47bc51109ee2a9a47ac19311e3063c01744a189424d6a477cfeb2ad11dde0c6877681eb0804040818703e2035c07a8597038523b60ec92f291d70dcc0a081f091d304ac098860291cf081c06d81f091cb094c9c992b091c75a7cb1248e1866657ca46ed2710845236e1a192148abb1da428e855c91b3180c14c42b785a60ada46bc06700c607c246ac11d0cae315a469c05704a20f1c3cf48d1820207c2467d287119b47f422a48cb85b2537a464c849034f069c0f8421b86ea0dcc10d8876918f1a4c26386dc918b23144638f1708f63bca463c46308ca3bf2462d61b1e4522fe04d81f0917b546c5ee860b17f1205e5798ad3082a0c9456a400d801a205a2ddc00d0b7519de006867688030034200438f801a0e3a45dc00d2cc522e600696fa916f00348bc48b5801a5c3a271c00d09c522ce00696e0916300347cd4011801a0042185c00d061522be00691a69153003464648a7801a56f226ac00d09a92296006934491470034b4141ab801a06aa450c00d2c45227e00692a0912f0034b214749801a1d22440c00d2b9521e600696608c8f00343234867801a593a42ac00d258d214e006966890930034a674847801a46da412c00d22dd207e00694268f530034a65474d801a48da371c00d0dc51d16006932e8e6f00349c7458b801a162a08bc00d022d1466006851880bb003402e4297801a0a5a393c00d23811b4e00688968c2f0034930456b801a1b4a18fc00d063d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4075808d0536445c07e8639056a1a1441580ff01ee35742ee85db0ed6019c9fd80bd03c61cec2fe878280cf3574075807924962e5c46b869510a6004c00e8067035d01e603c8b128d0b023407e868500e90ad671480571aba1daca4b8a3b0bf244fc42985650ad60f14925914d1ba242cc2cf82b4824701d414d89a72dc6023409187ab1fce09d407588e5205e3f2c66c80fd0c7203fc55d824100aa00ac9e48a6915fe575458b84e588124b72015c0950bba176c3b586bf115e126c931834d035a13940f1802b0331269e09182752dd6239603a85db07661a4c92695ab053617743b5808d0c7203fc4ef8cd9001a0f660d681e2824701d414d85dd0bb60234916812307b2025410a8223249624ac43b86950e991f563b5924b0c72214a1ecc08d02461eac4fc922d01d60a6cb7196290b3609d481a8abb1f9640bc02b82410fa9048e13a80750ed6023414d863901fe5124091924b172e214c46b83ab835a1e8a091c63900ea023409183ab14760f62342c5dd17ca58a21ecc2752ca640ba1d5c123011a0a6c4fc922d00ea17749e483ab07b21a145f28ff287b32f9470243ab811a27e403a85dd17ca0722091c63913f201d404680eb0722048c36586d7147658a413a9047204a40d455d80570421048e1c88639053627e49168075011a03ac9e481c90246387434288e482470e440e494d910161edc021859b04ea048c3428be31f961f54307856b23f5048e55d93ef0c1e0d0c2b2856b1bd238ac8fd941a80f32c8cb16803507f608348769117209e449c80583810b4216c403c83fd134e1e148a282cd0eea308c1d58f0b07b2048c3b94b239c3a3832589d0ed222e413c8058e290b4201647bd4acf812a106c26f83f2947b02ec0174a378cce14ca357c0bb0d5d23967f983ff200501d603a85a517ca0232357c0b504f51a1613a8241146d199e1b3836505ca1c0232ec71506c90ad616e91d08423092c16e9632835f088c43b8951147a53e203ac8e5053601d4357808d0c5a03f407b80ff035e32e46db8f491f4a3df410885ef0b3219742dc928b24962e5c2d182f9002600740a488d71f4e254406483fb10b6201440487d710ea1834382836506ce0cf41a282cd1eb6190c15a465d81fa36dc31d966501d63cd402a8acf1f4e1974333863b159e3e9cb32868508ea3e7a32ecf350c5a03ac9168f8b0b621972567cc890b4617943d487150cf519766db8f3500aa1974333c3fb0b0d19762cc838124063e5c1ff88c317be2014404885f10ea197430641af811a03fc07b80fd053601d40d790ed1c52199c0298055172e402a333c5a11c52357435780eb0cce16e49258b97002600740a4895101920fec8eb46678b4238a4644900b209e269c58d82cd0cce4d448a641af811a239407e829b00ea1abcb3280eb157609d456785b71fce17947e585a3035e0904823866716352b3e13a902f19b2166c04680fd157603fc31d863901ee0a6c075922d206a015c3ea824b048240947e591a50b72492c5cb8309110224dc4a895890a86241451ec34d083e26541b247d596222b347bd83ff0fa901d6046965311ca2c4c56788e513f258a42db85e50b4601d44f7914d02ca120478540758b6e17942d1829b1fce03ac5348abb006e01d47d381650f0f120475f46858b6e126c49b81ad01fe220431d8639147a5624b7583b907ee1264272854280eb09d48238fcb00aa09040b280751db21e1c3d78684959f023447289f92c5216dc2f285a305363f9c6448acf162740bc57acf7d04ea43b2567d1fb2c5203ac57a8fa521664534714900b00862b3a57ad1fb01fe03ac534849b15762bd47d3816f27d211a47ce4af5806e09d481290471f962b3e16e8055139250cc3da4abb9bb609d46db4a69aa2e09d46ed83cb207d28fe6d982751bb127e607e808c91cb5994046829b292d20ae00c891a8fa309ec017810d02e509ae211920104372b3c587408d9cda0a6c31c863b147e5b8cb7589df04ae085c2ee85db0b8e023418d86d70d824f24415826b0bf2214c2a1920b27b201bc211920114d21f4410d8b5111ca2efa3e8cabb0fa1023614d86390c7628fcb7196eb011a581c90589f924a12b4e7c582791d2127e610b85dd0bb61afc457882b0bf209aa4efc2170bb6285c1d9869312050236b71863b0c722a5c9ec8423240202344ef8b0f159e29124efc5db29c21f4687691171aba0ef44fc8912811b5b8c90084230bb6538454b806f04ae171c0468bd5161e2d445df932d0fa21f343e087f7159e094c664822517c2277c4d98ba8959f2efc1918d0d1751023610b85dd0bb62aec35f8163105609ac2fc88af011a09e465c4abb92262acc13c8e8b077a3a42559d4fd1ef928fe51f8e6c91cb23945d44a3f947e081c081966525552a965bd948116bd2a561c181d094d32c045928b1f22d22b3a52ec2411cc9293e2fc8542949338e41258fb6948f38a41258fa4947f28fc14d810101f223acb3294dc948b3dac521ce81148309e48594a3f8536599460591d305365994135826d03260dc46058c890c7618e4080886b1436277c2a14a3da49a54140ee4a3b8d7e1dac10b93f7120622bc2fc8d2494732bfcb088b16946f2bfc58b8b1127122b3251ac09b005d1b96128824b0dc928ce72d82771e9d28c658984af162d28be8a88d84945b2cfcb088b0c94570dc41a185650ad6) (ReplayFast.packedGroup 6 0x1d0c19d815511d620ac18c8187068a26f2091c78d144103563d58a4480cf03e4080812300cd022e916802b053618b43b7808b01fa078c1f28f931c324474a9b80eb006a1654127893b16222b3457f80d5162d0f96a9b830b81d638a48a48fa5040716543ea41e38056022c07e876f0ece1ce4399922d0536080c0f14211806e24ea0f1c30b147e078c7c5827507ca093c81b42038c5a00ac14d922d0e661cc439c87670ed61dbc04580fd0616078c10882030b062aec397c0eb292a24143e78ebf0b1e00cc92980190bde24dc0d688f106ce0d9416682f3067a1cba482c2750b3624122c1c04d083253e490189370b0617ba397c3830f9e163c2d685731e8e3afc7d3872f1eb51f3e82182751f45080e316802b053648b43b3876b0ede022c07e87330e72078c1858211157603ac76389a7040517be0ef87cf13d5080e1c180eb1f463d247be85ad12ba17bca4a96391d7e080c49b81ad11e20d9c1b28f5b059a0bcc19e872f1f4d080e0ef83070405269e13a89058faa410a108c30b03c603ac10889a71209274e0ef89d31b52054c37f8a230c162eba4d3cfa31ed6163c2d68251129921d67d18f6b10ea3df249ac7a5003224d4ac98325122124166d78bad028224dc18a88f1835a0d141b2421184ea166c47880570faa409c125821123a2415c166867e91e309d411e8de1049a0f92185c1e301fe03dc478830a8fab00d43ea48f1a92e15dc07f80f704ae0f949a994ff12d50c2ea4b857727de095c1858da907c916c601a893a87cb2c445668aff162e0f9458e430b846e0c2cacc41e3a84a013411a81e3292d08d611a83aba06a09d47c54235846a09d41d58aba846b2aec1e3904281171ce4015829b0c5a01d411a808b1cda35dc39c80eb11e244747c98e190b2a54e449d85b1200123c67d28d770e7203ac2d88e411c5227b48a4408b91e208d4015829b0ece1dac3168e6d1aee1ce403a80eb011624147288f911b66163c018893b0b623cca49dc2491275241639c80eb0b3609e46c58e93006a093c49d8e630b6316c4101c20713a5022e6bb96070e7201d404587390e66080a453cdb71f4600c44ed420384060c642d8c20711d645c404b8c9a811735dcb0380eb0676081c16688a713a60d5c482935301d6022c4998e4b1b06396c2d8894c81170b34b71960704060bc4179808a920b09e44d38a2f0b36241481149a7a90a3602482c7b50f5e1e243bc8ffd2886363a478c2352c0e00ac14d87330e721d9c3b580750c5a03ac48289df11e2364447d81390dca269c18a89ed1cba00c4929858d0b22350c7e249edaa722852478c0eb13be581c47849dfa1423dd46ff90cd12571654a9c87d4920b08d4015829b0e661ce43b3876b00ea18b4075890511f604e451086e513be24cc4958e5b0b5a25324efc27904ee00c47a789db8b1e494a4d3c76b1759258617589da925709d401a92531cf12416b038a4511e3080c18a8bac84070d0c10188a691cb085c040815503e2229c04d88f0846b00ac14d87390ed601d411a810101f22394024815503e21d9c4158081030e074647a836481170e0c7d18f971d7e3d6c7d3858f0b5a17b404580390c86041c39781d1067a3cd44538307282d2396399873900ea20265228bad0092479cb238a6c846b00ac14d87390c5a202403a82351f4921d6128895c901300ac316829b0e721d9c3b780b180ea08d405847ab86361e368f38bac8a6b15b42bc867a87cb4cb4906922681633e8c05896e31cd902c62c780eb0846480472a8f7d1f2e00f41ca85ed01162014405880923361e3443a83e501621834266819b0a0a14d47d0423581d61eac11a8e0f2a7e445c71487d5229108d63d5810101f239b4753911721da4524b7191ff0b5a25841268243148a08d480547ab9c1e03ac3d58c3304f22b4c6c68ea50fab093c92947ab820203e42fb468587f2137c21445f784f239b45698e8b1d4a5b8c2d6804323fe25041268243148a399411aca6d00be08d42bb8307063b28340f8407580ea0c747d24431813a06441fc431d863a0f665698db707570f1c7d1431d820203e4033c0671cd9078e2b787d880cf2b4c0338fa280f301e413640759cda078c07c810100e9078ea9b81af84f22b4caad8d8c8247040407c8e6d00eb01d4046d11700ce452203ac27900ea39b203cc09b127101d67528ad300cf0f0c4f68912805718e4033808d024606bc65c80750ed600ac41580fd0bba176c03c873b0bee1be48f980bd03c500ae046807501fe03f409180670bb606bc3d580951972545c24d88af126e17dc0158904835f01d409196eb0bb60ecc349924d011a03fc0338cb903ba0eac3a6412380ce3e9431c8067011a01d40d787ab1972025491685dd0bb603f407f8123105624ac2b588af056b280439141af8c7201d42ee808d17ca06bc046806701d60ad47be8f8b1f2e0ffc21842b581fa36da0d7c08d00ea03f42ee8be5024758a451d81c880f31d342b588af09424942033c0750536019c7f38123011a03ac6ae900b01fa18e407f8e29209e015403c96eb0f5643b401585a1279227bc7bd8b1725d22bfa03cc6391aba17742ed876b076656ac0ee869307b1019e916812300ea0a6c2ee85db0ed6023407591171aba03f431c8e2900ae0ad4342882b00ce02543d5892b21da1f54429856b0b42413c57590b315fe0c748e840678246)) (q (ReplayFast.packedGroup 6 0xac03380fd053600c47f38da9175a022a101c0670056077449b81ad25aa5bac01895db090906ae033802b03ba01a449b81ad03560d9c10182f3292a0c6c1b2818f024623c43808ec702f603fc4408149004203dc07e829b00623f9c31680eb1056022c1568211002602ec1da83b91c9e5baa108d4f9005e0fec0298210855b22844f442118b0e3f3c636827500663cc449d8f848117019c051808b137213c49e6420380ce00ac0ee8069126e06ac09188f100f20a6c0188fe70632052407e862d040506ae033802b03ba01a449b81ad0292048c07e8079053600c47f3862d01d61d9c0d7863d23ce36a40d58147102d01a60a48021024600ac03380fd053600c47f3862d00d257a431e87310ece084402682ac857f06ec4b08366855b20aca5c967f04f508460a08203105617ba101c0eb175a06ae763823d06fa2fdc1088f7282930084091802b03ba019c07e8031029206ac49b804d035a4b54b75964707650086091802b03ba019c07f80f701fa0a6c0188fe70286008443581ad040606bc135c31b028652543338171095a131429989b71b9a08d61bf88f70a162aba101c17b028636a4948930d150e2c5c58d81212529077639c874b0c790086033802b01fa048c0d5804d029224dc0d694f9083a00840d78367292a0bcc0ee82751d7e3e9c23f8fa083bb3b64823847f208106be015806701fe03dc14d80311fce121438689bd143a0cea010c02b00ce03f409181ab009a052449b94f9083a06b401880870042007407f80f700f20a6c7f391e7056a36a4948849310920bd438681af04ea3e747d384651f4106be812904720821c1c5114087810e06bc1da4087a44a5bac39c8087126d06be02680ff01ee56aca4983b70c7a15b4398876723620afc3af41abaa8609d4aac4149824600ac03380ff01fa00c414d81df03d201a40a08143027a2754af483b50afa18f4b3f802f0e621d9c02685ef056a274caf5412380ce03fc07b829b00624fdc080c093292e4d742bb80b112d503562798ac0816301a40a183ba811b08f47ba837d219a00d42ca893a81172c6c57f8c4b150d021e20c92d5250a46c203cc733194d019e033874b0c36187403c8d770062081c0ee407980ce3c9c0184067805618f40338e6d005618f439c829b00625b8cb7582071aee040c0ee85772555019e39c8e6d0062018407c810105365b8cb7594e1076a15dc136809b10d500c60339117005600c407e80672a6e18b418540678056022c31e829b006256441d5802b006203f4045863d0536564411a80ff01ee186c30c874b0e7a1d0c916862d010e0854b028dc70292004c00e801f11ae01e455d80b100ce2544a7c89bd07f60d140cb959901d6080c2d683831e923d6c04680eb04063d1c2c788710c1a1c1439740b18c5a00ac01880fd011618f414d9591046a01e430d80f7010e371cb028149003a1d2c07f88d71576007c00980eb040616b42c7821507061d2c7be8f4910ea2544a7c8037060226f41fd83951eb61c04402808d8eea4d8c9f6863f0c8a122422c8f9c80f300ac14d808b0c7a01e4018408780f216b42c79591046a03ac043808d04922532046c0eb04063cd2043d591157501e6ac887ce80cf10649014059809a547c9e640318056019c03c9537011618f414d862d01d6016488e8e951c323e4c47d80310b2a570449d801d1b8e400202cc02b00ce01e4a9b8d772c0e022c31e86190e961cf414d862d01d60164b028dc7003a207cae081391b2224ac72e8031137a0d5418082bb0582277c1b385e90dca16349294059870654dc720914900b204e402b892b1cba3cf47a880312cde24ec2f087850b2212248c996cb1f8a3174082943d05f23ebc08581091eca45fc7644059aa6e016203cc0670056022c31e829b0c5a03ac03c808d11f6570400e8dc70162163c0438e511cc616c46c540878b1e09e46d980871e6502c674982791f210236015829b011618f40338d770e9602346e3820711ad0236316802b00ce01e4075808d12663a9472a87d51b19023613c9353114d021e018893a80f306bc1ec40678056022c31e86190e960a6c3168ec100ce01e4043911d1d2a40047c988fb0b5e090c2ca803b0ba621bcaaf87b720da213c16a82cf1e02058485040879cda18b4015829b011618f476080670e96186403c8059ab82021c1c18ea71f4a4524805820d0b2a00ec121955f00b2510c83b886910de464c3b987b70efa0ab4427407981f204040468e6c80eb010c2d7848e80cf01d4ad68075279200ac14d808b0c7a3b0407c86190e961d0c033807902da048a03ac0d50056022c31e80f9020201d4058874307ca06ac1b0836702aa1cda0d5c33907c901d6015829b011618f43a58075016206ac73641e3946609d413c8e788357012407c81010e961d0c4728808816318b4015829b011618f43a580b101ab00ac14d808b0c7a3b043a5922d028e019c0d593cd261214ac421935f22b6480406a826b177e2d9c551839f17b106ae015829b011618f43a58619028e019c07c81010c3648b431681e303561d0c1f2882b0f2e05b436c43e5a7c21b6a0d5c74b0e8617dca7383e51cda0c6c3a58743042e5b8c3cb84230db2347425684f10356557c6388aa4891f090c4a043e58db61b843cb84ad0f4a0064247892d1d7a49ca0f1c74b028e019c06acec10e86035476080f90202) (q (ReplayFast.packedGroup 6 0x13ba462c7150f5121be0db81ad03e11e963a18980822b04543d2470d8e1a231423f886e92e726844b9498b8ada15e4b8149339266262a4dccad529da2b7a4dbcb6d29da2d724d4d4d10afe5b6a08cd5e70c9a00c608c811500620b124d3c415134e2b5c2e58b6e934f173c5704935964e24d24c4c5f307ed1b6e3b286da8d33542c4c4869892f7567432345f38be625ea229c4d708a51926324811e9347214c4d7499b8bf217d435e495d92ba5b8a034c7430e6a01a2499c5cf12662f424c5c93316112626a858f2108fa45924c2c373138d25de9c6891892d35b9c2a148dd8aee15bc2bf88dc92c315dc2b785e292bb4e34003495793fa0bda4a8d0fd1e3612048b0494d88c6454a207c40f158e173c547493b8e1210f249acb0f17be172c5ee49338b9a17245854699a21611fc881467b956e172c55c431386261a6433d490387222612451c76b1205218e04788a28e9308043a4483b88f2262a19ac1e913c902ce05983348a1f143c431443b8c9a20ea105c20b087519e632a86789257193461d48e786ea239a470c14111c1210e3b488428ef70ba43bd438d88360e32494c4d7082e15bc1fb80250ae2115a1d5c2230755249629e8eb29243143ca25491d823659d248dc2012bed1ee612487b890fb16bc43e491987f6255a488d0a5216523de23788f6920b24144c48f28920b43ec880847f1de923ee3ca87c491eb23d4771846121191cde01085530e6d19de04b867691ef11d44ff48f588ba11dc77348e5923a4f3a342c6850845229e9008bae8c6718cc17b487595663e7a3aacbcf0eaa2f4a438c87110ea0cac1948b2890eb2c041968bc690e32b641948b5e90df119c4d490f890a33a248b1484196b224a45af481786560c845d04809980a2dec1958bc48fab42cc8458409215d1d1e4a287970e8d1f3e59294ed16011eae1ff90a68f4b04640f84665856a481c332801a867b0cf4af8478d8bb61dac3c188408f0b00940c98d6e8ebf1dac36d432795420c9c54c474b95ee2b9c1928afc8ccb24b448d891112421994492448b8eba122a2fec5fd0d351ce62bf85f91436150a39bc4bd140d1cbe5a78225174d1c3680889a3253623120d0c1a1092601b2382c4bd0a851a6e34d85428e071d4c2b5423990c2081c46b88e704711b6602594388d770bdc1ac82ca8cf30d1c1624617813a0fca2fbc8d7047117be323935086530ca419784148bd3415448c89688bc323ac08c92868bb31d741bc45b1826204ac017458d822e115a2c3c18f0cf115f63b58f870c7912362468366848b21dc2be8245047e309a2c1c8eb013a19e2185c371061515f643b8c2f048232ba295cf6f2182093c6fc44b78ada20320e8c75703a1123e125823f1b950f9e3b5863d0c32186c33785d687b31a7c26543bb844608dc1d5c8770c2d0e7e0a68fe7189d0dfe3b586390d82240a1bec3c71b6d0cf658e8b170a222a1a18cc20b02050c2e47a8938855b11540ea40b9817225620cac19503261c0a13ec37304fa00bc0f8811906310a6e6fd90c7049e3dc2135c5d1109d08461b3836504070aec4d841dd8a16142454941af8292300427f8ab48293141c42841018a16141c54440ff895a481c44140bd93b20d9205cc5d91aed021e5eb808717bd02c682696091d5902867a190ae811b1aec726408b81421d5c0c98364810f12dc5ed40678ea2240a018c37103e100ae5798a24804300ac010876b0c7a186c91281dd00ce03fc07b80fd00f200c40588937035a021c0b8806900b1021e26395da80d31b641798f8680b3012c42440218056077403380ff01ee00c4034804d004202cc0d6893710d609ec2be89d48043019c03492d52dd6022c01580b906ce0bcc1669495009a0a6c01880f701fe07740808fe701fa008472080eb1f4a016404681df29f248ec043841d00a6132c24987d90b1a02f407ac035278502f69198da48173019c034804d01fe03f405c80b3017a06ec67e91b08173019c03492d52dd600ac03c829b00623f9c8f3808b03ba03f40108e4101460164046817b247212b48598a2303560b8cad8408d81fe03dc49b886b2971022e033804d00560a6c01880f701fe077408080fd0ece489431e861b028e02c449b81ad035e2124948406980560a6c018806701ee03fc0ee81011fce03f40108e4100d2023407a808b016602e40d68937105609ea045c02b0062019c07e80f700420a6c7f38e4101fe07740808069011a03d418d826b029205ec045414983ba00344f595e92b9d03d6a4a81dd1f4a27bc4cd88a9035a23c41b383650cce0b34179833d069a03d4265876f040503d601f84c5092614cc1f3847d12ed0236015829b0062019c07b80ff03ba04047f380fd004201e431680eb23ce03d45d6808c81eb00ac03c829b00623f9c8f3806900ce03f40108e4103ba028c85989ef126a288c25680f506ca052449b817b069a06ac17195b10ede1314101d22510cd06ae5488a83064a2a120a4c02b00ce03f44f78031028652e4091d2250ede132a034c02b053600c403380f701fe07740808fe701fa008472080790ece489431e861b028e02c449b81ad035e479c40b90b2804300ac0ee806701fe03f40518079053600c47f3812300420524034893702f606b40d5804d29f210749e6820311e20d9418c870104220c6ca4a8171095a022c6e6837f11ee2fbc5fd421182f6) (ReplayFast.packedGroup 6 0x844ec499f8dc600842a986190c36267a527cb0d29da2cfa057c0af151202a452d43e78042154c1f34a318ed600842a988a3113d263e52b94ed14bd26364c78ee3131a3bba507d3f7149e34924fcc09907ed261eaec9425244a261a3cec62d2bd63fa43ce47b9a162422c7f28df50b261ee23d5d0cf1fde0924700479dac8a42c48458fe52de23a021fec3fd0f3a10243d54941a19a42547f68a8f2ddd0ff684a90c907fa42a21c5c395071625024fac505182d273e5fb909492e712b407f492183c201b22e9d2550ba524466ff8fed049243323ced09108064222061c88101851e0e93a90c48e8f286c3a6473f90f21142393c6472d4907a60f48a308ccb004c1dc432986522bfc56b832b16350c66488908a856b07d43ce40ff81fe0ad44c596ab06320a9a302ca5901522a1a2fbcb190c0a2c7225bc3ab0bed0ad607f829d0506006c91c8175056a4a5c3988769057d123e14e832d8ede495a0d1c48f20b104e6027884881ff0cb415381770272068c19680ff22fa262c91c894b02ea04bc0dd84b724821b7c3c18f87025a080414e8a991d1e25fc4b282650cca0d8225bc883096d1996b8486730d221d1a07fc66502ea068c07f86df24a204f4103898b05ea45b40814665865a0a9a317c3cf1c0503fe19682a7040e04e431780ff159918be14e828300360cb4153820713160ad4081457d92fe0d7a271c2f50cfd0ad64c5817512e6024c10382b4865b0cb40d1857c896f00ac4e7432d865a04e425b44878c3a0084b3f9364865b00840ba898b12e6068c91c95d913b21d9c15f41a38346121c15392510286081c2718177131648e41968611885a10f2243c4871316081c08181750376121c317925102861cfc10384e32af2068c2e381390cca02d49fd81c916222c5c58c8a87161e184449044af964a12bc590452b842e29a433784a4890f068c15341e9897612c4599417783b607a40bb41a38042154c271817513a618e40d18d0d0a5608cc14e41a382ea04e44c584e3034639b427181750272262c0d1863913a600842a985db090e14aca90801d0e4d068e31c89d30042154c2ee876b034625cc53485f90bf627e49ed88c710a648043df8b0f16422bb452d8b2510722c7a4b9c2170096024c9fb827b0e4d138e2f3898b0272008431c8973053a0a642dc886102ee080494585a5141e138c6d68883039228e2271c6390c76274c4fa869f236a4dc427187bc941f4a2c2d2931b230251640e48bad14410c8658d8aeb06422b5a4c5c1d9256d25ce010855302ea04e44b98201025a03fc3918093122525ce0108175027249bc25bd63d122508e652a8a6083471e3425b41398346274c11c86df248236a409c878382ea48e48be8201025e05dc412898b2a4104e614e823902ea068c36f8da9051649047c389d3247204e415395790c5e45fc4d183550eca0d9209cc29d0472068c6d4828b24823e1c4e980210ed6268ca2c8138847305d414e80190346274c91c91fb0b7249ec145823910c20a9c0bb82010a565164736452b8ed64c6c4d1926d110e074ca3944b78ed617742ed8783094a1b72243c48700420cb454c4487853a0a9c5078639053110b62db89d4865b27ec2d193768347068c14e842d05260a2c00c89d302ea48e4196804f027212dc24382a722fa01e42428210890f05d4196804f085a0a7400c89d3247212dc24382010e4602dca0944b78472259405a84b6890f013ca2c964704750cb6243814124a20a7421681a30a560a2c14889d302ea04e439380950f7a4dc40a58973026a09d44af432986522f0c1968b5c890f068c216918111de2e7c519442d9b52068e14e91fb051639b40d191fb0b72218494585a513a605d42f3829d051600845078727012a1ef49b881c9029642b42438f9e834747ec2dc886102ee080494585a50bce0a741458021085a460498d81a328b22e7c5104a4b85d6513a216c29d085a0a2c98d945916f929267a58e5704ee3eba132c265053128be3b289a31531039621e80e5172d23ce3d4802c885b10b44794a298376031a057c0af015a292a243c487149118a63148ac68a5714ac514824d145d2b367cf913f04ea40fa563c0e705312b065438a59162e2c749c38b1095770a2c14e413982722882559c29905392a8620f8095120d27e69ed842284c70a7413189f891af00740cc88d6832b06542a14a99853a0a9c06d8298951f00dc0208d9a950711d423b8eee94db3bb48498481219d29a62fa85f90ac9233646693fe947f04541654a35869e0662519d0b11bea093c7b54a2f849638da512c263053928760498a15851e5702372d025216609d47b5448fa16a0b5c7b544878496121a216c48f0859037638480dc82731b9409c44a58d8a1ae450a44a3a36a460425184a50b82548250ac31f0c8e2082309c6132c2510b62168dba9417045416440a18142422a06ac13b0a1203524e9c375053b274c14e48239c8e208c2398e769047391c765882291ef23dc4824a07a48e468a500c6f703311376214842309ba241a4ffcbc30b962f024fecbdb29022efa4e1ca0b0845009e013900a889f270c22749f98c0610824f7d143200e090c7d049ed828e26524f2cfa31d4a09e48a449df90fa3c2a4edc57724ca10824ecc29d24ae0a9a4e9c021053d159e085803b0acd271e64891a2934328d40f841b9837206c40f849818322)))) (q (q (ReplayFast.packedGroup 6 0x5c940cf910708ba455a0d7c1af09f6145455e45d3958a13f455e44b98e761d0c34d403d807a3952018c031058d11169c691810c510ff623290f08643165c92e431d849609447dd40e398ea43d478984691df101b6071806d039f1dac52a40e380da00842a980ff0d7e18e445180e3099212b48fd8e6d248e108c9008a2681c701b407f80210aa6274c14e81cf03b2079c47680df01c6165c56941cf8c720a7451d8298814318e4451406d80da073c05041258c060a72050c0a1063a0c82050c125014204a409791cc8143049405094070402497409f806d259e1dbc4c34321888a0286092806d0ba60284097807923ce0c82050c1250ba604bc33f812d097201b401080a107f62dcc30840a18e0202841f083fc8e0319fc5bf86118f56434484b90cf1fde38042c7803700aa50ba2e9c5d3024a0804b1a8bac8ba712e40108553024a4974100926b03862b9ca0388ed10d605d4256806d0c5a4c5c3ea8bd714fa2f845df8bdf13fa34c43838911128112e62e984b9063b0494036802100f2276414e91e70e6a0c74015896306ae491a2e9c125040206f4b1a8bad097301b425c43219b520c820d5c1a50355111603695ea864701542d785d2824b0c8c09243278ece495a191c29d0ece01b492b42398a2e2a320d2c327065e0c8c54e4125824a1dbc0368a54824b11140d2806d00f2479c01080ff035608e451184ad0152049228ec4950995069603681a50f3911160368da8834b00840d2804b26ca255404780ff05c7274c4ac41a580da06940e7c76714a904960d582392b62049441781cf05c506960ba84ad0042031c051806d00f2276414e91e70e9e1dbc6d481a51d361114af581ab2b624e7cb088b04834b01b4051802115820694af54445888a2c6a0d2c02100da516403c91e711da276414e802b175a1cd43b38299284a0d941db8535034911165438b17088a2c5225cc62d053a0a0c3dc431986322c3a245cc0509722ff21bac8c52a550c96104963481570e4c055431d8846229a12dc5b72a5505de57f8b1b15d62c744e68a8682632a8c2458bb880db04c431d817725f601b412d8c231cda05dc986806d04b618ec94b832525be054c1048639289e0d7c9438371063a25aa192c325026205dc31d92fb00da096c611867f159a082498683752402257464884df284610b21bac13100da21c212dc25b064b39b40bb863b0262091497d425b8c72501c31d8177261a08240b7813d13ba58d403683350bde096c098802106ea4b7c063891918e210545af8b59064a27c21bac63902ee4c34104940704b618ec97d816f2c6a01b419a85ef0262091448c8acd18e22102122c02129dd01b631c8aed02ee18ec97d83750a3a4c341049297048a054c01086390262154c64889d3053a01b48d196bc87b70d94175870086eb05dc98682090c764a5c97d8245026204bc29b802107b639b44e996652556256404d819704dd091631d8639280e58d40b7813d06ea1c9c389864704890f6ea7792fa84b749ac4768610848b501cb1a8746826305dc9a3930d048a0f6c09891ef27ca096a098c63902ee09141ed813115d91ec68179533208d04c6211820902610f6e122817704124c349359407085a096e3d88e6c848b05dc9db93470c764a5c1048021048a054c569837106c909160bb930d0c7600849a3865d048a4edc1048639280e58d43938375005509161228177268e4c3412d83db23de4f9451087b18846270c9c696e287b7091412d842302ee082431c8aed026304c4b71924711d225fa12dc42302ee18ec97d851b04124c3431c926b11da501c216843d28c22882122c177268e18ec94b8209261a0084a2c93e5048a58d41ed424587f6054c3d88ad3059a096c1228cb9185e50ec75743db82ee4c3431d8021268e19749db8639280e1c9c1b383758c7618e417b874514b20b2a0edc27b24b905de57b8e6d03b6268457b817706ea132c8fe84ad15e6480452288092c222f1c40b8b5e82ef05dc91c9207085a07240a5891286eb2bdc4d081db161204bc0ed89a115ee2c244ad8153099647f47368afd06ea0dc443b825b048a508450b82eb1a6a33c468483db18792bf6010855315fa0ec438588bf812e22fa584c63902de49ac8cf88ed280e050c216843d1cda2bf65228919175d256e01081772472481c21681c912b6052c7504af79342008457b80c69343076c4d092cf15fa06fc2144afd93422bde0ed81bb259d26860ed89a1084639b4579d4232dc617ec923828d15ee03fa4d0caf30c7200844d087b111da2aca4d0c1db13412bce0ed8af3025e4b3a579c0ff15e6108c73681db28465b8c2fd9247051a2bde506897f12b20142579c1db0c722684576c29d12c7258c14c49a1804249bc967495f84ea3b623d8c65d22d91ce6a5287b08cbb005ca7541db8402076c0ec863b0c7203fc14e8c8902be0a6439c835f06ce513c32e86e3250e286c015849513e11ce631c81d9053a0a6407f815f2cca08040ed863b0e72197407f84ad034a491c211920123f6289a32ed52b0f520d2c32e47399a4a183c4af81a4863b1ce4146831c80db23a4095813100da268414c496b8e72302c4b54ae7817e02dc13d4ae182a62b4e4409364959b3fa45bf90b4958f044444f495b92b6446a547c45513e1296e03991f094b3286c1a3874c92bf1ea4a95413592be04d413a872494ab) (ReplayFast.packedGroup 6 0x4aca12919f099212b40bb89d305e6081c9a581478cce22844b4412b840e02744e6934b098a03dc05d829d0326274c454817b0992028c25692d517ca5a3c2b885a70abe265c3a7873109ce081c8cf82cd029205dc28280eb02561614071814708fe3afa0a4c0210292141420789330b9a173c66e84ff18350526a9b80210a0a1614071870707f902ee04e84c9098a273407b820701760524b1a802b24d64c2c4fe8a8f0919052604e89cd13a6132407b81591152274c14e833b06ce0d7c3b4834d068902ee04e820726960d9a04ec207139a03dc05d9653029205941ed84c70a9e1afc0a9804b13a60a74064895911020a0c0c9938d00361c2caf0927b115e02740c7841e847b08f48eb89ce8a9f274c02c43db8c6a02ea0a4c20707b605bc0a1813f280e49acb1a89cd017603dc010828912c24c6c14e89970c520a0c00d86ff240605221edc0bb004237ca1a2c345135a4c7a0bfc21500d600ba0a4c0230a6205242c24147849e09d46f2847f1b2d04ae88b8e291f4a15cc8a440e3a08e09d47d340bb81c6274c05d89cd01ee081c0bf8153119204ac05c82f50bae253c0a389d3040e00843b28359142e20a446b89fe82ff038c26380bb139a12b40bf4197a6162f942ba86fe82ff03dc14e82830326006c37f930b284a2532071c9d30176273407b8207259e132c0a988c901c60bac8df40e3939a274c07b80bb040e4b3c0a988c901c6051e1ed85330eae2a2c2c240e38176081c96789d302a6273407b88c911020a74141801b0e1602e409584ad06b2285c46b91810a42253401087570bb2260c2c2850b035502ee4e680f7040e056405d84c7066e0ce44e9829d126e0a0c00d86cf0daa1b0c07195c506ce0d7cb4789950e2e065ca84865881771efc4e6815913a624dc10388810996059418d80f700420a74141801b01760ccc17982e5088a16a40bf94250a9e2b3c51b81470e2e1c742fe454f895a28e42e5869882ff0a0c00d84932cce126448f829881770a744e9893701ee05fc1af8013002e02ec0cb85310a9e16123dfc9cd17ca169cb478165095a1efa27cc50509f216123dfc31b004216144fa85cb0f7e3c222a7c54f147a052231ac0210bcd18ae315937686f7026c1a4896d033220fc1b2431da1220dec77541a18136085c1a4896d06ca06643858521034218d214dc31d053517662e985d8943347f468684ca942f00840a38a9893ff274c51743a38ada0e8a4fed63524d60464246418f932a0f6c299417f8506006c0c740e386ce0d7c1a6872080fb038c4f4817f00fa3b5a4fac9b50bb253b42858a84939b081c48649ad852626b21a7c09b069e33ec50546599142196237ec6fd030d09f6ad7827c938f172c4da49c3a6a626d24d0c3c11dfd26063ce93e5039125363ab8a38922336d46e048ff9222479a268c8ff09a1250e07c8938925f10e404f844492430d7c14e85870dfb0a0c00d461789be185a0c7c18f0675064e6d682990c52576a0c7c35f0692063c0c9834514324c7a1b9c37311d6045437e425f8dbe2484472825e92431b7c48a89a72279242e4858ad08afb0a742be848c8193274c06446fd813628d231ad3c1248e09bc37e84e68bb32cf45838b3b0bb217262e486348b97172ca768606921b24340814607926627fa2e5c5cb0c0e25322e5c5cf0b962fc2486c0db0539078e0f18d9080fb526403e45059f46452413a904289f308d427c8aab07fa1414207490b9f7608fc80c42739f423a8c13990408b0f064c2c346078b9a2fca0fbc1f70c0d1b260c4917b0d922622282c5050a222cda277c4ef1242260227bca7514ee13dc53d48179caa3aa41708e48823f154c017811f0181140e40b890c8473298ca408a6a83bb077411c8b3e81df140c0778ab5158a140455e48f7848e3e8a3abca330eae389c1268db68eaf09441258fa2863b0c7471e824d1b79142614c892f11b113f62848b9509fa2e3208fc757023d019e2ee806690470efc4a1450f895a23da281c50f0a050996256882281bf037c132409d813a242a498c553004224c2045c01d0115068600981a08173058c05c41f583ea2dc2033c76b00cd160e10385829287093c4a148c98096232241fc521107d174e5d995b081ab03542e944f989f22b0c56484f7157d261e6c6824f1d491ee650a854289f31ee428884f9183925fe4e3862888d342ac85a8469211525ae07382a292d3038c227824f13d11846227861113d1258eae8845108ae0534148811692b70a54151494d983e53b45e84941ac02580c35586ad229524660fe8a4c92231d0c46c4503abae140a3dfc47f229510e63df84390c4a0ee2474c05f2cf900e601c803f1ca9231678c915f08da453a453d13b228211948984841836a06a402e411b823600ba417c305068e150a40bc371058520263b492ae8fcb0f047c747d5877e379a34bc69726dd140e603850318311ee64fa8c208f571eac55184ff17b11eae27d8515154d06be2ab8968829305240d7479dabba1e741e483cf1c091e7687583cb1c4d1d1e07087e48e4f045426a44c389860cea258c4bf09623052380cf7d1fe60904702469b8d4e2be2308c5f11dad0d460f8835114150ff69ce8b42833f067c28b85151655067e5498513151106760cf819d0c2211ec1fe4611833a2534880450989e614245c844b9add246d419d44a78286129c39984b8833f)) (q (ReplayFast.packedGroup 6 0x23bc1ce856d0ade499450289bd053103de5028298817701f407e818f05e6006403e8081010605840c78155053a239c141801b0666161c08680db013a064405d8c53067207549af839d0ada15bc2b892650d4210c421280f7275a0d9207bc9ed01ed02ee0aa8207017622842bc864f29f5063e03e829d02aa239c141801b0257161c1af40f78a6608d4462963d1e222bea04ed4e10ada4c04a7095ab0aee15e405d84a680fb006407f820701ee243419c831b0032008407582f105e64de40b88ae3027e0a74141801b0d5e4c2c3ce812b275a551404e8537041610e426b807c8257052c4e3895081ef0064103890d02561e74026930b17ca02d42ba87ef01ee04e2095c207121a0d7c1b386f7031e00649d68207063605c491d814106761d94412812a831f03dc02c412ba6a604aa0c2c14301765bd20bfc1df06ce0d7c24686732e12085c3a882670fa105ee36f97090d0505de2f382890d72168c362882126ee25f20a4d37915c6265c0ea409d8032081c0b8814106764de4010809d05e607544cb88a10af21574a7f88bd1c81051e2dd83b8825758fcaf840c98bbe4d4205ccda71ef9014e0d588ac8033014c07c820700a6274c05c84c702ae12b426480fd00321a94450808301020c2c49c816301924f6436586bf03a226f44ca870c819312b402980b9099203f400c89d30106020418580c88033085c00d8019125a24c446f81f91732184a064c93903a2014c4e989390172058c0b6876513a6081c49089bd0cea0bdc0c28726817303240298083010203e410a89d31272074401080530102179c05c80fd13a603e449c80c9074a078c2628dad1a2a5a7c9db880926be04aa08ac6172401032602989d301f2055c0b68083040e0a74141801b0d4a032418885e106e623fa064c05302da020c04080f9053a0a0c00d830b01721314064820713a6055c35288a11272058c08a81d10e3e2022095c617240224d208ac9f10e1a00ac2ab82f7137a1c9a05cc05302da055c265812b01f24f5410a80810d4a02e411d91810af2170405d84aa81734f5410a8207237e02e408a85830f7904ae02989d301f203f40b68a1902c6055c041808100420a74141801b06161a94064810d0996179c256812b208a06942e9929f0c0e2792095c5e7095a28e40a39563092604aa0a3caf10356174c3a5929f06d62ba45828b0316161a2c377892482573b94845846b2155043650384448193014c04180f913a624e40b1816d27c21f642b88633124102ee10386a50b1902e6adb91be813b2a1c5888b1915fe07dc5874053939a03dc02993f701760274090816512b205ec05c84c7098a18d455d8da916362a1c94a8b168173081c4e680f700a64fdc04e8959021a02e41bd809d139a014c9fb80f7040e2aec05c81650176095c051802109964d2c31a8da916362a1c58e85f70a2e198420887cb04fd027605d8053095a008404e8143098a4a446f9802114720e949a9409d80a6027405d84ad0042032426483a523f628e2064c9cd00a6024c10b809d0e22013406486ff12ba081cb1a80bb004218d41d28bad1b520c6204ec9cd00a6024c50a80f727ee22a40958207013a4fdc4b68a0d233e15dc2bf89970d42051a064c0bb00a612b401080c9028613149488df306365a6c4e14147a7ee024c4c88177032d03264e680530126285410b80f7040e03240b786ff029103264e680530126285407b93f7115204ac0a340bb939a014c9fb80f7040e03240a9858b01762aecaf040bb840e273402993f701ee03244ac810d0126012c0bf81650176068405c40bb939a03dc103805327ee0324086895901720dec4e680f7040e014c9fb80c901762562064c9cd00a6024c50a93f7042e03dc103809d019205bc37f8149284a18d430788ae8293050c09f813d27ee024c6d694b9093612840c981e512fe15e492392592782476c0d784cb0eca14e2064c9cd00a6024c50a80f727ee22a4095809d004237cca128149098a12640c7877101921ac20c7c09d139a00846f994250292124c24c80530126285407b93f71152063c0cbc569069226549238ca50331064e049949726ba15dc1db418f813a27340108df3284a052424c80530126285407b93f7115205de1a48995269d05264e680530126285407b93f7115204ac04e80211be650940a3c2070177132c05d899082574fdc36186d512ce03261a98a0e81774d2c42195891922052204ec9cd00a64fdc07b8be5032e15bc50688a880a7008404e84c90bce273407b809d098a081c05d8153009603244e9814707f622040868165099203ac0959425105600bcaf08053053a08cc5d68ec7047904ae05d89cd01ee274c103809d02a6012c064934b110204340b284c9098a12b40108be52d1e51a42b885750abe496c0178735053a2a640c9823302561d5c0bb414988720ed2095d53701c616142328f9d04ea40f205dc09d099213144e680bb0256065c0a4942510561bfca12820702de04fc8cf802101d60a745d68283031e0d1445e85352a4227da1a2c9d310121da450b8713135d063e5d68a8f05ed052626280f7028f064c14e412b840e02ec8cf89d3013a132426289cd01ee12b401081591152220414e8193025656242b4930b284a05240bb88bd1c8208ec29a81468293274c3b48843142e28044d7412b8176027410389cd2696131407b829d0326) (q (ReplayFast.packedGroup 6 0x154c081876b14aa028635f80a086330b5c34d417786322b641908adf25be2b941c98177099219fcab2860b229905de56c92df15ca144c10083450a3e2b741a696b30cfe05dc878864b069d05de2208176869b2b641a990ef19aa0d321a9d5cd2ac90d3e00c845708a2499c06f9378869b43bc8a98397261624a44284345a5be4eec33f956522bd0c8600c8a53063247a456a4319813612b493e936a81b31cec39983ab01b10c2e39983050a050c263ae832f2a1d0c0e9208f8713450b660de811e857b1dac92b41a583b2079c0d242b983b22052156d6ab0261030e00c815f02a6030a143c24f2d1a18c213fc5e7251601b2133c59f006a0b74125822084bf0064afd423d847e120a10ac5a50bc9047e0af823c8237017c10a804501fa05840aa8167127e047c08d81f084af1a5436d423d80322b8211bc0190541021600c808481f303e44684235808a540c8de80fb10a908ce0229503295e023c4234231837605740a88ad284170cec62792150299081e39984c2840b1c643898675112d07e638c87130c8e23ca0fbc9e9089e090476b40b5816a2d9a0f2c553002e007c67487f883c70e5c1cc856d0cc907462bb856f26aa0aaa0e5c551054506be2cf82dd0cd608820d5c6cf29910696023817283432b447a6890a832f07f48c140f783c2062c07b4195829e1d220c9c0210aa61b0438188a306c106468d893fd1235063e3168102830f172427441858f2e1bca05ec0bd0a8505fe7aa87b882ef110cb748ada82972b7cb088ad48293150c18288ba827b0bac8ca4131829612ec258412b85b20ae2081c019054d037e00b801f0109036e1e583bd1c2d03661848236817b17e413640b596b22dd45bb8491168d027e8a28ea304f23e82045c3c71d21020e181834f03e1020624b899680fb16bc118402b9052241c39040238d96032200cc9d3003201f40158019040e00840e5828912c2179cae6809f01024f640c380b50046020c42388b510d607c447584f12d6a04f495e808b06ae0d74165829d05ee168c33786c526ee1ea454c80bd12ee29140188a1f01af21d447e823f017709e4805408b8032027c01580210396061c04080b50046020c423820710d6022a041c019040e079c06b859702e5008e00c80210056072c04f81870106179c103816102aa4bbc19b89d103e2239c93186270c56485c2b580cd004502d600c80210056072c04f81871285027e010802b039600641039607020635dc40f80d7013e37cc19040b38352151204fc01901ae03642cb8ae2813b4ab441086c512f501a696e8b5e806312bc513402b813a03f404e8019005606a407c88468057027c04e808301020064103802100560d5c07c829d0506006c0c38965127223ac4358025125e0814980803127c250f40c8806901be0e945be8d2d1442078c0f4824d08ba2922018c6df032244b41ce402b813a081c00c809f004200ac1ce93e126be15c42ba9581030e03e449c88eb10d600c412f402b813a020410380190106027c01080f9005602cc0c387f9127207c443592350e3e3e1c09e96bb287a503447788e31e2a22f4291842328c239b2059c01b05060a72015c09d01f2081c04f8021016605cc0a086df0056063a059c09d0106020400c8157127206e43bb870c813f02740aa8019040e03e414e86fd03e1027600c807d1399026e25f841480fb02cc14e405988b611c489c40238cf2192200cc9d30032081c010807d053a0a0c06d801b00b20204041828912c2179c0118161108e21243e8809b0b461ae4362867526ee065204dc29d01b6081c02c808301020064141801b004605843e88847013601f401085e70b0e27ec44389ff06c9008e14e807d00b2006406d8283003600842f38289030a081c4cb956f27b2020c0409717257a02743e8817303be03f405a85a30d721b142f193770a860a64130809f0846008c38a9230816b05cc0ef80252e2e27ec14c826105960bdc2be409d80fa0164010829d0506006c0aa92ef0256239a02cc29d0506006c06d807d0032081c010810301fe0a242f392ef0d9a01640b886af28060522045c289132e4f640bb81d480fb0064103807d0102020c05d829d0506036c00d87d1013a4d7c05a808b2a9a211a045c29d01b6081c03e80810106006405d828300361f4404e935f016a4f8436f839d0ae200940108173028204c435d892701160fbc20b855b09f104c600c820702e605040ef8571006215f204ec019017605fc0c981a1003201f40c9814f053a036c1038081010602ec141801b0fa222e48d1809d11de218c42385870d4a04840bf8131057a258c62782f5024200640cb93ad13c655120cbc14b147227143c1824d227904c64778bad1cfa108c0984193853a05fc103807d0102036c041801901760a0c00d87d1004a00840b987df028624bc98080fd032255bc7c392410dbe19d4a1e80df074a276c3878193124610a41f840df8506006c14380df0cdd064698088ef175a06440cb417f840e01f4040829d01b6020c00c80bb0506006c3e8884902e605040d286df023205fa0d2c019040e05cc0a08143004a00840158191031f05cc0a182ad031d068617a86de832f0ab417b41938a660fbc29c4191a87a23d47744131977e2f7c3d58130831f29b44d3905d1506111a05dc07d0032055405d818f06660a7414180db11ce006c2c3810d013a) (ReplayFast.packedGroup 6 0x17c411f824d1ccd17de04780910ad517ce7e082471e7917c672d82471c9511464e984508617274c18545ef93a624f22f0c9d3147d177e4e9893e8187274c061423393a608ca2ecc9d31081175e4e988be83f3274c0fc40f993a603e2102c9d304090c0e4e983028237274c08d417f93a605fa0a4c9d30291051e4e981468107274c041413993a604e2040c9d30101174e4e9882e8b9b274c36444a793a6129a2e5c9d3158d17264e9873e86eb274c1ba40c593a6031225bc9d3096d17064e989dc8b7b274c505442d93a610b20ecc9d303b116ee4e98a688b53274c4c441b993a606e22c6c9d31335162e4e9886e8b0f274c2f9458393a61c0a2bec9d3132915d64e989d48ad7274c49c456993a61af22b2c9d3129515864e989448ab7274c49b400d93a600322a7c9d30b7515264e986768803274c200438f93a60e3a2a3c9d3116915164e988b28a87274c457453993a622a226ac9d309a914de4e988a08a67274c44f452f93a6225a295c9d31101148e4e986468a33274c433451793a62152280c9d310d513f64e9884689f3274c3d444f593a61d32267c9d30e89045e4e9811680bb274c02e44a193a61b4a208c9d30ad50c7e4e9831e8757274c2b2435f93a6151a1a8c9d30a8507c64e981f085d70a34ae342c185263b0212bc76f0a364bea108c9d30ece1bd43d4420380c252b209dcc892d49035609d80d483cb3414137418588fa1282065c2930539019e0f281411a1a49b419b86950032061403382c1138208444d980cb24f6095a065c5bd0aa61c7c339872d034e154406596b6830b274c10181411a1a49b419b801906c20d7c3b2852d04020bac0f08063030a1cf4208889f01be58d20c2c9d30eca1a542a9885307560a5c39081850c4222dc26742eb93a61d9450583512b05079617584f524da1934101801903ca1b2c19b86950032019c108899f054d13d610183370d2a13e4b8484f489f349b4175864d0406006427c81e586c20d7c16494770e3e079227cc69505d61b1468685b924da193400c85530b4600b42a482a685d7080c19b869504ae0bac36e876509e9095e10183370d2a095c27ac21100ce0d82175cd0d0406050493683370d2a006436882eb022210442588293054110464e989e1158d0bae3688d0d24f6274c101926d0d2a0064429834706c20d7c44f899503cb08040f2420393a649b417582ed0d2a080c0a08d0d066e00642a982a70ed61d7c20092a9118e0d940d9845511c206e49ec870c82ef10440bb8b3689d31324297433593a60cd20c9c9d302b61462059c9d305e206540c9815d067602cc4b688ea8327274c1788193020512c64e98639146108d64e9823484bf012412f44af88ea11dc78643e1a71a0a72072c61d271a039206cc41907c102f64e98c9f0516007406c80bc8957274c2f744a58dc6283a250c47b1e1911064e984408613173c1844497a7b615c49f444918b3617c21fec41707f9123632593e88907124ca1e430b861619343bd892b28be1c6438985430dce280a229c49308a5116e26b8c9088a7114c012969c84930f3412496ee888b491c8c0829d01121114ae14451803257ec48e88548887241441d850f08fa457a220c93f238510c64d08d9e870700648d641ef870607ba20ecf0b12be3afa1b8c3711d7e00cc6db44118a0e21ea207c41d29dd101e180892a84e3193438f827087fb24a44068015002e26a21f7c057278d0a661f7829887e30bb4a2f43efa24a0ffc875968f224a100c8a1429985323a9208fc9d3023d08c64e9823085b3274c16c43db8b2654421a8c74106a10e963b483a486171d0c18541b380c65b5a0d3c0210aa6088c43b87670e09030602580c10366274c0d343cb83fe006448c438b8b1e0e2a1a5c34b14550dd638d837486a319541a843c793a62b4a0f6c9d3142507662d1852a81c318743b78437087a40b40ec81ed01c2158443c8989092a50aa1d2c6f52bf10e7656c8a6516b21a345bd437d809e46421bdcfa306fa3e2a142c7cd05090dce10087f881c7038c8a64371806a00fc6cf406989fa01a21a9c27520550d3e2669670869b1694945434580be021219ac8af0ad603fa190c04507c10c561679078811736340458ea48533101c892426d83c245ec21c41718eda01b208cc1e7062a26fa04ec76b0db90226153829d0c3e0a62034c06916f5019e100801906e2062c190809d068a019c0b888b102e6017436081030aa6228c30e861f237a03a2033c3450642027400c855300ce05d41bf810280cf0c841ab8345013a079c08c82012e2e062c00c8155257a221c4fd806706aa0a64044833480cf0c8408c815513f60d1400c8553054e2894033411986ae0d1404e820106421b340b981752e2e079c2d1818b06e200642a9811906b64cd4b5d86830df6129414491bd0c3e09b20cac28d053905de0bb8b3f0a022c920bbc4f5110904960bb8ad6813b04a4096809d02a20494458409d825a04a4190818b06e2080400c8553069a00741b98195013a343434a8a9701121b8204ec37103160dcc4238201064204a4096834d0032154c3a3801d032a0d3c1ad812f06a60dec44381d301390dee3c294d70c9a194404486dc86e70c8407f43538dbe490491e8784869f08041b8818b064204a4096834d037e024c04b88b501fd0d3600c85530a321c8a1a2c019053a0af415343218032))))) (q (q (q (ReplayFast.packedGroup 6 0x7444c240e9854e032c074865d28b21c6c38a89d90c9a0bb416383430432168c31c84f50ba60c343d292d502e103a632682ed0196197416440cb8c9a0864048871506ba1c6c38f835b2e3a0b241628025003e051406581bd19d2162c20c80e901c20524186826718ce0972133c23500d909760e883f8846f193410c92b52966169c38440cb8c9a0d741ad82c9058a007c012871b0e2a032ca478305029205fc04480e9852a03a44ad40cb8c9a0d741ad82c50592051411b80e101960c5a11bc35b0c9a0d741648025058a05140de858b03be33a438f82190f4a169c20f41df851a09a20dec35b28e619341ae871f0592005c00f821906e503a630e80e8812319b433981bd0e2a03843b28675012201e408141c381fa03fa089c553022506f614e81858506006c2a84113897a0a8a085c151029e054c07f400380062192070c71b0c2d030e7de847d1d9102461d584aa811f0a5c25b40658a1e241422181851e3100b62d185230059000e0328d510006023c12d80c28007000c69b806504ce354421c8d1f012203846a6846b075d03860328d510872347c061848d08fa325a048cd5901c201946a884391a3e0f3465d85950122342c037875704ce030c0858d4d092612342418455192e041426882871d5e1e6407583fb0336310a085c46b192e0bbc16789c91066042a048c09101c201946a88cbb1ab2093c1e68113192e11ac6a6849308aa33cc16a8eaf07f611f46aa84531a7e070c6af411380ca05946a840e181c230fa032c06508ee0242070c08f0406099a048c4391a3d019664b80650379023e0018d3680cb038464b80650122056c0ae897280cb099c00c85530226012c001808f005e019469b409184ce006411b81df0122030211bc0c30c96140492d41c3918620640e140e188ba3532001c23701c210e41338d1f1aa2357c1de80031a7e106c2378d54846f357c11b80e10872347c6a883bd000634fcb488266846f09b407084390532030c68f8d511a9a30fc2cc80030c9608dc69f8775100a216c23b8409192e09746aa426d81c210e41368d27078a30d2136c0e107820ef462340038a8214fc2cc83ff0386000c8cd83a9100a5492070c4390532099c0618d1f1a9a03842b785a31abe356465d83bf04da20443ba881d100a070ca6c8d3f08121f746aa40e181c230fc1528811103a10d421c8d1f04ce00646af81c30641038621a80c30532353421c8d1f0742099c29e853b006e0f0411b8775100a112c6ac86cb280a357c2cc88c3072a34fc20480951aaa1c4c38c84d70a5e2fac07083f2889710e468f823710261e2c1e080372396093c65d44358872347c21a8c3f006e0f0411b8775100a112a21ac2a51022207421c8d1f04ce058c64b8d5f08fa070c6aa841b1a7d0a9621c8d1f01860a94136843486430c8469f444b87f60e542cc8d5e8873030c2d38be504cd0a661338299009a4c4c06142999a3e11746a8846308d610e40858831101e0a6221ccc9705df099c0618cf31aaa0bbcad3429984da0a9406182991ab253340b18c7e886b3334a668d5887bf1314b4c42e389f21792133c2e318d106f606194691a3d042e322810b0895030e1718d671abe31a421a84391a3e11d42408d51192e012c0de81630032030c0b28c3f071a0fec6858cbb1a7e0f7c8dd826688730b8c634968f086b35546b382e318d211c423f8d51075f325c1d3c1bb023d0b8e6af827919750a962a0853f075d0a6611b8c3e84db0efc1d342378a8214fc02b83c10751070e1ff83de837f168ca1b41ada9ea3e22064c3ab019219fa0c5c16304fd06261dc84350a0105e614c9148818b040c2478627262e03140bc8157037105e631384c92cca5604a01801902f2022403681590a7222c450241798b7221840dc40c5a98a560431384c9018a1dbc26286390b924b7c09d9403037e006414e8291051a05e40c481f682f3132409d84c5095a00640bc8189913639b20bcc01902f2113c0c48663059a18420c4c7b102df09d4a97413f8d52174433e40c58c4e131496f8201018a147c2ab813f02de10b42ba86252d16189cac08201098a03142ab92df0a3e36b409f897f046d05be31380c5098a36b428f958104024b7c2ab813f12fe132400c81e102de34ac2e684330ade2294a20416f8402189c0628557098a4b7c28f95811b5a04fc4bf81e12d4208da09fc621076614640c59230818b189c2629581040203140b788452e320e641cb81e103120634009856f07ee10e2062c1bf0c4e1314ac08201003204fc0ab8061281a4c042bb826d03860114062416f837e189c26284c925be08040b781c32ae6078429b82290e1905be100816f035a00320b7c627098a56041da83b90aee09b431384c5076a05641009317003225ac0f8413f8402157c39881bf0c4e1314ac0816f11da49ac09f849b296e52e42bb85790872020427591f2837f06a40df80190c4e04a409682e30c064c5c152462b88225992313c0192d560a9a06dce090c4e0f2406d46278c4e0f141e18e0a8c4f18bc86c4621801a0ed2144c2890d1e0272184c1fb0611032606487670955186e36685a50bca179c30d85b50ece185e38a83508c270d0c0a442d793760b5c78682d520f10b5e16b882c8baf175c7aa45f194823daa046c5f10119181e82285fd8bfa08fc12690088bfb23dc79a45f38be608fc126901e8be3) (ReplayFast.packedGroup 6 0x4d1c5948b0b004229840fd860b2722531459c40ab833606045948021018e29840c78b3d163602ac14e9403065906060c0818f831e2a4428592dd1615063e0c78b4104362c2c0cc8b450a1a076459441998a96095c59c8b0b09e6066212bc019161607fc53092ff25ba58443ff8507095a1e5459480ff245e01bc9118b3084370c6c585854b2c7a53b20c0c181167907660ec93470301076697b8b3c83334b7459e418195220084530819904ae4edcb558b39168a13140c08b35258a21343d3965c8333142c27f8b3d04ae2ce2077cb25165605dc28894c101dd064ea6380fe82bf314c350412f95c6022206bc0932b9102868dc8f54813b009404988d880ff594c0364069850a1e3a033c5f50bf2104202dc55301be46f40c9403192f23c7477d8479221900a63b5801901be00a426385dd121217042a980a10bb6503436b84c90d9612b401891bd27b2016c0728d0d09aa239417b814b04da291202dc5db0bba1afc27a86f908021b2c26e84e90e1900a62ed85dd0032154c02d86c109ea1be4ae6833901be12c4200837f121205543668031237a4f643b583630052057c9008c7100d100a621484dd005206e202dce6d0032019c2ee890901be1dac02d85032b9a00c49ec85db0aa607641ca82a9104e10ac2fd88dd050e48042688b6716ea2dec5bb8a6510722d6202dc5dd1212006403380310572037c2ed876b00b607641a584d505ed016e00c8067257a0222018c16102c60ea400c80df008e17742a9876b0552021402f82630032011cafd816102c60ea414480df029e01fc0ad83a124b246f4097808500ba4f6402f805b06ca02747fd83590332157426f8469240200c406b821a8753011c042801902b601742ee85db0ed61ae41d4857f0b76161c39b85d90f450ea62ed876b0aa600b631c802c80b7016c1d0c01901be011c04285d90265016e00c8161008e02141d0805f00b6058c2a9878d0bf602221d0d3d908450a5e14b81a2807b00f4021803b1d1500f601e8f7c82f715b42bc869102f50e6632584ec847329ac11c84b514cd0e5e0108235072e0e6401080ff05e627643b3876b0cfd0e6696d86cd01fd0e5e010883501b20254a578064872b0d4492081d90db90dd636596a486e7007400980fb01fa540c02e436d8d8e1c64a0242478fae464c17d82471132002c03e40f3828603cc254436b8032019c32e95e681970bb432680cb0d0504ee365952b02765c0410885e686d31b5c1a643478d96500ca9585b70b6a14d49db844c865f16dc24d43218c52570a18bcc7105ee105218ac01f26350c3e0fd80d30fe647da177c81b2ce10b262a182e2858b0c0417291d8856b139ca608622854b0d441a385328547141c2898b3e85333ec413a904a83c7078c14c8cd5226d078e24981e285334c2c66a83970ada0e6400983b909263a7c13c8f9c852f0b7418a405980b244cc22f914681b3013406c42958cba46b446c4287ad6210da13fc36d06d20dac5cd426d84da08fc7be87871f4d09b67f98ed109024032132c0fd0469097607f85a30d9609fa0a2c3431a4a024c504857f03be0b24a9485bd002e05142ad883c830f1c340c38064846f23b49ee806c83a31ae42c3802c830f4f9c249801f0b821b4426540ef846e07440108a51151203bc0c38ab10d122a8c1848a9e846f061c55884b301dd07460c38ab101de12cc07786a3151219ec55b81d1030e2ac43448759112a200412e8a9e83a32a7c13280ee830f2a7c0e880ef1546061c55a9323153d061e0778187153d03be08180ef153e584413640ef953e08dc551826d157212d40778ab0846f2a7c1368ab906364ac43ff8859154612d411b8ab084db2ae4ae68ab484d316bc09f42678ea6150a0e8c31b154603bc55c8187156a1304b0840ef8032154c0a18693098e0334b7481d10ed61b746c4864b0e5627cc2ee8619094203cc1a882090df22ad407792dc830f1314b55818704cb0cbc5444187956e00645288aa3097e061a0e8cab72b9a074442e880104bb006452887610f01074655a81d1154508de55184c72d562ad40e8c4bb0ca5072e56a948115bd06f67ea824320c105ce0b9925f1c0e11dc71641739b3a368c22e8da081e700642a98143240e48fc0b98061237a03ca0b8c59b122e1c1c39c4087810e122c25a84c117fd057e1a886f90b51054e5e786b4829310247d0411d924e39b2060c51d06a1018e0a9815f0a56154c08f80c100c6165a07cc6cb06ea04ea074c1990a2d036e049938081971c5406581710e36214c32686730432154414e40cb837a0bb406593f506b6036c00c80e90291036e176864d0d020bb4065871f23b245fc2d38264819706f432682ed2a521c7c38d811d01b60384182830f01f2032c07481490ab204c20a4d44f16f903e607c80fe81b70474176864d00321a040a480e9019606f432682ed2a521c7c38d87150b4611548d780db0686072c15340db8c9a0b24012801f01be08dc0a380db084e10145dc8a7d17ae2a8c5b382b517b1072e1568b7c823b006434f80e1037a4dc417691b5242a1c7c326811d08ae18dc21987150e36599c2a795c311b602220dec0190e360dd44ec417180320bb49fa834301d239b20a4c149002e4c4a0a4c64d05da0b1c2d3871b0e2a08640a484bd0c7a214c25541498c9a169c10c81cb0e3e193417682c70b4e1c6c38a821910a6)) (q (ReplayFast.packedGroup 6 0x1edc0908f9d032e067c07c816d217a527c8ac419f87223c520cbc27504f207ac8248e7503070bb491a81c106d500c60188481229a01dc13c848104ca3aa203bc4811f4d00c63db879b00620104093800b08d611dc240878b0722065c6e189ab1f621154ae88493092a13647ca81ad00ee03ac0cf81831eed067e4698fc309ea0a9a0cbc7b70f3600c40208127001611ac23b848108fa1e2c09083911392065c0cf8e33049642fa0cfc4811392010409083910cae1154ae88081092612540cf898d1c02428c26c94e527a201dc86780eb09ea0a84145835321a1067e4e485a1293e08f41258e431c7e374c26c84db09ea391413c82751b2637942ad919c832f065c0fb89690602492c145829922b9065e22a84932bea060e1728455063613144db403188ee1204090839103aa3ee44e480311c7603fc120818280630e44090848108ee3ee401881ee83070b1480b4031803200c413c82751d624144022899282af010403d8dbf1b7a36e42c996dd287a120c2448db30b5a0eb43ba880512225bca0a9c1530faa37c20a9c3c1079a41aa09ac1050f3103c631c81d30669033608a8974816b006415383e1284a23bc00c8169022a02d428b856b05d639b205ad42511de05b4ab181632a26502416d8157022a12b40c180f1026a0334b4983e7057a0dbc05a41358306509447784ad022a05b4ab180f12812055c0a9836f0c7a1dbc09a8a26831b0a2c7364183a84a006408a91bd08461a142fd8e6c82a703c45d7413784f23a2a09ac24d13c90456132942481e3045445540238b46008c10280f08267177c9c0413182165ae2079c0f3110504b62b681b282031b7c05540f18d9614d40df40ed87660ed42bc968081a70444085813281a357141af40c983460a5ca8340a785ae076416e8256814b2aec7364095814a029c96f84f10a0e13ec59b801925be297c5c583d5230a063437a8b0707f62c5c1c9810b04020d74ab9835b2e322b7c0518095242a0a7418791c307d2111c923884b165e032404883a3031204d2053c0a5054600642789317054d02961fd819f0a2a02949a68a8c814b0fec0804073803205740a883c680e30704155405980b2229a034c6ad0155000e1ab812d06660c6c062801900d2000c3ae807106f21fec44694ed14be29c42e7849e80e3000c034812d06660c6c0fd8d230ff62234a7680c500e21a2c184958706ba2cfa038c1fb1a461fdc3f687ff0f2a1fec3e094ed173a2bbc2e780730612104c12a80ed0e524b9a001c069025a0ccc18d8019000601c4574807314dd01c600c80c502161a2c0528a5714ee29cc46085cf00e21d6ca8e94e9038e07144498889111621643f087ed0f92153409882ff05fa13c412082b106ba29ec27b86e92ae60d04051822d0c120a02052c0c500e62c1c0fe8e1506ba2c32001c069025a0ccc18d80c501a22c1c5d285cf0d16000c12987c3112204da001c069018a0ccc0688ba50d162c1c2e78bb5025a0c6c00181530261000e06280d106662e9458389d7176a006453b800301a6025c111812d032e088c18d80690b9e029c09680f10d1603140d485eb044e060c05241a9803209bc50291bd0a7217a20cbc339003259941378a05237a14e4ab340d3818a03441998ba5160e08945a680690b9e2ed400c8a77025a0ce418d82010c7e0ac406985e1032e599413791bd1bd1065e841816d1be1034e07380d2800703140688333174a2c1c1128b4d04460c6c00c8a7700d2173c053812d01e22ed4314800301a7034c5e440a7814e087407688fb04a9054e3f08889026d03c62e7821f04aa1f143e187f511220f4c2ce86b281a7034c15886eb02a6065c07881c70fc5065e3c787ed067d054e0e681c505fa332c9114003818a03441118333174a2c1c1128b4d0c522f24034868b0b9e275c5da827f025a0c6c0a98183044e1bb430a835d179e000a0a9c0c501a22c1c1998ba5176a006403485cf025a1a2c53b831b014b029409bc35d02a502964498895111a1fd43ca87c707a203b412a80a5152a1bb409b40d180d204b4199831b00321d6c0688a5714e629bc46085cf0d1653a4a8e8893111222540e381c50fea1f843f687c705fa0bfc1e9813104aa0ac42d08043045a00641ae931914f503463ad821b28f603443468b4b021a2e8a068cacb021a2c0a034c12d06660ce40628019015606a453c807301a202ac5e68a79176e01a40ff9223021a2f2a068c0c5179a006453c879310ae4ea41ae82a480d32d3c397819701a2096403441a981560c6c0d4807329da29fa0d4c0ab063653b40d48a7e825b0ccc19c831b025a12ec037801906ae031425f80ab14fe2f340d4c1fb06ee1ffc3ca86691006303c0868b54826f1e443f892cb01d904c6157813705f904b6256810b018a08049bc813082532504055410b821604a40968201053a180c0d481f083ff07fc0fe8a7885533fec37142a58ec61d52124c7670949091e169824680c70064031420f806e09220f7c1210885077e10781ee813b005404e4097812e077a0f3c5a70d6d02060f3808083230e6c0c842898be61552143c5530b6107e625682ac83af168c0fc408183ae0202142c2bb0621098e281830d0549095e16982df1d71086e604918d032d0766786907905a20b5a0ccc0292515063e126941d0c610606a068dad00d902ae081818f167a02ac54892df168a) (q (ReplayFast.packedGroup 6 0x594278816d095a0c6c19d869f060a31c455281cb14b608e204cc02b001a1d9c97d81650c72061c0b684ad063657d445587cf0e021204218402b8c7200842a985830ece168c00ec71505c5003631c800d0042154c2c187670b4a0b8c37a873b25764f649db8153254e4f7400a80170a8a113430d857d084a00ac571893a801b18e401085530b061d9c21484230a5a148400e83eb0132037c0b68545001a5ab40fc8912801b00840b3816d01be16dcb5a800d2c8212e204cd3b70852108c01086390aa6160c290801d07d61c7c1f0809909e218e401085530b0616dcb44966506361d9c2e3808904de28340bf80b306b20d0c0068687067624040f9814d082a08e404d95e32bde2d8a04cc6390042154c2c185b72d12132c19783b1093205940b586e300a209f4222401dacca0fe42df801d013246f492685390391055e3cb92da829f0f642be413da37a0a1c0a7804702b604f403084510622057a0a9c5790afe15c42b08c88828f042c92e413385ce172a093c15d02710416085813c81db042c1be40c3892603b2058c20d04263d6a048cea912e23952047c4af1e0d02368758ff3045e3812039c10b00e50206adf913c80e301840a3402d8c7600b2012c533291e00947aa808880bb154c0e780910eca10042ed85dd0d7e1b04038802901fd010630f829c8063042c48d4023a71a36b41ef93590bcd003e10484c526f100360068188801701043cd87b72802049c23e848108ee11ac082800f20f2002c011907b210250f4b8084d900623d7c02f82c100ba42b48df949f257a420a02ec56912a60d4438c822880631e6c24080412802003c83c8477004611f484087b71fb63d7c2d089c9047a090c856965f2105008e005879b09020104a00800f20f2049c082846b08fa1edc09080f90062008c07c943d0906122483996dd00820e44763805d139205b40de823d293e3f7a02ec3911d8e3d8c7968f591eae3d941ff83bf07124752018c0f9020a00c4325943d2e02020424a805d1ec2421ca4f816d11f1017626c84db02d205b42b5808f023215b41b6403181f2008e83f8f5d293e05b482d400b8f3612040209401001e41e40938105001611ac23b847d0f6e1e2c018805d20f637ac01194cd20fe4f447ae40239bd60e447ec947f20fe008c159806c80bb1e2c3db80410f36500423e847708d6049c0058105001e120483c80310c965c04b6e84d900ba120c046813b01860acc6d4408d8f3601040938105090250040079079287a1edc23b864b0f1611f423580312dba5c0426c805d011a1b3c363838f237e0a4c1dd408d8c965b74b8084d900ba120ca1e8495011a054c26d871f0cfe14d405889b1137e1592058d6970a362ab45548aaf13622a6c5d683cb1c2902360cb837480bb37b47af89c927a2092c1209083215a3f6c2d185b923f22aec39b4031a10237bc83e864b287a5c04241849520d20f047b093d10ffa421c7ee83750b461b2c93f86f5034d003e020879b024e0414005846b08fa1edc3c581210062017400780b102ae05cc203813303061934a1e9701092a1bd4046829b032f1b2c2d181a724fd060e4e48dbd1f5601ec24187e482e71934235812106ea05cc099829b0906030a0b9c2e91a95055e058800f00ba00c4020879b024e0414005846b08fa1edc3c581570b4637344e480c309063eaa0abc0410f36049c0828031001e04843db847d08d6017405881ab0266120c005878b02ae04ec061415782760a6a099c3911c5e3b1418e824b139102c600780310c9a01043cd8127020a02c4a1e9701092a1364099815700460dd42d181a682af1e2c3db879b08fa11ac020812700160414018805d001e02c421d81330602120c3ab80c282671e6c0208127020a00c400780b1087650f415991fc81870e444e4872502ad02c6007805d006201043cd8127020a11ac3db87eb0efe10ec1c882f90162030c09989c905661622099cdb91e6e31747d640c38046168c0d5806c81630be4326830d0602030c6dc8f6d01620cc435181a2816309440588fac818727240618df7293e02c471840c3a7a2092c85d80b180460dd438984f4801f017401880410f36049c082846b08ee1edc0908391001e05cc7d489c9049609048568407201d003e02e803100821e6c0938105001e11f43db9701099a11dc09080b12dba030c7cc8dbb07223edc2cc83ff2ce2466c402951710b5030e4e480ff05d223542f485a3061502c61c88e3512de27241258241215a404c046c2e911a90176018821900821e6c09381050016003c23b847d0f6e065cb80805d011a02c41f883730eda18da058c1eb0161023604681eb16f902361ee943d01860114b6e9701099a08640468f991e723ed42d7813326de0184017843b0bbe47f2099c489093a3e344818fb7075a0ffc177408d8c9a272404680c38b4609c2046c0fd087e1104a55813280bb1e6c0188041024e04140cb970108fa1edc07c805d1392030c26c818302da03e40cf828904f202320cfc2c1071e068a061c16d03420f7455d827280bb00c407c83911d8e01043cd8127020a065c241943d0912002c23e812100ba3e3c7dd80c30b5a0efc1d68775100a0524b79405d8f36010409381050062065c24180f92e020e44b6e84db02d20174a56819e83470bb491a419f9ca6502421182ed16cd065e01880410f36049c082846b08fa) (ReplayFast.packedGroup 6 0x2bd48178093010e3df401690eb1c0a4f443d69193010a17ec20f86d91de243a42fc8a1d011a119c23980e121ca439c24a8398811b17e4682858d071e03fa042c02d15ea40bca4b810f0109021e57a902f01fa20dc778809329c6011410b837301f6264c01790e9083e5b8c1468467022e4392042c2830119019ea2984c2805b2bd4817808500ce3df487682791d1628743078543005a070c41b402d95ea40bc7be90ed04f23a2c50e80850c1e150c006802c80cf021457a902f042e3df403390ed02060dfc6928136810b021457a902f010e0264845966502ce05549558a0d03e1026657a902f1efa08fc55d8ff2810f0214055800d21de2bd4817808721161aac8739665255628342b54087810a2bd48178549142a05b400680b3005902167be8e0521da00348778af5205e179c31c863b010a021c7f9806d00aa0a7414180b31de2245c17087ad23261f5c11582f906760b9483184910256001c00196de810f2bd455d902e810b381457a902f1efa092c38080bd211501960518e6d19c6040c14e816702aa05840b681950042187c2f785d706922834923856f00ca276420882e280cb05543b3836506c206e4179842527fa019202ec5f72701014636f894101921052016cf07011e43bc23c8ef0805717ec21040239c5236dc13c82752a6a3632006c02304ca0032011c0190aa6007407c85a3004616dc2f286c5005605d44c59469005a18e403681d1142100b62d1953d004500ae2db80290bc5008e00e80f90b4600ac0ba802303325b1a011c0f9003a00ac0ba93d900463fcc80284771da100ae0068023008e021402f900b1cca09e479a400d803a0032011c0f9003a008c0ba822328d201b40814023804600a4081402381f200742d18909005600648de93d90aa659942f386972d56008a015c0192c4a069421e40238b4617942da84f501f2599426e83f52402021c489401d85e62272007cd430625003607f825d26260d1c00b813a800f001c2dc800f0042154c0ab92db0c320032007c00f000e00842a98753003a18e419a401d87ba00a2007c0070042003c00e9459172e1d9c06385b904764a2c2d2863907ba00ac07291a3090e106c0118186805720a4b3381c9003e2a84390401f8a4e053a00ec0070c72007400f9665111e39b200fc7670dee1b8c1ac8abb06aa0c3418a8262803b00741a48e6c803b59945028e6c801f001c2dc802100ba59940d9835b111e49142c58e6c800f003c010801d02da001c31c855304ce59943b3829d013a00ac028865d018e572401688290a8a132c04c84990492007a04ccc4f29e60cec1ac8d2502de54b2028c021000e003c31c855304ce599400e802b06b6000c692801f0416132a016c0210aa6099cb3287670b4600b40eb825b05c6084420f938d120d00ae96f93b7018d00760038021046a01fc003400f8c72001c00e807f0ece003c1a8801d000e00843078231025d003e007801d000e00842da8ffb0baa07041cb81c9053a51648d1924c803f16dc010829d06420222007c01d000e003cb3280210aa600b42db96530391007600380210469003e0038021003a08d4007401d8bba2422007c0210aa61d4c19a40078042154c31c80070ea600a419a40078c72003c00380210aa6054c3b39665003a15b42d2806d003e00acb5580510132461437a83510e42075406f813d10fd02660ea946503390146003801d005618e4010855302a6003c2d2806d01be1d9c22b88cf0dea1c8426d805b11ca1aec04d8f0680570084003801d0b4a01b406f8639001e1d9c01585450dea0e94060402b800e00742d2806d02c618e4007870d000e00742d2806d004259948de802b06b209bc736402b8c7215f4003801d0b4a01b40b180210aa6054c0079665003e46f401583a507ee480443889f08057001c00e85a500da058c31c80210aa6054c0079665003e171c4728687004210540158fe914ca57bc5bd402b895a09b40a5401f804201b406f91bd0ece4edc414842308ae0fe4b12804703aa12b450c86bb058e029c0a5826d13cd0076003876705c6007438b8429084a1bdc92393d90c7208dc559401d8ece0b8c38b86f50dee1cec31c800f000e00842a98153003a500c03688ab0316037c97d91e70de21aec472839d062d00760c9802100da01948de80df008e056c08580e8801f1d9c2d1801d001b00842a987530755001e003802b001a18e401085530b061d9c007857d0e2e0b8c2d2801f0a4a01440b082f123de0cec34f898080a318e401085530b061d9c38b82e30b4a075431c80210aa6160c3b3871705c616942be805103f23c1a028c6390042154c2c196650d3e127419d81c906b246f4047826f1a59007e31c80210aa6160c3b3800d0056001c007871705c616942be815300a2007c34f833b2d565aa200fc02103aa116400f80df1301014631c80210aa6160c3b3871705c616942be85b52cca054c0b082f124ce072425c815d2c1a34ac216400f8042154c2c1876705523feca01806502660bc42614007801a500c04c802102da00ac00686390aa6160c0a987670afa059400383a52cca003c2e48a1b06660c146388051240234ac4fc853880a307dc56c400781320594010816d0c72154c2c1857d00a21c5c015800d029a0d741ac82e5053a14c426581590666126424a810d09de001c284414d8c7200842a985830afa)))) (q (q (ReplayFast.packedGroup 6 0x4a9c7248d8d002e245c3d6919301021154ae88657092a004c1a682151cca16ac2d9937f05f20b2c23f91db1d46155c290863b0ee1004e74593dd1d52006472489170f5a4a9c00b88170f66020422a84950cae57449ec8d8d00264f9c74880570fd216942cf86a30da21b5c74080f5066203ac17c82cb23b606140894081a54e004c9f38e910fae4f74724859f1cf6190c4658ea708fe0be475183fd1d2e17b40ef931b1cc901f600c80011c92245c3d68e8b0b3e11b474f820d08fe3a8c1fe8e971d4e0e142f6807d07ae124c73284550b5e4c9473d407d80023924745847f1d463a9c00c89170f5a167c2368e9f07fa3a5c2f683850b8e0834748808b0b5a05b442f86431cda39ec1a18abb119901ee75484791d4211b474f8ea700323a2c01c884f0f5a1654106847f1d460ff474b83850bda01f474883d71cca16bc03d887c80fb213c3d68595041a16b4aa0807b8cbe217a038c0191d1600e442787b50f1201bc0388e8100f61b3c2e3808b2626005c2418e9f08ce55d475140719d16006401c884f0f5a16542e3806f041a4fac4e580f501164c4c00b84831d3e0e1c2338773019e05f40fa405f882e5aca00fc29d175a0ca418d801f0282008455d91e7050a1a7403c9665042a09bc8de806c803f187c1948bad0282008418d8e6d04ca051c07f80c7095a047c1928a390032021c32d847b12ae007c2c24059812a03ba028ce911b1a3a9443683da809f0d4424c807080931654135403b814239b201ac8831369008e130817e800300b400c800128d200d401193dd007500d61d380a4804f2834736402382ca013c953802328d20bc4076816105e2128c0138dad122a444c56b40238216008c35184ad009e51a41a6894105e205743ec812d0271008e256802305e203b40a880ab2dea57340f44023804602aca3484ad0dbe27ec44383348047017c0b084ad00464f6405586df0606042c0ad85a701961ccc09c817b0231008e0b082f527b20402000c019005a4f7400084ad28d2008c804900d0d4e04040118f35201601cc13c8e64804751a425693dd00460bc401d402381da0124011845f1f39008e01180490d4e51a4256805100e60584736805900fa00d41e78319010101f60328d8c80b304445258343036a025c04182c280a34f740804049a8d2013c62c80e303760e0a01dc6df0251008e25693dd0a0a279404980730376536c07f401b8b1e3e92000c02d0002006c1d3946918b1006ea349140800300b40008165003602c417880ed27ba44f480290711f3e44c489f85910b5e190c1c3802302c2388ca0f87ad10be33542f684172241008e32d805880370bc4002c04f01a50006016804f020a00b49ee8001074e42b432d9005128241c47cf801b0fce3592000c65b005a00649ee800101da032400280b120ea3f5c82c8f5b1cf641bc2c886a90b5e00ec1c38641035e04fc11087ad10be17fc83b4005948a196c9ee805101da0b4c03e86a9009210544d280051cca00ec011407d9f464024752913505f6159a024c2d30d5210544d28f35000b0b4c6594001805a00649ee82cd00023dac7d18f351eb61aa412382fb0fb5000616693dd0092000401d8e811cca39ec75282fb000a1eec03e40498092020673d827920ed0126166859f04421eb49ee801b059a4f7452180238b3e08843d687d72326008c80482fb056e1df489a84972229008e2cf82210f5a091c05d8e64803744f480282472159006600d802d27ba00640b080228033008c9a982f10092006404d833a8033008c9a98049004e0bc4076839f0032059419b82a1055a0202024c02326a60a44178810b024d009e17880a706020a440684023a7ba013c0118756803700b400d8049068a00b414e801b27b2009c303816d1f3e00b49ec8ebf08c23e740428103057a0cec17984791f4d009e00c88e927b2009c13c82650af502362d380ca80470d14303401b853a00b400d91fb051602340118275204a092c6ed40238eae47ec046828b1e92594c13b8e5480370a74016802300363afc00696531caa3e947d385a504ee3d2414781030c7611e47cf80a10591006e9a9801905220a4c1458283003639b4207804d054e540caec848513d6162ca7f827b0ada02dc29c819080470a740119353051602f413a80dda5f24522011c02d053a037406f80e1051e008c20840e18b8a413a06fc02d053a0374081863b01bd009626782e50686009430940dfa09e169413a858105c6008e82782791eaa183c52e802281bb040c1b492450b720a4c2d2828300360d3436080f1063e04c41b240c1aca639b2043c757001a021a05ed043049e376a053c2e5060252c4925809bac0a5a4c14f40999d7e0904768408d948e42ca043cfa71c56092c85a4085805a0cdc199847903ce3e9a016d0ed1efa04dc57a902f1efa00b4166814520c60b54167908b00e63bc2016caf5205e287401690eb1efa021c70293d10f5a464c042809901361c7c046409b95ea40bc0438f7d005a43ac70293d10f5a464c04285fb013207042bf856f0aee287404d80a71de201cc16c80fe814f43bc0538af5205e28941b240a788f2439c2bf83ed0afa11b44cc90e48137070457a902f005a43ac10b8f7d29de562407580dd0ae60edc86a409995ea40bc0438f7d005a43ac70293d10f5a464c04285fb012643a420f86d91de2026423f90ee8133) (ReplayFast.packedGroup 6 0xb42e3802127c223a4000899d11ca277c8054013802a42cc00d8019005a1654010862d00023c2c01f80131c524f84474914d04d2402a009c00500360004785801300390056002801b00460004785801d02da38a4009c595002a004c8054023803a006c0b68e290b2a008c8058011003d008e00e801b005a05b47148017003f0004785401d800a007400d80190b8e007c0e780aa803f171c03c8019227e00b4aec80210aa61a8c353914d0b4e4f7cb3b801f090a19c425081e7094e220a00fc02d27be4514b3b85a7003200842a9940500b20ad406a8ae70261007689f801b003200b42e3807904be4dbc0e780ab0d4e45349ef9677251d006e2e3807900360c6c126801d1b1201a489f401d8036007c18d800507220074101806c803b001400e83cd07ba38a200ec01b003e093402185c70c5a00748a6899d1291006e85980250036008a012c005227e11dc0398f0a803742cc7d285c7001212b40138025003605b47f3914d01ba0af41968327015619845274027879a05b47144025a0160014316807507f611040398e2900223c2a011cfa5222e007c859862d02da208c714401fa22e16b41c88fa5000a028c2e380cd00860024010862d049a063c4a38f0b07f628a200ec5c7001e006e2e1806b1f4a12b4859816d1fce318406e8165065a41dc78582d505e626e200bc0091f4a005c8a696c50009005e03785c701ba18b448b87af0ef2510c88b846d07ae44da00ac06f0b8e54dc1e683d7005a44dcb4796c5228a11948a6401380de171c06e80330c5a16bc0089537079a00b4b4796c5228a45341708465009244dc35180c30926048a008c06f0b8e0374019862d0645003eb339695003d00262ca801a800f1dac1f24005853a000e0078003001200a430f83350bba00ea001c00f0c76000c0028e6d051601b42d280a105c5001600780150156000cb328013004200148de8007160202bc73685f1065604941ab826e800f003c9ec801500420014008800723ca1812008c00f27b2000c01091bd2cca003400e8011271a1a1402d801680230084007800327b200342a985b7030257ec0308143008e004408e401d801e4f6421480030c7600848de9665001a187c0b18017271a039cb12804f09c215aa00bc42f02390056007801500320e440019665001a001473685f1004e0a2c14684fd04d90056001818d23f5000e0018019001e003430f80051cda019462c828b0166120404c4003802600840028003002a18149a38b0e802b000c3b7800f1912001c0629297098a0d941b383331436008c7364003801e02ac18d9665001a187c01080050c7639b4013828d016600946388015000600d42b2860480070c6c010800709824c8c516898f13721e840018a84802b297c58b8adf0152000c546400f8c3e00840028079057a0cb42428017001e39b455d801514be2c5c0548a8d0006019a00ac00501560c6c032806f002a295c3e98b0c802b02ac96e94ed264613c425680310679003e15e80170156187c242832d000a39b44f28abb005601b42f8839100021aa40078c590cfe4c4c1ab801503c9003e7368abb124e00742d3800e80570af400b80ab0c3e1214015816309c62502015c079057a0cb400b8e6d1576479c146861f090a001400e8201005606c42b580f3121d00ae04f85472ae603dc0bb802b08490076010800503ba00740548a8500a62a3200bc0051cda2aec01c4013800a005c009803d012a102c00c403d8042001473680ad1576007401cc6072c72019200eca5725ba297a009c3fb280600348478005005a1034455920107f6004a00bc3fb000a0cb40069403005a4804455908f081a004e7368c9109ae14a2004c0210aa600a414e861f01e20cd43a98009031a01b2004c33906c100160098d8d00123aa408180050722003475295d9002e02d41e48f271d42058c1c784851c9211ac74f8535281d005e0048ea9020600347528e6d157639942d7857b1d4e18b40028e550b4208341c8838100ea5b341fd91ff11561804434924708b6217c1a18e9f0c8a39ea009c0091d52005c03781030c5a001472a85a1072200f4736800d1d4a554419180512d363992004c0091b1a196c0818e55000a0e4423a848109a63a8472481651d0201b400983d71d2100260048ea108ea0012004c1630011005e72a806f0496261c00e8e8080270f041f74009800a12047244005800a3a840008e49001211e47544009801a395475280091caa000472482d5002639ea004cea71d1600047248039000a3a8400c884f0f5a1ed4230847323361e249f093132d663a7c7518d8d002e0fec20b83cf0f3e5c0474b8009069d004e0468e8a800b00047458e49000a169c07c93e11d4a363472a859500263a44045805727d63a040d58e7b05aa041c03840139caa3a2c724800527c2363407c8ea50b4e4c4c0f1801709063a7c08480131d0206ac73d82d500e201542338e651d46105c3de40139c9200147459313002e120c74f810903c60fec75380f91d4a39549f08d8d05b618c423380710f5a3a8c00480552336017c7328e972cce17b41f140059caa3aa474580131d3e00149ee846d1c9100167458ea5010201ec1668005102d01ee7528ea900fa01ea040cea900fa024403d40139d523a2c0098ea500fa020403dc07b00023922040c2cd01da205a009ce8b1d5200649ee940327b2)) (q (ReplayFast.packedGroup 5 0x1412003c00b001a003c2dc80071cda038c00c802110c20044240841c8023018c0f6815b01fd003e0038e6d00320e44132806c800f00641c88abb000e01b2005c0010a0a2aec303400784ca0012001d6530059000600b85c7053a187c24282bd0006001c008802104ea002c01680d900260a2c20e8001081e169ca02800f0b09004e14e8003001600b402680210c3e0a540db9503013a0364008800704ea004c0f8828d2d8a0002009c55304f5002e003801104ea171c14e861f090a000c01083910016004c9eb879d2ab25a6c14689910a7201b2005c5c7053a000c0058093051a0a2c00d80070086004430f8485065a18b40e0858b003a102430589ef0029007600b85c7053a0cb400180070042154c31694d900ea202c76887b70c6209ec05f804526a611dc3e7400b8036066c008800704ea005c2e3829d057a000c316841d0382161420494d900ea202c7e587b7052218c42c586e5060e0cec166800a8037001c00882750b8e0a7430f84850006008406383fb29b2202c3db8367059a27249e8949f003607844c888f101121b9408d8dda8037171c14e861f090a000c00395d90042093400d828b01b64d4a00dc9eb0dc9005e2e3829d0c3e121400195d90042012c085926f12aa0afa00ac38b167e13945864013808a57ec08a400f88ce40f2000c3910032001c00880210c5a00042078ed9208e410481d85ed080605c2004c4810059001e002800700123afc0108232800f171c00380091d7e01cc7b5862d1b6e1d5c0008391002600dc4a3800f00d9002600a80092d1e00b400b83fb003a36dc00d8076803b177c2244017804253bc00a4009802a0024b47802c801300747b58015000e0024316824507f65bcc403877907ba005a00ec01f003a00b200fd68f002900762e387571ed60054010801d07f653ba00ec5c71b6e18b4003812106e200241918f35128e003e0078f8a802b3e8400a847d0059005e2e380168037171caec862d041e3cd402084852d260a7414582f32962535a00bcf350bfa5b3200acfa12d8a001c0088009004218b47d38017005a03647cb801508ce3e7200bc47b1f4d005638385ed080611ec306801910e61de4a2196cd0ac63e2c79a86a707ae3e7a003c5c72bb2008400380151b6e550c1e683cf01b200047cf8ebf2d1e3e842338f9d09262f942b884ec802b080c003c0a30022171c03c95d9004203341bd8f8b01b201bc1e1938b1f3e05b498593e12d1e01747b580071f4e3e848e493470e0e1aa46098a8118420a94a3d40138722004401080b9071a0522008cfa50036007c00a8e290026007400d802d0b2a005c008900a802b004c00a90b30036) (q (ReplayFast.packedGroup 3 0x287431e96930016452c004802d09023c22005cabb05e60514103400980060004003800522923e8c0398f090a0a2874b498485004218b41c8840f01b200648a18179224a17b40b8914b0b4e501423391348007002400180048013001c004800500e61074006848101c500260038005001a01cc31d860f09f218e42088215005a023c002860f0c72001c3158a0d032a14e2003c0050012001c00080210aa6002c8a485051f4642c404988370b363c2416d800f00da01340ed80d6801f024c2a9804506e6036c017819b0269002e004826500fd002601080a5001600342dc8abb01c62184008841d01820022005c0011576) (ReplayFast.packedGroup 0 0x8180010006001c00280730a0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33945 : (runProg 6 (evenMask 217) (s33945,get4 s33945 0) p33945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h42 h76 h82 h84 h86 h88 h94 h96 h100 h104 h106 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33945 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R Z7368 u118 118),(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4600,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1931,Z5807,Z1931,Z1931⟩,⟨(R u22 Z2763 22),Z6828,(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R u76 Z172 76),Z3831,Z7623,(R u76 Z172 76)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z4903,(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨(R u42 Z2156 42),Z6110,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3015 u106 106),(R (R Z6975 u40 40) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u88 Z396 88),Z4174,Z7762,(R u88 Z396 88)⟩,⟨Z1369,(R (R Z5259 u84 84) u96 96),Z1369,Z1369⟩,⟨Z2356,Z6446,Z2356,Z2356⟩,⟨(R u127 Z3166 127),(R Z7143 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4424,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5561,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z6713,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3335,(R Z7252 u82 82),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3675,(R Z7397 u118 118),(R u65 Z26 65)⟩,⟨Z888,Z4676,Z888,Z888⟩,⟨(R Z1972 u104 104),Z5871,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z6863 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z244,Z3876,(R Z7658 u118 118),Z244⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5146 u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2235,Z6152,Z2235,Z2235⟩,⟨Z3068,(R (R Z7017 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z459,(R Z4222 u84 84),(R (R Z7798 u40 40) u104 104),Z459⟩,⟨Z1398,(R Z5279 u84 84),Z1398,Z1398⟩,⟨Z2382,(R (R Z6544 u40 40) u104 104),Z2382,Z2382⟩,⟨(R Z3224 u118 118),Z7167,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z695 u30 30),Z4468,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1765,(R Z5599 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2551 49),Z6742,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3454,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R (R Z7470 u40 40) u104 104),(R u1 Z44 1)⟩,⟨Z973,Z4720,Z973,Z973⟩,⟨Z2083,(R (R Z6004 u40 40) u104 104),Z2083,Z2083⟩,⟨(R u49 Z2920 49),(R Z6881 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4007 u96 96),Z7679,(R Z294 u86 86)⟩,⟨Z1274,Z5186,Z1274,Z1274⟩,⟨Z2259,(R Z6216 u82 82),Z2259,Z2259⟩,⟨Z3106,(R Z7047 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4326 u96 96),(R (R Z7826 u40 40) u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1471 u30 30),(R Z5310 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6604 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7190 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4512,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1822,(R (R Z5714 u96 96) u100 100),Z1822,Z1822⟩,⟨(R u113 Z2635 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3510,(R (R Z7290 u82 82) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,Z7575,(R u65 Z118 65)⟩,⟨Z1063,(R Z4782 u84 84),Z1063,Z1063⟩,⟨(R u42 Z2140 42),Z6066,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u42 Z2977 42),Z6920,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4124 u84 84),Z7744,(R u79 Z341 79)⟩,⟨Z1308,(R Z5232 u84 84),Z1308,Z1308⟩,⟨Z2331,(R Z6344 u118 118),Z2331,Z2331⟩,⟨Z3122,Z7102,Z3122,Z3122⟩⟩,⟨⟨(R u76 Z605 76),Z4370,Z7847,(R u76 Z605 76)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R Z5537 u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R Z2505 u104 104),(R (R (R Z6648 u40 40) u104 104) u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3273 63),(R Z7223 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4550 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1893,(R Z5760 u100 100),Z1893,Z1893⟩,⟨(R Z2695 u84 84),Z6790,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3572,Z7333,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R (R Z7380 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4610,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1941,Z5814,Z1941,Z1941⟩,⟨(R u22 Z2771 22),Z6843,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3858,Z7644,(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),(R Z5064 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6993,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4184,(R Z7766 u118 118),(R u1 Z415 1)⟩,⟨Z1376,(R (R Z5265 u84 84) u96 96),Z1376,Z1376⟩,⟨(R u42 Z2360 42),(R (R Z6466 u40 40) u104 104),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3198,(R (R Z7155 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z646 79),(R Z4432 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5573,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2539 113),Z6721,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3357,(R Z7256 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3683,(R Z7432 u118 118),(R u65 Z30 65)⟩,⟨Z926,Z4692,Z926,Z926⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5964 u82 82),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z2852 127),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u22 Z261 22),Z3881,(R Z7665 u118 118),(R u22 Z261 22)⟩,⟨Z1235,(R Z5153 u100 100),Z1235,Z1235⟩,⟨Z2240,Z6168,Z2240,Z2240⟩,⟨Z3086,(R (R Z7021 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z486 76),(R Z4234 u84 84),(R (R Z7802 u40 40) u104 104),(R u76 Z486 76)⟩,⟨Z1405,(R Z5283 u84 84),Z1405,Z1405⟩,⟨Z2389,Z6552,Z2389,Z2389⟩,⟨(R u63 Z3237 63),(R Z7172 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4476 u100 100),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1787,(R Z5608 u100 100),Z1787,Z1787⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6748 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3460,(R Z7278 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,Z7475,(R u65 Z65 65)⟩,⟨Z980,Z4732,Z980,Z980⟩,⟨(R u42 Z2089 42),(R Z6024 u118 118),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2943 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z298 u86 86),Z4016,(R Z7683 u118 118),(R Z298 u86 86)⟩,⟨Z1286,Z5192,Z1286,Z1286⟩,⟨(R u76 Z2287 76),Z6256,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3110,(R (R Z7051 u82 82) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z555 79),Z4336,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u79 Z555 79)⟩,⟨(R u94 Z1481 94),Z5429,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6628,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4520 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1832,(R Z5728 u96 96),Z1832,Z1832⟩,⟨Z2664,(R (R Z6772 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3528,Z7297,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,Z7601,(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),Z4821,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u42 Z2144 42),(R (R Z6075 u40 40) u104 104),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u42 Z2984 42),(R Z6930 u118 118),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z349,Z4138,(R (R Z7750 u40 40) u104 104),Z349⟩,⟨Z1318,(R (R Z5236 u84 84) u96 96),Z1318,Z1318⟩,⟨Z2343,Z6410,Z2343,Z2343⟩,⟨(R u63 Z3128 63),Z7113,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4380 u96 96),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5545 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),(R (R Z6652 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),(R Z7229 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4566 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1899,(R Z5777 u100 100),Z1899,Z1899⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z6811 u40 40) u104 104),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3585,Z7339,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z7387,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4628,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1946 u40 40),Z5834,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2814 63),(R (R Z6849 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3862,Z7648,(R u65 Z225 65)⟩,⟨(R u88 Z1161 88),(R Z5071 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2214,Z6138,Z2214,Z2214⟩,⟨(R u127 Z3049 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4202 u84 84),(R (R Z7776 u40 40) u104 104),(R u65 Z440 65)⟩,⟨Z1388,(R (R Z5269 u84 84) u100 100),Z1388,Z1388⟩,⟨Z2364,Z6474,Z2364,Z2364⟩,⟨(R Z3203 u30 30),Z7159,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z657 79),Z4448,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,Z5580,Z1712,Z1712⟩,⟨(R u49 Z2543 49),(R Z6729 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3394,(R Z7262 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3699,Z7450,(R u1 Z36 1)⟩,⟨Z941,Z4700,Z941,Z941⟩,⟨(R Z2002 u40 40),Z5984,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6871,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z269,Z3885,(R (R Z7670 u40 40) u104 104),Z269⟩,⟨Z1248,Z5159,Z1248,Z1248⟩,⟨(R u42 Z2244 42),(R Z6188 u82 82),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3094,Z7030,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z499 76),(R Z4242 u84 84),(R (R Z7818 u40 40) u104 104),(R u76 Z499 76)⟩,⟨(R Z1418 u12 12),(R Z5290 u84 84),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2396 u106 106),Z6566,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3248 127),(R Z7178 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4490,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1809,Z5640,Z1809,Z1809⟩,⟨(R u49 Z2610 49),(R Z6754 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,(R Z7282 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3758,Z7482,(R Z87 u82 82)⟩,⟨Z990,Z4759,Z990,Z990⟩,⟨(R Z2130 u106 106),(R Z6036 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2953 113),(R Z6908 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4032,(R Z7687 u118 118),(R u15 Z308 15)⟩,⟨Z1291,(R Z5218 u84 84),Z1291,Z1291⟩,⟨Z2312,Z6292,Z2312,Z2312⟩,⟨Z3114,(R (R Z7061 u40 40) u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z594 76),Z4352,(R Z7835 u118 118),(R u76 Z594 76)⟩,⟨Z1492,(R Z5464 u100 100),Z1492,Z1492⟩,⟨Z2477,(R (R Z6635 u40 40) u104 104),Z2477,Z2477⟩,⟨(R u63 Z3265 63),(R (R Z7200 u82 82) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4534 u96 96),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1843 u40 40),(R Z5750 u96 96),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2669,(R Z6777 u118 118),Z2669,Z2669⟩,⟨Z3539,(R Z7305 u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z157,Z3810,(R (R Z7613 u40 40) u104 104),Z157⟩,⟨Z1075,Z4834,Z1075,Z1075⟩,⟨(R u42 Z2148 42),Z6082,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z2998,Z6938,Z2998,Z2998⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4148 u96 96),Z7754,(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 Z1326 94),(R Z5244 u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2348,(R (R Z6422 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u127 Z3151 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z613 76),Z4400,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5549 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6670,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u96 96),(R Z7234 u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4574 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1918,(R Z5783 u100 100),Z1918,Z1918⟩,⟨(R u49 Z2719 49),Z6815,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3593,Z7353,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,Z7392,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4636,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1957,Z5865,Z1957,Z1957⟩,⟨(R u127 Z2834 127),(R Z6854 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R (R Z7653 u40 40) u104 104),(R u65 Z233 65)⟩,⟨Z1181,(R Z5116 u96 96),Z1181,Z1181⟩,⟨Z2223,(R (R Z6144 u40 40) u104 104),Z2223,Z2223⟩,⟨(R u127 Z3057 127),Z7010,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4212 u84 84) u96 96),(R (R Z7781 u40 40) u104 104),(R u65 Z449 65)⟩,⟨Z1393,(R (R Z5274 u84 84) u100 100),Z1393,Z1393⟩,⟨Z2368,Z6492,Z2368,Z2368⟩,⟨Z3215,Z7163,Z3215,Z3215⟩⟩,⟨⟨Z669,Z4456,Z669,Z669⟩,⟨(R (R Z1760 u100 100) u106 106),Z5586,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2547 49),Z6735,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R Z7267 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R Z7459 u118 118),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),Z4710,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2025 u104 104),Z5996,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u88 Z2892 88),(R Z6876 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z284,Z3990,Z7674,Z284⟩,⟨Z1260,Z5163,Z1260,Z1260⟩,⟨Z2250,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2250,Z2250⟩,⟨Z3099,(R Z7040 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z525 15),(R Z4252 u84 84),(R (R Z7822 u40 40) u104 104),(R u15 Z525 15)⟩,⟨(R u76 Z1436 76),(R Z5305 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2400 u106 106),(R (R Z6576 u40 40) u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3252 127),(R Z7183 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4500,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1815 u100 100),(R Z5663 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2624 113),(R Z6758 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R Z7286 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R (R Z7571 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u22 Z1025 22),(R (R Z4774 u84 84) u100 100),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2135,Z6054,Z2135,Z2135⟩,⟨Z2961,(R Z6912 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),Z4044,Z7738,(R u79 Z331 79)⟩,⟨Z1298,(R Z5226 u84 84),Z1298,Z1298⟩,⟨Z2327,(R (R Z6322 u40 40) u104 104),Z2327,Z2327⟩,⟨Z3118,(R (R Z7075 u40 40) u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u76 Z601 76),Z4360,(R Z7840 u118 118),(R u76 Z601 76)⟩,⟨(R u94 Z1533 94),Z5512,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2501 u104 104),(R (R Z6643 u40 40) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3269 63),(R Z7219 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4540 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1875,(R Z5756 u100 100),Z1875,Z1875⟩,⟨Z2673,Z6784,Z2673,Z2673⟩,⟨Z3555,Z7326,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z164,Z3826,(R (R Z7617 u40 40) u104 104),Z164⟩,⟨(R u22 Z1095 22),(R Z4857 u96 96),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u42 Z2152 42),Z6098,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3009,Z6943,Z3009,Z3009⟩⟩,⟨⟨(R u88 Z385 88),Z4160,Z7758,(R u88 Z385 88)⟩,⟨Z1341,(R (R Z5248 u84 84) u100 100),Z1341,Z1341⟩,⟨Z2352,Z6432,Z2352,Z2352⟩,⟨(R u127 Z3162 127),Z7134,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z617 76),Z4406,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5554,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2531 113),Z6688,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z7248 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z762 15),(R Z4584 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,(R Z5787 u100 100),Z1923,Z1923⟩,⟨(R u113 Z2744 113),Z6824,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3615,(R Z7360 u118 118),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R (R Z7370 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z4604,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1932,Z5810,Z1932,Z1932⟩,⟨Z2767,Z6839,Z2767,Z2767⟩⟩,⟨⟨(R u76 Z178 76),Z3832,Z7624,(R u76 Z178 76)⟩,⟨Z1129,(R Z5060 u84 84),Z1129,Z1129⟩,⟨(R u42 Z2157 42),Z6118,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R Z3016 u106 106),Z6977,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z401 u104 104),Z4176,Z7763,(R Z401 u104 104)⟩,⟨Z1370,(R (R Z5260 u84 84) u96 96),Z1370,Z1370⟩,⟨Z2357,Z6448,Z2357,Z2357⟩,⟨Z3175,(R (R Z7145 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z632 15),(R Z4426 u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5562,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6714 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3341,(R Z7253 u82 82),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,Z7424,(R u65 Z27 65)⟩,⟨Z917,Z4680,Z917,Z917⟩,⟨(R (R Z1973 u104 104) u118 118),Z5958,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z2847 127),(R (R Z6864 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z247,Z3878,Z7659,Z247⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5148 u100 100),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2236,Z6154,Z2236,Z2236⟩,⟨Z3071,(R (R Z7018 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u42 Z469 42),(R Z4224 u84 84),(R (R Z7799 u40 40) u104 104),(R u42 Z469 42)⟩,⟨Z1399,(R Z5280 u84 84),Z1399,Z1399⟩,⟨Z2383,Z6546,Z2383,Z2383⟩,⟨(R u63 Z3232 63),Z7169,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4470 u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1770,(R Z5600 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2569 113),Z6743,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3455,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R (R Z7471 u40 40) u104 104),(R u1 Z45 1)⟩,⟨Z974,Z4724,Z974,Z974⟩,⟨(R u42 Z2084 42),Z6006,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u49 Z2921 49),Z6882,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z295,(R Z4008 u96 96),(R Z7680 u118 118),Z295⟩,⟨Z1282,Z5188,Z1282,Z1282⟩,⟨Z2274,(R Z6220 u82 82),Z2274,Z2274⟩,⟨Z3107,(R Z7048 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4328 u96 96),(R (R Z7827 u40 40) u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 Z1478 94),(R Z5311 u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6612,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7192 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z719,(R (R Z4514 u96 96) u100 100),Z719,Z719⟩,⟨Z1826,(R (R Z5715 u96 96) u100 100),Z1826,Z1826⟩,⟨(R u113 Z2636 113),(R Z6763 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3512,(R Z7291 u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,(R (R Z7590 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1064,(R Z4815 u96 96),Z1064,Z1064⟩,⟨(R u42 Z2141 42),Z6070,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2978,Z6923,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z343 79),Z4130,(R Z7746 u118 118),(R u79 Z343 79)⟩,⟨(R Z1314 u30 30),(R Z5233 u84 84),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2338,Z6346,Z2338,Z2338⟩,⟨Z3123,Z7108,Z3123,Z3123⟩⟩,⟨⟨(R u76 Z606 76),Z4372,(R Z7848 u118 118),(R u76 Z606 76)⟩,⟨(R (R u94 Z1549 94) u96 96),(R Z5538 u96 96),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u49 Z2509 49),(R (R Z6649 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R Z7224 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4552 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1894,(R Z5765 u100 100),Z1894,Z1894⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6791 u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3574,Z7334,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R (R (R Z7381 u40 40) u104 104) u118 118),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),Z4612,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1942,Z5816,Z1942,Z1942⟩,⟨(R u22 Z2773 22),Z6845,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3859,(R (R Z7645 u40 40) u104 104),(R u1 Z201 1)⟩,⟨(R u88 Z1156 88),(R Z5068 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2191,Z6132,Z2191,Z2191⟩,⟨(R u63 Z3025 63),(R (R Z6994 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4186,Z7767,(R u1 Z426 1)⟩,⟨Z1381,(R (R Z5266 u84 84) u96 96),Z1381,Z1381⟩,⟨(R u42 Z2361 42),(R (R Z6467 u40 40) u104 104),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R Z3200 u30 30),(R (R (R Z7156 u40 40) u104 104) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z647 79),Z4436,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5575,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),Z6722,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,Z7433,(R u65 Z31 65)⟩,⟨Z938,Z4694,Z938,Z938⟩,⟨Z1977,Z5968,Z1977,Z1977⟩,⟨Z2855,(R (R Z6868 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨Z262,Z3882,(R (R Z7667 u40 40) u104 104),Z262⟩,⟨Z1236,(R Z5154 u100 100),Z1236,Z1236⟩,⟨Z2241,(R Z6176 u82 82),Z2241,Z2241⟩,⟨Z3087,Z7023,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z488 76),(R Z4236 u84 84),Z7804,(R u76 Z488 76)⟩,⟨Z1407,(R Z5284 u84 84),Z1407,Z1407⟩,⟨Z2390,Z6556,Z2390,Z2390⟩,⟨(R u63 Z3238 63),(R Z7173 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z704,Z4480,Z704,Z704⟩,⟨Z1788,(R Z5613 u100 100),Z1788,Z1788⟩,⟨Z2594,(R Z6749 u82 82),Z2594,Z2594⟩,⟨Z3467,(R Z7279 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,Z7478,(R u65 Z66 65)⟩,⟨Z984,(R Z4751 u84 84),Z984,Z984⟩,⟨Z2109,Z6026,Z2109,Z2109⟩,⟨(R u113 Z2946 113),(R Z6901 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z299 u86 86),Z4020,Z7684,(R Z299 u86 86)⟩,⟨Z1287,(R (R Z5211 u84 84) u96 96),Z1287,Z1287⟩,⟨(R (R Z2289 u100 100) u106 106),(R (R Z6266 u40 40) u104 104),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3111,(R Z7052 u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z556 79),Z4340,(R (R Z7831 u40 40) u104 104),(R u79 Z556 79)⟩,⟨(R u94 Z1482 94),(R Z5432 u96 96),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2454,(R (R Z6630 u40 40) u104 104),Z2454,Z2454⟩,⟨(R u127 Z3261 127),(R Z7196 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4522 u96 96),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1833,(R Z5730 u96 96),Z1833,Z1833⟩,⟨Z2665,Z6774,Z2665,Z2665⟩,⟨Z3534,(R (R Z7300 u40 40) u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,Z7602,(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),Z4822,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u42 Z2145 42),(R (R Z6076 u40 40) u104 104),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2987,Z6934,Z2987,Z2987⟩⟩,⟨⟨Z353,Z4140,(R (R Z7751 u40 40) u104 104),Z353⟩,⟨(R u94 Z1320 94),(R (R Z5237 u84 84) u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2344,Z6412,Z2344,Z2344⟩,⟨(R u63 Z3137 63),Z7114,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4384 u100 100),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5546 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),Z6656,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4568 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1901,(R Z5779 u100 100),Z1901,Z1901⟩,⟨Z2700,Z6812,Z2700,Z2700⟩,⟨Z3587,Z7340,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7388,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4630,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1948 u40 40),Z5837,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2815 63),Z6850,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3863,Z7649,(R u65 Z226 65)⟩,⟨(R u88 Z1162 88),(R Z5072 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2217,Z6140,Z2217,Z2217⟩,⟨(R u127 Z3050 127),Z7006,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4204 u84 84),(R (R Z7777 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1389,(R (R Z5271 u84 84) u100 100),Z1389,Z1389⟩,⟨(R u42 Z2365 42),Z6476,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3209,Z7160,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z658 79),Z4450,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u42 Z1723 42),Z5582,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2544 49),Z6730,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,(R (R Z7263 u82 82) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3704,(R Z7451 u118 118),(R u1 Z37 1)⟩,⟨Z960,Z4704,Z960,Z960⟩,⟨Z2015,Z5990,Z2015,Z2015⟩,⟨(R (R Z2883 u24 24) u40 40),Z6873,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z275,Z3980,(R (R (R Z7671 u40 40) u104 104) u118 118),Z275⟩,⟨Z1256,Z5160,Z1256,Z1256⟩,⟨(R u42 Z2245 42),(R Z6194 u82 82),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3095,(R Z7032 u118 118),Z3095,Z3095⟩⟩,⟨⟨(R Z510 u106 106),(R Z4244 u84 84),(R (R Z7819 u40 40) u104 104),(R Z510 u106 106)⟩,⟨(R u76 Z1423 76),(R Z5299 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2397 u106 106),Z6568,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3249 127),(R Z7179 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,Z4492,Z708,Z708⟩,⟨(R Z1812 u100 100),Z5648,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6755 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,(R Z7283 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z7485,Z88⟩,⟨(R Z995 u24 24),(R Z4770 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2131 u106 106),Z6042,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2955 113),(R Z6909 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4034,Z7733,(R u15 Z309 15)⟩,⟨Z1292,(R Z5222 u84 84),Z1292,Z1292⟩,⟨Z2318,Z6304,Z2318,Z2318⟩,⟨Z3115,Z7062,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z595 76),Z4354,Z7836,(R u76 Z595 76)⟩,⟨Z1493,(R Z5469 u100 100),Z1493,Z1493⟩,⟨(R Z2478 u40 40),(R (R Z6636 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3266 63),(R Z7215 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4536 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1844 u40 40),(R Z5752 u96 96),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2670,Z6778,Z2670,Z2670⟩,⟨Z3540,Z7306,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z160,Z3811,(R (R Z7614 u40 40) u104 104),Z160⟩,⟨(R u22 Z1082 22),(R Z4838 u96 96),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u42 Z2149 42),Z6084,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3002,(R (R Z6939 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4150 u100 100),Z7755,(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 Z1327 94),(R Z5245 u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u42 Z2349 42),(R (R Z6423 u40 40) u104 104),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3152 127),Z7131,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z614 76),Z4401,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5550 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6672,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,(R Z7235 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z758,(R Z4576 u100 100),Z758,Z758⟩,⟨Z1919,(R Z5784 u100 100),Z1919,Z1919⟩,⟨(R u113 Z2738 113),Z6817,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3594,(R (R Z7355 u40 40) u104 104),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R Z7393 u118 118),(R u65 Z23 65)⟩,⟨(R u22 Z875 22),Z4640,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1959,Z5866,Z1959,Z1959⟩,⟨(R u127 Z2837 127),Z6855,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3873,Z7654,(R u65 Z237 65)⟩,⟨(R u88 Z1218 88),(R Z5117 u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2224,Z6146,Z2224,Z2224⟩,⟨(R u127 Z3061 127),Z7012,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4214 u84 84) u100 100),Z7788,(R u65 Z450 65)⟩,⟨Z1394,(R (R Z5275 u84 84) u100 100),Z1394,Z1394⟩,⟨Z2376,Z6536,Z2376,Z2376⟩,⟨(R u94 Z3216 94),Z7164,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z671,Z4460,Z671,Z671⟩,⟨(R Z1761 u100 100),(R Z5587 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2548 49),Z6736,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,(R (R Z7270 u82 82) u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R (R Z7461 u40 40) u104 104),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),Z4712,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2027 u104 104),Z6000,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u88 Z2903 88),Z6877,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z286,Z3992,Z7675,Z286⟩,⟨Z1262,Z5164,Z1262,Z1262⟩,⟨(R u42 Z2253 42),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3100,(R Z7041 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z531 15),Z4316,(R (R Z7823 u40 40) u104 104),(R u15 Z531 15)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5307 u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6580,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7184 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4504,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1817,(R Z5669 u100 100),Z1817,Z1817⟩,⟨(R u113 Z2632 113),(R Z6759 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,(R Z7287 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,Z7572,(R u65 Z115 65)⟩,⟨(R u22 Z1031 22),(R Z4775 u84 84),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u42 Z2137 42),Z6056,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z2965,(R Z6914 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),Z4046,(R Z7739 u118 118),(R u79 Z334 79)⟩,⟨Z1302,(R Z5229 u84 84),Z1302,Z1302⟩,⟨Z2328,Z6332,Z2328,Z2328⟩,⟨Z3119,Z7095,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z602 76),Z4364,Z7841,(R u76 Z602 76)⟩,⟨(R u94 Z1536 94),Z5519,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2502 u104 104),(R (R Z6644 u40 40) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3270 63),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4542 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1885,(R Z5757 u100 100),Z1885,Z1885⟩,⟨Z2678,(R (R Z6786 u40 40) u104 104),Z2678,Z2678⟩,⟨Z3559,Z7327,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3827,Z7618,(R Z165 u12 12)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),(R Z4858 u96 96),(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨(R u42 Z2153 42),Z6100,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R Z3012 u106 106),(R (R Z6964 u40 40) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z390,Z4168,Z7759,Z390⟩,⟨Z1343,(R Z5254 u84 84),Z1343,Z1343⟩,⟨(R u42 Z2353 42),Z6434,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3163 127),(R Z7135 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,Z4408,Z618,Z618⟩,⟨(R Z1629 u30 30),Z5555,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2532 113),(R Z6694 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,(R Z7249 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z766 15),(R Z4588 u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1924,(R Z5788 u100 100),Z1924,Z1924⟩,⟨(R u113 Z2745 113),Z6825,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3616,Z7361,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R (R Z7378 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),Z4606,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1933,Z5812,Z1933,Z1933⟩,⟨(R u22 Z2768 22),(R (R Z6841 u40 40) u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3847,Z7626,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1150 u24 24),(R (R Z5062 u84 84) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u42 Z2159 42),Z6120,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R Z3017 u106 106),Z6979,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z406,Z4178,(R Z7764 u118 118),Z406⟩,⟨Z1371,(R (R Z5263 u84 84) u96 96),Z1371,Z1371⟩,⟨Z2358,Z6454,Z2358,Z2358⟩,⟨Z3177,(R (R Z7152 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),(R Z4428 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5564,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),Z6715,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,(R Z7254 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3680,(R (R Z7427 u40 40) u104 104),(R u65 Z28 65)⟩,⟨Z922,Z4684,Z922,Z922⟩,⟨(R (R Z1974 u104 104) u118 118),Z5960,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z2849 127),(R (R Z6865 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u22 Z250 22),Z3879,(R (R Z7660 u40 40) u104 104),(R u22 Z250 22)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5151 u100 100),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2237,(R Z6162 u118 118),Z2237,Z2237⟩,⟨Z3080,(R (R Z7019 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u42 Z478 42),(R Z4230 u84 84),(R (R Z7800 u40 40) u104 104),(R u42 Z478 42)⟩,⟨Z1401,(R Z5281 u84 84),Z1401,Z1401⟩,⟨Z2384,Z6548,Z2384,Z2384⟩,⟨(R u63 Z3233 63),(R Z7170 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4472 u96 96),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1782,(R Z5604 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2570 113),(R Z6746 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3456,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R (R (R Z7472 u40 40) u104 104) u118 118),(R u65 Z62 65)⟩,⟨Z978,Z4726,Z978,Z978⟩,⟨(R u42 Z2086 42),Z6008,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u49 Z2932 49),(R Z6883 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4010 u100 100),Z7681,(R Z296 u86 86)⟩,⟨Z1283,Z5189,Z1283,Z1283⟩,⟨(R u76 Z2275 76),(R (R Z6228 u82 82) u118 118),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3108,(R Z7049 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z550 79),(R Z4332 u100 100),(R (R (R Z7828 u40 40) u104 104) u118 118),(R u79 Z550 79)⟩,⟨(R u94 Z1479 94),(R Z5312 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6624 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7193 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4516 u96 96) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1827,(R Z5721 u96 96),Z1827,Z1827⟩,⟨Z2645,Z6764,Z2645,Z2645⟩,⟨Z3514,(R (R Z7292 u82 82) u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R Z7595 u118 118),(R u65 Z127 65)⟩,⟨Z1065,Z4817,Z1065,Z1065⟩,⟨(R u42 Z2142 42),Z6072,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u42 Z2979 42),(R (R Z6925 u40 40) u104 104),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u79 Z344 79),Z4132,(R (R Z7748 u40 40) u104 104),(R u79 Z344 79)⟩,⟨(R u94 Z1315 94),(R Z5234 u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2341,Z6348,Z2341,Z2341⟩,⟨Z3124,(R (R Z7111 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z607 76),Z4376,Z7850,(R u76 Z607 76)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R Z5540 u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u49 Z2514 49),(R (R Z6650 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),(R (R Z7225 u82 82) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4556 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1896,(R Z5774 u100 100),Z1896,Z1896⟩,⟨(R (R Z2697 u84 84) u100 100),Z6792,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3575,(R (R Z7336 u40 40) u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3642,(R (R Z7382 u40 40) u104 104),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4616,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1943,Z5828,Z1943,Z1943⟩,⟨Z2774,(R Z6846 u118 118),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z213 1),Z3860,Z7646,(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),(R Z5069 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2203,Z6134,Z2203,Z2203⟩,⟨(R u63 Z3037 63),Z6997,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4188,(R Z7768 u118 118),(R u65 Z434 65)⟩,⟨Z1382,(R (R Z5267 u84 84) u96 96),Z1382,Z1382⟩,⟨Z2362,(R (R Z6468 u40 40) u104 104),Z2362,Z2362⟩,⟨(R Z3201 u30 30),(R (R Z7157 u40 40) u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z648 79),Z4438,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5577,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,(R (R Z6724 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3380,(R Z7260 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,Z7444,(R u65 Z32 65)⟩,⟨Z939,Z4696,Z939,Z939⟩,⟨Z1989,Z5980,Z1989,Z1989⟩,⟨Z2859,Z6869,Z2859,Z2859⟩⟩,⟨⟨(R u22 Z263 22),Z3883,(R (R Z7668 u40 40) u104 104),(R u22 Z263 22)⟩,⟨Z1238,(R Z5155 u100 100),Z1238,Z1238⟩,⟨Z2242,(R Z6184 u82 82),Z2242,Z2242⟩,⟨Z3091,Z7027,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z496 76),(R Z4238 u84 84),Z7811,(R u76 Z496 76)⟩,⟨Z1409,(R Z5287 u84 84),Z1409,Z1409⟩,⟨Z2394,(R Z6562 u118 118),Z2394,Z2394⟩,⟨(R u63 Z3241 63),(R Z7175 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u94 Z705 94),Z4482,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1789,(R Z5615 u100 100),Z1789,Z1789⟩,⟨(R u49 Z2597 49),(R Z6751 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,(R Z7280 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,Z7479,(R u65 Z68 65)⟩,⟨Z985,(R Z4757 u96 96),Z985,Z985⟩,⟨Z2121,Z6028,Z2121,Z2121⟩,⟨(R u113 Z2947 113),(R Z6905 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,Z4026,(R Z7685 u118 118),Z300⟩,⟨Z1288,(R (R Z5212 u84 84) u100 100),Z1288,Z1288⟩,⟨Z2295,(R (R Z6267 u40 40) u104 104),Z2295,Z2295⟩,⟨Z3112,Z7053,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z557 79),Z4348,(R (R (R Z7832 u40 40) u104 104) u118 118),(R u79 Z557 79)⟩,⟨(R u94 Z1483 94),(R Z5460 u96 96),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2475 u40 40),(R (R Z6631 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3263 127),(R Z7197 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4524 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1834,(R Z5748 u96 96),Z1834,Z1834⟩,⟨Z2666,Z6775,Z2666,Z2666⟩,⟨Z3536,Z7303,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z139,Z3799,(R Z7603 u118 118),Z139⟩,⟨(R Z1072 u86 86),Z4824,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u42 Z2146 42),Z6078,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z2992,Z6936,Z2992,Z2992⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4144,(R (R (R Z7752 u40 40) u104 104) u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨(R u94 Z1321 94),(R Z5238 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2345,Z6416,Z2345,Z2345⟩,⟨(R u63 Z3139 63),Z7115,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u76 Z611 76),Z4390,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5547 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z6660,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),(R Z7232 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4570 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1905,(R Z5780 u100 100),Z1905,Z1905⟩,⟨(R u49 Z2706 49),Z6813,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R Z7341 u118 118),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,Z7389,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4632,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1950 u40 40),Z5858,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2820 63),Z6851,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R Z7650 u118 118),(R u65 Z227 65)⟩,⟨(R u88 Z1165 88),(R Z5092 u100 100),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2218,(R (R Z6142 u40 40) u104 104),Z2218,Z2218⟩,⟨(R u127 Z3051 127),(R Z7007 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4208 u84 84),(R (R Z7779 u40 40) u104 104),(R u65 Z446 65)⟩,⟨Z1390,(R (R Z5272 u84 84) u100 100),Z1390,Z1390⟩,⟨(R u42 Z2366 42),Z6480,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u94 Z3210 94),(R Z7161 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4452,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1735,Z5583,Z1735,Z1735⟩,⟨(R u49 Z2545 49),(R Z6731 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3397,(R Z7264 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R (R Z7454 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),Z4706,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2016,Z5991,Z2016,Z2016⟩,⟨(R (R Z2884 u24 24) u40 40),Z6874,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z277,(R Z3982 u84 84),(R (R Z7672 u40 40) u104 104),Z277⟩,⟨Z1257,Z5161,Z1257,Z1257⟩,⟨Z2247,(R Z6196 u82 82),Z2247,Z2247⟩,⟨Z3096,(R Z7034 u118 118),Z3096,Z3096⟩⟩,⟨⟨Z512,(R Z4246 u84 84),(R (R Z7820 u40 40) u104 104),Z512⟩,⟨Z1424,(R Z5301 u84 84),Z1424,Z1424⟩,⟨Z2398,(R (R Z6574 u40 40) u104 104),Z2398,Z2398⟩,⟨(R u127 Z3250 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4496,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1813 u100 100),(R Z5659 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2622 113),(R Z6756 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,(R Z7284 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R Z7486 u118 118),(R u1 Z91 1)⟩,⟨(R Z996 u24 24),(R Z4771 u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z2133 u106 106),Z6044,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2956 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4036,(R (R Z7734 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1296,(R (R Z5224 u84 84) u96 96),Z1296,Z1296⟩,⟨Z2319,Z6310,Z2319,Z2319⟩,⟨Z3116,(R Z7066 u118 118),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z599 76),Z4356,(R Z7838 u118 118),(R u76 Z599 76)⟩,⟨Z1499,Z5504,Z1499,Z1499⟩,⟨(R Z2479 u40 40),(R (R Z6639 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3267 63),(R Z7217 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4538 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R Z5753 u100 100),Z1871,Z1871⟩,⟨Z2671,Z6781,Z2671,Z2671⟩,⟨Z3542,Z7320,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3813,(R (R Z7615 u40 40) u104 104),(R Z162 u12 12)⟩,⟨(R u22 Z1083 22),(R Z4854 u96 96),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u42 Z2150 42),Z6086,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3004,Z6940,Z3004,Z3004⟩⟩,⟨⟨Z380,(R Z4152 u100 100),Z7756,Z380⟩,⟨(R u94 Z1333 94),(R Z5246 u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2350,(R (R Z6424 u40 40) u104 104),Z2350,Z2350⟩,⟨(R u127 Z3153 127),Z7132,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z615 76),Z4402,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5551,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),(R Z6684 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R (R Z7236 u82 82) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),(R Z4580 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1920,(R Z5785 u100 100),Z1920,Z1920⟩,⟨(R u113 Z2739 113),(R (R Z6822 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3613,Z7356,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,Z7394,(R u65 Z24 65)⟩,⟨(R u22 Z876 22),Z4644,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z1968,Z5868,Z1968,Z1968⟩,⟨(R u127 Z2840 127),(R (R Z6856 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3874,Z7655,(R u65 Z238 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z5125,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2229,Z6148,Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R Z7014 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4216 u84 84) u100 100),(R Z7794 u118 118),(R u65 Z452 65)⟩,⟨Z1395,(R (R Z5276 u84 84) u100 100),Z1395,Z1395⟩,⟨Z2377,Z6540,Z2377,Z2377⟩,⟨(R u94 Z3219 94),(R Z7165 u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z693,Z4462,Z693,Z693⟩,⟨(R (R Z1762 u100 100) u106 106),Z5594,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2549 49),Z6738,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3451,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R (R Z7468 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z969,Z4716,Z969,Z969⟩,⟨(R Z2028 u104 104),(R (R Z6002 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6878,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z288,Z4000,(R Z7676 u118 118),Z288⟩,⟨Z1265,Z5183,Z1265,Z1265⟩,⟨(R u42 Z2254 42),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3101,(R Z7043 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4320,(R (R Z7824 u40 40) u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1447,(R Z5308 u84 84),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6600,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z715,Z4506,Z715,Z715⟩,⟨Z1820,Z5683,Z1820,Z1820⟩,⟨(R u113 Z2633 113),(R Z6760 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3505,(R (R Z7288 u82 82) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,Z7573,(R u65 Z116 65)⟩,⟨(R u22 Z1032 22),(R Z4779 u84 84),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u42 Z2138 42),Z6062,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2966,(R (R Z6915 u82 82) u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z335 79),Z4048,(R (R Z7741 u40 40) u104 104),(R u79 Z335 79)⟩,⟨Z1303,(R Z5230 u84 84),Z1303,Z1303⟩,⟨Z2329,Z6334,Z2329,Z2329⟩,⟨Z3120,Z7097,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z603 76),Z4366,(R Z7842 u118 118),(R u76 Z603 76)⟩,⟨(R u94 Z1545 94),(R (R Z5532 u96 96) u100 100),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2503,(R (R (R Z6646 u40 40) u104 104) u118 118),Z2503,Z2503⟩,⟨(R u63 Z3271 63),(R Z7221 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4544 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1887,(R Z5758 u100 100),Z1887,Z1887⟩,⟨Z2684,Z6788,Z2684,Z2684⟩,⟨Z3561,Z7328,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3829,Z7619,(R Z166 u12 12)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R Z4859 u100 100),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨(R u42 Z2154 42),(R Z6104 u82 82),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3013,Z6972,Z3013,Z3013⟩⟩,⟨⟨(R u88 Z391 88),Z4170,Z7760,(R u88 Z391 88)⟩,⟨Z1364,(R Z5256 u84 84),Z1364,Z1364⟩,⟨(R u42 Z2354 42),Z6436,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3164 127),Z7136,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4420,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5557,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2533 113),(R Z6703 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z767 15),Z4590,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1929,Z5803,Z1929,Z1929⟩,⟨(R Z2750 u118 118),Z6826,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3617,(R (R Z7363 u40 40) u104 104),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R (R Z7379 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4608,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1934,Z5813,Z1934,Z1934⟩,⟨(R u22 Z2769 22),Z6842,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z194,Z3854,Z7627,Z194⟩,⟨(R Z1153 u24 24),(R (R Z5063 u84 84) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2162 42),Z6124,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3018,(R Z6980 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),Z4180,Z7765,(R u1 Z414 1)⟩,⟨Z1375,(R (R Z5264 u84 84) u96 96),Z1375,Z1375⟩,⟨(R u42 Z2359 42),Z6456,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3194,(R (R Z7153 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),(R Z4430 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5572,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z6716,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3352,(R (R Z7255 u82 82) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3682,Z7431,(R u65 Z29 65)⟩,⟨Z925,Z4688,Z925,Z925⟩,⟨(R Z1975 u118 118),(R Z5962 u82 82),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 Z2850 127),(R (R Z6866 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u22 Z259 22),Z3880,Z7663,(R u22 Z259 22)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5152 u100 100),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2238,Z6166,Z2238,Z2238⟩,⟨Z3085,(R (R (R Z7020 u40 40) u104 104) u118 118),Z3085,Z3085⟩⟩,⟨⟨(R Z480 u12 12),(R Z4232 u84 84),(R (R (R Z7801 u40 40) u104 104) u118 118),(R Z480 u12 12)⟩,⟨Z1403,(R Z5282 u84 84),Z1403,Z1403⟩,⟨Z2388,Z6551,Z2388,Z2388⟩,⟨(R u63 Z3234 63),Z7171,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,(R Z4474 u100 100),Z702,Z702⟩,⟨Z1786,(R Z5606 u96 96),Z1786,Z1786⟩,⟨(R u113 Z2575 113),Z6747,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,(R (R Z7473 u40 40) u104 104),(R u65 Z63 65)⟩,⟨Z979,Z4728,Z979,Z979⟩,⟨(R u42 Z2087 42),Z6011,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u113 Z2940 113),(R Z6884 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4012 u100 100),Z7682,(R Z297 u86 86)⟩,⟨Z1285,Z5190,Z1285,Z1285⟩,⟨(R u76 Z2278 76),(R Z6232 u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3109,(R Z7050 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z551 79),Z4334,(R (R Z7829 u40 40) u104 104),(R u79 Z551 79)⟩,⟨(R u94 Z1480 94),Z5422,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6626,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R Z7194 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4518 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1828,(R Z5723 u96 96),Z1828,Z1828⟩,⟨Z2647,Z6767,Z2647,Z2647⟩,⟨Z3515,Z7295,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,Z7596,(R u65 Z128 65)⟩,⟨Z1069,Z4820,Z1069,Z1069⟩,⟨(R u42 Z2143 42),(R (R Z6074 u40 40) u104 104),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u42 Z2981 42),Z6929,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u79 Z346 79),Z4134,(R (R Z7749 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1317,(R Z5235 u84 84),Z1317,Z1317⟩,⟨Z2342,Z6404,Z2342,Z2342⟩,⟨(R u63 Z3127 63),Z7112,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4378 u96 96),(R Z7851 u118 118),(R u76 Z608 76)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R Z5542 u100 100),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u49 Z2515 49),(R (R Z6651 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R Z7228 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4560 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,(R Z5775 u100 100),Z1897,Z1897⟩,⟨(R (R Z2698 u84 84) u100 100),Z6809,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3581,Z7338,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,Z7383,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4620,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1944,Z5833,Z1944,Z1944⟩,⟨Z2806,Z6847,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z221 65),Z3861,Z7647,(R u65 Z221 65)⟩,⟨(R u88 Z1159 88),(R Z5070 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2212,Z6136,Z2212,Z2212⟩,⟨(R u127 Z3045 127),(R Z6999 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4196 u84 84),(R (R Z7769 u40 40) u104 104),(R u65 Z437 65)⟩,⟨Z1383,(R (R Z5268 u84 84) u100 100),Z1383,Z1383⟩,⟨Z2363,Z6472,Z2363,Z2363⟩,⟨(R Z3202 u30 30),Z7158,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z656 79),Z4440,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5579,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),Z6728,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3392,(R Z7261 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,(R (R Z7446 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z940,Z4698,Z940,Z940⟩,⟨(R Z2001 u40 40),Z5982,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2881 u24 24),Z6870,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u22 Z267 22),Z3884,(R (R Z7669 u40 40) u104 104),(R u22 Z267 22)⟩,⟨Z1247,(R Z5156 u100 100),Z1247,Z1247⟩,⟨(R u42 Z2243 42),(R Z6186 u82 82),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3092,(R Z7029 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u76 Z497 76),(R Z4240 u84 84),(R Z7813 u118 118),(R u76 Z497 76)⟩,⟨Z1412,(R Z5288 u84 84),Z1412,Z1412⟩,⟨(R Z2395 u106 106),(R Z6564 u118 118),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3247 63),(R Z7176 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z706,Z4484,Z706,Z706⟩,⟨Z1791,Z5623,Z1791,Z1791⟩,⟨(R u49 Z2598 49),(R Z6752 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,(R (R Z7281 u82 82) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R Z7481 u118 118),(R u65 Z70 65)⟩,⟨Z986,(R Z4758 u100 100),Z986,Z986⟩,⟨Z2125,Z6030,Z2125,Z2125⟩,⟨(R u113 Z2952 113),(R Z6907 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4028,Z7686,(R u15 Z302 15)⟩,⟨Z1290,(R Z5213 u84 84),Z1290,Z1290⟩,⟨Z2300,(R (R Z6268 u40 40) u104 104),Z2300,Z2300⟩,⟨Z3113,Z7058,Z3113,Z3113⟩⟩,⟨⟨(R u76 Z593 76),Z4350,Z7833,(R u76 Z593 76)⟩,⟨Z1490,(R Z5462 u96 96),Z1490,Z1490⟩,⟨(R Z2476 u40 40),(R (R Z6632 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3264,(R Z7199 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z732 15),(R Z4532 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1838,(R Z5749 u96 96),Z1838,Z1838⟩,⟨Z2667,Z6776,Z2667,Z2667⟩,⟨Z3538,Z7304,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z141,Z3800,(R (R Z7612 u40 40) u104 104),Z141⟩,⟨(R Z1074 u86 86),(R Z4827 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u42 Z2147 42),Z6080,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2995,Z6937,Z2995,Z2995⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4146 u96 96),(R (R Z7753 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1324,(R Z5243 u84 84),Z1324,Z1324⟩,⟨Z2347,Z6420,Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z7117,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z612 76),Z4392,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5548 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6668 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),(R Z7233 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4572 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1906,(R Z5782 u100 100),Z1906,Z1906⟩,⟨(R u49 Z2707 49),Z6814,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,Z7342,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,Z7391,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4634,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1955,Z5864,Z1955,Z1955⟩,⟨(R u63 Z2826 63),Z6853,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,Z7651,(R u65 Z232 65)⟩,⟨Z1174,Z5113,Z1174,Z1174⟩,⟨Z2219,(R (R Z6143 u40 40) u104 104),Z2219,Z2219⟩,⟨(R u127 Z3056 127),(R (R Z7009 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4210 u84 84) u96 96),(R (R (R Z7780 u40 40) u104 104) u118 118),(R u65 Z447 65)⟩,⟨Z1392,(R (R Z5273 u84 84) u100 100),Z1392,Z1392⟩,⟨(R u42 Z2367 42),(R Z6488 u118 118),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u94 Z3213 94),Z7162,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4454,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5584,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2546 49),Z6733,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3399,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,Z7458,(R u1 Z39 1)⟩,⟨(R Z965 u84 84),Z4708,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2024 u104 104),Z5992,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6875,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z282,(R Z3984 u84 84),Z7673,Z282⟩,⟨Z1259,Z5162,Z1259,Z1259⟩,⟨Z2248,(R Z6204 u82 82),Z2248,Z2248⟩,⟨Z3097,(R Z7037 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z524 15),(R Z4250 u84 84),(R (R (R Z7821 u40 40) u104 104) u118 118),(R u15 Z524 15)⟩,⟨(R u76 Z1430 76),(R Z5303 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2399 u106 106),(R (R Z6575 u40 40) u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3251 127),(R Z7182 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4498,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1814 u100 100),(R Z5661 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2623 113),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,(R (R Z7285 u82 82) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,Z7487,(R u1 Z92 1)⟩,⟨Z1023,(R (R Z4773 u84 84) u96 96),Z1023,Z1023⟩,⟨(R Z2134 u106 106),Z6050,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2958 113),(R Z6911 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4040,Z7736,(R u79 Z328 79)⟩,⟨Z1297,(R (R Z5225 u84 84) u100 100),Z1297,Z1297⟩,⟨Z2326,Z6312,Z2326,Z2326⟩,⟨Z3117,Z7067,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z600 76),Z4358,Z7839,(R u76 Z600 76)⟩,⟨(R u94 Z1532 94),(R Z5510 u96 96),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2492,(R (R Z6640 u40 40) u104 104),Z2492,Z2492⟩,⟨(R u63 Z3268 63),(R Z7218 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4539 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,(R Z5755 u100 100),Z1873,Z1873⟩,⟨Z2672,Z6783,Z2672,Z2672⟩,⟨Z3553,(R (R Z7325 u40 40) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3823,(R (R (R Z7616 u40 40) u104 104) u118 118),(R Z163 u12 12)⟩,⟨(R u22 Z1086 22),(R Z4855 u96 96),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u42 Z2151 42),(R Z6096 u118 118),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3006,Z6941,Z3006,Z3006⟩⟩,⟨⟨(R u88 Z382 88),Z4156,(R Z7757 u118 118),(R u88 Z382 88)⟩,⟨(R Z1338 u82 82),(R (R Z5247 u84 84) u96 96),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2351,Z6428,Z2351,Z2351⟩,⟨(R u127 Z3154 127),Z7133,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z616 76),Z4404,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5553,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2530 113),Z6686,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,(R Z7237 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z761 15),(R Z4582 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1922,(R Z5786 u100 100),Z1922,Z1922⟩,⟨(R u113 Z2743 113),Z6823,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3614,Z7359,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,(R Z7395 u118 118),(R u65 Z25 65)⟩,⟨(R u22 Z877 22),Z4648,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5869,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2841 127),(R Z6861 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,Z7657,(R u65 Z239 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5139 u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2230,Z6150,Z2230,Z2230⟩,⟨(R u127 Z3063 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,(R Z4218 u84 84),(R (R Z7797 u40 40) u104 104),Z455⟩,⟨Z1396,(R Z5277 u84 84),Z1396,Z1396⟩,⟨Z2378,(R (R Z6543 u40 40) u104 104),Z2378,Z2378⟩,⟨(R u94 Z3222 94),Z7166,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z694 u30 30),Z4466,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1763 u106 106),(R (R Z5598 u96 96) u100 100),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2550 49),(R (R Z6741 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3452,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,(R (R Z7469 u40 40) u104 104),(R u1 Z43 1)⟩,⟨Z972,Z4718,Z972,Z972⟩,⟨Z2029,(R (R Z6003 u40 40) u104 104),Z2029,Z2029⟩,⟨Z2912,Z6880,Z2912,Z2912⟩⟩,⟨⟨Z291,(R Z4006 u96 96),Z7677,Z291⟩,⟨Z1267,Z5185,Z1267,Z1267⟩,⟨(R u42 Z2256 42),(R Z6212 u82 82),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3105,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4322,(R (R (R Z7825 u40 40) u104 104) u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1470 u30 30),(R Z5309 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6603 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7187 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4508,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1821,(R (R Z5708 u96 96) u100 100),Z1821,Z1821⟩,⟨(R u113 Z2634 113),(R Z6761 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3506,(R Z7289 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,Z7574,(R u65 Z117 65)⟩,⟨Z1037,(R Z4780 u84 84),Z1037,Z1037⟩,⟨(R u42 Z2139 42),Z6064,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u42 Z2968 42),Z6917,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4122 u84 84),Z7742,(R u79 Z340 79)⟩,⟨Z1304,(R Z5231 u84 84),Z1304,Z1304⟩,⟨Z2330,(R Z6342 u118 118),Z2330,Z2330⟩,⟨Z3121,(R (R Z7100 u40 40) u104 104),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z604 76),Z4368,Z7845,(R u76 Z604 76)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R Z5533 u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R Z2504 u104 104),(R (R (R Z6647 u40 40) u104 104) u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3272 63),(R Z7222 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4548 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1892,(R Z5759 u100 100),Z1892,Z1892⟩,⟨(R Z2694 u100 100),Z6789,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3566,Z7329,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3830,Z7620,(R Z167 u12 12)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z4899,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R u42 Z2155 42),Z6107,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3014 u106 106),Z6974,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u88 Z393 88),Z4172,(R Z7761 u118 118),(R u88 Z393 88)⟩,⟨Z1366,(R (R (R Z5258 u84 84) u96 96) u100 100),Z1366,Z1366⟩,⟨(R u42 Z2355 42),(R Z6444 u118 118),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3165 127),(R (R Z7138 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4422,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1659,Z5558,Z1659,Z1659⟩,⟨(R u113 Z2534 113),(R Z6712 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3328,(R Z7251 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z768 15),Z4592,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1930,Z5805,Z1930,Z1930⟩,⟨Z2755,(R Z6827 u118 118),Z2755,Z2755⟩,⟨Z3618,Z7367,Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33945 ok33945)
