import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s29350 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109964250185744) (lf 57349) (lf 57349)) (node (lf 6510092321) (lf 810733698323677212) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173196812426) (lf 122604942393356) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16309182643) (lf 134153572876356) (lf 16309182643) (lf 16309182643))) (node (node (lf 900799099506311300) (lf 123158389325868) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745419407) (lf 109963377033256) (lf 11745419407) (lf 11745419407)) (node (lf 16376283332) (lf 108858027212870) (lf 16376283332) (lf 16376283332)) (node (lf 2072701) (lf 108858899562566) (lf 2072701) (lf 2072701))) (node (node (lf 10805715085) (lf 963883583041880142) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 123158724870188) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 7748461248061741924360) (lf 778319) (lf 778319)) (lf 3326211)) (node (node (lf 14698127515) (lf 819738698689347608) (lf 14698127515) (lf 14698127515)) (node (lf 1135011022429913244) (lf 138551887888448) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1621353597059760168) (lf 103359462211604) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3293509))) (node (node (node (lf 1335435) (lf 927848735823216664) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 900822190524940316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241787917) (lf 14966161428) (lf 6241787917) (lf 6241787917)) (node (lf 16980549861) (lf 16375513168) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624369291) (lf 98966985769012) (lf 13624369291) (lf 13624369291)) (node (lf 102816619602099) (lf 123158724870184) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798001593970114710) (lf 122610311200848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609606975708)) (node (node (lf 10182836931263069331474) (lf 1135030262339436640) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 101717040857240) (lf 1080973873409556526) (lf 101717040857240) (lf 101717040857240)) (node (lf 942181) (lf 101164465455116) (lf 942181) (lf 942181)) (lf 3326229)) (node (node (lf 85837127663781805736280076) (lf 1008889885857513496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 981902379933450326) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 120957419880486) (lf 16846250187) (lf 16846250187)) (lf 3424599))) (node (node (node (lf 2617319431) (lf 963877533110681628) (lf 2617319431) (lf 2617319431)) (node (lf 1333122668064743432) (lf 8043708243428550230044) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1071978770998018190) (lf 1826896) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880279) (lf 828760193340211250) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771370446980) (lf 107214866481210) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325255864371) (lf 109962840096812) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003407790235) (lf 14966161496) (lf 138003407790235) (lf 138003407790235)) (lf 2105583)) (node (node (lf 14429642887) (lf 1134986279256391696) (lf 14429642887) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 1008916279774150708) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990819) (lf 828739304498331660) (lf 1990819) (lf 1990819)) (lf 3162411)) (node (node (lf 270359) (lf 900822190256504856) (lf 270359) (lf 270359)) (node (lf 12027736546106338197510) (lf 9298239990318203011150) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194319) (lf 103366038880306) (lf 16175194319) (lf 16175194319)) (lf 3490145))) (node (node (node (lf 22541666164743) (lf 123156241842216) (lf 22541666164743) (lf 22541666164743)) (node (lf 33538124898317) (lf 117653515894824) (lf 33538124898317) (lf 33538124898317)) (node (lf 12470512451469747699730) (lf 103360469073980) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140753999036600) (lf 990895278289190972) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 11745222791) (lf 123156241842240) (lf 11745222791) (lf 11745222791)) (node (lf 134153036562613) (lf 1080963973643681836) (lf 134153036562613) (lf 134153036562613)) (node (lf 8389369885) (lf 93467615510536) (lf 8389369885) (lf 8389369885)) (lf 8657969249)) (node (node (lf 101715094462601) (lf 7896134284241535614992) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738221977645) (lf 927843783054721082) (lf 35738221977645) (lf 35738221977645)) (node (lf 7047274535) (lf 1044912086343942156) (lf 7047274535) (lf 7047274535)) (lf 3506487)) (node (node (lf 1826971) (lf 8265069170114444247064) (lf 1826971) (lf 1826971)) (node (lf 128106595131529) (lf 14966390792) (lf 128106595131529) (lf 128106595131529)) (node (lf 13577380161132188991568) (lf 134152767569976) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3277173)))) (node (node (node (node (lf 155655) (lf 1080953530431176720) (lf 155655) (lf 155655)) (node (lf 10805780625) (lf 109961632120860) (lf 10805780625) (lf 10805780625)) (node (lf 7315529803) (lf 1004423672578670604) (lf 7315529803) (lf 7315529803)) (node (lf 68727329300533) (lf 13288439878) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1138699) (lf 837765199141748782) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 1008908577555300392) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587207) (lf 122609103142986) (lf 48934106587207) (lf 48934106587207)) (node (lf 68726792364093) (lf 111057922818122) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422724115) (lf 1080977171206242382) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558569) (lf 1008919572671741996) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 882780299124572168) (lf 1827023) (lf 1827023)) (lf 3293449)) (node (node (lf 14698111115) (lf 1008889885857480728) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 981902372551442496) (lf 516155) (lf 516155)) (node (lf 132506789404873) (lf 120952453726228) (lf 132506789404873) (lf 132506789404873)) (lf 3260743))) (node (node (node (lf 7158066364012550996100) (lf 1008895936929988632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 9297996768450533867548) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315431437) (lf 14966734898) (lf 7315431437) (lf 7315431437)) (node (lf 16443547829) (lf 15570108504) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944059559947) (lf 963877534721294388) (lf 15944059559947) (lf 15944059559947)) (node (lf 133603213615283) (lf 1080977167783411752) (lf 133603213615283) (lf 133603213615283)) (node (lf 189121973370904) (lf 115455096979538) (lf 189121973370904) (lf 189121973370904)) (lf 1139548161054572732)) (node (node (lf 1237015) (lf 8264825971336519286800) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 837768491032854580) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 111060070252556) (lf 1925349) (lf 1925349)) (lf 3391773)) (node (node (lf 121506572230797) (lf 6715425574329711493144) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663171) (lf 1080983770759037018) (lf 1663171) (lf 1663171)) (node (lf 8389533805) (lf 101166478721066) (lf 8389533805) (lf 8389533805)) (lf 3277145))) (node (node (node (lf 9597689991) (lf 4496654376) (lf 9597689991) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 8265105201110486532124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465169) (lf 1826904) (lf 5436465169) (lf 5436465169)) (node (lf 16577650871) (lf 846777890921480248) (lf 16577650871) (lf 16577650871))) (node (node (lf 1140973575) (lf 963877535123947578) (lf 1140973575) (lf 1140973575)) (node (lf 33538930286613) (lf 98960341893164) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029609626) (lf 122610311331932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056431)) (node (node (lf 48929945346057) (lf 927820693310373904) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227823600260169882) (lf 8855364995867386429492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 846753703007846412) (lf 7315726437) (lf 7315726437)) (lf 3326251)) (node (node (lf 221199) (lf 927825091357048856) (lf 221199) (lf 221199)) (node (lf 113812943986823) (lf 8855446079352376918102) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911055) (lf 11946262578) (lf 16040911055) (lf 16040911055)) (lf 3309923))) (node (node (node (lf 9740061023700435124228) (lf 95668450738220) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1351112876580225036) (lf 138546786959400) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 16309248211) (lf 1004413780731969604) (lf 16309248211) (lf 16309248211)) (node (lf 8389615675) (lf 9003056046445689634876) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187857) (lf 138549404860480) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 1008908577555300396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353243) (lf 108860778528776) (lf 16980353243) (lf 16980353243)) (lf 17249050865)) (node (node (lf 101165808427158) (lf 8043744265628499492880) (lf 101165808427158) (lf 101165808427158)) (node (lf 68723839311917) (lf 981894682412531770) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577798375) (lf 11945787412) (lf 16577798375) (lf 16577798375)) (lf 3506491)) (node (node (lf 1564815) (lf 8855446045267516456984) (lf 1564815) (lf 1564815)) (node (lf 1044945627757707400) (lf 945830694914506760) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1990771) (lf 12617121852) (lf 1990771) (lf 1990771)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 783715955561054232) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 1008892084880769052) (lf 352291) (lf 352291)) (node (lf 5033730061) (lf 1098955282677751820) (lf 5033730061) (lf 5033730061)) (node (lf 13724936101522781798452) (lf 120959835799626) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5033517067) (lf 109964250431534) (lf 5033517067) (lf 5033517067)) (node (lf 16107552912) (lf 117653516058664) (lf 16107552912) (lf 16107552912)) (node (lf 103367511432038389123694614) (lf 1004423676739420234) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 114852675792889672121417788) (lf 990902975944425546) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013723795) (lf 1008923977362178134) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 1080981565829988396) (lf 35737953542169) (lf 35737953542169)) (node (lf 106390194929471084095471648) (lf 1098953083654373384) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3408145)) (node (node (lf 51131384569883) (lf 810731499300421656) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564855) (lf 1080987063388209216) (lf 1564855) (lf 1564855)) (node (lf 15638241481) (lf 93469628776486) (lf 15638241481) (lf 15638241481)) (lf 3408207))) (node (node (node (lf 1409392645) (lf 89620667007004) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 1008892084880932892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 14966816828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549813) (lf 14764834908) (lf 16980549813) (lf 16980549813))) (node (node (lf 3020136461) (lf 109963377926198) (lf 3020136461) (lf 3020136461)) (node (lf 6863008549520194945170) (lf 1135024762163740712) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357961242) (lf 1044950569250971730) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056863)) (node (node (lf 5838921751) (lf 7895909104260166680592) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 927840484519837748) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 127552744914956) (lf 1925351) (lf 1925351)) (lf 3473695)) (node (node (lf 121508719763613) (lf 7896017195049270280216) (lf 121508719763613) (lf 121508719763613)) (node (lf 15369576645) (lf 1135039060915486832) (lf 15369576645) (lf 15369576645)) (node (lf 1957999) (lf 111062083518506) (lf 1957999) (lf 1957999)) (lf 3391835))) (node (node (node (lf 11208351879) (lf 10939269160) (lf 11208351879) (lf 11208351879)) (node (lf 129205167055019) (lf 9298167905236374257692) (lf 129205167055019) (lf 129205167055019)) (node (lf 7584096337) (lf 884831) (lf 7584096337) (lf 7584096337)) (node (lf 17248985321) (lf 101162318168120) (lf 17248985321) (lf 17248985321))) (node (node (lf 5301723143) (lf 1135009371618508858) (lf 5301723143) (lf 5301723143)) (node (lf 11363716799950966136852) (lf 981883680853491756) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 68725987057755) (lf 134148204101727) (lf 68725987057755) (lf 68725987057755)) (lf 2023615)) (node (node (lf 48932092846101) (lf 900819990696345616) (lf 48932092846101) (lf 48932092846101)) (node (lf 35738222026781) (lf 8855446060660679245876) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 8117450174931155845132) (lf 7315693637) (lf 7315693637)) (lf 3359023)) (node (node (lf 1319067) (lf 1080947480969347096) (lf 1319067) (lf 1319067)) (node (lf 8486466157489772093634) (lf 9298167939321234718810) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1974385) (lf 108863999754296) (lf 1974385) (lf 1974385)) (lf 3309929))) (node (node (node (lf 84122371432583) (lf 10939269164) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433647) (lf 109963242799144) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 990899676537126980) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599003) (lf 8117477227315245695044) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035389073414974177288) (lf 117661167542358) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107859607) (lf 113254932676652) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 120955406614536) (lf 15101304989) (lf 15101304989)) (lf 17248952545)) (node (node (lf 1269787) (lf 8855446040869469945872) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 8855419042361449857082) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 13556596756) (lf 16040911015) (lf 16040911015)) (lf 3440961)) (node (node (lf 2214830097) (lf 810733698323644444) (lf 2214830097) (lf 2214830097)) (node (lf 6107553867) (lf 1044909887320743944) (lf 6107553867) (lf 6107553867)) (node (lf 16577896691) (lf 127555966140476) (lf 16577896691) (lf 16577896691)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 89620398735384) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 810733699129049116) (lf 1466531) (lf 1466531)) (node (lf 6241787973) (lf 6376062996) (lf 6241787973) (lf 6241787973)) (node (lf 16443662517) (lf 720976) (lf 16443662517) (lf 16443662517))) (node (node (lf 13624254603) (lf 1008901984982138926) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 138546787123240) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 122609103372362) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067049149) (lf 120953527566416) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14161436819) (lf 1008926174237950042) (lf 14161436819) (lf 14161436819)) (node (lf 101717107974297) (lf 1080987063388209196) (lf 101717107974297) (lf 101717107974297)) (node (lf 1153045214564941984) (lf 76971182817292) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178773)) (node (node (lf 51131384569869) (lf 109961363685400) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 981897981886939214) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 108862791794726) (lf 7315742763) (lf 7315742763)) (lf 3162451))) (node (node (node (lf 13221568645) (lf 89620667170844) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999369) (lf 981894680399265820) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717199) (lf 14966898758) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023667) (lf 7231970444888118886438) (lf 2023667) (lf 2023667))) (node (node (lf 702640716170477700) (lf 981884785264377910) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 1080987063388209192) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 120952655151192) (lf 121510733439131) (lf 121510733439131)) (lf 909407)) (node (node (lf 14429659287) (lf 927820693310341136) (lf 14429659287) (lf 14429659287)) (node (lf 138001394393259) (lf 1080962874132135988) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 765688907835981836) (lf 1990891) (lf 1990891)) (lf 3211559)) (node (node (lf 990895282853224602) (lf 819738699360550936) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1630279) (lf 8855419053356566134862) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 127554758180906) (lf 7584210991) (lf 7584210991)) (lf 3375457))) (node (node (node (lf 13356032135) (lf 117658683621416) (lf 13356032135) (lf 13356032135)) (node (lf 1053944579064422562) (lf 102258474057768) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12396716473473078771728) (lf 1044926379995160614) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140753999134952) (lf 8560172059089269456956) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 11745239183) (lf 113262784528448) (lf 11745239183) (lf 11745239183)) (node (lf 134702859493557) (lf 100059853537324) (lf 134702859493557) (lf 134702859493557)) (node (lf 68725718605853) (lf 630578721870413832) (lf 68725718605853) (lf 68725718605853)) (lf 2105473)) (node (node (lf 84628054252200188107210772) (lf 981894679593959440) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723570860085) (lf 1008916279908368438) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 909804097791148044) (lf 16443547845) (lf 16443547845)) (lf 3424565)) (node (node (lf 1826977) (lf 981894680130830360) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 14965997631) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323242088) (lf 12348751928) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3482023))) (node (node (node (lf 110510650499205) (lf 113260637044780) (lf 110510650499205) (lf 110510650499205)) (node (lf 11142328850567594819598) (lf 1008905279020367912) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443482309) (lf 1098986069003329604) (lf 16443482309) (lf 16443482309)) (node (lf 16846250203) (lf 107759387934788) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956877) (lf 131954818441328) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925158) (lf 138546787123244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 7231952413996934955016) (lf 1826911) (lf 1826911)) (lf 3219847)) (node (node (lf 6107389979) (lf 702645109048705048) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021021) (lf 117661166649408) (lf 139100906021021) (lf 139100906021021)) (node (lf 9076870068535266164902) (lf 884756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3547567)) (node (node (lf 4362346521) (lf 981870486713860124) (lf 4362346521) (lf 4362346521)) (node (lf 129207314768011) (lf 9396019212) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577880275) (lf 13153992772) (lf 16577880275) (lf 16577880275)) (lf 89619861700624))))) (node (node (node (node (node (lf 90117) (lf 927831143100301328) (lf 90117) (lf 90117)) (node (lf 10805813401) (lf 819740897712635932) (lf 10805813401) (lf 10805813401)) (node (lf 8634058124478159274122) (lf 1004418175020449804) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056519836713138) (lf 13288210502) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 900803497552822404) (lf 131952334995500) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040452263) (lf 1008906378532012072) (lf 16040452263) (lf 16040452263)) (node (lf 134155184259268) (lf 1044943972181205062) (lf 134155184259268) (lf 134155184259268)) (node (lf 68727329366109) (lf 990900776921169990) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805715081) (lf 981897979403911246) (lf 10805715081) (lf 10805715081)) (node (lf 35737953558581) (lf 131954818023468) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843423) (lf 828737104132898824) (lf 1843423) (lf 1843423)) (lf 3178761)) (node (node (lf 12550627475) (lf 83567179005976) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198940) (lf 981897974504865856) (lf 138551150198940) (lf 138551150198940)) (node (lf 1621357445551800360) (lf 1044938474622779412) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3342661))) (node (node (node (lf 1597579) (lf 963859940656201752) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 7600896313666168111132) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315529741) (lf 134148203995156) (lf 7315529741) (lf 7315529741)) (node (lf 2072821) (lf 14093582418) (lf 2072821) (lf 2072821))) (node (node (lf 13624500363) (lf 109963243708468) (lf 13624500363) (lf 13624500363)) (node (lf 100617462112403) (lf 131954818023464) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332287348761) (lf 127558314950736) (lf 53332287348761) (lf 53332287348761)) (lf 1153060609606975676)) (node (node (lf 10182836929063844724740) (lf 1135039058432458864) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1531963) (lf 8265123225404600696878) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 103363488743436) (lf 942183) (lf 942183)) (lf 3375385)) (node (node (lf 85837127663780156267462668) (lf 1080947480969183256) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 1008923977697722454) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 127554489745446) (lf 16846250155) (lf 16846250155)) (lf 3490135))) (node (node (node (lf 4764803079) (lf 1134996726765027356) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 8265069172313467502620) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 14093639762) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880247) (lf 8117396152626348228658) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771571798148) (lf 109964250529850) (lf 85771571798148) (lf 85771571798148)) (node (lf 33538661834773) (lf 1008901980485435436) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675210) (lf 134148203995224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105567)) (node (node (lf 14429905047) (lf 810727101253910544) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 1080973873812209716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1597603) (lf 7231970430594467725324) (lf 1597603) (lf 1597603)) (lf 3244331)) (node (node (lf 270351) (lf 8264979098121896673304) (lf 270351) (lf 270351)) (node (lf 12027736550504384708614) (lf 8265123247394833252438) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194287) (lf 107764085456946) (lf 16175194287) (lf 16175194287)) (lf 3514795))) (node (node (node (lf 13745036271621) (lf 123151745310760) (lf 13745036271621) (lf 13745036271621)) (node (lf 59927477723179) (lf 119852807585832) (lf 59927477723179) (lf 59927477723179)) (node (lf 14698602707) (lf 990895278490615868) (lf 14698602707) (lf 14698602707)) (node (lf 140753864818872) (lf 103361341423676) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 13892706439) (lf 123158389325888) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 102258876825644) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 101164197019656) (lf 15101305051) (lf 15101305051)) (lf 8657969217)) (node (node (lf 101715631349897) (lf 8043708236831480463376) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738221977629) (lf 1008908577555349562) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449927751) (lf 76973062422540) (lf 7449927751) (lf 7449927751)) (lf 3277113)) (node (node (lf 1237135) (lf 8855364980474223640600) (lf 1237135) (lf 1237135)) (node (lf 127556839325892) (lf 882780300131205128) (lf 127556839325892) (lf 127556839325892)) (node (lf 16175194345) (lf 107764756545596) (lf 16175194345) (lf 16175194345)) (lf 3309941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620398538776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 927827290380140572) (lf 15100813465) (lf 15100813465)) (node (lf 5436432397) (lf 1044957718492545036) (lf 5436432397) (lf 5436432397)) (node (lf 1675407238955417700) (lf 13556645962) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1812045835) (lf 95668450885678) (lf 1812045835) (lf 1812045835)) (node (lf 16174669969) (lf 1080966172666970152) (lf 16174669969) (lf 16174669969)) (node (lf 48934106488855) (lf 1004418179181199434) (lf 48934106488855) (lf 48934106488855)) (node (lf 114852675792889672658419804) (lf 945866979670638666) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5570207763) (lf 1135020366734786638) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 1080977167783411756) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843297) (lf 882780301003620360) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 14698373275) (lf 1080947480969150488) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 1080981565829988416) (lf 516151) (lf 516151)) (node (lf 15638257865) (lf 7248412692) (lf 15638257865) (lf 15638257865)) (lf 3342663))) (node (node (node (lf 872488965) (lf 1080971123154092056) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652258) (lf 109961632284700) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315628045) (lf 12819300408) (lf 7315628045) (lf 7315628045)) (node (lf 2007221) (lf 884824) (lf 2007221) (lf 2007221))) (node (node (lf 24740957921293) (lf 1008905283517022260) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816619585683) (lf 1135020364117164072) (lf 102816619585683) (lf 102816619585683)) (node (lf 189122443157528) (lf 122609640079442) (lf 189122443157528) (lf 189122443157528)) (lf 1153060609204125884)) (node (node (lf 3691192343) (lf 702640709391581200) (lf 3691192343) (lf 3691192343)) (node (lf 67623924949035) (lf 8264979113515059462196) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 9395896332) (lf 1990885) (lf 1990885)) (lf 3490077)) (node (node (lf 121508719730843) (lf 810731500105793560) (lf 121508719730843) (lf 121508719730843)) (node (lf 1728707) (lf 1135026966287581274) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 103365502009386) (lf 68727060930605) (lf 68727060930605)) (lf 3293529))) (node (node (node (lf 10134560903) (lf 98966985670696) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 8265123215508996046876) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192783) (lf 14764728412) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577896681) (lf 882806687403638840) (lf 16577896681) (lf 16577896681))) (node (node (lf 3154255887) (lf 981886984287633466) (lf 3154255887) (lf 3154255887)) (node (lf 64325524332597) (lf 109963242799148) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956382669815962) (lf 1098999263142862940) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056415)) (node (node (lf 48930482233365) (lf 1008885487811002384) (lf 48930482233365) (lf 48930482233365)) (node (lf 1548349) (lf 8265105214304626065460) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 7453367388276404027404) (lf 7852597349) (lf 7852597349)) (lf 3375405)) (node (node (lf 778267) (lf 963853888912883736) (lf 778267) (lf 778267)) (node (lf 127008023060679) (lf 9298167937122211463254) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911023) (lf 134152364916786) (lf 16040911023) (lf 16040911023)) (lf 3178857))) (node (node (node (lf 9740061028098481635332) (lf 98966985670700) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1351139265865949226) (lf 1008901980485435432) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 14698569875) (lf 122608700489796) (lf 14698569875) (lf 14698569875)) (node (lf 8255135803) (lf 1098981670956924988) (lf 8255135803) (lf 8255135803))) (node (node (lf 44531361898505) (lf 138551552344128) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957927) (lf 1080966172666970156) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 111059801817096) (lf 14832853149) (lf 14832853149)) (lf 17249050849)) (node (node (lf 101165338640520) (lf 8265105194513416765456) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723839311901) (lf 1008916280176803898) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257863) (lf 12348489748) (lf 15638257863) (lf 15638257863)) (lf 3350935)) (node (node (lf 1826959) (lf 9298167903037351002136) (lf 1826959) (lf 1826959)) (node (lf 127556839325832) (lf 74773166751752) (lf 127556839325832) (lf 127556839325832)) (node (lf 7852679251) (lf 115461338054716) (lf 7852679251) (lf 7852679251)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 810737553325326360) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 1080949679992438812) (lf 417827) (lf 417827)) (node (lf 7315628107) (lf 1826836) (lf 7315628107) (lf 7315628107)) (node (lf 1675407238955302964) (lf 127556905664586) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 9597722763) (lf 927837191689322542) (lf 9597722763) (lf 9597722763)) (node (lf 16107552912) (lf 119852807749672) (lf 16107552912) (lf 16107552912)) (node (lf 135804116164807) (lf 1044946171204460618) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852565098911132447113276) (lf 115455969345616) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161207443) (lf 1080981569252753494) (lf 14161207443) (lf 14161207443)) (node (lf 31339638497305) (lf 1135024762163740716) (lf 31339638497305) (lf 31339638497305)) (node (lf 106390194929471083827036192) (lf 74774039166984) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3457297)) (node (node (lf 33537050976269) (lf 819738698689380376) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 1135030259721961536) (lf 1564847) (lf 1564847)) (node (lf 16175145161) (lf 101166210285606) (lf 16175145161) (lf 16175145161)) (lf 3457359))) (node (node (node (lf 4630618117) (lf 85766403620892) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174537) (lf 1080949679992602652) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 13154902084) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443547829) (lf 15570141288) (lf 16443547829) (lf 16443547829))) (node (node (lf 80999653353768227677749252) (lf 109964250497078) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8929061901273753084066) (lf 1008926169741606952) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357895706) (lf 1044957723190165586) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007727)) (node (node (lf 10268893331) (lf 79167790317584) (lf 10268893331) (lf 10268893331)) (node (lf 103916399648923) (lf 963869282075672628) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 9396125708) (lf 1990887) (lf 1990887)) (lf 3490079)) (node (node (lf 121508719730829) (lf 8264952076524132401176) (lf 121508719730829) (lf 121508719730829)) (node (lf 13490495621) (lf 8265105228598277226574) (lf 13490495621) (lf 13490495621)) (node (lf 7584211051) (lf 11409162282) (lf 7584211051) (lf 7584211051)) (lf 3473755))) (node (node (node (lf 13355835527) (lf 13423108136) (lf 13355835527) (lf 13355835527)) (node (lf 129204361715851) (lf 95660598984744) (lf 129204361715851) (lf 129204361715851)) (node (lf 6510223377) (lf 1826924) (lf 6510223377) (lf 6510223377)) (node (lf 17248985273) (lf 101162318233656) (lf 17248985273) (lf 17248985273))) (node (node (lf 5301985295) (lf 13423108160) (lf 5301985295) (lf 5301985295)) (node (lf 103916265447603) (lf 1008905279020367916) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332555816989) (lf 76974940848136) (lf 53332555816989) (lf 53332555816989)) (lf 1958111)) (node (node (lf 48930482233353) (lf 109960826978320) (lf 48930482233353) (lf 48930482233353)) (node (lf 68723839311931) (lf 9298167918430513791028) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 882782500026875916) (lf 7852564549) (lf 7852564549)) (lf 3408175)) (node (node (lf 1319063) (lf 1134990677303099416) (lf 1319063) (lf 1319063)) (node (lf 7896134315035445444742) (lf 9298240000213807661152) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129722695761) (lf 111063023042616) (lf 62129722695761) (lf 62129722695761)) (lf 3285391))) (node (node (node (lf 110510650499207) (lf 13086752812) (lf 110510650499207) (lf 110510650499207)) (node (lf 25841409253391) (lf 927840484519739432) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832787653) (lf 1044942872669577284) (lf 14832787653) (lf 14832787653)) (node (lf 16980598971) (lf 909834884116725828) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035389081661512728588) (lf 119860190797914) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 135802102669479) (lf 117653516058668) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218653) (lf 127552476479496) (lf 139103322218653) (lf 139103322218653)) (lf 3162371)) (node (node (lf 3959660571) (lf 702645107438092312) (lf 3959660571) (lf 3959660571)) (node (lf 68723570745373) (lf 8855446063959214129210) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781959) (lf 655380) (lf 16577781959) (lf 16577781959)) (lf 3473729)) (node (node (lf 4362346525) (lf 85766202261532) (lf 4362346525) (lf 4362346525)) (node (lf 50033081278475) (lf 1044957718224109576) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846332147) (lf 12617351228) (lf 16846332147) (lf 16846332147)) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 109961363611672) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 900818891990007836) (lf 1368103) (lf 1368103)) (node (lf 7315529797) (lf 127550328922132) (lf 7315529797) (lf 7315529797)) (node (lf 16980549875) (lf 14764703824) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476787339) (lf 1080959579020197934) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 113263120072744) (lf 32439284441139) (lf 32439284441139)) (node (lf 999917328870719638) (lf 1098989367538212938) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224719037) (lf 1098999263142838352) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 945853788618670227) (lf 1008926176385433690) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12416639157) (lf 1135030259721961516) (lf 12416639157) (lf 12416639157)) (node (lf 1153045214564941984) (lf 91268860657676) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195157)) (node (node (lf 85835946946058649289785356) (lf 927825091356885016) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705601568) (lf 1008919579651211342) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 111061815083046) (lf 7181262891) (lf 7181262891)) (lf 3195219))) (node (node (node (lf 13221601413) (lf 107212853215260) (lf 13221601413) (lf 13221601413)) (node (lf 1333096278779019272) (lf 1008916278163537948) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1071978770998051014) (lf 13556768842) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023655) (lf 846767994779959334) (lf 2023655) (lf 2023655))) (node (node (lf 702640716170477700) (lf 1008906383028650038) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1482805) (lf 1135030259721961512) (lf 1482805) (lf 1482805)) (node (lf 138003542139083) (lf 122610311200856) (lf 138003542139083) (lf 138003542139083)) (lf 115457138689183988937637950)) (node (node (lf 12282159251) (lf 963849490866176016) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 1135006070465888308) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 7231952416195958210572) (lf 1925315) (lf 1925315)) (lf 3375401)) (node (node (lf 990895282651873420) (lf 900819991233216536) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 47834057990151) (lf 9298140911126400680014) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449731119) (lf 11409391658) (lf 7449731119) (lf 7449731119)) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 117660831105064) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053937981793255562) (lf 4295327784) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 91266713640998) (lf 1728595) (lf 1728595)) (node (lf 1153056760913526968) (lf 882808888305942588) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 13892722831) (lf 117658683621440) (lf 13892722831) (lf 13892722831)) (node (lf 1098981675520925874) (lf 109963377033260) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8389402717) (lf 9126969352) (lf 8389402717) (lf 8389402717)) (lf 8658067569)) (node (node (lf 84628054252196339615170568) (lf 1008916277358231568) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33539064438813) (lf 8265123229802647207990) (lf 33539064438813) (lf 33539064438813)) (node (lf 134155989721284) (lf 76971720179724) (lf 134155989721284) (lf 134155989721284)) (lf 3359031)) (node (node (lf 1269911) (lf 1008916277895102488) (lf 1269911) (lf 1269911)) (node (lf 128106595147973) (lf 12818677855) (lf 128106595147973) (lf 128106595147973)) (node (lf 13577312605488510992464) (lf 120958627840056) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506545))) (node (node (node (lf 110511187370117) (lf 117658683621420) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745452199) (lf 1080962874132037672) (lf 11745452199) (lf 11745452199)) (node (lf 134155184259268) (lf 1004413780866187334) (lf 134155184259268) (lf 134155184259268)) (node (lf 16846250171) (lf 107759388000324) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956873) (lf 131954818703472) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 113263120072748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 7305739390291907379208) (lf 794719) (lf 794719)) (lf 3227907)) (node (node (lf 10537361555) (lf 8264843990133075312664) (lf 10537361555) (lf 10537361555)) (node (lf 139100905971869) (lf 119860189937728) (lf 139100905971869) (lf 139100905971869)) (node (lf 1908841) (lf 16375513108) (lf 1908841) (lf 1908841)) (lf 3178821)) (node (node (lf 6509830169) (lf 1008892084880736284) (lf 6509830169) (lf 6509830169)) (node (lf 1053962173398212802) (lf 14966423564) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880243) (lf 13154058308) (lf 16577880243) (lf 16577880243)) (lf 783715955024183312))))) (node (node (node (node (node (lf 155653) (lf 963877532305375248) (lf 155653) (lf 155653)) (node (lf 10805813393) (lf 837755296490553372) (lf 10805813393) (lf 10805813393)) (node (lf 5436432453) (lf 76972190007308) (lf 5436432453) (lf 5436432453)) (node (lf 2007157) (lf 13288276038) (lf 2007157) (lf 2007157))) (node (node (lf 900803498022609030) (lf 138549404860460) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040452239) (lf 1080963973643681832) (lf 16040452239) (lf 16040452239)) (node (lf 16376365252) (lf 1044957722384859206) (lf 16376365252) (lf 16376365252)) (node (lf 68727329366077) (lf 111056580640842) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 720655664502898824) (lf 1008919577168183374) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772813353) (lf 138551887888428) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827035) (lf 828737105475076104) (lf 1827035) (lf 1827035)) (lf 3211529)) (node (node (lf 14698111123) (lf 109961363652632) (lf 14698111123) (lf 14698111123)) (node (lf 138551150149788) (lf 1008919572671742016) (lf 138551150149788) (lf 138551150149788)) (node (lf 1621357445551783976) (lf 107759387836436) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3162439))) (node (node (node (lf 1335443) (lf 963877532842246168) (lf 1335443) (lf 1335443)) (node (lf 100617059360903) (lf 8264979100320919928860) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315628101) (lf 12819152934) (lf 7315628101) (lf 7315628101)) (node (lf 16980549813) (lf 14093746258) (lf 16980549813) (lf 16980549813))) (node (node (lf 7453250302387237781643) (lf 109964250480692) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 138551887888424) (lf 133602945179827) (lf 133602945179827)) (node (lf 189122443157590) (lf 14966161488) (lf 189122443157590) (lf 189122443157590)) (lf 9445872513900345000124)) (node (node (lf 10182836931262867980292) (lf 684626310882066448) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33539064487979) (lf 819754092523339828) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 107761535320076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424537)) (node (node (lf 85837127663781805736230924) (lf 1134990677302935576) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 1080981571735781462) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 11140956198) (lf 15772246187) (lf 15772246187)) (lf 3178841))) (node (node (node (lf 4764852231) (lf 2953117731) (lf 4764852231) (lf 4764852231)) (node (lf 32438747504683) (lf 8855364982673246896156) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510223439) (lf 14966997074) (lf 6510223439) (lf 6510223439)) (node (lf 16577781975) (lf 8560136024794692288562) (lf 16577781975) (lf 16577781975))) (node (node (lf 1171471) (lf 927843788759089210) (lf 1171471) (lf 1171471)) (node (lf 64325524299827) (lf 819754091852234796) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191345281055680184474) (lf 1044957723861254236) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105535)) (node (node (lf 7896026202252887867526) (lf 79169132527632) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029082) (lf 1135017069340753972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 7453331359479384997900) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260715)) (node (node (lf 778273) (lf 9297996766251510611992) (lf 778273) (lf 778273)) (node (lf 118211393167559) (lf 8855419057754612645974) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943823) (lf 11946033202) (lf 16040943823) (lf 16040943823)) (lf 3539297))) (node (node (node (lf 22541666230281) (lf 131952334995496) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964941) (lf 123151745122344) (lf 59926403964941) (lf 59926403964941)) (node (lf 16309215443) (lf 1004411581708681284) (lf 16309215443) (lf 16309215443)) (node (lf 2056315) (lf 1098981670956695612) (lf 2056315) (lf 2056315))) (node (node (lf 13892968591) (lf 131952334995520) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 109963645501484) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218715) (lf 103363220307976) (lf 139103322218715) (lf 139103322218715)) (lf 8657838145)) (node (node (lf 828750302635278472) (lf 8265069165716397735952) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311925) (lf 1080966172667019322) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912794663) (lf 990868891083964428) (lf 6912794663) (lf 6912794663)) (lf 3359035)) (node (node (lf 1564823) (lf 8043744270026546003992) (lf 1564823) (lf 1564823)) (node (lf 110514207752328) (lf 909801897895477256) (lf 110514207752328) (lf 110514207752328)) (node (lf 17248952553) (lf 108864268189756) (lf 17248952553) (lf 17248952553)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 89620398571544) (lf 1106053) (lf 1106053)) (node (lf 15100813457) (lf 963856087935975452) (lf 15100813457) (lf 15100813457)) (node (lf 6241738821) (lf 76973062479884) (lf 6241738821) (lf 6241738821)) (node (lf 1675407238955417652) (lf 115462277578826) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 2885787659) (lf 107214061174830) (lf 2885787659) (lf 2885787659)) (node (lf 1425552) (lf 13422297128) (lf 1425552) (lf 1425552)) (node (lf 47834326425623) (lf 111057050468426) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672658419772) (lf 990902974870650954) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3422773267) (lf 981902379597906006) (lf 3422773267) (lf 3422773267)) (node (lf 31339772715033) (lf 981902372551442476) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555800657) (lf 990866690986868744) (lf 53332555800657) (lf 53332555800657)) (lf 3293453)) (node (node (lf 8043618171440365453450) (lf 1134990677302902808) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 1135024762163740736) (lf 516143) (lf 516143)) (node (lf 16175145189) (lf 7248478228) (lf 16175145189) (lf 16175145189)) (lf 3391821))) (node (node (node (lf 1409359877) (lf 89620666974236) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 927827290380304412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285802479628) (lf 14966784056) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16980549861) (lf 16375513176) (lf 16980549861) (lf 16980549861))) (node (node (lf 1946296333) (lf 837769597188259894) (lf 1946296333) (lf 1946296333)) (node (lf 133603213631667) (lf 1008923970718318632) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 990907373118521426) (lf 51133398278219) (lf 51133398278219)) (lf 1056891)) (node (node (lf 5838675991) (lf 702640709660016656) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 9297996781644673400884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 9395961868) (lf 1876163) (lf 1876163)) (lf 3359007)) (node (node (lf 103914654638221) (lf 900818891721572376) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 1080987069293920352) (lf 1613893) (lf 1613893)) (node (lf 7584194605) (lf 107763548586026) (lf 7584194605) (lf 7584194605)) (lf 3342681))) (node (node (node (lf 11208302727) (lf 100066497314856) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532267569981440010) (lf 9298140883638609985564) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750412305) (lf 14967079004) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896633) (lf 882806689282687032) (lf 16577896633) (lf 16577896633))) (node (node (lf 5301739535) (lf 1008908582051905594) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864341) (lf 927840484519739436) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810525) (lf 127558314983528) (lf 1810525) (lf 1810525)) (lf 2023663)) (node (node (lf 31337759285257) (lf 1080943082922672144) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026805) (lf 8855401024664405458996) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258181) (lf 882782498147827724) (lf 7047258181) (lf 7047258181)) (lf 3391789)) (node (node (lf 188431) (lf 981868287690801176) (lf 188431) (lf 188431)) (node (lf 118210990497927) (lf 9298239994716249522262) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040714415) (lf 103366441533496) (lf 16040714415) (lf 16040714415)) (lf 3211625))) (node (node (node (lf 9740061028098951421958) (lf 100066497314860) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11068532865973856059404) (lf 819754091852234792) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 133605361377491) (lf 945863680263340100) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599027) (lf 909834882237677636) (lf 16980599027) (lf 16980599027))) (node (node (lf 44531361882121) (lf 113263120769102) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957911) (lf 1135009369000722476) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 9127460872) (lf 139103053766813) (lf 139103053766813)) (lf 2105585)) (node (node (lf 828750302635278472) (lf 8855401004873196158992) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33538661785629) (lf 1080973874214862906) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257831) (lf 12616957972) (lf 15638257831) (lf 15638257831)) (lf 3375425)) (node (node (lf 8191210140627507527822) (lf 9298239960631389061144) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127556839309448) (lf 122604674023432) (lf 127556839309448) (lf 127556839309448)) (node (lf 7852679219) (lf 12617187388) (lf 7852679219) (lf 7852679219)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 819744752580083736) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 1134992876326191132) (lf 1368227) (lf 1368227)) (node (lf 6241738765) (lf 107758515421204) (lf 6241738765) (lf 6241738765)) (node (lf 16980549875) (lf 13556875338) (lf 16980549875) (lf 16980549875))) (node (node (lf 10403029131) (lf 963865988708352046) (lf 10403029131) (lf 10403029131)) (node (lf 16107552912) (lf 123151745286184) (lf 16107552912) (lf 16107552912)) (node (lf 118211661586583) (lf 1044957722653294666) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792886373586534460) (lf 7248478288) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12013756563) (lf 1080981571400237142) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 1008926169741606956) (lf 35737953443865) (lf 35737953443865)) (node (lf 140752589668572) (lf 990866692060708872) (lf 140752589668572) (lf 140752589668572)) (lf 3490065)) (node (node (lf 51129237020685) (lf 837753097467297816) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806208975238779568160) (lf 1135039055815114816) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1080992019110461640) (lf 103365233573926) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490127))) (node (node (node (lf 4630683653) (lf 819744752848519196) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999399) (lf 1134992876326354972) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532717255) (lf 13154115652) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 16375513196) (lf 2023543) (lf 2023543))) (node (node (lf 86321394720907) (lf 963870386754863158) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929043885775664726162) (lf 1080983764853276712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510733439179) (lf 115455969452114) (lf 121510733439179) (lf 121510733439179)) (lf 1007711)) (node (node (lf 10268893319) (lf 79169132494864) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393267) (lf 981883680853590068) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892547) (lf 134149814779916) (lf 1892547) (lf 1892547)) (lf 3522847)) (node (node (lf 846764701413228684) (lf 8855247886883911794712) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15369543813) (lf 8855401038958056620110) (lf 15369543813) (lf 15369543813)) (node (lf 7584211047) (lf 11409227818) (lf 7584211047) (lf 7584211047)) (lf 3490139))) (node (node (node (lf 11208417415) (lf 13423370280) (lf 11208417415) (lf 11208417415)) (node (lf 129205167022219) (lf 98959536521256) (lf 129205167022219) (lf 129205167022219)) (node (lf 7583965201) (lf 16376389748) (lf 7583965201) (lf 7583965201)) (node (lf 16443580601) (lf 7453367414664683094076) (lf 16443580601) (lf 16443580601))) (node (node (lf 9731956875) (lf 13423370304) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025331) (lf 1080962874132037676) (lf 134702591025331) (lf 134702591025331)) (node (lf 8389369947) (lf 7231754255613330292744) (lf 8389369947) (lf 8389369947)) (lf 1958079)) (node (node (lf 48932092911641) (lf 927851484065415184) (lf 48932092911641) (lf 48932092911641)) (node (lf 33539064504365) (lf 109963377115190) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443580645) (lf 909804095912099852) (lf 16443580645) (lf 16443580645)) (lf 3506479)) (node (node (lf 1319055) (lf 927851484602286104) (lf 1319055) (lf 1319055)) (node (lf 8486430125394151096454) (lf 107764958093380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 70926084186193) (lf 12348686392) (lf 70926084186193) (lf 70926084186193)) (lf 3408241))) (node (node (node (lf 110511187370119) (lf 13423108140) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049810471) (lf 963869282075574312) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443482323) (lf 1044957722250641476) (lf 16443482323) (lf 16443482323)) (node (lf 16846315739) (lf 107758045757508) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035389081661512728584) (lf 123158725419104) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 100617327796375) (lf 123151745286188) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353181) (lf 9127690248) (lf 16980353181) (lf 16980353181)) (lf 3187075)) (node (node (lf 6107144219) (lf 702645107706527768) (lf 6107144219) (lf 6107144219)) (node (lf 103916399665309) (lf 9298167921729048674362) (lf 103916399665309) (lf 103916399665309)) (node (lf 16577781927) (lf 720916) (lf 16577781927) (lf 16577781927)) (lf 3506497)) (node (node (lf 6509830173) (lf 109961632088092) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 1098953083654496264) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662547) (lf 134153036005436) (lf 16443662547) (lf 16443662547)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 109962102767640) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 9297969746852769595420) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436383245) (lf 127558314950676) (lf 5436383245) (lf 5436383245)) (node (lf 139104664576181) (lf 15570108496) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13624270987) (lf 1135002774548742190) (lf 13624270987) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 117661166649384) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951382) (lf 122609640030288) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224522429) (lf 134148204101712) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 29139004497941) (lf 1080987066810892384) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639129) (lf 1135039055815114796) (lf 12416639129) (lf 12416639129)) (node (lf 140752589668512) (lf 93467883945996) (lf 140752589668512) (lf 140752589668512)) (lf 3277077)) (node (node (lf 85837127537679366701088780) (lf 963853888912719896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 1080977173689270350) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943819) (lf 11140726822) (lf 16040943819) (lf 16040943819)) (lf 3277139))) (node (node (node (lf 107761535877253) (lf 109964250284060) (lf 107761535877253) (lf 107761535877253)) (node (lf 1333122668064743462) (lf 1080973872201596956) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 999912930287337614) (lf 1564752) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023639) (lf 846767996659007526) (lf 2023639) (lf 2023639))) (node (node (lf 79174300680324) (lf 1135007172595253302) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538930286643) (lf 1135039055815114792) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733373595) (lf 127550328922200) (lf 121510733373595) (lf 121510733373595)) (lf 2105595)) (node (node (lf 14429642899) (lf 1008885487810969616) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 927851486481334324) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 7453313345080875483148) (lf 1925283) (lf 1925283)) (lf 3424553)) (node (node (lf 990895282853224588) (lf 8264961083723387158552) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12027736550504854511682) (lf 8855446074954330406990) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194347) (lf 134151828045866) (lf 16175194347) (lf 16175194347)) (lf 3440993))) (node (node (node (lf 1122313) (lf 119857706909736) (lf 1122313) (lf 1122313)) (node (lf 1053944578863022218) (lf 13422133288) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512453668972421186) (lf 1004418177570586674) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 140753999134904) (lf 909830484191166524) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 11745222795) (lf 119857706909760) (lf 11745222795) (lf 11745222795)) (node (lf 134152768102578) (lf 963870381587218476) (lf 134152768102578) (lf 134152768102578)) (node (lf 6510321693) (lf 74774038609928) (lf 6510321693) (lf 6510321693)) (lf 8658067553)) (node (node (lf 84628054252200188107210760) (lf 1080973871396290576) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723570860077) (lf 8855446061760190873654) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 990868890010124300) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 1269903) (lf 1080973871933161496) (lf 1269903) (lf 1269903)) (node (lf 110514274869385) (lf 630578720997998600) (lf 110514274869385) (lf 110514274869385)) (node (lf 13577380161132323242064) (lf 127555697705016) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3539313))) (node (node (node (lf 110511187435657) (lf 119857706909740) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745452175) (lf 1135006070465789992) (lf 11745452175) (lf 11745452175)) (node (lf 14765670596) (lf 122608834707526) (lf 14765670596) (lf 14765670596)) (node (lf 16846119099) (lf 990899677409542212) (lf 16846119099) (lf 16846119099))) (node (node (lf 88520417976457) (lf 138551888207996) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651826838) (lf 117661166649388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 7453313342881852227592) (lf 778331) (lf 778331)) (lf 3285391)) (node (node (lf 10537361547) (lf 83565836828696) (lf 10537361547) (lf 10537361547)) (node (lf 103916332548252) (lf 123158724870208) (lf 103916332548252) (lf 103916332548252)) (node (lf 1621357445551800420) (lf 101160438923284) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3195205)) (node (node (lf 4362346513) (lf 1134992876326158364) (lf 4362346513) (lf 4362346513)) (node (lf 981897982089117834) (lf 882782499154460684) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315731) (lf 120959433146436) (lf 16846315731) (lf 16846315731)) (lf 837759150552727568))))) (node (node (node (node (node (lf 286725) (lf 1008895936393117712) (lf 286725) (lf 286725)) (node (lf 15100813469) (lf 85766202294300) (lf 15100813469) (lf 15100813469)) (node (lf 6241787979) (lf 122604942458892) (lf 6241787979) (lf 6241787979)) (node (lf 68727329415221) (lf 127556637229126) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 900803498022609028) (lf 810743601377476654) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 131403384971407) (lf 109963645501480) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 1098987168514957382) (lf 1761367) (lf 1761367)) (node (lf 68727329235005) (lf 990902974870585418) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1204243) (lf 1008919579315667022) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 963883575726948396) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827031) (lf 846751502105542664) (lf 1827031) (lf 1827031)) (lf 3260681)) (node (node (lf 12550627467) (lf 963853888912687128) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 1080977167783411776) (lf 532543) (lf 532543)) (node (lf 16175145191) (lf 5906235412) (lf 16175145191) (lf 16175145191)) (lf 3211591))) (node (node (node (lf 1597587) (lf 981891931351760920) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 8855274910680699322396) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241689613) (lf 14966636582) (lf 6241689613) (lf 6241689613)) (node (lf 2007269) (lf 14764703832) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 927840490224205876) (lf 1155085) (lf 1155085)) (node (lf 102816485367955) (lf 1008919572671741992) (lf 102816485367955) (lf 102816485367955)) (node (lf 1549291054346977304) (lf 134155384815696) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 1153060609606779068)) (node (node (lf 10182836931263069331460) (lf 900803498021683216) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33539064422427) (lf 8264961099116549947444) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892581) (lf 108861046964236) (lf 1892581) (lf 1892581)) (lf 3490073)) (node (node (lf 103914386186381) (lf 900815593186639896) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 1008926176720978010) (lf 1630403) (lf 1630403)) (node (lf 1126030764498567338) (lf 97867943788586) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3211609))) (node (node (node (lf 4765048839) (lf 10939105320) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532267570048622626) (lf 8043744272225569259548) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7583965263) (lf 1564760) (lf 7583965263) (lf 7583965263)) (node (lf 16577781943) (lf 97863783284786) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140973579) (lf 963872585778118714) (lf 1140973579) (lf 1140973579)) (node (lf 64324987412501) (lf 837768490630152236) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675162) (lf 120953527591004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056439)) (node (node (lf 1253401) (lf 109960826814480) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 8265069185507607035956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 846753701128798220) (lf 1876069) (lf 1876069)) (lf 3309867)) (node (node (lf 221207) (lf 109961363849240) (lf 221207) (lf 221207)) (node (lf 127007486189767) (lf 9298140915524447191126) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943791) (lf 11946098738) (lf 16040943791) (lf 16040943791)) (lf 3162467))) (node (node (node (lf 9739988966106397196292) (lf 138549404860456) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59927477723149) (lf 131948911886376) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 909834883244310596) (lf 14430134419) (lf 14430134419)) (node (lf 8389615707) (lf 990895279363031100) (lf 8389615707) (lf 8389615707))) (node (node (lf 7600842263877932630150) (lf 131954482479168) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 927843783054671916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977949) (lf 107761266884616) (lf 123709890977949) (lf 123709890977949)) (lf 2105597)) (node (node (lf 87971199107208) (lf 8855364976076177129488) (lf 87971199107208) (lf 87971199107208)) (node (lf 35738221912093) (lf 1135009369000771642) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040927463) (lf 11408850964) (lf 16040927463) (lf 16040927463)) (lf 3391803)) (node (node (lf 1826967) (lf 8265105198911463276568) (lf 1826967) (lf 1826967)) (node (lf 1044945627757707400) (lf 1004413776705437704) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140753663541480) (lf 111063291478076) (lf 140753663541480) (lf 140753663541480)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 107212584615960) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 981870486713892892) (lf 319523) (lf 319523)) (node (lf 7315480645) (lf 122604942622732) (lf 7315480645) (lf 7315480645)) (node (lf 1675403390463279156) (lf 13556711498) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 2885902347) (lf 109962841055278) (lf 2885902347) (lf 2885902347)) (node (lf 1966254) (lf 113254932676648) (lf 1966254) (lf 1966254)) (node (lf 103367511432038939215052822) (lf 122609103208522) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658288700) (lf 111057922883658) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570453523) (lf 1008923975214694486) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542185) (lf 1008923970718318636) (lf 35737953542185) (lf 35737953542185)) (node (lf 106390194929471084095537184) (lf 74774039101448) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3375377)) (node (node (lf 1286173) (lf 783709901133545496) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 1008926169741606976) (lf 1564859) (lf 1564859)) (node (lf 132506789388489) (lf 120953527566356) (lf 132506789388489) (lf 132506789388489)) (lf 3359055))) (node (node (node (lf 4630585349) (lf 85764860043292) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 963856087936139292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523139655) (lf 12819333180) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104664461493) (lf 127558113624156) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3020038157) (lf 100066497396790) (lf 3020038157) (lf 3020038157)) (node (lf 133603213598867) (lf 1080981565829988392) (lf 133603213598867) (lf 133603213598867)) (node (lf 104575551798932480008470554) (lf 1004423677276291154) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 1056879)) (node (node (lf 3691175955) (lf 900805697044971536) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550600218) (lf 109963242897460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 120955675049996) (lf 1876131) (lf 1876131)) (lf 3408159)) (node (node (lf 121506840682637) (lf 7600869289869380583448) (lf 121506840682637) (lf 121506840682637)) (node (lf 1459221259480481796) (lf 1135030264822464608) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8389500973) (lf 108863060230186) (lf 8389500973) (lf 8389500973)) (lf 3359067))) (node (node (node (lf 13355786375) (lf 102265520603176) (lf 13355786375) (lf 13355786375)) (node (lf 102816082649227) (lf 8855446047466539712540) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434513) (lf 1564780) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577798329) (lf 909828287046959160) (lf 16577798329) (lf 16577798329))) (node (node (lf 5301723147) (lf 1080966176089964602) (lf 5301723147) (lf 5301723147)) (node (lf 64325524299797) (lf 963869282075574316) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510321755) (lf 1099005860212703327) (lf 6510321755) (lf 6510321755)) (lf 2023647)) (node (node (lf 48929945329673) (lf 900818891184701456) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738222026797) (lf 8265123228703135580212) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 882782498684698636) (lf 7852630117) (lf 7852630117)) (lf 3457325)) (node (node (lf 86441664369572614215221262) (lf 1008889885857677336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 8855446081551400173658) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855513644349823500462) (lf 107764488110136) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260777))) (node (node (node (lf 9740061028098951421956) (lf 102265520603180) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1351139265865949196) (lf 98960341893160) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 133605361344659) (lf 107758515585092) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599019) (lf 909834882774548548) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035172900632860393480) (lf 113263121031246) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 13422297132) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980386013) (lf 9127526408) (lf 16980386013) (lf 16980386013)) (lf 2105569)) (node (node (lf 101165808427144) (lf 9298122862643030704144) (lf 101165808427144) (lf 101165808427144)) (node (lf 68723570810925) (lf 1135017069743407162) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911047) (lf 13153894420) (lf 16040911047) (lf 16040911047)) (lf 3408193)) (node (node (lf 2214830105) (lf 85764860084252) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 1004423672310235144) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 120958896275516) (lf 7718199347) (lf 7718199347)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 837759151089598488) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 6862999529118679597084) (lf 1400995) (lf 1400995)) (node (lf 7315480589) (lf 115455096930324) (lf 7315480589) (lf 7315480589)) (node (lf 2007283) (lf 14093533264) (lf 2007283) (lf 2007283))) (node (node (lf 11476770955) (lf 981880387217866798) (lf 11476770955) (lf 11476770955)) (node (lf 1966224) (lf 131948912050216) (lf 1966224) (lf 1966224)) (node (lf 135804116066455) (lf 111057922941002) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245757) (lf 134148203937872) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161240211) (lf 1135024766928781398) (lf 14161240211) (lf 14161240211)) (node (lf 11511056563710483300376) (lf 1080983764853276716) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 123709958095008) (lf 9395404812) (lf 123709958095008) (lf 123709958095008)) (lf 3522833)) (node (node (lf 51131384569877) (lf 83567179038744) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601592) (lf 963883583377424462) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742795) (lf 107763280150566) (lf 7315742795) (lf 7315742795)) (lf 3211601))) (node (node (node (lf 9463472261) (lf 837759151358033948) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 927851484870721564) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 14966882372) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986667575) (lf 828753596807315494) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321394720901) (lf 963877534855512118) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929061900174174208146) (lf 1135026961187029032) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003542139091) (lf 1098993765584724050) (lf 138003542139091) (lf 138003542139091)) (lf 974959)) (node (node (lf 12282175639) (lf 109960826781712) (lf 12282175639) (lf 12282175639)) (node (lf 103916399583387) (lf 1008905279020466228) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892515) (lf 6936741460621285212172) (lf 1892515) (lf 1892515)) (lf 3162407)) (node (node (lf 990879889489084556) (lf 9297969744653746339864) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1026930679425286276) (lf 8265123242996786741326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584211023) (lf 120957688315946) (lf 7584211023) (lf 7584211023)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 113260637044776) (lf 13355901063) (lf 13355901063)) (node (lf 837765199679471754) (lf 100059182366760) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192721) (lf 882796792805621798) (lf 62128917192721) (lf 62128917192721)) (node (lf 17248886969) (lf 882808886426894396) (lf 17248886969) (lf 17248886969))) (node (node (lf 9731956871) (lf 113260637044800) (lf 9731956871) (lf 9731956871)) (node (lf 134702859460787) (lf 1135006070465789996) (lf 134702859460787) (lf 134702859460787)) (node (lf 6241869853) (lf 630578719991365640) (lf 6241869853) (lf 6241869853)) (lf 9445859000902036996286)) (node (node (lf 48932092846089) (lf 963880281084444688) (lf 48932092846089) (lf 48932092846089)) (node (lf 33539064504349) (lf 1008906378532094006) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241477) (lf 909804096448970764) (lf 15638241477) (lf 15638241477)) (lf 3162419)) (node (node (lf 1564833) (lf 963880281621315608) (lf 1564833) (lf 1564833)) (node (lf 8486466154191170060422) (lf 122609640030271) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 111225898279995991999184976) (lf 115461069619256) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3457393))) (node (node (node (lf 84122371432581) (lf 13423370284) (lf 84122371432581) (lf 84122371432581)) (node (lf 11142328850567594852366) (lf 981883680853491752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443400389) (lf 107759388057668) (lf 16443400389) (lf 16443400389)) (node (lf 16846315707) (lf 990899676335702084) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035389081661512712200) (lf 123158725681248) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 7010591510958326464662) (lf 131948912050220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135030266232520860) (lf 6789149491433807593480) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3195139)) (node (node (lf 3959644179) (lf 6641530511643681980440) (lf 3959644179) (lf 3959644179)) (node (lf 139100906021045) (lf 113263120072768) (lf 139100906021045) (lf 139100906021045)) (node (lf 15503777959) (lf 14764703764) (lf 15503777959) (lf 15503777959)) (lf 3522881)) (node (node (lf 2214797329) (lf 963856087935942684) (lf 2214797329) (lf 2214797329)) (node (lf 120410416439435) (lf 76972189450252) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662515) (lf 111063828348996) (lf 16443662515) (lf 16443662515)) (lf 89619861667856)))) (node (node (node (node (lf 1204363) (lf 109964250251288) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 837755296893321244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7315628113) (lf 7248535572) (lf 7315628113) (lf 7315628113)) (node (lf 16443662517) (lf 884816) (lf 16443662517) (lf 16443662517))) (node (node (lf 11476885643) (lf 819754099167117364) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319405306755432466) (lf 119860189937704) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553853078) (lf 14965997648) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664395965) (lf 120953527566424) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10182728842672787832836) (lf 1080987068958376032) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416622745) (lf 1008916279371497518) (lf 12416622745) (lf 12416622745)) (node (lf 843877) (lf 97865930522636) (lf 843877) (lf 843877)) (lf 3293461)) (node (node (lf 85837127663781805736280084) (lf 981868287690637336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 1135020369217814606) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 11140792358) (lf 16040943787) (lf 16040943787)) (lf 3342675))) (node (node (node (lf 1105927) (lf 927831143905607708) (lf 1105927) (lf 1105927)) (node (lf 10920940896786378440712) (lf 1135017067730141212) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1071978770998050958) (lf 778320) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023607) (lf 91266713518118) (lf 2023607) (lf 2023607))) (node (node (lf 85771571798154) (lf 102265520652346) (lf 85771571798154) (lf 85771571798154)) (node (lf 31339638579221) (lf 95661806960684) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407855819) (lf 127558314950744) (lf 138003407855819) (lf 138003407855819)) (lf 2105591)) (node (node (lf 12282159239) (lf 1080943082922639376) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109979) (lf 963880283500363828) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 828739302619283468) (lf 1990851) (lf 1990851)) (lf 3457321)) (node (node (lf 270363) (lf 837753097870065688) (lf 270363) (lf 270363)) (node (lf 12027664488512300269574) (lf 9298167932724164952142) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194343) (lf 101167015591986) (lf 16175194343) (lf 16175194343)) (lf 3473761))) (node (node (node (lf 22541129293831) (lf 123151745089571) (lf 22541129293831) (lf 22541129293831)) (node (lf 8633913991695749628042) (lf 113254932512808) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470404365078690807826) (lf 105015709139000) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 135256306679992) (lf 909830486070214716) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 13892706443) (lf 119859854393408) (lf 13892706443) (lf 13892706443)) (node (lf 134153036538034) (lf 1008906378532012076) (lf 134153036538034) (lf 134153036538034)) (node (lf 68725987057693) (lf 91268592222216) (lf 68725987057693) (lf 68725987057693)) (lf 8658067521)) (node (node (lf 84628054252200188107194376) (lf 1135017066924834832) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723570860061) (lf 109963645550650) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 76973062357004) (lf 7047274567) (lf 7047274567)) (lf 3473719)) (node (node (lf 1564827) (lf 1135017067461705752) (lf 1564827) (lf 1564827)) (node (lf 128106595147913) (lf 12818907144) (lf 128106595147913) (lf 128106595147913)) (node (lf 13577380161132323209296) (lf 12348915768) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3178869))) (node (node (node (lf 684626317392527492) (lf 123156241842220) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452267) (lf 100059853537320) (lf 16040452267) (lf 16040452267)) (node (lf 16376365266) (lf 945864779774967878) (lf 16376365266) (lf 16376365266)) (node (lf 9298289549712696230074) (lf 909835983628353606) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731940489) (lf 138551888470140) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 119860189937708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 828737103596027912) (lf 778327) (lf 778327)) (lf 3293443)) (node (node (lf 12550643867) (lf 810731499300388888) (lf 12550643867) (lf 12550643867)) (node (lf 138551150198964) (lf 131954818023488) (lf 138551150198964) (lf 138551150198964)) (node (lf 13282160193960349040680) (lf 101162317971476) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260741)) (node (node (lf 6509830161) (lf 783712100156801052) (lf 6509830161) (lf 6509830161)) (node (lf 1053955576127045770) (lf 1004411577950584844) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846315699) (lf 13154222148) (lf 16846315699) (lf 16846315699)) (lf 107212047908880))))))
set_option maxRecDepth 524288 in
private def p29350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x110e284844284af085c12b425b842e096a12cc21704b10ede1d283b68987141426144038752100a1fec3a907f90fee1d483fa887b142421e443b8a1210ea220c50908810be61c882f885fb0e4417e42ff87220bfa1a4c38f06910d0e1c7834286830e3c1a0422f842a08ba115c215045508c610a823084bb085c12e42b184320ac215ac219056911c61d584708453085411443d7874e0f5a250c5070941127e283849e893b141c24e42f787220bda17dc39105f50ae610c82b88567086415942b784320ada1ecc3a707b10f561d383d487a30e9c1e843d3874e0f4a1ffc3a907fd10061d484008933141c24c449b8a0e126a265c5050995131e28284c6898b141426244c98a0a1322756c3a91d59145e28185168a2b140c28a451b8a06146a336c3a70cd93d1618e8f8a9d9b085c7a245438a863daa765c5071d9506f610c81bc9b630e44766429d842a36c2092c109053a3c9c0924fa18f7a1c963f387249f3f14346ea4f9d9e6a0e7a7cdc10b1ef11cf63f3873c9ee704e47b981668f471f0c3d1475d8fce1d727ccc05103d93e5e3078f95873e3e4e3c087e29f2304247bc4f8f8e3e1f8a7c6c04d00b20fa2336c0590aee0f621d7c2190ce619b415c40e181c20374014439f873e0eba00ec535003a08b27c5c3910c7e04dc17d4f8989f61b94287451989de14627aacf810bcd2d565aa8f55130a0c2c5404f55862a3d525aac9c716aa0c345464f8783e60d440b9819e9f0b062406a81ec9edf08047b74f838ce60d0a289c4fb0a253e062df85bd0a893dfe1c8813705ed3df614185e3051d3dee35f86c70d413de61cf803502463cd41d74f7787560e942404f758a0e19141e5849e9ee7141c7598f5d0c8a127a7b8c6e91dce3d6c2a24f6f89f61b942878ef31d613db61d485a50a893dae29a801d045d0d161c783449ed3082c28c47498ed61d227b3c015003a01fa7b2cf5b1eb93d8e00c807e9ec30ae4014824f030e0d1a7afc6c10d4d3d76026822e9eb715d42b886d6853b084c14e4f59840605927abc67306893b9e3748ee69eab26ec18489c69ea7157c0218f518b023d3e0358f4d8fa21c263db870882db08240b64f4b842a15b41154f49819609e21a3c38f068d3d1e1c78673068d3d162d280a304b93d0e2e585c70a893d0624484a88a3b1bc428e4f3f8d8e1af43304f3d8272127279dc1d103b6059a3c0c7b70f013ce60e881db02d91c7e3db871e9e6f17942f186d69e6b1e0c390c76b0e413cce29885330cfd3ace2bb8eb29e6316e41c680cb04ed3cbe36d86670b52135434885dd0fda1fbc3ea439b8dba0e1c100836907353cb636f83989e5713ec37084570a213ca62f6810902460a74793c7570e313c9606186e70dad3c8e1d385090a0e0f62790c64f0cae1b5a78fc14f0245024604882488eaf1fa43ab4f1d8b5a16a458d4f1b84123c6606d81049b2f373c1198d9682df37fc2a78e0082d705ac0e9816e9e2f046423842e787160b9a777c3871ddd3c561758eb29e2739d42148d5a9e2302641fe4f0f830205f41fe4f0d8a0e0504014817b03d93c2e3b687518fea1d42784c1d703d204120cec4fb0a2206743dd87298fde1ca2061c66f0cda151205fc0bf001e030a116c21504593c1e04c83fe9d6708547594f059e0a39e46a68e6c9e0b3c14208840f1abd3c1674484291aa93c0e2d083ff07f6008433a85449e0307240794eff82ea12ca6a6c417081e353277ec5b90bbd10fe28480e5087d3bee04c84009a1319d423484c699af3424687842919ad3be677c8e79084e357a77cc4250856353277bcd5d1d3210a473b4ef589f6080477785111de71dd43e0c7c30f813bc61c583091ddf08041ce41cd871608742dc8279039a0ba2776c20902cd3bae335817906593ba61c7867b1dcf16f436b4ee58a0613c428c4ee38a0a0e3c33e86d69dc3162c32c46a58c461a920dec60102320ad20ddc1bb03a206f276fc565008e0f0a12fc09f0a6e14d4298825f030600a2382c7eb0e093b7607482908cc719cc36b465f8cc61afc32f4edb8366030276cc6e90d413b4601b8ed09daf080c0b44ed5866e07b2769c0ff017103f60d680fd01713b4607f80bc9d9f1a1430846fd8dfa1f843084ecd8c92050c17d4ecb8c92050c24e471d8fa61c72397c1cf0f621fbc3974ec98c96194436b4ec780760eda762c671098d3b0e04b80b8810f085c6704085810e00340424ec18a0614723a0c3a90e8136c62b682f100aa08ba3a0c5a501460ffa39bc5810e821cda21fc5cd087d1aae6d882631bcd1aa635486bd0d553afe02b80288f0b142421f400384c6000a37ac6f50f091d063f487ca81d703ac0168d728b2f16642cb8db0800f1fa43a04003800e000c2cc82488f9b04e40f6479d8dfa1e7237cc6f90f991e1e37c87868e731fac39c47e58fd21cda3a1c7e50e853af62b085809d771efc389c7d90e25050609e814100513ae609f813b00513ade09a813300513ad63388181098d3ace02c822e9d630e1c1cd4d0d884a3432757c13702d93ab60be818108013aae2148e549d53085400e853504610b0675482c11d550af66ea8de9057a3712160c2c11be93aa675482cb057a372a160c2c11b813aae6e68ea99bc20b146df4ea7975a114c4ae4ea588a2111c5cd4ea380a201540f6403180623a8c0158d169d47336c018c02d0062334a750c2010731) (ReplayFast.packedGroup 6 0xd3c1228ffc9f870804197c245069e19ac0bc8fc3065e1d9c3b7474b9f8a09b213bc5b9069e0914136874b0e9e1d443b9827703863f3a84ecf0b04ed3d1e1bc8f46a13708047e14ff98cd63fe284cc245069e09b43a5874f0ea21dcc13b86af1d61425e222845312a942560bf8f569e0307c438a872b1e01424e06681f1089a408475dcebb01e53ca637081ff1e511cb639680f2a12300dc05c508f88c61272111c041044542362d1825ca11707d42289020a113199c3485087886242163c987bea10705ec0db5081825a073a83fc143093d41f67b2868e9ee31b747b8507b88c61b1c263507987560ea426250778c6e0b9a83ac18503d941ce35e86c120e31324837c1dd0f0941b60ee84c8a0d7118c76550698df61d1a833c6b30d214076103901ca0cb3d94287506386ce4122830c7250ee20e7282fc5a50f0941762b983d6a0b7083428e50598de2145282bceb307d541561069028a0a716bc7315051841a145a827c6e90d4d41363d787ba9dcb081c3788ee4a0971dac25950499d620684823c72b0ee9411606680f29b0306546c04f298b6e0334794504382fe06e2820c0b71e1940fe0bd817d005140f60f682f505111cb6389872ca0771ebc3c84f4782fe3d1a81cc17b037140de35f86c70d4d404e36f8369202540d61f890338b7610c22fdc5fb0dad40c62dd8276a05f1dd43e08512a05b19ec1a3502b8ce2139435350298dd61462813c17306a206827f3c36b1fcd409606580f2a0471b34144502189be407e36e83c29dfb1efc3e387130f721d4406585b91dfa1f4c11b80f4a03b1bc428d47cd8a0e1f3280dc6df20333ac480bc691202b1ec43b7501383fa02bc8004fad8dd63eb27e0c2011f813ebe7d785dc9f43144c7d0815ca0231d44387500f8cd60fc4259500d9d720bf2805c67d0995402610d82e8a00f118c265448f8c6e04c4247500588ae3f02801c13705f540067588fcb01e50abe33b8183055e0d227ffcfb50bb93ff60bc866b065d3fee30d86a09ff305e42594ff783aa078c0b34ff5826e0bf27f9c56d1fdd3fc61e385449fdf01341164f719ee20f0a780cf0103413fb60df832e9f631bc47d84feb8b86179a7f4c12d02b93f9e36f8eb09fcb06042644fe38aee0f5a7f0c2070a2d3f7e0ee81049fbb05d426c866709653f6e26685169fb3081c27885169faf01f478d4fd5840606da7e9c3c5087917861e284410d9a127a2edc5e10d5e176a7e8c1f31f9f1b8c7584fcd841a3b027e5c7150ee93f2610086e51d621dbc3a6826904d610ac2118fc09f5b13cc7d64fc79d6209bc7e2c74f0ee53f0e3728eb09f831b947588fbf9de60f0a7dec71301e93eee3e385de9f7305cc0d04fb7813203027dac7770fb93ece106851a9f63083428c4faf9f4a144a7d6c2070a353eae39387749f533cb40404fa787863e963e087da9f4716ec13c4f978ada3d727c5c0f50e2f1c5c2ef4f858f3a1dfa7b9c5d1052d3dc63488f658f621eea7b0c20b1d813d2609b81689e5b012402581ec9e5303cc2ee87178e2e1f7278fc5c108813c0e00b807e9dff154c7cb4ef98406059a77bc5c10bcd3bd61e2849e9de3033407a4ee782861924765846505fe046415b4ee18dba137c2874ea18eca0cb26a6c1190c020ada3fac7b10d291fce10a8f708fdf08647b047ed842a3dca3f5c2151ec9084e1098f28833b07d40ce47e9805a3c7a3f3c3871de91f8677c8ef68a33140c28c47d98a0a3e123ebc66f1dcd1f4e1c68f488b370e1c79640918b3602423e4c4fd1dfd1f0e3728ef08f6f10246a640fd806e03f23dac3a91e051a9631d8ee08a231b9c352439d870e0e7213bc38d04ed091e108824684970844125424d84220932124c21104910f0e27d8510877b0e841de438b87420f0a174c38b05d1088e10782228443083c110421f841e087a13cc38d04f10a7e109829e8ef30e1c7504399870e0e621cbc387072d0e561c3839488c30e8c23043bf87420efa1e0c3a1078111761d1845c88bf0e8c22f44af89fa12ba259c4fd096510c628084308e031de438047778ef21dda38bc7790e2d073e3e181ce8e571f0c39547958f861e523b5c7c30f691c563e187148e4f1f0c393400b8ed6002a385c76b0e151bee3db86fa8f571edc3d5470d8f6e1c323e3c7d90fad1e4e3ec87928e9f1f643a7473f8fb21cfa3acc7e70eb11e863f387a08f631fbc3f647af8fde1ec23c6c7ef0f191d9e3f787668e9b1fbc3a646bb8fea1aea37fc7f50dfd1ea63fa87ae8f1f1fd43c747658fea1d923adc7f50eb51e9e3e987e08f331f4c3d447638fa61d8a3cbc7eb0f4d1cd63f587968a4b1fa429243898fd20e22399c7e90f311aee3f986ba8a4b1f1c29247318f9214920e7c733039d1cb639881ce8e031cd40e746ff8e5a073a005c70100151bee37f800a8def1bec00546f38dee002a1c4c6f300150cb61c4832c865f0e2419744b189fa12c2248c4ff0921123e27f848e88671404219450f89f6143a7c4c2011f113e0e1c78f829d8b1414762451d8a0614727b4c5031ed13d7e3648f5e9ebb08547ae4f3d8a0e3cf27b6c2171ed93d5e1c78f569e2b15dc78a4f2b83fe3caa777c6e51ddd3c3e1d48f0e9e230ea47884f178c023c5a77dc3a91df53dae1038ee49dd70e247754f0787523c1a76fc3a11dbd3b1e1d28ec69a1314146844eb589da3ad2144c3930511)) (q (ReplayFast.packedGroup 6 0x1b841e187b90f1e10c41f983f117410fce1dc83e2819f133423e40a9815231240a78be0815307640f38167183a0ee42bd83e9186e153401a839f0f061c2c390877b184e1b0c28185070d9e141428489d713b227544ed881b077646345f780a9020e042c0848c5d0bee1984315913281530eec1d084f9023e033c1c481f502ea0fcc2458bd917da32ac033848d089a02a4396448b89f2122c2448bd70e5e12ba5f7c1d903ce059c28189db0a12275428289d90a0e00d41cf87830e161c8430284750bea11c45f7810700ce3de408f8623089a40844ef518d8a0e141426684d308fa047c2fa810708e1461601b9184986330a41618c30a30b0134659517d888e2a9a60ec5070a123072870c10b21c145ee01b80ff010145ae23884809ec70bac15a801922713316311838498eb141c2848c74997f025c12d4cb381fe01fa651c5050a123c42292c2110a921492307c5eb0c1d011e2178046990b15840208237044131d62b0855f183b309c3368c3898170804372839d1de63e225f9c04d0105278e0088f62878331d48be8477196632fc4f18c1d029e2fcc8c98c85091211e46628ca30a1a45ac2108c0a808f011c2b283c0992b17bc2304c7598ea45ec64a517d8d8633363678658992b45f464a49e3999a278c63a9185231945b60d986a293c7465465989e322da079c0ec8cbf02ce12248c98c84a32b33348c28c9508e6104c66251938a0e14248c946fd8dfa1dfa8c9c04f07ba0f4a8c2d1851966141c282850907fa0fec00f91918a7211c28c2c5050a1246147888c0aa31f17dc15b5185999a278c8b681e703b232fc0b38489190a46141ee842918e9278e4f18ca2a31b103c64a49e38da61b0c28185e713c6111422389e893c7140c28489e101a311444f140cf819e03441c4518b8f621a328c4d0150d19461e28385051e2d461628385050a120f441e98531002e100a8c1c33106f946060918f8f0c2145fe35382d90d4140c60699030a2d7141c2828503178614245d98f1122d545de8b883c29e6b3cd408f516da2da45da84ec0d30b7642728bec405194545ee28285091e22302c2148ccca2f3140c283850922f225ac2228960a2f3114c28185070a1211245d95177a2ee140c283850922f22ecc2238ca2a2f345dc2288ca2a2ef140c283850917922ed42228ca2a2eb3eec1ce51738dc2115c79591719f4a177a8b7c6e3072d45b636986c30bcd3eee7dd8772a2d70fc464a516984021b9433384d106ca43448b3d0150d1d45961f18082a2c70bac1904f1787563c5a8b0c04f07a5457e36e8694a2bb01f414b515b8cfa062c1a350198dbe199c80c4fe380b23f8a7abc3771ead42c68588a36a2b31bb433046638dd2198a793c1090bda0b1c0918f27053d3f7e0e88fdea2af108c6765155841a42da8a9c0470441454613d822ca29f15ac1ea514d856e452e29c825ca2931bb48a3c659228b1b342f35143866209728a0c671098544fe2d28400a27b0604265513b8abe010c1e0513985d608ba89bc6730d4544d62b082228e73157c2c046f38e721bca899c2eb056944c631786a2a25f0f441ec804f07d944b631582dea09307cc824406b829e01aa895c353159144a61b58aec986730cc627841b1879449e008801f017543ee008801f01813b3e2f58ece984b1b543628c2521f5449603491239e9a15fa890c55f0afd447e0858122a21717d42a250db87260a32536d0db14d914962cc8524984b442c612511d801a0eda88cc109058e446488dcf8f0fd144662a582c721bd445e1c5852308c1445623091138f3a1e22888c50101a6073a887c62b0cb1425e84b8b9b0892256a886c57700b208c2885c39107263d2a884c5930cb1441e00b80baa20b055c03551038abe0ef2880c4b51df543fe02783d6a1e7063c87950fd86be2b8a87dc39321b943e608c8601057143de1f090f580720eda879c681070543c609190ef9f1e183a876c351165943ae50c8a1706a62872874c09704ad439e2af90e580860e2a871c56b07ad043e2f7810f08c143860a88122a1bf17b430750dd8bce0a3a86dd0db06120c344d550db92fe0c2c53750d98d8a1b4432c50d783ca075c0b350d5863e05a2869c3910726013411450d186ca166a173c353026218dc14d830305ce166c3ad876ca19f1b8c800c1fd200117ee2ff85fa8d2319a434850cd815a07c40d050cb8ab23b1a864c6f11f65431e30d862d1e8543160ed84caa067034c819507d8272059a810c4d10cce1b740fa902106e241f2843c1ff019a421c2894ebf83da044c75f50c3831619f426350c18dce188c32e50bf8dde197285ec0d501ae00a20bec17d02f642ee03b807100513f2e7e5839c865b05cc334832ca1731b7426883c29d0f133c1f884451d0d42de3778ec0a08b07fc2269044a16b18dc09882e8a167137c0d050af9eca1a52151ceb900520a8c17d4d059a0a053c6bf4f1da15e3c7458c50b1889628f2857cf1d0b5e2f4a856c5ab0d293e860fd8fa09ee3199c7b850ab83f605727f4c1fb1fd1045e298825c8227045c08981eca1533a3c6b184111cf5293626d84dd099e29324f6c5ad13d9429e231849896e319a43338b70a14b05fc1ba81b4a14707e41b286df06220e62850c6df0cce135480c509f871e05fc0f6507782fe0d1a82fc25b0b8a417a7c9c5cd01ca1102305cf930c153ff609890769f8b) (ReplayFast.packedGroup 6 0x1fcc10b8219249d28161b1834d1409494e17d82f9027e08b20acc6dd023a137c0ac450f8f7a143a928c6c90d9a0ab4927d24f05fd3b160ed8ec487d3126423b83e8a49f076c1a4524d85420d128dbc631236d492e10a821905f1067e2cf8cbe82b307bc28787bd0f761c94394819f02b1492636486c106f61a8a923c3c52451322e2e48c8aa48b1814240524385520d12920ca1306d62c72208ce5f0822396a91fc0150046030291ec371140d48ee23490268c3f1b2436684650c3e180a91cc3ab074e126291bc219075618042a25235901a203c2a2488190fe22042a2523383520302918c137063a05b2917c2c71b8d48b636086cd0c320c6c32e522b8282127a914c4650931489e2328ecaa44b082c28e4fbf84021b9426d8fbf061e4342911c0b10e5947fe100836323fd488604d825aa43f11145cf503ba32e40ec81a521d8996076c250521b86d6284290ccb01088a2bea832c4db03f6419290bc6e503f2136c7df90a2a42b13b47f25213854236c28afc14305fd4196832915ea4231b043668658a41f38846b982c71b8948363d8915ea41707442635209840a3252903c4df06d646ea8fac44b03f647d2902c2a11ead480e0ed82fe9f7307d41ad8fb8a3ff13748ff52018dca47fe7df8778a3fb1b8428951fb825605628fcc4e5099147de3ae82e8a373166c80a9088a243010c8dc9120a3eb1b842eb8512a3e70ec4319855aa3e304540f647f58fea1dba8f7c10b08c1454e0a182fc8acb15948a951ed822a47528f5c1f322630dac2cd41c78f5e1dba0e0c44b14c906fe19882dc8347068c0df81a482bf1b24360913082b7057c0e0815a833f071c0cf51e982121fa28f3c1b30709479649f893923c7112c49e51c3880a470a8f0c055045d2a164c58a9706162a128efc4870289472e04a91caa3bb353417f51db883a34ca5c3cb91088a2e1a8ecc4a31749475e0c583489bfb37f470a8dff081a38c28e4c059045925c602a91c892cf259c2228970a36f1b2436091b6a3ab0ccc15b51d3801e005c04151d1809a012c17f5107801a441a8e7c7710eb20b428e6c31114b5472e0d380b8a3930bc411751c782c2127a817c201205d471604a81a70181470e7838e14a3830cdc12e419b82b2071c0cd51bf836602fa8dec4f5017d46ee7c48ef30ef140be372902f0ef146e67a68068a36f13bc35051b5822611c28d9ca6512fa128c5304dfd9c2237f42098df69c23103c2128e10a3630f7c027914ea35f113458545d78f7e1f1c2eb4aeda35e0d941a68aeca35f2b8c1ac8af89a8b35142078d42a35b106c2118d24a35737e42148d2a882310446a451a9812e02f28d3c2050369469653385af1579468e01a85ed1dfd468602783d4a33f2af41b48a96a33b17b4084829ea3372a641b989f2a33329a44f7836b14b5434e00b825a97431b7c5d04ecf859e3b3a7b8c4d11ee1421e2269086a15b1b6c8564f29889e3ca2859c1f521651fae86987ea84270b1c1094c4d83fe3132397c4d30e5d198e1c78662a2230e34888503581a640d28cbc179201d40160ff900484930994124519586ce3f4289ac23722690cb61af832c9fcf07cc7f34091842202423bcc6e50ef1464e06d8f1e9d6b141475a518da31a464c46883511085464e1a9836b106d463645f88e906be20e28c2c219042e45e61bf9165870a45460bf83489f6f00ec7db4249811a166412450f78aa60e7a865c4b5080141fe324907ea15f159c2b486d6a14315b48a8508b8aae43da842c5571d8d418e2759062a0eb139c80e443387864214219506388c6409a825c6e10b5242bc84550278302131a810c1db03a606da7ccc56f07a93de602981ec997735d41618dc6995f081406b81ec99573d6c11781351f3132762fd82b6992b142406d81ec904b07e40ac4823904620942a24c8b8b8a151262ec6c90f09313606584571d763caa604c1f50dca418a3f3c6e50fcd300e2d586db0bb92fbe04b825c97db1b0436486a097cf1b9c32c4bd984121f6485d8bd78a0a41d25d0c4d50cce422485087f1037e412a4f2c62b0cbd1cbe0ba872e903707d40cf477b83fe113485c472f83ea0682396c1f3204d122e3e287771ddd052e1638c28808b01140a5848b180e11e465d842b1981122e022814b091611e4246cc091992108c650448b983a052c281850703b2078428284cd091612240db848d09ba135c5e1448d8a06141c2828a47099e2922245c14b008a11dc60184211939052e0228477183a15ec65184790296432c246848b1916101c64e448b88ee11e4865848d1826328c244872d091632242098ca48e5b079c281850703b214140b3872d17ce053c4f284cf13cd1cb628185070a0a12b45e184db0c462f1a246ccaf09120ee41f58ca1091703fc8bc414b808a11e465d8ca3191e101c64f4045808a304a067c73308c1011661b80451892052c06743f385aa0ad20a5d1870a9a00d41cf877f0f3230747a08c44819f30746248c370a9a00d41cf877b0e6631046148109019e11d420c8c4c819f31142448c94815317d42384045984e02a460e83b90a0e14142bd8147008a17d42388011009a4592022cc49028e02a461b8c1d184e011424491851806107464e4045819e30dc60e83b90a06141c2bd804507c62e8a022c54d006a0e7c3be86f902961dec37a8c75077a0e2c02285070a0a15ec2be85b70896))) (q (q (ReplayFast.packedGroup 6 0x1284987c1db098d07060e08a669f2b154c01a8f950c2545f6987845122f94c4e9898e2a9c9b39346ef415f8d9a057c2f192f8a63f23b45b14e2f9c5e33c22b8c57104554c2e98592d69717128c5c5531d96ae0c344e74fa78dc23e9c2ee52d5a5aa4b5a2ebc6e10bae0f0a98dca9b15462a84225931691db4c3447692f6a6332bbc3f38b00a62f2a343f38aa09c9b4c442118d209a833504728841d1c994c5613f828ea5cb377c9728cf482bf057c97952e5846636926e4c26504ce36aa476c2652535057e0af86810d921b0431286a3051e0b4c138827f1b924c544768ced0846334a476c2bb262e4b9412484230e8e35cc4768dc4a61b4c3466952e59b4e359c9728dbca62f0aec68b8d3525ca347a98ace19084634b2989cdb504ca34b26e4c681057637247154b0b963211145854dc999ea35e46e48e3525cb04242f692e4a62334ac1328db2a61f2aa42228ab8a61b099467041c18382297a6d1c4230812355a5b1cda319e928965128b62a6173ed42ec5309951a29741b389f49f9f4b547e75307840207d44f9526ba4d6277296acfb525a94b963f48f8f0c194b165138af6a53734c411b8d1a9c5f38bc11b8da0a4d3128c5da526790162164251886082bf057c369c6d50d921b4c3668f37247f18c48f4c6cd17cd46de2048ceaa0d3384c11b8d9a9b47369411b8e3299e701040218d988e5f0dec06046a785c20bac16f461f821641a20afc6c90d82057c30f86a308f21a9a30fc63102be0dec1d2872f0d921b0436686a125c611cc32e82d324d246da0afc6c10d92499c312837b0e5e057c36086cd0cba0b4c9719281247e0f9414785cd1e86187c9554cdf9b4633cc66f823519c5368e8f482390466368a8f4cd93046e37728dbcf43051d45de2b8822ca163387c7dcc40f1c1527662e6828e934f15c4141822c91db1c7c8f447f3805e3bfa397c15f0762057c2c892c48c5f33946f882371b290cbe4ed8999138e27044d3832f13b118764ed87e7138d057e36a86c90da61b343978f37051645dc0af837b25c648fc30e862f1f71187639786c90d9a1b543698f3717cd057e2e086c90d821a8c0af861d236e007497e92b1216223b422288f4803b1b5436486d30d9a00743f951b790a6215485851779f621cba858c6c90d821a8c0af8fb98c3a3e025b4c35125c91cbe8db80a70d921b042d886cd051e1734312865d063e492435186a117ce0c0493f929b069613342bd84e922ee4bb490c83950eea1cac96e90b10e5e3ee45b452e995ee1f9c58c5177a60e4ba43709176a5d328ec9748b7ca60f2dfc982c7e717594c0e6ea930199da08cc6ce52ff8b8a3bec95252fda5ea33b297dc44517394be63128be6a5ef36e411b8d90a5eb387411b8d9ca5e71b0436692cea5e335d40a68dd8a5df15440b74b6396c628c2962c62f0ab528865108a2b15de0d6c5af527fa58a49fa8bfc6c90d8245fa8b8c6e122e14bb65bf92eb88a22df2974cea51f771b8c7dd8fd0a5cf1d448184b6396c60d6c57a416584124b240b24a2194420d9c1a88ae4944328241a78a20a5cb05cc824529b8d921b041bb92669c9f35042058e4ea4ff4a6c93f4aeb8d823f32513caeb14260d3c51352e38026008406052e1840207e44ed52df9d4a2eb296eca3b0e5a2daa96dc4510fcd4b6621788eea4d31b243669268a5af1b8c1ce52d58dc61772969cfa50bb53ebe3708faea5970804779c6e50a263bcc84d4a25a59628941a78a108bb31b8c2ec52d18c4a196a967c6250cb94b3637185d91f6a3f3a575c36706a22baa965c36706a22ba2964c1d303c604127e2cb6b174e3f1458f52c7874e0e941f252c5a53607e40f9897a96eb2dd41a9836b14492dd65ba835114a14b0e08c8480a583199c0ba84d909614abe3648183255e0d22954d08f09ed49660c292a88feb0d943fa9258a57f0ad429f8eb6a57b076c0f180a51d6d4aee27486a08feb13843fa52b987e235521acc35706b228d20d2c11d03492ef62248bbca56f080428951ff8dca47fa95ac4e50d414ace0e8851a833707bc08e819aa48f1b349238c8a80b70f2402d4ffb8d921b047fd52b191ee1114477521d8d921b3490e526ba4d6276a8eac6d50da61b3417f81ed23aa4abe36a86d3022247c2956ca3116c60d7c5c952ab8ade0f62954c46b09954a9e2fb82b4a54b036c21e52a3888e290a950c173137d4a7e06b805aa53b119c24e529b840207d40fd8978a53315bc1e8529781ae04fc02d522ba47248aa94ac34d06c60d94514527f939e07bc51850478bee49fa0d2c36324b2411c0d24b87970e11442238b84a52718b45f652918b3a0ffa947c8d5107a0d8c452528d812a024c0f6493988a6111449c4ed58daa1b4c93892211da94a2e2cf825aa5130a6c7fe51c7a342471a943c09f03d93d5e1508f5703b60bea942c59d1e0d4a0e1d583a508f54a060068017018149fe91b8480a4fb238c22288d8a4f7050c91b82fea4f307741a4527789e24322279c4f3219149d600b83d4a4e704a417f52718b3e0962937c44707e23a22936c04b028949ae22589d4a47713ac91d52698c3a180a933c6310d45499610c82fea25f44bc1f1487790ee21d42a252639e8e2962930c21d2169497e1a68a58a4bb1b043669108a4b7159c2ca525983e60d8c1cc525789d23422502ca0514020d4456352558daa1b2436986cd1f02) (ReplayFast.packedGroup 6 0x31c2630c96b08aa2f22625c0db0881310e021824b22260efa61ac4ff09f62e8a60cc6cd086a1282606c41d181915a62b486410a891cd613d917088b305dc628841b186a1cd422c841f19591cd627f84fb18de31b465b84a488b330d462885d302ee140427d8409188632a46468c1904961e6c39987350fbe1164767842301d2318460281b30076026405d4c4382ee31e43d287330496310a61acc51083630d4628841f02ee32e46258c789973314420d8c6f083e11cc65c4cc381c600a2656ccb9195a31e465bcccf0495312e3d287330496310c2398c4a98770dac80d4bf98a0213f427f84fb17860f145db445d88ba14a45fc8c51081232dc61d8efb09d610247db8c3a996f107c6254cb58dda179a64dc6ed26e1321e02783dd01052fe6628842317f1117622e8c3498f313fc27d84a49847107c63b4c11813202f222ec45d08322fd620d8cc688bb10740bb854708ba2fd401a841b183d117626685290836101422e4bf5873e3e14125445d998e303464b91011969092e2f584fd09fe11720bbc24b02ee31e2125cc230496422c5fa8c871822332c65b4c87a1162fd42ab850109fe13ec7638cc307b6053c64384a700861e9437a83be8497326c5fa8c23049632de65b8cc308bf13fc27d814f094e117c667c7330f49332e21084731995326e6678c23193643d48818cb7049711cc1254c9b807214a46688423083e10246088ccb1936026477d84eb1da5440e1ee8c872206444c22f539b8f321e229ccc09301321e12881c50109fe440a22fc4fd09fe042c22f53978de23bda125cccb083e33420bbc41b19a1023e003808f049605dc1c4539580e205b29c9c02b00d14e4637083c2a4030804900538f8c2a1884645538d872218fc36b513f814644fa846c0592119082e1058516a7170dec35453898b1a161c2a253878026008405e4ea39d4608c2846c57707a9127e322849e86730ce484653858bf60aca9c1c4e109aa291a2fcc5fd0bf21b5a9c0c56d045d4dfe2f985f10dad4df63398348a6f707f41b48eb093cf0174032816713cd3e8e0698fa2a6f31ca43b78394a6ef18ec31c8544a6eb1acc3464f8b83fa033437185b7089e3e2a7fac31d1fe94dce2778514a6e318f432c536f8dce188c2c9925d0bcd4db631e936b878a3bd49b4c1e308814d9e2c99158a6cb07f40328fcb01e9408e2e69023087d3eae7d592d6a6c3162c9b053578dc24d5a9b0c59101854d7e37386a0a6bb0f147c9535783fe115c28947d78b821ba42f380db26ae464c8b6935d074e17043c285090dd215ac87f935f26c2155431e8ec90fae3c943389363804210029b0c20526ca4d840db93630d414d968d386a326c719bc75653618d3206ac36b849703d94d7e8458c32a6af03fc8b6d35d01b617043c28205020a45b428485c126ae1ba42f39085186545b636386e90bce192c8b686a0a6bb17049adc6e926b3164c2f353578dd21f5c36b86711df54d5630a8be6a6a7125402b83d688df18f424f406f88de132a036c06f000201b29a8c37520ed4d3e3778514a69b0f4494c934b8ae61b5a9a4c2150511408e766828887a7408c17f40a9890a02a423e405380a60f4a9a3c1fd1d614d16895843aa6870eac23e53418b6e3f3a99fc5b71ffd4cf60408049009e1102867c44f219d4cee1318df0a57f08640998137257d44ae1eb80530f092b1e563912b15ad4ce60278080a66f0d9436f916721454cd62d083faa667188c98dc4f50d514c5636486bd0bcd4c462c4858f018547760a1907f1d9645c48ee52f98c621aa2979c62317cd4bb62c6858701854ab681890330f2a1d5284ed09d2135011602283c0a523082c85b4fff8dc63ffc1cb4127841205a2090c127000a04824dec315061226f25bacb752559492637086dd172948fe104817d036948ee09c8168a45300b41cf4ecf8a9e3b3a8fcc67123f1485632092288a33082c28c51e9805e43da8e4c675247545fe3389214a2a719248a951718aee472284ac37921293afe1d38ebea07b0e4c81e4f058c620b82725d2911a7d361e2e685c1051d35668b891fc9a8338a411a8d9e9a7b108c2048d3c82bf057c9794d3f9e0a1ede6ac841b0f6d34ee6a08d3f0836108c69d4d3f9a7e10a472546d387f602920afc6d302bd352e0088019010527666e48df282bf2764318815f1b0e47a42b385570b29057e18f86c90d821a8c0af8d87262a03fc1a5924922fe1334180805d0d9a474c7e6927f25f215ec948923f1a964ba69888e1e9a974bb46a5931aa47f48647824d8793b2361a7ddc545246a2204251887a9b0f1b340af8d8707c24be26c5c451088e24126c3c6c11f9a057c03e917f099a0c0402e868105761b242d886cd247e15ec32a83df0d4649241a5859101fe0a3c98a93331b16361c98892e91f7621cc57a899710e2128c7a1922915e53eee3f38fbb14214cce36486c10d46492493f834b170e45f46a5c3950ee21cf412047b78f6e108c6a54dad9a4a09946d6532f8e7a1dc26e4d32f1b914cc62ce83fa9f2b09946dc4d599ab2102c20e8e729ab3354c2028d589b173a7473c8f951b154cbe13382631a3937266e48d22a65b174c6f8532b95461144550527ba4f63b2a994c0130036020a993c04f1f313a5e0b081ec8b9f159c2e74e75878a41fa6c3cd871cea3e5474b532582ba3eac1ca5323809a45da990c6c90d9a)) (q (ReplayFast.packedGroup 6 0x118c99041cb89f205dc0e281cb08d20fd41d484370a8a15642364437802614bc1db846c839717d426381db03be30649bf41c588ce05dc27e84ff09f62f0c488890f038a072c5e5861b0ce218b4645907107ea15143f884fb09fe119c488890f02ee072c5e5862d0c3613f45e181c50ce2322c83883f50a8a13e40ee81e9086e131c8578c3512d711dc1f141cb88ce13fc27d81c509fa2f0c0bb81cb191a11dc12541cb88ce13ec27f81c5039625ac5e485a91226243c48884fd178605dc27c83f5086a11b45ed855926fe15124b5c4fb09fe2f2422a896b01b616a427e8bc302ee1104364846d198e11dc27090271491244e27d84ff0b9211545d1896b078e312a0e5c1c508ce13ec27f890f122213f45e181770b82244c0e58a492392060435a8b7b036e05dc2e08913038a11b477b85891d8d2dee2e084fb09fe07543f8c7f108811ad6637854507ea13220e5c1c508ce13ec27f81cb0d6a279e87984e118c51fc61e38ba28d6b13ec27f817708ce13f45e181c50d63430c28ac47708d9071623384fb09fe13f45e184e909d62f2c52481c503970dcc58741c582ee119c27d84ff09fa2f0c27484eb14922f2c23c84cd0c0a1ad40e581c50d621a3c3f8872b13ce0682233c51508ce138c520896888cf2dec0748515099a3b047b581d303aa17842718a4108cd2dee28a817709fa11d427189191f9a0f144ac49e78846107463b496f82ee307c20d8479182925b60c5867d0689069618881a492c315ac87f49318c7a3bd2489c5550bcd1286363849314710f3e0f481e309f21b5c25083a7079e10dc1e284fb11ea0ef463744a1894212fc21d446d88da2fd2320c93d08aa2ae224dc4f908da126c36b84bb17e9126e5ea841b17b511b620c8c2288d317241e7844088bf4dfc2fa85f103ca12721dec1770ab2092e2348c97080a31da118c6cd16f624620bbc23102ee092c1de817704621afc22f44698812106c633445f89c6423c0e9851688bb1b0435f936a88b314cc29b83cf17110ef60bb82310a0213fc1de84e30a2a145c378820d176a11544b043bd877a05dc118845d09c6290494185151fc2145c83986f103a2075410683f51a12110427f845908aa2e944898ff088b313fc4b7896d126216a42708cc6877b05dc11886c10497138c28a4177849605dc240424b82ee126c118845d09fe13ec1d5824b08c6243c2348c8b087612d4242424b875605dc24d86410462116422e84ff09f60f141e3890f08d2322c2a283f50f0a07540f180db08da31cc1ef8aad13ce2f942028be282ef126c320823108ba13fc27d83a502ee092c1e283c9121e11ac23483b30052322c1fb80df0f09092e1d284ff09f6118c487846b08d20ecc2398c8b192611041fb8cc282ef126c320845902ee140427f83bd08be0f6c1258beb1952310c640424b89fe13ec24d864108b205dc1de845f07b614045dd879b04962fa463f8043077e1e243cc84a7029e305a5ddc4ff09f61e5c25243bd8a0213fc1ee83e11f26320c658824b0f361e1c1de8edf0aba3fbc62c446d89fe13ec403896b078a11b45c4449b9776126c28084fb120e241427f8bb30c8208c422c845d08c60ecc1fc83db08bf32f45f88cb108be306a5e3c18500512eee5dd8230978b0c7c0b54bbb89f6140427f8bbb1765126e28084fb09fe2ecc320823108ba126c5ddc4630901126e28084fb120e241427f8bb307ba00e41fcc463242a429c24d86c70c8a076c0a0854507f2132a320c50109f62e6c118864108c630d25c4cc8b087611041fa81e3093e1512320c4ff09f619045d14b8383b6078c62e84ca8c8308c448c86410d9a2dee3648435218a1272320c919079e0e9c118845d0c82078c3c28b7b097631bc00983b708f52dee320823108ba120427d813913b63b1c87a9063259228ec4ad80ad180a2fdc0a78bdc8c8324641e783a70462117427d849d0d8e190451c878516b70fd447a85449473077421b84ca9233126c24c81e30d9a1102118c4fb09fa28e448c8501176e13fc5e1891b046211745ad8bf9248e4da424d4b5b94722c8e27e84fb174d291e1028f1894732904523896989fe13f45e3896917123f649c18a38948f08c44b1c63d093a074c85b4399a02e0e6235cd3630a8908c627e84ff0462258c35c8a41178d1ae611884ff09fa258c5c4845902ee1ae40e289690de22f147ec8a4706d62c8c34192cc964713fc4b184fd046225a45c48a3989fe13f47ec8a4706d61bc45e286b5038a16a480d496989fe13f45c485151f9a3dac2668969148e0dac51c87290ede3f9a51cc1cb2199258e51c823116460f1428084fd12c62eec520c6eb26e5258e2808a3904622c8c1e284fd1fb229045c1836b16b608344b181cb0d6202b4270904896b714041e284fd1fb229045c186b5038a145c28e9029099a2ee45dd85a918752c8e85b81d308dd28e611886ef046214547e68f6b26e61334233c4fd03961ac45bd8bab147225641b580ad209108c627e84fb174e13ec27e89190a022edc27f8bc3075611745fc907f1f262d6c5918467248e10ec22081e3013a038c24f802904620ecc559821d18ae106c62d4cad887610f436681e30941324e21d843d0d9241b2646c4c3098a1b248374c798316402a272c6eb09c931ce649840518e5139627292b323f131c690e843a98df19d433c854498db17043c24bf597ea) (ReplayFast.packedGroup 6 0x139441d80bb11be02b495c44e789ce324a656c63d247114663758518888717342214ca99182199c650cc7911bd110e1d383a901ca110a64bc5c10875324e0c09078992341148089030991b080c0dc450185421402641c5931935320618e8f4898ff11442d48fa6837f06fc1704c778406427a639c36b06b131c61ac929521d9319e8d691aa98c70c6c9094c6198c235ec1628d6898c30b0c1678dca9537112c54d4573899e29da25fc5730c7a43fa241c4bf090529fe2e09326860f0c441838a7e98bb137c898836b241a1dba62dc3a70796442c2ba4c598c9249ea62bc63f218131463738660988710fc2f94c3b88a211542238964986b25348d78b189847106c2048df6971727445c58b90983f2aa42268ab898370ff469f4c199792305e08c8eca982b18f494e4c0d8d9a1b043304c058c2a18842a240dd8726037405081ec97fb04f424e4bf98c7e0bfa5fbc4b509ed2fd627b84b509012fc692c84f697d70e9c1e592270a892fa62248aa697cb036c06a83fe97c71704955496b8c7a1982498c0db18d915d631e849c896307d426983c288670a2c59c9155166e11441458b3900fa26ac2ba9155166e38640fd86e10c7e128c5998143093a41fc835893108b60ee41ef8b3516624bcc22585b7167642e426886670f7210cc3d481c9096115d603e89ab14de01741458b39164a3d747598f9706420c3409585750b96455459b86e112d63e842258c4b166125ae8aa8b3700fa26ac251865f166625ac24c4bdd83d24dc25edc13723c12f567ce8120979729744a3806513312f26324915e978f0f146254bc380822f0a2f9c5f30cd92f0e119910497773d342c04bb78b1a4dda5dac0a30b4a096a005c3a300861224005879f08c12ece31f8ff497570d447e8435f82e60d7c0d04b8983260d625c1c19706b343ac94a8359143d0116022937e96f717ec15c47b3889e3f3a3c9c0b12091070e1f8866b02f2465c25987b303861e4c2184b5b890a432c2404b238bd6042c878422d850208b2524c333057103de10281b881e303c40e180f693c303444f4844713c1034622280d094731b7c0ba84d92091279e06690ce92df133c1f884b38786413425949698cee490a494c22b045214c4869491988ae4b4c795491384ae026c943475f8e7e1d7a487c63f0cc123d62988539056e494a0adc15b0fe307e483046f38842107c6a944a188361282358c41d0852387a319cf130846106c6a7462d85120a3a30dc61b1b463a1420b8d5a8c373a546b1840b1d1d17d610b93488be73b2c75945f1a0fe45c48a9451787261bc42e186d68a2b0e4409d91f10a0318fc17d44f9a07e06d225ecdad1bfd1296379822089430eb43f0841d0832359224dc1f903fa24a2246c211011a0e22236c451161111a6283850907b60712233c48d1942328c64884091991117e22b8aa688b310bc2448b968873041484b44378912439a21ac4512721092e36f85ab26ea3ffa118c63d093107a631386170a89072e25284ab025a12420e2c56b07a105de0bb81c508f2072a0e2c231038a092c78881e883974d3c0e543cf89ce3f82118c1cb09c611b20e5c439038a140427e84fb176e241c48284ff17660f3c0e583cb18de08c452181770c7a118c315908f1e7a2d1c0ed89e1023a25bc26341e983d2303463b418983122f1a1e7c1c50a0213ec27f8bb30c7a140427d84ff176613f48538bb683d3108c0f44231838a140427e84fb176e13ac11843bd82723be2118c46d0872140427d81c5120e241427f8bb309fa2edc1188ec70076418c1fc83cb18dd08c628084fb038a13f45db81810872241c48284ff176606dc8108205212e3dd4637906283d3106c5fe41cb838a140427d8b9a838b072c0bb8559038a1afc21b845d086a0f3c35e823108da12d479e90630c6607a2118c3bd0397071435f843724720f3c22c845d086a08c436086bd09f6118c5ad81ca886f13fc27d84350872243c48883cf0462071422f907307ea15144898bc90dd2071422f83cf0d7a05dc21b8515204d10de0bb845f079e1ac421b445f887213fc21a84fb121e24441e78231038a1b0435e817708f211d40e583f50a8a2e8c21a81c50d8213fc27d83c708820f8c06d858918c110e63138176886f13ec21a8b7509fe29244f38bca886b0f3c0e286bd02ee138c28b81d10a2a131a1e7c1c509fa13fc27d83cf178611745d343cf879e07143758968879f071437884fd079e11745d443cf838a1bac27e845d175616a462842318c2e05da0f4c4fb12de28ec4ed811d1681072e21d8a390f0907160bb8467038a072c2fa85f103d232b41e28b23170612720f4c177039617d40e284f908be10d448c41cb83d20ef40bb81e90aaa3bdc29785290a4e0f3c0e581c508ce13e427d84b5097a12ec48c823114720f1421b8bad0da2125c275863308aa07b44b78a3b1682256c104811d13b507a60e283cf0872119c27c84fb03d2118c48c83c511e910e61d583a9074e31c20f4cc8b08b22e24637854507ea1e140f484a10dad0f3e0e581c508ce05dc27e84fb08ea0f3c48c41cb838a119c27e84fb03960f3c0e281770a2a24621e7c3c5174d072e0e281cb08c632320e5c1c508ce072c0ee843920f60f3a0e5c3f5038a05dc23481cb0d8e1b242f98441078a10dc009852f076e126a21bc3a902ee15142ac849a839707140e583c50882)))) (q (q (q (ReplayFast.packedGroup 6 0x2264010853d09b6133c44e88970fae0ffc8bf47fb802a226c443886911161504297853d0a6e1fec97193870366407444c8201088a224c49887d70d7222742ee85af09b622dc44447fb8ff6226482d828c8ff721a410b8453088a1fec447889323263f5c1e28811112a128c98948d590d2232610b92e8918716dc1008fce91370a3446188871be6085c43489d90a7a03fc6f485ad0b5e102444d889d1bce45b478348c3910e085c43488a5a5c62762443c86911160d3c1b483611112227445288869183164c77b48b78cd2406a459c451115313747e046db8db616ac34645dd83161772452c219042e0ddc7c14891841a3f6a34ac5c705111a4e34a86ad0d25223600a92ed1e6d220631184f527150aae155834890ab005407f923e9083005431186c726c22f9a41ec3450682168c65f483b8402112c2db853a9057005437685931ea9209e00a807d1fae0fb4776809900763ada411c27b051d20864da85ab136d201601a8804903f18ec2bc480f806a042c402cf35073d200636f9167072d1ffe00a86770cf64e223e4c38506811ece6a38d811cc1177610c82170cfa0d2229fc0e501b60a3229dc6e322e914d60fc8fab104914b62d68ffe89631bb488443a58dca0e92245c6e725a10a4e376829288fb18fc17e444382ea135c1b38792875707e496b43a9888a1a2a1d3c6dd06d23e247b29088874b122c95b4207a61a33d208ec4df1edd008e1ba9042802b005401183a507520474768847c81770c1493040278b6e1eca00accb9195a009c00a80bb0756128c40f40bb8176005447b83a7017600544138207107612c466892b0874f005441380a7099a0eac47d883b0886200410384b1074e0ea422592a511dd12c62668fc10fce4a3c41e88548887313479588910f7e110c389904511dd0eae05d88f7002b1ffc2ee80bb195a009c1d584a3105632f42588805002a203a1d5ccbd0176177448f853f0a5a14ec29a84b1100a220400ac0bb195a009c4138023002a16b406083ab09d60fc43e44805920e23cc41045dd874a0e9c2ee47ff8ffe32c205dc4f1104e008c00a915501751ebe1b58a38804f081c0138cc9100a133441d84eb1eee22a430287ae900b13d46644027a522244441d88a9104e133429f8027100a21cc15a88b710460d341b188c9212a2102439c31d18ad201648888a9014e133448b8365104622dc41e8841100a23c241ec1af1901208e41e88f0900b0dac41192c7120201f4849880490b7076c0b44855914a0c0c45945d7889616dc2eb483d90462404963807d100a216c2268309240120ee3158f7687570e9c1d483ab1d16122473f4827874a0ea469f4823874e0ea441192a51009208e8028cd112291ffe03e92c68fab1b7c1cb47c9904e128c48d47af8a7e14b429d85351046243448b8667266d1d660f086d685f318fc17c454382fe0d02277cc7318e111f6854847d1cde105c6a7447d881e10a46ab411d823a4b1c27788b30a8633bc3ac852d258e14d42ca8cef10aa11f418f881f00ca20041458891043a367a3acce2910aa1a4611b8d9e89df33bc08e831b08fb4b1c6ec88550a5a14d41d383a90472383c7028e290b2a386466892d885a3120434f847c823b4b1c452853f004e0ea41d58e0f1c46047445982b51b8e0a6c46184ad1c4e0b4465d8ded040e302c47b84ef09e20e12168c30305ca1a447548d9e823b4b1c67788a5023a081c1878854823b0eac1d292450756388c1d48e0f114a0474103834d05a212b446142d1914a0d94605928f11fe3eb447b411d9bb20eac45283a5040e0b4423e84cd237623dc7ec831d107a047440f42d185a221543ac87af0ee2200484d916f11ee416c47d47af80ca0c7440f47918d8e1af432e478f8dce4b3a387c6c70d451a2e267903a89cb13d4743420789ca081c258c3a707524a92103c20711d612c446f84e9196d12c6345927d11b2238c10388eb0d22223426783f1206a40ec3c8878f11821ebc3dc84b110763d1c12192ac89631f2435684b08d17081c475905509cb1a4414987d509ca238c3ff88d503fe1a4444683a9075621cc057902519221c3c122878f118240d465044e589ca081c27788ea89cb1ffc10388eb196e237c668868b11b2238c22484e491cf07fc07948d588ae113447387d599a22362103c2070b5e21ca345c3a919a23a1c46c4207840e239c1d283a711aa17762c983e289cf3aec1e14207840e238c64984cd09ce333c348888d0b721b7465485dd0faa1ec434586051eed324e10388e31aa620ec64988df09a2139c74c8ccf874e0ea42258cce89cf1a4444685b90ffe07fc22b8fa6840f354c41d84f11aa620ec27388df09aa081c1d383a90a36407436088e7087616a474188d91d3210bc7484ca987520eac3348ca89aa7063c6644cd1874e0ea464b4ccfa54a2362665c44b1f4d1a463488cc980460e9400a83a9018234fa348ccb1051621cc66488eb11ce110c46c83a907561a4463c88df0b560ea4937469190e623ac47386db0b6e23041ae844718063cbc3ea88df0f62324c2668690999332c41d4917f11be21cc22188d90516239c663c5ad24dd23ce2518cad1201230e1d483ab118631e447946918b561a42661cb631c5e1a243174cbd9ece4b1a65cc3a5268532de1d483ab228132c601183a5002a0ea405e8d3e8387133c0e144e58ffe008c00a83a91f5a) (ReplayFast.packedGroup 6 0x21f2055c0e90042004c05c81f1004e032c10b80ab1b92426240dc02701960e3410c82150dfe1db41ca830105f12066375902a900703a410c821706523e0c45f8021002602e4414887086570cac1a8835b10e10cae10c821706523e0c44d88be84f33dfc40c4275a1363c2c13c4273906e09cc10c821706523e0c44d887084e720dc43f883103ea086410b83291f0621bc0b988030432085c1948f8310de37041958027042a36541398275108621b443884fb004e0e3410c82150dca426c3ba876d039e206c35d4843911e009a41bc8030a86086410b83291f06009c122883706ce22fa401c8430432085c1948f83100621c2421c219042e0ca47c18843117e200e44d88029087210c1ad821725c602c469b48438432085c1948f831072226c6d54829842e0d6c4ec4543842e2292194c829065216bc6f988290652086410b836906e6225c2a1883890530ca410c821711d220a41a7836711a2150c42148298652009c4338857043a22f442788d10d1f091440144ff804e09c4146432d830213ac7ea432986520cb4013827110620a34013827124ee0a3a194c869004e09c42a0852f0a7a085429b8871110a211c437887f06a6080484d87750eda1d44449828d06523e8c43c91931c7613fc1e2887689ff006c10a853707ae13fc31783db0d1e37ca27fc015003614dc1eb85410a5e14f403e889c8653085c6d5821909fe0ca46e0481b8c6a49ca273c45309cd1fee10c82151d620e5c84d81f9060221843fd8828865b21a40c7918d110a238c196468f883638e2196c21910e221bc43f86df1fce19a40b984df0eea1db43b7872b0eca1ec440d868f0659238e4428869031e46340138271043221c443786df1fce19a43ba876d0ede1cac3b287b1065a224c14690c9099a3e1c347c68f058e181416f886a89ff009c1c68219042a0874139886d17922ecc43d880d09fe4202449c02704e20a3a434c8850432085c1a0817f106221a41b5887090d3009c4348857111f08744234869909e21b242bc2151b29213e10c8215042e0d0c1a086c72405200e10b8daa8ff70c247bf88ba8fef08cc6cf477b8c56326a38bc31b0387086410a82f8818b1b842db87172089009e3fd80c50386009c3bd8803089a1fda3bdc8110516215c2258864804f070c06287fb004e1fdc14580d90bea211c42888650b621b24100877b109e0d3c42ec5ad1f9d1dee2ee889311aa21741a5882d09a63f02013c027018a2142013c0270ff603143bd81c2907f03a414b477b900603343728217108e0d3c4719000804f03143fd80270696224c42740278ff603140e18027100603343728219042a085c84d90010eea029c3e0883f0b86213c14485dd03ba21749be877b10cd20fe10b92e91105200e4088856804f07fc408821910063f0401388c50bba240c26984d1107e4254485402793ce10ac013480390220d2c44988c510de085c4018f291013098c6d94803842e09846d941c3818a202443040c590121fec10c8215042e070c2e18289018a07740f1880311de21a443f88e103fa23dc3898773111e24849be88cd069e0e54180830905ee22ea47bc21701e6238e05392e890d323bc4018215042e1fec0e185c3051203140ff88e30dca21a43f383c326021efc02e8fbc90d30a2c10b8021002621a405c92e909ba20c2434c4cd042a085c2e182890dca031443481d503ba1504297853d0a6e23dc91a88fb2002029c7ea48fb8696323247bc21725d2029c80088f3869606e2471c7fb03860a2c10b880311c621c2478c59311a523be40187fb03860a2c3fc821711c74e1c974480789b63f02401c7fb03860a2c40488e3100e0a2c40884451005238e3fd881108a620242248904912b4df41be488f8dbe4dea445c6e90bcd14b63769358838720243fd888b0386223c2968217270e4ba443f452d90121fec44581c3111e247440889050b6e0d2c29e802107fe2384471887f060214b2447c34b0a7a204401083ff042a0a5c06c85f511c616c444a80ff25c64bf470f81b30caa2fb44474895842e4ba444188711f8208047e7841308563552445c8090ff620444458909088a2472445c8090ff620446c541c3802a1fec449853d102200841ff88090a8214bc10a8537042e004c14b80d90bea1b342d8888b25fa03fc69f92e9076e0f7443c888310e221fc437807d1c321b8c7dd81c3214e21f2445c53d0ff6204401083ff052e238c06c85f50d921b0444986550d46387c4458883112a414c49148e3842a4c0c47180ff11d7422c69f48e39c3a08546ea82351b39237e47088190946236a46ccdc51baa0afc6b945d98bb23ed48b748d58432085c8a848b78402332a44ecfbb1bd9226e44d883106a221ba44dc34f06ce20da44cc217040d221e10c8215042e076c0ee83d283a3086410b81d103aa221c1a4489790e223a41ae88be912b220c472834f119d224e10c821706820d0c0ee88878d9217d2404c7fb042a085c443880891134a6c6694809911220449c382171fb22904404888b11264ba46af87f9015a20c2449c44708aa200a404c809121223944418923019a1124809488f9116220c2d78922911716b42d488849113036457585f4910f170c14481d50a3921a618a9364902303942e685f48ff70a3c40887fb11a920463fd889b110e222c97193870366432444c8fc111364b8c0d993872192)) (q (ReplayFast.packedGroup 6 0x7e499246cb843208545e486cb0642004c00d821519be020c01382710e7d1b2e10a802704e2006c00986cb19be020c39fc325051d1cee10b8e4c8d97009c13880ab05b2326c14742f785ee494c0ed86c706910cae0138215043a0c246c9432980fa43d2172c62b090909be25e841b23b502e6172826f0172006c00980830652164c37680ab0bce1b2490882d90fe90ca6009801b0106164c10280ab0432009410a82f901f60c940a28329213e27941bf4329842a30b4613823507810c962c9863d22b102e613780ff04323d14137807d00ba0c9410282e501560d2c0138537017215ec19583290602058418f864f04820dfc39d873f071e05fc3ad8773192a426c45191c7115e02ec46d4329840a05a4195826f00fa081417283290156086429b81db027206dc87f91930d960dfc31582dc8d971334055834b06ea235445186650f221814469921f061e200205cc0b90156058418f837f0fea1b2c07d8c76817308647a2807d004e02e410e88b08173009c10a82171b26364412280b91e7e235205cc0b9117d144e6988db904ca38ca0efc1df0eb109be13782e5042a1bb428985e719be1b2418f87f48a334b2477c451384de0ca42c985188753086410a8bf884df0b9419483250a26164c3768ef70156085410b8b6311da06cc13783a91c5d1ff6717841f16c5144e1928215042e1bb4289931f06520b940558215036609bc7178ef70751144e192832905ca144c19546af8a561aba3eac3690fa9011661280448ff719c495d468b84fe1a2a3fad18501550aae0c182aa8a030c6c2804769822a292228bc1352729126e100849a830b140c28b406f830a01ba3b3c63926a91d5637292488ea7025c19c417782ee30fa070c01504e2009c070474f8dbe1fd2357c533208d1ab636e9064803b170c00e468fa5fe312a0d2c1f903491a2e2cf8ed482b30dc40ac45438b6e47d229ec4db2095016e071805a8a2708140558513036623f440e84db0b5e389c68a814f1b1d146610280ab0a5e004c1db8513036605ac32a84848a2714bc00983b70a7a04145f287b689cb4b240b343a9888a136c485432b9dca09bc2bd8325040a0b9405580270432085449088e106561dc43b6873d0ea20ea448290311f46091410e88cd117623541ba86c711560bfc18792c900ba09021d4c57b004e006c10a801323263c641ef805d01062ecc45d821d061208fa137c32505ca02ac05381b3219224842d7826f0e9e1dcc470832b81560d2c36f87fa84df02ac1a5826e86530c9417280ab065223240d990c9124216bc70f4329864a0b940558329036602ac1a58021042a386c76892fd26024c0c195902f0caa009c10c82171b8a35cc6d98ced1c42053c122802d1e4d0cae26d88e886532324192c3251dca21fa192c0ab06960c94194909b10e10ca60138219042a2f24436821d0a8214bc29e85370eda1d447d188790b822f1c43b4325864a02ac1a5802710f621b410e81310c6e21c484d830923ee1dc2192c8710a160b9419480ab06963dbc26d888485cb02ac1a5802705ca13fc27987d7064a0914438887f10f2080484d86e50b76034c3ba82750f8208744368329088a144a194c015043208545e485410a5e14f429b8bb31f750c9627f87d709e6086484a80ab0696009c10a88bf119a231410085bb01a609d410e88ad1792231c1928ef309462ecc40b4325843242543eb84f30a310b960138271051a086484a80ab06f60d2c01384f30fae0b94194832510e2427443c43258156086484a84f30fae0dec1728325065302ac1a58027119a2384482830f20621d4c3a887670eda1fec1ca86ad1fd90c963eb80ab0696009c10b832511ae40c43a9874d04d2029c22292e8864b02ac1a58fc885cb02ac1a580271156228484e88a68157009c17283250d1e0ca4055889306561f5c27f432b865202ac29e802107fe45fc192802710f221f41d48fad10fd0c9627f8219042e0ca47c18325119e0b9443785ad1be50c9610c821706523e0c17280ab004214f427987d7119a0ffc28c88bf22fe232c2678fc085cb02ac10c821706523e0c27f83251f5a1394172834f06561f5c28c42e589fe02ac19483251f5a0b9447087d7088a235a28cc8cd088a2312272c0ab06520c947d6887f09fe114422288830fae21e2192c4e50432085c1948f8310de14641928dc48a33085c6d944e589ca16b470f44e58432085c1948f830a3213940138217119e09146d944e58a3202ac1948fad09fe086410b8f83004214f43eb83ff22fe150c46688c509ca232a28cc0ab06523eb427f8219042e3e0c01380210a7a21bc441887f0fae0ffc28c88788a87009c1a788e111ae1a2c46e4519a2fe1a2c43e44fd81b61e12195c8cf08a22332172c8e508a22382139c219042a04ac096884d1792216205cc219042a0c0418482f9115902ae0558839017202ac2a188308173086410b83291f06226a055c273065202ac7d88892815702ac10c821706523e0c01080130ff21ff405c882881570cac0748219042e0ca47c18021002602e405589d910dd02ae40c8803065609cc055817509fa009c0f880cb06520e3428c86ff039e206c3b687550ed221b49a383951dd61abc17287d28a33086410a883710da2f2443d812d0a3120de09585198a32203240cc273106e0ca410c82171f0620644654837900602ac13983291032) (ReplayFast.packedGroup 6 0x122460e42bf94920afc47d846708ea0c040f3850703b2304c0b48c49188a30740a88489130d0afe18086cf03ce086c17e88fb08ce292423a82bb189231146098151057e30a42fb82b500322bac4908a3918712bae18086cf0d861982524cc55059a304a51cc90d27363d024f3cb35166e134459d49d5858e3e42491cc45223e304a490c5070a1215ac1ec410f89122434889810e923f247c189830f138d247e4c283111519246e2b68594922f079c0ec8166922b141c28481c4922300d45ea490d89123b7a485cad115a6134456b49078a0a141c0a58f17188924162f585ed188a461c61445bb846e2f8213ac0d30b7609d2481c0170101052e609814b18a924060f3850303b214240a7816713c123fe020804318391cce021873291fb152c62a48fb91f623f420f8413191123f664c8407194923ee28285091e2223ec6078421194923ee20f842b180112ee26d87e6890712ec24148f7899e10d2478c6cd0d8217242e288ef8c521972474c447267d23960078017013e01fc0b18e9691c701f45e246298c52186425b48e198b2237e8b8907e91b7236c2c988dd972e128c4ea48db8b262e6a46bc1ad1d851cce244814f0216129c3d286f50e66445a46ac18b0cfa456c1a28bb5037a31e2332c6650691201e229880691a718f432e485b8406216c7ea40a9830202a2468c6ef0f0a075476048cf97920f62466c013108d232e0098860919302b43d748c789b2059a462c0571ef123062c8858b096d22fe0568f00917b188c37387fa9177136c21a48b990ee06da45ac6bd0d921ffc2f3485d8b6e2172458cdf5058e3702071c0e3005122be22891fe915b02dc8d348ab8406076c0da88a7816a02dc26c48a58dbe16bc1b491b89147118c84784e91d8922868b8843f2119227e22791e2913b155c01d83db076d048e788809900763edc05e8f0f09d603da000c0010012048a44dc58d0ffe21f40c648998ce21a8a44bc6cd0d82196a2c2c4e30a36074c847458389b631fa28fc5850a3e160a035c02d00d515be2b7934a91270c3c8ff4015802a3012447c015176d221600a8bdc83d300540f446b9802a1ae235ac0150d6921f600a8c6e87f300541fc4569802a15a20c4c015031113e600a84f890f300548204877802a40fa43ac01526c121c600a92ec90df00549bb486d802a4032434c015271d216600a931090af00549c4484f802a3eea421c015257920e600a9246906f00546454835802a4952414c01517b1207600a90c6902b005485d417d802a05f23fcc01521790a8e00a82a28fdf00547a14759802a3e0239dc0150fdd1c5e00a8f248a8b005478640c3802a030a2a0c0151d71136600a8eb6828300540a04029802a00a225bc0150a890cae2fe84b708e10bde00a8ec90b4607a213cc477093102e610c821504f222ba009c02704e20a34009808701720c2443841e18c7a18ac32e40b9810e0cac0f082f7002602ac1a5802704e20a3c43880b90a8220c40af81f3072a1dc43b6875d0ea242d47d1887b10f22f1c43a42f781560d2c1ba83770bba20c4442887d10e207cc122cfe709b21ebc80c87750ed6105c7ee41e180260cac04380ab0696009c138886b060a0a3c1468871017220c40f983950ee21db43ae875101763e8c43d887923260f1443a40138656021c10c801b042a004c436871710d6078417b8f7f101a0c4c44982450ff201fc0328cf686570cac013821d0e2f021c38b886c8cc71bb44604541815602e41c1432b804e08740438219042a21b40f082f8848b02e41be80aa83c30c742a04087810e078418f8662810f009c043821d0656224c10a8027010e087427f80ff19be364c18488f0810f198c10c82151efe13fc0f08217048a3644043807d11610916055834b004e0914456881506ea177441a88b90eb222ba195c215042e205a0f0c02704e20a343318219042a07847bf80ab004e09c410b832b0e7620741228829115a0a3c05c83851e724df2414c027042a08741828d928e770cac3318219042a07847bf80ff0e760c3c18288ae8657198c10c821503c23dfc44f832b1141205e68d88171b49078610b82190156009c138828d051e02e41be838526fa0784339838f1052178c79048298156009c138828d051e02e41c2881b8dd2179c409c6cd25e51b2e87a84848cc713fc33185410d9603fc0e188130e751b2e27f86630a821b2c40d481d842a085c0438d9090370854972821711321cec11988199a36205e1328d908d97009c138802100261b2a400c4d31811198e331802704e20a3c400821d0e2e164c4584815815622b41bb88bc9003009c138828d051e02e40108215042e004c6c88da504ca030468d42f7804e09c410c82150a6e085c17b4087842e36a411980868d970a3c05c80c08cc702ac365880105b2198a401ce290d2233ba331c02704e20a3c90886ed0cc51b2e40086cb0026006c10a8cdf00fe009c138828f20b620546a081c311be0c244014815804e08546ec8d930e2e087440148019002150601382710a820a32400c8010386204e40988150626227a409c30d060a204a401c815116a128c45d48018026006c10a8cdf00fe03fc39d4541804e09c42a080b9051d1d6e97b8ce08cc7009c13890dc8a830054013827101560a3c2a082190a5e0854190837d070a18fc92a82ff03ce198a3acc1f309b21ebc13290188e7f))) (q (q (ReplayFast.packedGroup 6 0x27b2323c337034e0e0a321c6470c8612da656c271004e0e4c127833709b207b2655c03b017932962288ca48b9709c401385cb0b8e32a60f49210994f168421c4ca588a6259a651c64d0ca610e2650c01f0289327e19b81ec8a0b14145be4c9d8bfe19fa64cc39309b22e5a5b2c0ab018631ea24bc057092d28ce519835b16c9325610181b48a9b00bc2a6912099271d0469f4c9198f6323e363848a991702ac37488590d4532260bf924c98ff18fc32d414d82ae05346c64c7d812a48ca63dc62518ef1b9c3514c75845e21dc2a081ec98e721dc07b4c658dca0692402c6c70d7a196a3c1c78318ca28aa3c1c36906ce28fa0d7c1af035207b2004c14f245220143c180090e1601aa638d19b06ce0da44fe4c6f828a07b23e6c2030f9931ae437847498d31df425b4c6586e62e0262ac16302c21e22629c16302c207b2626c0410ac24492166c2cd1be9312643b81ec988b040407c81ec9883030c3504c3f8c56331261cc1eb03d130de43e84029863136476b4c2d82be11d2614c11102891a2634486871d39309e36886c50cb930860f483c0983b17ec15a4c1986620ae2609c1b70705226e00c801b002e161c44d4c0f8bc6496a201c5a10805302686d871896f30c2410e8b78980f21f42644c0590fa0f52600c38f0ffe10e2160c37f05812ffe244810b0bd644544864bfb9c3606546954bf99a4e38241328dae97c336dc69782651c612f765a18b3d08962d025ecc18717ab060c0144497892e41725e1c13b02352eee1c8813703d92ede8b28342973708142dd4b97841203640f648b1916235b25bdc62b05c12de611f932f1ddd2cd6625933c95372a8c49b8aa118962a6a575c5692455292618c8f5893ab1fbc4e5c0e10511261e13d8bb480ab015402881ec92af07747878ead0b8a1102491c41d1cb5180608c8601226524862a58ebc922f0cec0f6446d888e11b248ac3030ef1244e04f81ec920f241c58185a91609241e2d685af176124161ff83fd0b42131a480c6490286477460c80290ff2061c0f648c5918a23f647e8157029e35aa47ecce302a2336a462d2f119dd033e06788c48adf033c2b748e5819e239217bc0cf05ed2236067888c91f7033c9c240dd819e037246ec0cf18ed1fae06789128f3b033c5bd4515819e14523cbc0cf19391e26067928c8bf3033c2fc477d819e4dfa38ec0cf26991c6e0678ea28e33033c7d44717819e4e32382c0cf19551be60678cae8daf033c85746cf819e3cda2fdc0cf0bf51b0e0678ebe8b77033c84f4113819e044a2aec0cf207915460678f2c8a13033c7ad4507819e1faa281c0cf1e4111d6067871688d3033c7644467819e3ba221cc0cf0dad07b606781ec87ab033c2fc91b4878321bc32e42fd806e32ca15fc0cf118a0f520f5c0cf0b3e0bda076c2d90709033e0678c410836101464c80cf1882107420d8ca3181d033e61b80cf21161b0c0768ccc829714cc295859481db272c61b40cf98262f8462488fb08ce0f040678475230e07ac62a40cf97c203b46248157078230dc016814b188a248c0858f9b057e1c6429082fd019d0f065f0802d189203b40ab814b0aba3114870871b0e0a1e5c5e1898683b32b248dd8ad281db03b464f8469180e328c6478409198103b65f08c2d03b203b20f5cc29182630dc0a7855083b307ac60981d9078219542c98901194d0f0636186cf221d07ae3678605096231044808c1283b307ac2c981d883cf053c59141d99826052c0f3850303b214240a78167135e26cc4da844b188107ae36186cf0cb2304c0a788fb08ce11d41e0814b08f230dc6228c130a9a3e6a076c14b03ce1b0c0ec86cf01da196431581670df226b2076cc2d03d6076421c80a701da04140a585030a0e2d044ad831f13b601945504507829623ec28387e7165e0c7c282cb790946271a076c0a7029607ac281850703b203b4082895b12ae253c251831f124d10e6616877d0b7607ac28181d90a121c743c4842f0a0a10e23c4cc01210a31aa282c5050a1242147888c688efb052c28185070a122cf45cd831f11b91c766168655029600bc62a89051dfd1be60a585030a0e2cfc2518b408b7724540f581e70a06141c0ec8c7d0b76245437c8c650a0a1424788840518f51be648a85571d8e31f40f581e70a06141c0ec85bb97fe0414076895b12ae128c0b389268abb23ec23984668aa3154c4ea44698846330215fc14b17861c1c385871d0f0643841cf85511841052e48386f90efa31240a582bf007e30e45f08c1d182600b40a78469078231d447e82371ea111a62348480857f052c624877d0df230e45f08c1d18263c8c490855d078223f411b8bbb0b75052e62489070df231544828c450912052c3c4879d1491052e6248907188a052c6148917057e0aec4869163184d29268f78c12922f245c3bec9070df21df447fd08b09011df63618ccd0df30afc60989cb0caa0f0463a8c37006a15341cf877d0df231042be85d318a516ee2dd8be111fe01aa4e5c8fb08f2119a4c3cf411839241e47d846708b611d4483469f803e097215fc2bf1859052e14c8c1318620a6447d8467029611e461b869f17f61074620469f91f6119c34f85030a0a06cc27b42bf989223ec2338a4908ea261c15f82fd0a1208d411983c1188a2f8424491b11871261e15f830f06260c040f3850703b205a44e542fd988a) (ReplayFast.packedGroup 6 0x179c14585d101d215f45fc928b002e45dc7038d270a9233a42928d988afb174404e828b0dda179c24b8fdf25921b5436480e90afa15c48bb80170df24a2c1038dc91c76332c1a482eb1c9a00c47378dfc8afb174404e828b092e03a42be8bb5040e38ec47680311bf915f66278ea325fa102474e45258056313224bc09d05161bb42f385bd092e149499185bf0afa34cc36686611a52276435582d90cb11aae366866101f6040c36486ab0642204c1bf8ccd176e0bb48ea46ab8d9a198401c80fb02061b5403e8161010e2f8465c81ec8afb0a2c5da84971d09149644e8497892e380c2118d26892f1aac04e828b0dda179c99180fb02061b5436486cd0ba2125c33087eb1b9238ec2a4855f0afa1f2c3e786f50f4e3644292837f176e0e1495783331a3616ec2a88edf02c20bb48ef45258abe37241d082d905a634742928d151a69364636686610daa1b241328d911dbe121c6d3837f176e0e1495783330b7615440b082ed0289369e33082bb05b20b4c6de90df1b4d1fae01c828b01f6040c2df86d5042e4a2c3f58cf723a5125e727849725d1393e145889a8d57027414586ed0bce16f48c986aa97c31b3404380150cb11aae7278bb525d2107c1fd84e917c1048e09186ab08123832670cce104c6339272ac409083639526dcd33b1b7133ae675840919d9313611b8c4c9d47455c751802b1bf93a8e2118e1c9d3b41a46754e97976a3a126fec5492241373e4ec8d331a5309846dd47eb842e01c40b081ed0fd6027c5ea4cb980e205f4633cbd90705313e69584091a5130de633889d9bfe34cc20e8e1e91372ed469f4497883612f204ec5e3051630dc8b8858d0b0e164c04e80ff010e226c44e8c331d2e027461b889b113a30cc2c9808701fe16342c38e9d0b261bb438b86cf0a06125c0b68dce9137164c04e90850b2630dc2c3893107a218f48a7809d020230cc15f86cf113606a46fe4c378b1a161c2c986ed013a464c65c8c4f01fe178c0438ea3013230dc38b85031bbe05ac5aa4ea3813a32e470f85931c2a10148428dfe9973178c04e8593197242146198099232616342c386ed01fe021c61b87170a0605ac6e7cb551b9e106c6ea4cb98b2602748428c2319713a5e74b8e9d8b4221f477d4e978b261bb438b86cf0a0618f424b92e502da416c54e8b551ca538366d982631bd132ee01d80c099733ee46fc48dba38637fa197c385070609be1698d1e84b336441318d9484af2d5469d409d8b26021c13792c904ae16342c385e50bc60a2c1978259065e3a742c9808704de3c2412b858d0b0e178c04e432f8b26163474e8e9704ae2fe4137820725d2021c78492c90b0e17942f1828b20b64c4c2378e0d0c9e140c65c8cbb10fa08140b388db0a0a10bc970832f029e35c2706ce9d1d2e09bc964846f04ae4c4c82d8bf9040e4ba42c980870b1a161c2f285e3051639340b6815716aa236c4eb863f0e2e494c217848910fa3c5c7064e9d8b26021c1378f0904ae291c78d8cbb0c7e193c5aa8e4c9d2f164c043826f1fbe3c2496482570b0e453c1e886f90c7a32ea04ec64f0a0632ec61b8205013a041212cce4d02da09626f3c5a10cfd2136185884c997716342c385e50bc632e44468d6316df28a44ec426fa116095c1374087810e214a51ac4d902d109665aa87170b42190a12bc28b0bc617945da82170b1a161c12b864f197209642d1843911d63c2212bc28b0bc617945da893104ae16342c385931bce4b2482d816d08de28d45aa8dd91976236a51ac2170e2e168c3214257842e161c2c9825707a218f4600492392463522514cb6f1452287c1ae8a3491c31924470846723b909be13792e890333934103823310324b92321c391096e190c2fd92529d1f08242724e8b8bda3882742ce1f081734cc2058e149c9f393c70f8d2b082e382a727c409084634a269ecdd51a7a393a741cd2104ce37326f3cbb511d535166f38d449cff027c0144e6f8472144a71dcf951a612a76550898509462a7271ccabb25962a62711c38f066211a428182dc9bef027c40a4de7882e3aaa6e9c48517ea0ddc89b4dcb8266371e3ce82dc9b6f18bc5b1826711110d665b7835886570cac2404daf844a00a2514c34f06d228a25b7c36706e60d6c5b3425784b2095c298927496bf2dbc5c0835d16bd36b637486a296df0da41a78b6e9b571df42fd82de9b470d841b6836f1469364e891806c9b1f078c0ea81689b1b30041bf4d81813e470238dcf391d5e1c6a69bc3851a6e0e0a6bac6d70b292a464c184a3152135a633d86771181358e2c38c0108ea0e0a6afc55325de38d26adc3490cee32c238dc56d0e35355e1508382980b301421c4d558d9a1b0432e4c17982e36c26a9c56b093d32e61c7843908ce32e26a7c6770691327e64f87ea9a8321bc32c4d3785a60d2243cc0b510f134be0888c1c9a3f19f48eb4d158bda347a689c789018133de2de81e924b9328600b8ca099a3033c1eb4ccf840a06da657c699195d33361bf82ad176d332e1c1815f06f932661388027034e02dc64c4cc9a42230343148320998b1b9c38b4cc18632400a65fc509045d32f61798438997737546e8842f1ba52e365c68b92997319dc25b43a789a20e9a65bcd75245e38b25c6c9d309462e32659c49503d90abe1578349196319ec25b414d829a33740a88d12995f1a7421c49ed8b5e)) (q (ReplayFast.packedGroup 6 0x2334693c6ed112f225c2f34ca994ca296c534897d14ae1c2418591ba912f16f42df8629112d10be949842e8a13309428441d995a62b4450084d303b110be7fd875883af075c00e88cd085e349c374831f06fa29fc3b385e7229218843ac482b8ece4524310882a83af349c217905b0dd200744668ca90642057c9ad888b0b1a193c6b18c3d2432075c49891931a6a3c647db8c329a6b147c6194d3389ea4d7a693c42f06f600744668ca90642081400e88cd114e03fc0be84f5036d32a61c8863f111a2f9c3b386970c421d64662442f885e32a418f83849a3b069c6224ca9885e0074466831f06fe32a4453cef9114e4b22654c20901f605842dd4c0595de302c58047b5960a2bbc50487af15fd10be217801d119a349a217c2050f6a10bc68e8301003a32a4842905b1fbe291c0db921918091ed600e88cd0f6a349a694c4eb07f91ed6102801d119a1ed407c81a7016a02dc0d98c3303da150419082d909091ed62178f09148e32a42f1858d0b0e140c3da8d3e99531bb400e88cd0bce16f42df8ca89a4f1bb41c2838305b229fc8a3442f885e422c68e854d21ea15643768658885f10bc1c18d1d23a600744668a7f0dda03fc6934a7f8dda178c3278c00890729fc2f3442fa0b634748e980fb01fe040c180801d119a1bb469385e30b1a19543278c010b0e10bc8c99219090611bc8108c05899a4c62241d219187a3014240442f8dda46c44b08931085e15d461984390bf2120c6f34d278bce3bdc72548df91be2f2268ec01d119a33aa68ac0a1005118ce3198e2a99d71bb42c98ce98bce33362df8cf699831b7c34690152145321e15482ad064131be9b884770ae9316e1068104943b076c05285409433368c50c83691439313e05087d093f3133c26e89f8989b0d6c50c4c23a7320f62384c4db0e112fe619f81150571285e1a78367142d2f861c88541005207b408a82fe84c337b469682611b692ede82d84f68843348c6f484211bdd2d7e055807100ee13e2558cfdf199d2766095873e91db01f41f648db9ee22a4a44ec989152a0c2c541489b95222a5241acab1131a128c55d4813890a12040d584b909ed1f462a88c6e8f9f0e141c182a119811c7655984d713f51c2627089fa8a3f00e464342bf814a21dc0c3838284eb087413a42598b864c8a0cfc86f180102761c781ec810f39647348e452346360a00ec087013a0a2c37685e7033e16fc2de80ff003a45c42e880e9057e1c7412c8ce11b72147c11b81470e111c76043809d003a0a2c8b880ff0dda179c2df819f057e1b242de852501562d8c6f98c7120ee33dc5af451f815609646708db9046e147c3e587e5226a0b8c66445258156005435142bf813a1bb42f385bf1dee1aac043854d003a0afc2928c45034e30fc32c42bf810e027414586ed0bce067c2df85bd1dee1aac2a6801d0f9e027437685e70b7e3bdc3558087020203fc2a6801d057e069c409809d0dda179c043801d01fe04043558ef70b7e0afc0d3871c8f9f1f443e781a710691f3e3e787eb06fd20d604e801d0516153404386ab0dda3bdc2f385bd0b7e067c3e88813870a1fae32c82d918191f4636487d10366188c9af47d18076332c8e287cf8d92040462280cf06920f6410c814319910afe1f682be8e3b027437685e702be021c145819f0a9a00748b88ccb187e1bb432d855b0642494441a47098a9215846c946f981fe05aa36acef70e391aae36286d50bcd15f60b3852580ae04e41ec4087803a02743768ef70bce021c53f807d0ae1021e04e86ed0bce3bdc043828b003a45c42e880e9259214945b18e33040e147c3e887090afa01046d2457da72634ca292c5bd042e4a2c00b92ab1f320fb42928c828ae316fc2de86ed051645c4081804f14fe4aac03c896b190615c429780ab18b20b6419045718daa18a44808cc88a9b1afc8a2448d82261202217c4950901021e04e828b003a45c42e880e9085e1b3436086c90daa16f42df85c1091a4b242a688ed261a372471d80870a3e1f44384806d028e303432c82d906420ea467b4087803a027438e80871109153624692c9085e17042de86c10d9a007404e828b042e4a2c00b8f9925560fb432c85258ab2316a246c42f0b8216fc36a86c10d9a0274145801d22e2040c53f804f00fa01e41ee92ab11363724606865905b20c84470852f120110be04e8cb4874314c41ec412387060e141508348803b048c704809d003a03fc09186ed0bce0a2c08085bd0daa464c2e883a100763c1c67a8e330abe387c70a842f080e44ec71886f518fa11e43e58e350a9615fc5b1805522ed0e8604e801d02461bb42f385bd2326236c70f4123813a007407f86ed0bce0a2c0cf81010b7a1b548c985d1074245dc0068055091a4714091448d8ba2027400e80ff0dda179c145819f232616f41d091770daa040402a800d091a3c1c611448da38a38321d0c0e9074215247838ceb091a31340168d73092f10246b8448d9b3a10246cd43a19c3a3c1c2048e12803b1494704809d092e14947ef92c90dda179c36a86c90516174407483a10ae245dc00b86f92516081c7198d33005634a44ec8ccb06920bac15082ad1bbe0e1400e8e6f0a8e44821d0c3a116c615347198e97040e010c6998da51b7600ac9c98c4d0e06152c2468e3508ee38940858d788a9b38cc67a854d1bfd149624b809d0dda) (ReplayFast.packedGroup 6 0x1bfc7d1903102e20c9c10e824303da2b8c56c82ed0681057603986ed17c6179a0adc07900e603fc081805d02720d2c00e88cd0dca3bbc1008c0b0ee2133439281bb26de05940ae815b025a065c506427987961564664831b11c1095e12b801d22aa0a2c20183eb22e204e41a5827926de330c58d45718722309410e8ade880701e403980ff020600748aa8af502720d2c466936f16360dac27c8a1084af0a2c12b83eb22e24bf42868e2f04f30fb423c914884af1bb400e8257132e128c579937104ea18f413c425784ae0cc631e8c9b04ea09e628f827884eb1bb41f183c50ae2179a12bc07900e603fc081813906960074466936f02ca128c589836b09f228320b2c34b134a0dac27c8974827309d400e88f51ae204e400e827511e904e612b8301063e0c7400e827514ba09d400e905b14ca1bb4476816514c204e46374165803a09d452d8a5514ae24543b8875d0eda1b9427d86ed0516294c1c68165251218dc52c936f11aa29a453186670d7616c42f34257803a09d452e81651bda007413a91550dda095c46691b307d60f2c67b85e684af007413a85fd0662007413a8a5b02ca2334145897d0dda225420185e31fe616342c9858723a639241858a570c7e1c5c321886d0b4200e412b4403803a09d452d897d06622334376889508060c4444b8a54880701744ec890f14ad0cc600e82750bfa100c00e8275066217f603e8a5c866309d400e8a5d04ea007452d830112fa07e41ca876d0ea22f7c3b8872502060174466828b22aa01cc03c871b06620c6c2fe471b94ca25f453091b31fd10cc64be830114b60c8452b89d90ef646ca13ac27502ca0a2c480833115b6082412a8c2f0e3632a256dc9010b26007456d8c2e995333941198d94985f09d40b28dcc86630074145805d120215ec2c98c2f20b63fcc5d98330985f24048458c2e98fb398c6a384291cad30be480859301fe09d400e8aef13320c5469d4adb95de0c544cc490184ea059448089319b9a37c411c8ce4920309d43768165051624047f7863b0cc124066e68d95046a37c2475c03b18f917f61c889008907106c2118d4287a3028469f427591d6416c18e8165003a2334145848315b6178c2c982750b0e164c10485fd20fa0f422fecc2f1262164c2c3858d0bf92b6e0b2828b003a32e4317917104e9120e475905b063a0074145805d00fa120c2bd833089070a2c03e905b003a120c13ad19304e9120e03e86ed090525860c1881491d71bb4180801d119a0a2c65485e30b1a164c327858720b623ac19088e107221c5c446887d16022c1457f86b909a23012475cca920b6164c145801d063623ac13acaef15822b6c580827515f523ae654801d119a464c49885870b1a059420185930bc630bc2fec5fd0a051ae64cc8b0109462bf22fec87d0b421ae42008efb0bfa005c964857507ad100e00e88cd0b0e164c2c685e30dda0a2c07f91d31b060c84470871712c221f48c9840311d5360e145801d0b26017482d857b06360cc267ccac915ae481c500415993322c145808159141133263768c3c99730fac8b8862e99531bb400e88cd195218fc32c85e70b7a16fc0f44ca98dda00744668c3d8bce30ae2de85bf1991075e61482de82cb00740b281d711ea35c244ac01d11ea22525efc01d051633e452948f58b26297244ac01d20b6456431e91b2897f22541c2418b9a4237542118dde82cb075c0c5816504ab3094615823317bd05966c185e30dda059400e88cd04aa18fc4468d8c84ab062c6c1816503ae0a2c7a593030b0e164c2c685e3003a233412a887118d611d423485390c7a416c90c9193097e0f5c0068019076e45aa12ac5870b26178c376801d119a0e141bf820502fe300431e905b19a232a20c5cd8303ae05940c582550da20e3c860837e84ab422c03b81030b0e16342f186ed003a233412a887118d611d423485390c7a28d400f87fb22d509561458ff3176601dc07d81030b1a178c376801d119a32e41bf81ed0ffe067c51a8d2f04aa45e20c5c5870b2616342f186ed003a23341458d4b031618fc3218c0111e9062e2c9801d03160e3c1bf837d09e61f5c90c8c3c8317164c6a580fb0206161c2c685e3003a23346c8887118d611d431e87d103160df423481ab1ef53646376838506fe05fc600863d0fa1360e0eb8d718dda34d660685e699f3086c8b88fa32326297a633d30325ca106c5bccd9719f11be643b8c6682cb075c14586ed1a6a178c2c381650e2e18fc92982d70f21095e07f8d3e82cb095c69a81d70c4a007446683770b26178c376878f184e18f45bc86f902ca082403b8a35003e371a5bcd05b05163d2c5bc4257a0b6095a654d19324312de600e8b78993f296c4be830b14ad2de652e8ac116022b6c57e899916aa08742518e3686632bbc52e8ac116022de456d42578c56075c69a82570df2007437682090bc62334613865d0f22223c64f838321aa0b7496483312116374c2d34c9f86ea372c0b442578dda075c0f0862b051634d47a585870b2616342f186ed03ae00744668c270cba1e4444782570706062c64f83b7001a0f5c8c99219260646cc6544c9f890a00742668bb7097e48645aa9318897f0fd4498418b8516040c07d84bf23a6352c8c9926d0fa2327c0c583fd0b4d095e613837504ae358e1db82dd00221e7212bc4850366095a69ac1d7003a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47344be4b2f858a371248fca7914e6112c53d486d96a211145a4485590aa247c4368b2e983f458487f85c909f930566628320980f1c5c65f4c0586e60d9c59d4c01a3a20c825fcc5a30b3e328a5f1d2110dde197c560871706412b6e56d8bb48fd71b3436087ea97bf278461d8967177a2ede22292689737137451f4b9782b604e20c8c19115dd2d7e7308d5d032636225a2cf9319250a8e31f82a2827304e464f4afd93460c545334ae58a6214a42ca4adb9f261d0209cc13915b20c344cb4acf85c2355c16e46918b460ce4348825c958f1b240af8d3695831b1c35e8658957f0cac2814a619baa227e2868dda82cb13fc03f8165096d117e8f28c1f23ca227c22f4a49906e1102510cad3159e128c4c84a178dda300242ec44710b9229626a88a4818b112c06244f9815613e2502ca17140905766d1815c942f0d8450b4a1b83ca34ba4ecc0b5193122ae05588aa8d5f14e435743358bfe0cd24b7c1f51dc10fce2fb83f2922b0e4c5cb490f8bfe2fe209ec13d182901be33a806e8a13086c28444a5841e1292481c44512dd092e1b4824a811f084404748b78b6e22da480c1f518b90a8e92582a291df10fc8b848ed9b62089c91b48e5801e3c0a1feccb707f9238616e90f90901237e04d88e491ab120424284eb08e1229e0078902912f0c4c59b4895861e0c4c4e9488d911a0c441878988911b26cc18a8a7890db0c544d644c9899611cc2644855923e29c241ec4f709721202415d24b10d9200e2658473180d12762fc849c8faf31ac00a8c268ef704540f647238b0e1bb444788ee8e371bb432d46ff990e0d0a1ccc6df07311b5636f91890b351a4619e82de8c8721c46d6432b865612122b8ca1b165e0dac5a2456f86ca29a2279c8710a0513be56b86431591100e5768ac686630cc44cb415d82ba48f457c40d3932e268419880d287fb33e4569435394122c14580920715dd09e613c8af4869b0b741bb82b8866b0cd4159432781420ff2145c0b5016e00a20acc159132d06d61c28b9b06fd056e83f86b882730c54184899281a7100c2b79200803b007409c834b01a6296c2b881b50d2229a437f8391069623340ad84ef14aa05fc92f41b5803a034c52d8139069625f40da8a690dfe034c00e81b514d2296c1458a53027213cc3eb8a6514be0c9c52a834d062229647778f470daa1db2193c01d01a6296c0da8a6909e6299437281f90ae20e4409c834b119a0c9c1ce8301192218fc446432781a600740da8a6914b607e42b887750eda1d445ef8327025a298418d9152836b15c400e80d314b60a2c09c834b06ca0dac1a98a5513de2964102817f054220f40da457181a6007409c8a5b0e361a44534834b0dfe007409c85710e351a46104834b119a0d941b5835314aa27bc52c838f02fe22ac34846ff93de0d4452c867306c61bfc52a4327803a0a2c0698a5302721f5c52f90312222090c19392628e3700740698a5d0dda007446685931879034e82d80d289df04dc6228c9482b704dc42a8a4881a7007427780d302720d2c2fe8ac915de007409c88cd0b26056c503837110562be237fc6311b591b5612192e68d570f1c35a4691988a42922b8c34b0ae116f61a8912882b7056c06944ef82720d2c00e88cd09de16f443886231b5916f60698139003a16f40ae8691069617f22dec0d302720d2c00e8571919a15c2277c139069613bc31192f30d8e36b2277c0d30272007446684ef0b7a0642348cad70c870dac50045fd863e2dea2dec34b0ae315c44558ef88ae3082407f8b5e89df034c09c834b0516007403e83eb246245c466f880325fa0c7c0ad827909de143446a8bb71c5d056e03e801d119a229a069d05b003a034c2b88aee81a7034c2f2813906960074466857102b617f42de834b0b0e21c46d685250c96119c51045fd862a0c3c2c6858716ca26422dec15b0fae034c09c834b0ae2178c00e88cd10e236b432a84692432317a0adc571027200740c880d302720d2c00e88cd02b60c541878309066226444c987ff1911056e2b880d3003a2c042f285e302720074466815b1816136c582415b8d7218f45828c0102b515c62c980d28adf11144cd440389b62692069c0d31ae10cc64d28353132909e690d8b1a84eb081407d807300f2312212bc6911c510596026881e82b70d4c5724159934a0dac4ba40d382b2034c00e905b1601056600e80d315de056c1808c0b099a059431e850b01a61bb409c834b003a23341458c9b0c46189c3158617064247743ac88df0e2e41ac19f890b01ee05620c8cb0506d628220b2c50b02b6034c180813906960a2c00e816523262bec6028aef1582266457e84cd1dde08040968775222205c40c880f714110596069815b188e1bb498a86d482bb0d941b18a1482b70074069905b0d721bb446686ab02b641fc61e415b803a416c35c86ed119a4c542f3856f0b7a2212069c6ed003a2334145915501a62b0c2b8815b19060cc40b2415b803a100c466828b02b5034e376801d119a0a2c069815d190605961f5827907d905760698257003a23341458c4702b70fac1f691710dda4c542a68ef70bce45242b783d90b7a30ac2ac84b700ae17dc17f40d3803a233406982750a3e41fc66440d381f6040c02e84fb04ae0c0409c834b05160074623815d2326056c4cb8abf15e62bc40fd838d025a034c85587230ea2) (ReplayFast.packedGroup 6 0x3fc00e830100420c848aa806f051e075c31f80ff17ce0f8469f41d7836a0dfc6a18a1c80df017410a8219002621444058bc904e6499c39f402181f6021c03c8073020603fc00e8021051e09c4013827510ee22e4037863d04621514052825304fe10cc32b8473146501be03c802101ba01cc07f8103003a0a3c13880271172133413a812906f60dd418d915505a603ec043843d06960c04936811300de208c0eb8e1904763c743f38b8b0b522e3211dce931c7e391c0878e8083af133402e8b8713c21cfc0fc83950eea1f040eb8f1d081501be13880271172133421e8d3f21164844560861b051244f410d8c070db201bc97480d304763c7458a8b0924de2c6211dc7e709462bca037c05d170e45f41cb87710e7a08ea010c0dd00f200740438021042e0a3c13f806f0c7a08c4915824f04a60e0c373843280df008400e80dd0486455418d80fb010e10f403c8073020603fc18086f903da1f4465081130d22132c30d847f24fe0d2c266806f06ee1324335890b072a22cc3ba876f0e561d34416826d0c5920b6508817315d119ae93f87e70cd62e2c21a87bb0e9a20b425192a112f11be6121821724fe0d2c1808171066e36040c486f90cde4d7c266861b099219ac459890b97162bd45c78cc7170922ce1ca87750ede1cac3b5874d116609b452780b1034109b62d6885d04da290a459cb151612403c574466ba4fe1f9c5c586e1086a1eec3a6882d094627344df89c90cd6240a416ca2f04be2bca264d27f170e27841ca87750ede1f04395874d03ae132458c862d949e488c5b944c9888e290c584825f8b5a09b20ebc435176d00868aa80fb01ba0d2c03c80ff003a00840ed80a503ae0504009885110c22194459882c83af00840ed831b01ba03ec03981030fa2044c23f9155003a01bc34e815f0d320a3c603828880df009427b8bf100de1af433c848d07621a9425b4021810e11bc08180fb03da0c6c06e807900e6008410a8f5d0df21b9c3524021803a03fc07d807300f2455408180210c36075c009926683af00a40eb848c8043021c00e80fb01ba040c01081d7a1164844316402180420c6c8aa83e31b1216442c5864f1859037603c8073020603ec05580dd03ae0c8431f8cc304be07b42a080a303ae0c8403c80ab020603ec03980dd0c7e330c12f80ff09f2132212fc1db05fe09ec12f8fee899301cc06e80fb020601e405581d70642330c4588087087a18fc8aa80ff003a07b40a18d3f21162f9c560861b068a13245a684f7119e35cc6f48b8917063572467c451088e2d1a369c2671bd910ce32c85f911810ff670f8d2b04ce37a21e8ce8b1b89075e08180fb01ba01e40398087003a02ac6308029013e07b418d81d704620a3c12790f905bd037603c8073020603fc27c80dc83b337246e740dd81560f44190863f01ba1b9c351887517cd03761e8915501f6040c190801d01fe0a3c055807900e6021c180907f03b200a41fe83010142037417688b106821b4a1fec0ab143a02943ec818709ee2dbc23f8f1711620ff20ecd155015601e4039801f0222044c09d8c9111622f0c5eb8433030628145b78a2103b11b4e5b783fd94420ff21e8c08701fe03ec081807300f20074147831b0e7602ac63080291f260f4431e846f214e076c369473b8a623d7434a43d181fe03ec081807300f20c6c00e828f07a234fc845921115820a247ae85330e760b7a40fc81f08e90f46055831b18c2313c01443a9996e0a5a043c3a9010e194c1ef83d11fd60a5a1e8c4ff0ca633a414a43a98a3e013c07f80fb020601e44858321119e050c76583a903da044c1e880288cff19fc65148cf81f6021c0278ad1119e34bc2fa86530c9a15dc336843f185607a2467c04f15a234bc07d85f51216040c190807901fe147c4674ad1803a0a3a485c62b010f0f7c8a4829707be2b049088d830642331402780ff01f6040c03c87f5010e09d417885411aae13e2043c3df158248446c18321198a1fd48a4828f00f2040c07d80ff17c6147c0278301070a49fc46782f105d6208c0f6834311622dbc0c4890b08662b545688ad315ae28143f390190ba6021a467c8cf05120f1c6494d8d85da0ccc0f64d8387be452414b831b1d660f7c28f914901f6040c14783df242217d402780790512123473f8d829b13007c64f4c6182220b7a467cc910512028c661843f119d1cee088873a916331844584d8383da12342408a330fa1355e00e828f06fe06d4127814319ee0a226a1c24f0a8134be2e692aa99f344fc21f4cf79b0e4aaa664ccaf0909330e17681111cfe07b265cc01d196f3fac146426d816209b2257c175095d06ae0d881ab03d912e624284b90901329e9358ea5176e4b7a64fc4850902204c27b8c9b88c61f4264cc03711ca02f2648c63f17c10abe0c182ae9913086443b4c43835a069c0f6477b988645c2088c1110ef528ce24a83e2944f289c51992c48d8b1b44362866098df18fc32c4c6b93020c0c4c14c5f830231762758cce860f0c4c1834c4989462c425a6cb51136a128c5a6481f844e207a59fcb41135a128c59f4c3d9592264418a8a54856712042428b5b096a464208ad2a70bee027608a8111013a0aca25cc4b908e130ee6158400985f0c4c18789968b430c4c1878305137116762ce85a10a05196e373865a9857167465346418c82114c228893e9693)) (q (ReplayFast.packedGroup 6 0x36a466f8ddf04c624c41f581b522f20bd4759426b847a004c12a8149022e162c2c886170c4607a43f781eb08d2377c6d48d6904c60dfc6e6423d852e37846138d550f2223f408b80d9047a3e7c6ed826b0dce331427a8d6b059e0b1c6e68dbf183a460c87d8e4c84d735ac1678dcd036a479c964423d8cbe15ec6aa89cf13d20d848b787710ede1cf43a6823d04360a2412185ad04d5132611e875f05d112d678e8dde87ff036408b414987fe29741ff814915950aae1a18dd882930ffc0a48999062612d400e82aa896b0c4c58084cd16064b6c577449ba2b20a5a233c3611edd0ffe42a83ff1bb1108600e894e87ff23f44ed83ff003a249c2298dd487ff27742d68dde829305244628998829321541ff842108ce05246ec429b84e2045a0a4d1590c7a18d479f8c0d0dda1c5c00e8a9d167e337c10d850519c60a6c24d8361072a01940a4877123ee2542233c8551bb2108479f885507fe18142338a9d14e22a84551863d18a22a9454685ab22d2240454f906313e9119e21083ff19be21543028ddb08ce276c4ee850d05361b9c4e389df1dde4054125429b935a1b1479f8c0d0cc21df438b8c070a1218f44dd822b1d6600644eb827b1ba24a9c2448dbf1bae0a6c2388d1f1381119e1ff885519c618140a9814f08ce2eb45a08b7d06c21b8c8e7839c88cf2154530442190aa0ffc328864b1bb212d400e858709fe108454e8a71154207a409e8467231e2a1c6d88a810536390c2868e408843007421044b59bb2132425a88fd13ba16ac31189de89932a8c3118aa5097316ac6ef44b58aaa16542b692e488670dbc2198c02894316ac2ed44338d661b6a210cce31bb6375428689db00ca256a1ffc85507fe3762205c3af0cb90ffe42a879126be37846ed8ddf0d063e7c5d743e38fee33ba1d7c6ed052d0e5e6f682cb1c590d4e0ae8dcc856f044415b4343987a30bc5a443278b5a4692155cbcb19c509d613a8342851b14b414b4275868a093c5ea418d84ea2e041b88a2a804300840b2c393022f2b44146404b8ca61df433f40459d9a10fa010c021010a00741478d4b23a6011431f804b0c461b9c5f38ae502961fec08b907f0a3e46c45ad843e822f11c447f404b808a0c6c0108085003a0a3c07d80ff23a64ca40258385036a076c178854118ba00e460d843f0b9a44fc144404b808a0c6c31f8021010a0074147810301f603fc994804b064e045c0a1857503da05941cb82890caa194c2bb88a1185622120b2c82317920cec6a641178042012c193851f010a007414780450c7e03ec6a591d321fe3f8c60f853105123b3415986531dc61002025c021010a00741478045063618fc8aa810301f603fc6a591d32652012c84580390b9600a45f9855123a20a2419d914c80970ebc0ad8632808b0084042810301f6352c8e983210c560114373888102be012c1bb87fb031a15443e880830c7a00e4664404b8042352c04280fb0206007414780450642057c155912c808b0c843158021010a455408180fb1a96011408b851f0902204c0254117864218ac010808522aa040c07d8d4b23a64ca41a9863d245600e408b816486a70084042801d051e011408180fb1a961f441a9908b0072172c5f982891b0214a487a43538042021407d80450206352c190862b22aa045c64f4045864218ac0108085003a0a3c08180fb1a96011428f8eb3064e0a2416f848121f20cec025ccb30fa10116010808522aa0074147810301fe352c8e9932906023e4c02280390052012c2a8846f06a609b465383fc86a7021407f86b906a63c3c30d404580420c84042862b22aa040c07d8d4b23a64ca4022863d08de48ac0ed88ad02c9011602287d0875f2d140ec439786420a2478a82f1036a07644588aca864f361c99342e58ce6331208bc31b0042021400e828f020603ec07f90a5064e3acc81191d32342045c17243278042021400e828f01fe3e4c5a282e5810a03ec07f91d30e760ffc69f42ab8dce0ebc3ce850708720a2431e833b0fa109d61b28363147d059624082e509ee20f464d408788a2136c5d8404585be1abc25c4021810e0084022801d02ca0a32139d05909c6306a136ce2b0da634b2129c01d193101161478021010e19541f185590ca619341388027008a2fe413f88230af231a2022c0210caa0a5c07d80450b960a22022c0210caa1934329808707c6156414b8271004e455403980fb01fe086c4d3804504a60c8483f82f1044e207c13a84b7036a30ac0ec84790c3628840ae842084a718ac01041658caa19341f180390ab201fc0b286190bee30020b2c07f009a278c070865509fe1fbc65182890b460592037c7e1094201ba0ebc4551779062612892790d2901be3798e7d08463542010c02109fe33ac03740dd81c21a52037c2970043021c180801d01f6040c039807901ba0d2c01081d7064245540378253051e3e4c0c481ed05e20bb4144869504da1b24998837f06fa13b49af426d9a3e08ec1fd86c91895094e0518823192108ee1a482ab1a29075e06e802100f201cc08180fb01fe0074043831b051e09c47c9802703ae18f4118846f2456076c051873b04a608ec45c84b507f5094e31e815f0dce210421c423b870634dc6b48ac083af00741478f93063601e4039810301f609c4013874103121cec0f68ca107fd06260c48326804303741a5807901f6) (ReplayFast.packedGroup 6 0x20ec0e188351556072e5e3829683873bbc3b987c70ede1ec42d584a12616143483341318af6217c4318a9515722aec1b081f925ae16ac3b8876f26161e843d886b70d6616dc2da85b30b721b6c1cc8aa714d6182430384cd1f261cc41dc83db0f5611ec22d81ca81730d0c6ec803f12fa052452a91b314b618f48608a6914ca07ec2c98a67036a428a01fc149007e02e46ec8cdf0686004c08e865f1e7e303431f8cc5022e4d9c112827b05020a5c1358261020214541f583ed051611dc7db877a817300fc6ec80b9023b168408e89ab061226a208ec315061a2c9205cc63f007e02e40a48dd907c608542c585930b22311c098829710463df408e847508d235a4715837f027b36d41318dec823b35543c88cc507c6085408b8823044a0a04135839704c2040428a828b118a26ac4db897706d20472098c88d112e273a05cc2ab007f052405c8cdf007e415a05dc4a3047a141201fc0b90cbe00fc6068f3f0686052431f8cc50176132476540bba6ce288425a81311346265c05d89a48263128c2828af3162602ee2288fbe817309540a4858b0b2616442bd803f068604c43258651017602e4569886b15aa2b2430b81e9107630ac56684cb052d02ee12a8615119a04f205cc0bb0262181401f834304aa05242c585930b2215ec05c880d1346265c4d291691076267c4cd887d1b0e11a205cc0bb026202e401f83430292162c2c9859104aa185c0e18437119a0a5c08b81e903d6073606c86948387128c302857b0a0a2c4c579887b22d220ec5868545160d02ee098864b007e09540a4858b0b2221fc05d81898c2a04f62768474817700fc0a48343134202e40988b1b0b262bd40fc8adf163221fc2c581e90386121c17380bb1ad22ba2098c03f068605242c9857b1aaa04c45108ad315aa2b2441d8297178e2b32098cd55017200fc1a182550292162c2c985910af604c440689a11346265c4c9820125ae20ec3b8876d13361d743a8813d0fae11d431a863d039a26744c79289216a03944ca821b04a20a2209ec59313460d0c4cb823f134104c63c880b9007e0d0c0a4858b0b26164409886e70cba18e431e884f0a0a02ec251845115e6224c6998a0c81772bd456f8b0f03f24b5c3b8875d251202ec85a8ffd15d22b0c10d8299031104c605c803f068605242c9813d0a0a04c42518312827b164c2c587910fea0a5c6aa85910c7a10dc09e811701b20a2416084b708ca485430183db0d5d04c62c9813116310b0629c8251056a0b02189c1fb15ba2c4c57981b50f8504c62c5859315ea2b7c0fc92d70ee21d7409881c396362c3c21b85a925c904c685a821b026102e601f834304aa05242c585930b2215ec31f81c3062602e430286510a3e185c3118c2118560d4c4d089a3132e26948b4883b133e266c2a2c87d106e11a21a9c1c3052e141426583528a0b312458c435386a6128c579883b160d132e41b84fc86a72c6c57a81f906ca0d4c3598f1d26150d4e78e86d4862728845698ad5159239d441d8acc8173070c12a81490b22162c31f8d5508ea00fc1a18593017226844d18997047f269410092d7036b1dd43e088ba8173070c12a81490b22162c31f8d5508ea00fc1a18593052e02e458c84a3162206d42f840b98292164c01f81c3052e02e42518343022e09542c8858b0c7e355423a8ddf036a08f62d48b12836b03643c88591028636c483f8ecb036a2fac6a6825120ee0d4a05cc1c304aa05242c8858b0c7e355423a8593007e02e4098cf1d25c902e657a8b1b21461dc439e83430af6086c11f814f06863c746bf403f829208f401f80b9181a3cfc66f8297022e208c140813111fa26ac18489a9198a26dc1b4893104d745e417a81b4826300fc05c829719be3cfc606830f060a0c4c4dc89d1198a22541b785ab026102e601f81490af6095413586050172132c4d989b513561b8c1008623136e20841b4839b259a1dbc359918a89970c541868b37164a128c28f8b32817309ac12a8149007e0c3c182831301722744311889506de16ac9728df31efa14141bf426b8af600fc0a487911aaa132c2a289b3136a26ac1848201135233144db882106d20e6c13592cc8a8b0c541868155166e2ce459284a3198a2ccc59d8e7520d616ac59889e70bad132e6aa803f061e0c4c18287911372331444a836f13a216ac14b87911aaa4b9466281319be6045c411838506fe45e406c820502fe157201fc149047a132c0988605007e23144da89ab0496188c4db424b9dde1dbc3d8836904961434856451f8b22070c8a985f11b62305c76588ed231e171c282cd6908d1132e098803f029226cc59b862316a61f543b8876f0eba1ec42658b51064a4d9c2c98b4b0c6a18fc66f812d20122c9a276c7ef022d132e371860516a616ac1b486930d1a133435986670cd217645a78b2b0af6430c264c47707d909ae1358772886f3acc8f0846e84d71f1c35984a10a1a406a098c03f0292197c2c98d5504d6197431e8b4d0b22004c43786350f221c5c2bd8297022e036447e89b3135626a44d8883b026226bc264821b087e1694144426b8b261b9c47e88211bbd00fe0a4803f047b4d9c2c9863f20ae337a01fc297047a338c12a88fd029203a41358c0d1e7e337c6ee8d6b005a132c38b8c071d6600fc7c68dd100ce11dc3818dd70dea10da265ccdf10463cfc373811701b2))) (q (q (ReplayFast.packedGroup 6 0xfc0d3862b1aaa06b608b829701f20a220d3c03f0c5615b403680130062059401f82dd0f22355402ac2c1062e0a3c0d681a7052e0a04088805505150c5e9408313959e4e02160c78f198a0a5c31c91e10ed23112018c06d1c9a208c9728d21006210a45bc403180da004c01888fd02ca00fc16086250c3208fc183c8c105cf167c2d184688583155c6b582bb05ba1e446aa81bf1bc23b342a78b231bae43e4662915308fa08fc78b81db0b16200a155d07f086d09ae4f2803e84ab3a0c6ef423f93ba16ac4ef423d82220ae20f2c2dd198a0d3414b81010221070e04b80c082e7227c9814131807e27940e18173026227ac4f485ab00da12ac3d68721007e18ac15d81e5031e04846bc41e5939e2b3c4de41c382e604c44f584b913d105ce01f878f026227a4363862526be31ec266834b06f60ddc4bd89c3139e05cc3718792829300441a6413180da00fc098814903860c545c881c3062a2e4c0a88157047d070e5d68d0502f316ac5d741498c561e443c78c570c7616542ab8c7b06ee2382098c1490262162c2c8803f0c561e440368c5716ba0c349af8b65099a13d41a58377149e2dcc5c8927f26f2488a098c06d0292315c0988315061a2d5a0a6c6130a4218320a4cf1d029a3c7468240b991de19b2036c03f13ca00fc05c823d00da262c2518aaf0c7a1e3c55e8a85152e467c631906b1b620e6c5458b71156a0a643b681791d4101b62bd823d007e01b4340878f0c7a16b422885db0fb61f743e0877702922a448ca888112e5052622881fb09464e4426e81e480db16b42bd823d017200fc15d814901d2070c4c684510942343c3ee806d0eee1c1c1cd8763062d05262d684511a1e05240ab891909b6263211fc5ab19b908f605c8ab90b5a26240e1c15102ae337205cc03f13ca00fc2bd80b9047a26140fd8a9d154618f4370878f154a2a341b481c2847b02e455041e5906a22044fb4149927e24942d681fb0946176c49d87db0c7a1f043c788bb128102e641f81e50b2205241ed823f047a00fc25180b910ca2abc1d981eb046211bc1fc8aa908e64b247888e87156908fe05c893e8293079401f8149047b02e44c5414987ca128c0a48aaf0c7a0f143c7917d234a39420a4c451029107ae4788c4a83cb23144c44189888a25220a4ccff029e35f2098c5ad1a0902e62d684511ca100fe09882ab029202e4606852d026202e432f86051e7e303401f818914f225fc53d8dd914de29b46628a7d0b560da435641898172197c3118189026202e432f803f03ca07ac4c5898306c208f20f5c605062209aa0f2c88d1529062609880b90cbe00fc31183271ca504c605c865f007e0524311813114fa295453c897f094629d4192863d14f60fa42d58a6f078a0da448f88c314e504c60a4803f0172197c311813114d229944be91b3064a18f41f48a5b078a070490b415584a2045a098c131029202e4606852c8263052401f80b90cbe188c302813102aa26244c58983131a0d841cd876f0ee61ec43e390ad0a1a10ca0aac26102aa0c4444d8a97152a2a6473a836f0b562a3c225906b11b504c605c865f0c0a00fc09881eb131104c601f83271a0902e601f81490af616442c9858b017204c462381e5031229e4425897f14f607ec11f864b04aa11d42d88869123e356212ac57b0b22164c11f8a7b12fe212c623858b14fa16ac2a18a7314de361c1d3846910fa29da11fca7b0f2235545368a6f198a29f41b4823d88a24b2a0c4c1e50262311c05c81490b16164c2c8803f04c218fc925823f031209543028311047a09ae54b8a9906de16ac356423f807e07941308131017205242c987911aaa331411f4261860e31aa11fc23f04ab26244c1898d09b6119a11fc311152e2a642d58e2a847b2ae455d85ab029907960988dd88397025c0a9c27f251504c605c81490b2600fc098815314f225fc53684a302ae29d473a891f19d9054e2c9857b02a6072c4c4898b13060d8484d87730f8e188c4c684510941072e18383110722147c44d41538b261e446aa81531312262c4c1830306c2080484d89810eea33143e088bb1319054e2c9830702ae0c4444d8a97152a39d4547844b19d904c605c81490b2600fc098815312fe29ec31181cb14f9054e098862302a604c430280b90292164c01f81e503d7262c4c1824b131907960a981310ca2192c30281490b16164c2c8803f094607ac4328a97157a2abc0f49169156a21f484781db03ca30ac80341eb82a604c430280b90af600fc0a4823d03962a6441d8aab10ce07ec2c8883903d508f644d824b1069072e2d58d0482a704c430280b90292164c2bd803f13122ae454a81530c462aea0a9c1f906c216ac66086b3261504c605c81490b2615ec01f81311312262c4c18eef0ee61f1c11e41319aaa05242c9857b007e04c453c8a7b14de128c41d8a7526da29ca098cd550f2202e40a4858b0b2616442bd803f02621b9c662865d19c618e431e815311360d841ca87730f8e072c2518aaf047b16b422885da83970e543b987c70ee21d7455c8a83155a16b442e90b52616176c553821b0b72190427e8a6b01b63db414441319aaa02e40a48593007e04c40fd84a3047a2a5c55e8aaf039645f490b41cb8b26072a11ecd550f2215ec0f5889b15320dbc2d5936d151e112c2eb8f7109be2a4c83189f283d7164c3aa857b06c2) (ReplayFast.packedGroup 6 0xae487c8bfc84c30be408e41cd9aa612dc2b4849c823b04741308a6c838b44ac0e241238812107c746405592722fa449e403180aa048c0e6803083c33acc11381431846150202ac1e105560a5c08b805500620834814823120a2029c27184f10f690aae09183ec83c300c40f081238556015401888cd0dde048c2ab83b702d600341898ae5052e21bc7d98479217d0c4e01881170aae303c3778055119a059400e858720b22f2c85b8c2108f211cc0ea8539217e1e444b1863f180e0f5c09c86951f263db46818cff19fa33ec22c8d00824700c4377812300621bbc02a88cd02ca00749128fd9017e0c4c09c83430c7e34fc6158722862702fc69d42db803a1bc47b580be839b197c23c934e80ab00c4377805502473f3414b405580621bbc69a80312522048c0b282db00621bbc8aa90b71fb2045c14b81d303aa42140e685870aae303c0ec825504f6052402a847d04c20b8453641238062455485b81d503a63f6409182db0dde073652082970b0e045c138802702ca0e141c187230ffe1404128869516aa0732091c031022e09c4013816522aa3f6414b80bf0bc6076409182f78b4a34fa16dc0310dde0aac8aa83a88557164c01882a5a2aa0a5a140ccad06fd069e00e91bf034d08ce08b823181b2316a0f5c11105690796772829683c3045c0dfc6f11fd5069e82c829682b732b41be415999ee0a3a0a4c21705ed04fe1128116806305ac01841238dda161c44782f70cb901561198254807f15ac6684031807e27940918055006237644cc8a5d062a2bba091c0551c3200fc09f812307b600c446681eb0b2611b40188b0a827f015470c80310b26048c1ed82911f2611b461a41238246164c01888cd00aa00fc0d38632824700c402a835314ca164c53384511c3101b67c9811680ab00c401f813f0aae015435c8c0f0c7a18ac3c7865d0dda2b942ca856d0ad6127c147823103b6074c0f2847305c206fc6094055827e00c4466803f07b6164c0a491b30c561e440ad9303058205cc08b80d900aa04147ef8ced040a375409c815718ae048c0ac8de880ab00fc01888cd027e052431591b307b6164c0ad930302e6045c1d981650202375409c805500d905ce2c9829682b723340ad81eb08da14144f0415b85223e4c5ef414987b608c483f858b0556164c315921511820b7487c811704a205ca09fc03f006204fc35c863d02920a5c3c78ae502b60b6c5cb8139114242340a1906b1df601bc52392a882b700c409f86b902922b940f0856d086e056c83588a11df634ea0f0c03f0c56045c14b80d91aaa0a240f28d3a827f05240f083e50502052401888cd007e18ac6aa82db0272162c17c847d027e0a940f183d911821e142d2828e85b7454c09c4281829200c41f2828118ce46cc1e281c11ba90a060a481e183c200fc1f28eb30c7e1e3c8b8828100b218ac14b8105040a0c4a0f0c03f029200c446681a787ca3acc31f878f22e20a0402c81650c560a5c080848d05160c4a036c06d05b50526018803f0bca164c0f086b8806300fc4f281490062311c01f81a7058204f41a69312834f0c5c2ab8149006200fc1a9862b1aaa069c2ca856b052e03a454d8e18834f00fc0188317034e4c4c10b835302920f6c70c832503d645f2192c2911f26117a0d3c317210a069c6aa8031062e0d4c1cb814907b60a3c18b803b007e025c39783170076052401891a915b64a94192439796f600fa1a9c3e31bb10d363158055842a0152193c0b1015e24aa192c32722fa3a5218bc0311bf638ac20d8e1885cf173418b426b926e114c5504149807e27940a486ed003a13fc0188c47007e164c2c687230bc609ac989826d05ce168c38b8e231ac509ae0a480310c650526135803f0b2618ac0a4413d827a38aa18bc0e505110bd6240848509264aa2160c27b022d0a8e21f811683cb06fc5f74031807e18ac018414985c200748df9085090900c6018865f0b261bb46aa87910e2e2d5401f862b0291073611581cd04a24d420a4c0310cbe164c376865d0c7a2a7401f814905c21bb432e863d0c7235543c88717007e007427f865f0e46161c2c98c2705ba00740f2938107ae045c9818f93212d0796006801903ca0dd415c41e58706073408b80dd84a203720e6c01d197e08ac88382511c990526376865d0c7235543c887170cbe16342c9801d1e0a0dec05f8d3b02920eda0d6c369069e2712018c03f0c5600c2098cce119e9034613d89288063197c01f862b007e00c4170406d844a0bd43c482a280630344018813100da00fc315801302ca1e446aa805502ca06b408b8e2304fa2fbc0e68539036607941c1405585ba35543c8856d00a90346036803101a207644118233a5ca32a41338cd30466346a147c117052e036414440d180da00fc0688d550ace155416b8619051e085c2cf84b6851f159c36688190506494c7a540d1807e01b40188131186e155c0688ae50b2a18ac1db856d05ba003c8a1881881a30f6c1478adb0876208c98088fd01a10a3e10392e902ae03446258f9305210736980850d19e208cc6d040318062069e315803e806300c4170803e82e7045c0e68296806300c447e8131007e05cc0d38ddf07da27742d5863113bd069e23c8a6082e7197c018c13100da00fc01881a7012e054c0b288230ea6388c2348bef21d214e413e81e5070606cc0b941a78062)) (q (ReplayFast.packedGroup 6 0x3fdc79d8bbb03ae011c01d8fb7118e025c0059085063e083c45883410aae02ac0eb91550b16195c16683c9018604d624c84f71bdd002e00381d7041209d479d8ff71776059c02380ab0076231c04b8201026a41f400581ea841f125421441eb841202ac01d88c7012e059c7fb8f3b1776435c1db85270a562f6c0f588b1159615fc5384201841202ac01d88c7012e059c7fb8f3b20fa0b7c09a8209177608040058ec6840304cc00e85270a562f6c15c85db068d05661338d3081a322c41a282cc811307640688db6808f09d47474007863e001a005c01d07d63acc0ac400783ae09d415483b3069608240b381351fee3cec5dd907d21ae0c040a3801d22aa045c1c2837d04e232b437383230ce64df4013870508524afc0de8a1b05ce495c0448cf726621164107800b003a2e1c05380e9086a33cc0038067005a125c6bc40078e061c1c00386f50f3208042558e0f1c0a011c6cf42018dca08043bc8fc70ede165c3a6824d04d110d68db8cf4841f0fdc005ce191b3a33b41078e171c4235cc701810b005a002a1fbc46d16150aa6104827502ce04d47fb8f3b1776435c0eb801d070a0df43738673197e0aa42ab8d748553045c138802724222f9c1478cad04a20ed4437427587ee01f484581d704ea43d4293852915820aa213ac1d72116436413a83f70156058407d882922aa13da1fbc31f21160c7413a807700e2075c104801d21b2484456083850d3a32fc1be80fb022e32b41474381858608be03b8071041203ec08b811303da2054238809f0a6608bc4e54275863e09d2194c915022d09e62ee82c284eb075c23f8161063a082c13c80ab0652155c35490d915820b0c24c827486b3027c1474275837a01dc038827506b237ba13ac0ab04ea045a161c20908d61f6440a427983ae422c560935f0709075e2ac81d7065205aa125cdc5058637a2114c18712c1075e0eb855904123b1c87a84e483af11e4104807d1e76059c099813503ae082c1148fd511960a2a114c4790416188c0eb820900fa3cec1d9830108ee007411490c3098e131433c824b05b202ac5ba88c70132028c1fb8b6f1e3a2c2457a88e91631092e00e83010c0a19544658381104e3c1c3a08b6f1e3a2b4c57a8b1b0e9e2842114c4790416188c0eb801d093208a416c8f1d04f2399a114c62308f2082c24c81d700fa0ecc00e86550ca608a42db8e3083af082403e8167026a04cc79d830108f218142eb862303ae3f541458013108e13b4428824b10cd075e311807d1e763fdc1d9847908ee08240eb90c3098a238c1c080ab118e026408241d78c46142c03e83b3060211e4302801d0932238c32a86530452075c55a8a7b152e45a455e41d7a60e10d43e2877703ae27c44fe90d113e5075e0eb8a6f23d629f20ebc8af03ad08a67fb82091e762eec0b3813307e604d486b80131c5e231c5ed870504523ccc12787c883af2a640eb853c8baf142c23c84770c4618ac03e82091e76059c0998135003a389c2eb8fd50516085c10a87f50bb71b2414745d78932430c1c083591bd916de55c85b58b522aea2bec57d07c916ae2d58de88b67164c8a445ab9012387a241c4831245168620d8cd88aff2d8c3ad82630c5d15e66028a188aeb24142624571890213a435792c308e10d961b28a788adf1c242b789fc893312645268a5109aa292a077c1fd1f9603ba2b7c4dd157515a611a8e1c8a8b1bbc3304543937a4c72292cdd519da08e470e43c7878e29220cfc58d033d126626e8498855f0094157436f86de2bb21e5c64507950c962758324850f167c143452189fe007448e451f89fe0074484450589fe007447c44f189fe007444144ed89fe007443242bf802e0afa26bc21518e9002e2f5800a879321f4401436d8cee1bfa0cfc6ed033d0aa6373852481bf0f2406f42a785520a9a1aac36d140a0d5450f44cb95ae280426f8ad28993054c21c436f86c20d541b78b6688f711ec5af44b986e610e222accf905cd0b2e165845308a22532166ca05165231345644287850e4882165c94b08aa2c62164c4b905920b346b642c985960b246bd44b99b9a37841678d6a896b375471082cb1bd112767c7814c85630444158449989c212721e5c3cb093110f63c2843d0b920f5a250c01f023611ac200447b88f61eca24fc01310a5037e06f844083af0d8c0eb449d89ae2f4224ac2b10bfe0d1a23ecd69068911ee0cb81991a3111be753845508a2256a233c02f006a336a232d2df08a24bea19fcfe31d964432071cca501c50bbe17682ef067e077c0f6437196fe2ec41b58a3c85870b0c6b941d786e22a62071c1d712ca111c4b340df81be038a22fc9f90e3911664218166887743dc2a9860a87f30fe46f4433f83da0cfc15b44338a820bfa153c2a713a910a615a813302cd103e24081bd11610fe65978e20813b027415a43e99f263acc17343e39bd238841678d7286e7168c19e869f0f390c4e0208561062509e613c83e317260dcc51843e386d20d9c52840c381861a8a1ecc09b122506463c18190874f1bb465c435986b2100a1b2ca9506ca2aea18bc31714aa15bc52d439b803a13fc69343978dda007427f8a170f2d0d4e72b8e5d081e398a0c6c18d0ae10c5e18b8a9906c229f21a6cc29122d0c962359026862f0dbc1b48a6e835b06b44e9835d137d0c4e7a7857e85eb120424a82f48557) (ReplayFast.packedGroup 6 0x113c7b080c4811f088c5098975011e455449683331416113c0fb86cd0a8a0c042d892f3142a16a496a8a06825f25d4047812f0666282a097c97513de023c8aa892d00ca15ec7c58a06818b023c4ba8007125a03345088a130dc216c409782230af6177c06287db0f2a10542184223800e172c148412f811e25d44f78a110dc2001c49681ff0b624e448b98efd0af6172c4ff408f94220d445098223125a115c50981fb044624b4047812f14190d464188ccd14110d1e2e085cd0666284476e892d000e088c4ba408f8946023a199c6c106663f3449643338b82173476e42238656007450986e103f616c43668223141a128c8fe87bf0f8e177c2bd92f30b062852111c01d142604be37085b10d9a160c50a92f3114615ec50785df1f4a23da047c1fb0dc216c4419882f08ae4d5c7d787b90f7e1f143a887130f8e177c199808f13fe17345059087082e4112047c54908ae07ec27d838d01961f4c79888e701ea01042b08599005602342c087cb0fca0e240478223025e1c02199c7bf0e26019477e8ef113fe1734505432b88a2114c509801d1259096e12d8438865303fc187d08b186d0c1619c84c885e721d463b42ed800e0082168ce791cda104c73b42cd88ba4db42e488390b8a0b0e2c88884857b021401842b389c6118c2c2851b0d8e482a157c2c723390aa60088019010108ae179822a83af16bc0eb403d876600f2140c0691e9a1ce204fca27013e289212dc5a304b509e674684091d3d09a62ab83b6846b001c00e89dd08a2276a114c09720bd083e1b38b8684132df41b38a3a83db2c0c2288b0083070f340c141df96fe28f45d487af1761075e2d68b9480e30bb403881ec8323001c00e89ec831b490457b40bb81763c7204fc44b013e0634511834f145906361ad836716c1060e0a0929e81af035c06d83a117c9056e502815b08520b320bed0fd15f105be140811681bb42c46fc40a1814203740ef416d9c9a144c11a8816808b01141f4415d9abe05ba0a5c21500b200a2093d29f024d04de1338ce481bb1304200409f95e2282c1a88ae680fb0c3c1828ad880ef0a0c65e4071813e0cec8a582b6800f057407f815d00fa127c003816d18be216c27a820902d2057407d807100ee13e491d807d003a136409b8133022e09e4107814b06fe32b406e826882db05740b08007041203ec0b281ed022e060c0be415d800e0aa47474127a4ca2f8208dd2a3149d012e51e84511475001e02580ff000e00c2068c15d055d001e02580f90412001c068816507da0f942b58655091a41f42be81171b0e10fc9cc82b281a3001c104907d01a2007408d8333120e06446f9411b800e082483e816701a204cc00e8347031a241c6f940d1809603fc018804b01f2012c07f804b01a2025c04a801f000e082483e8c3302360b64242832b03ae120208dc04b01a202540038209012e0ca425f40d1863e082479d800720fa30cc1948385097e30fc37382d102a6049a025c04b01a2078c07d816c81a3012c1048f490096082491d811b0bfa012c1048517045201dc08d80ab146a034403e811704f24a44161801f254e007490c82bd0c462b345648ad515a6132c56b85a9116d0b0e00e83fd22aa1192068c04b041248ec025811b05c208a403e804b0a2e045c1048077023602ac0b28a3504f2001c246801d02d2103c240832b03b606f4068915517ba37a2157c57909dd049e3fd83d4823708a403e807700e2049c02580070412007407d8165177607b4099811b029718ac6aa865f02964e0416e8c19051d09e621e80a307d1046e5dd8385023606f4168422f803a0d52114c04b0061049e02581db024d060e1388026809745540b28e8f0096060c0558161000e007403e865509020b0c327831d0296082407d822f091a159c6c391c708e1012e18e8165055e3a3c0c182790156058410480fb022e07b441485cb0452012c5fc873a855f3a3c0c180ab02c24364908822f800e12041618209003a03ec117848d03da1fb41ac881484f302ac0b0800725e6188c36686d10c7a0e0424041839d1e01f40b08007041200740c1831f06fa0e1418e86550c9e0e3c1688485195e06f4345925b097e14bc11441839d1e01dc0b0820904f20c641c880fb022e07b4443818284f33a3c0b08007055e0b642428481086a13dc1c1838f04f110d600382d9090a057c34e86990a0e05940b080070412007407d8117051e12340f685f51bed0abe7478161000e08241be8385071e0b4497986e7187e1d9c9088279037a18f431d855b08e20f5415780db192510a65718357140d10464208c7687ff3f8c14482e725310fee6a2841087a7154c37e43559e3211921a3c623065631da199c63105be15c4242432982ce04dc3578428849b195455f41d79a6e2b1c34e84e907a9060e1be83370306061c1998daf07a5056e1aa82cc800f056c845800703ae197a0adc0070061046e08b815b097d001e12680ff049a01dc0388161000e046c64483288237093403b8209000e01c403e816121ea14bc0be88b908e6046c3fc82bf82ca07b214dc29b004d0936003824d055308240b388ab13b2045a13ac165188509a61fd8842849b1464003420f89b22f6c411853107f60afa100c8cf10d907ae0b28d128187430c766825d0cf2130a023ca3b16fa110c5d3400b87fe0412003c0070156082413a81670266)))) (q (q (q (ReplayFast.packedGroup 6 0xc7431f800709350f4e0b2856d196211a21e6ca17052d024e18e863f079a024c86087ce879b0b5c439837e877b024c1bf42d785ae17f20beca2902f90b5e7a282d7077318fc18e8007081505f604785bd02f90ede98b8aa509b62a8212bc16504ad0ed6232801d212d0ebe0f791fa874317342e388c108c90e7631e908e85df0594177436380720d8a1c9ce111d12103474c425b80763042115c165214209ec00b822b04b50cae2ab832a85e7059417941c58b82071464b41338ac204ca1c8c7f110490e3e244911521c9098e6bc82631acd0dce3768fea80d701040358f4d06e50e3600e800713150dce11b8920806b00d41b94355829e00b41aa4193871a065c0c98d64871b35240ca8e6680ff01cc03f438985da0a5a1c0c02102c63b021b9c3d321ed0a06021828086df11cc3544367a27e25b47664363809e0f7404042f381fe0bcc768435d9ae600b4676413799a604dc67a418987ee00740c4435b812e3b6a1aac1090bda4602167c10b059e446c7674331829e203a0c5c59f0315037e00d80de85f31af4198422d8dd60be2028c05104590d3e194808483c308540f0434d871e0d32153c219054d0d26102887881bf003406f4345815611f20e2c56b03890cc63648372864f25f4003893285f319c495a42b988a611444a7801d16850ade5a08b3d17ba113421040ad864e023c05689328237046c228844514890ad620d8419080a3a42149c00706410a369a08aa6850b01cc00e8464847305048ec41578472055c7a942578a0600c211fc073052d089e01b8c10835b06b427084db147506b65cd8bae833f06ec04740539fc60b9c02983fe82cf06b41984155852e045c2e18288826708dc39b9134822b001c00e823f1331039e101800709fe01ec03a8161035622e204dc36f01362cec56b834f1659026e340840306ba0da459440938406001c1c7817f0126026c0b388dd02d21544327812f09fe164c50b85c10b86229c073409b8126001c27f809b02d629fc097409b822a024c0f1809b040632040bf800702c23e5c3c88d5502660d241448293143504ce04d81611aaa024c00384ff052e05540cf411581360dd418f82e08137024c0bf838f0406001c27f865502d6026c852803723524d446b487188137024c101865502d232040f18115012605fc00384ff0136161c14b409b8aaa0e3c61c8d5a8127080c640800709fe024c0b4865f1e7e078c04d812f22b218ec0aa81e8813705fc9a88226812705fc099816111ba0a140498ac102de0d22049c2850266058446e817f071e19343298093192a026c1a486c9196a04ba04dc09b04ad024e329864d02660a14003820302c223740bf838f006e024c38c82b504ae0d24364828c856b05fc0b78340850b001c27f82850a7214ac2fb8d410dda04ba142c133000e080c640831f056a0aa40b088dd022e0a1465a915c83130adc0c4894a856f11242298b0882df09f408b41339fee0c7c101838f000e04cc908816f075e0272099c20319023be409983f302dd08ee26784d5157505be84a8ef902660ef47fb831f02fe080c00384ff025e1bb411d8ac10cb20d241a2863b0c72235408b816f04a20ed425b423b800e13fc376838f0c4e185c3268759116a10e2113c1150691062e13f85ce830f154c30840fb806201ce1768072814b11ec047409d8bf6027203cc01d14cd01ce03980ff031501ce1808007020603ec0398329003a059403c86e706ce25ac08e848b02be18e41c48363051e04441a682b880f3001c17c811702ca0c0408180fb00e601e419480a5030e09fc4f2865f0c2e04741308c9106aa0ada0c3c0a506020ca400e8c0d051d0296003830106520d6c00e882306020ca405289e5000e03fc1c040a580f2001c17c8073020603ec18085150052045c113801d104603fc4d38329030e1574052823b1ab6189c402438986021b9c1b38c07191e04721c0c34306fe07621b3c63f18a10d8e31282dc85f30c0410a82190026202c42882f910990d862418c7c86b7279408e41e5800e0792115c6c70d7e142411543599e7e30346034355803e003c12789ca86a3064c0474347853a31141758f4b121e0a0c2814333832e0482195c56b07b61652041c63f0cb50206040800701050c360a7891085e7315447242ef806e472c45380fd0e310ba635f870e857b02ac1794291815621d463d42878aae246a12bc339050e10e2111c36306c2023a04ec2ef0139087629585271ec5086e00e84ff0bca155c1ed856b0bf212dc6158493223a0f5a0fbc01d09fe193c2798a1706fd056699685d302b106d6354833926bd04be0038296811f04bc4ba8007011e0a5a097c08f142604bc508821b142a1b740fd89ef140e06d40fb408f9412023c296421b941208744f7812f1422023c41886e710821c5c6238a03087204ac18686350c7a2834148876105d2086c12b85930a06284c01886e100ba088c7d04257811e1b9c10e89ef0e2e280c186812b0c4604bc508935f099a0af43de872504ae42aa15ec21d025e28447c48a06852304ac3d18727091e42ac1dc805d0062193c1f5421d93de04bc508808f1062128c5068a090dce210431e87170872280c1c98c25043a27fa111c12f065628420fbc315073904be08b8a0922aa3dcc5098593037d031618082bc811f28244188ccd1426023c0978a130d82001c49683471416) (ReplayFast.packedGroup 6 0x9843388eb5064a4d4c29b81d684c3005400e808683af0a2c667401584aa142c1da84cd08de098433885c120e23b641fa84ff002a0ab40eb426188a6136c4af425588a611442678959003a2ea203dc07b1e71093613f825d0cde0c1a120c0db00e60f147e985e107ca08ee7db92c8843301cc25c420b8c7a228a0f5cc871a9d075e217888a8387167c2d183b8803f185c00f41498b0e163419484ff0292193c04282a9181e229c84586ed086a070c8e3824c838714fc6364149865202146c780111f2e0554194858d181e1bb4845858709fe052417b83c0806700cc673802b1a49067e0f983848227179c2df93152392418c24783b1225d03f600b800d01fa03fc8e583cc82070b1c8d140e395ee00744a240c3899a06540cf406d822611e40eb81c30206044c23c81eb00da075c17681bb08ee422c07193150312413c0ec83fb018612646f741eb841600820ebc2f30205044e08182ed020601b484581131bd24524071411387021bc41c4410380da422c32f8479269e37a41428d7101c501b608183dd00d9040e87a85290ab2044c0eb8de9007211bc08181ec83af43d42ac80390aae197c01080071ec21b0499e41c39cc639842158d46822700e400e8112820703fc0ec8103000e02045f991d3079a097419d82df0042098412a4191890e12a203fc07f010101ee03a807b17b105ce1a780308127138c049416784ca35e20afc01d0655054e1998687093905165bb844912a504f609e895512b2257c49787af07e20dac2118ba0827b112451b8b9911922e7a098c0b50a8209d2091c23b096e2ada089c5c12679034e15d82b30591028e05180c3227d02ee6389198803742140af8fd9004a02d407c8101000e007400d83e107b600ec2ab80d301560b7c170931b068e04441458145252e044c08b82a70246059c05d813104c604f42d5814f13c1048e003801d1ada37a46f98ded031227840a78ce08227054c17c825681a742140af8fd9004a02d407c810100360f841ed803b069609d41bd81b306ea11fc089817305ba0c0408b829d01a609fc19c40d384e2009c05a8007003a00ec2ab857b13961a542d886c9250a2bac7f2812301a602ee0c48e190176387a091c007003a070c09181eb03223c740eb850d03f6128c29d8e210d062f320f5ce1f13c22e1c28681f90bb22f3c4528bd2824738ac09184748387386c4f08b8722fa07e41ca87710e7a09046bb814f04f105ce10c854121f1057e8428cbb0076009408081eb0386001c00e83e107b6155c018829d022e0a3c2459215245a32820a2c64f245500960b99084803742141ed8f930036096c64b8294803742141ed8c4b0aae4a9434786cd214e1b040af86cd01b6001c32e831b0692006c01280ab0bba051423d4349906e47247db43039cc61a0c73040d78c9a20741814033806600bc66940598aee016420140bd8076026402c8577042a3edc05e83490202035c20144c39d321a1474d43398672095a062c01d0b260312174c5431139047608e82e90cb5047600e84ff0c85020e18082972666020c194803081070dec311830101060472207c1a9016e02d42a083fe8277103c09d828a827f003400b813f10551306102903901560a2c0dd44bf8dce188c42086a08973342425c85910b161ad225cc3ed07d60ec435542c38a4e14a4161438f90724db211bc55f071d01ae11b806a896f136c55943f387e60b7a21ac30710fa10d21c9cd110d06343a168c39305a1126e04b9090892f188430a87ef198912568458030892700641f9434981f20d22247c01d09fe1d62246c0ff0061122e13880270fdd073e13f927082ef05dc0e7434382ee1aea181c69b0d2e0c1a03ec3430916004403e8a5b0606295a245ca5515920d0c1848011158904962f7812489071144282447d9296001c4d0447b84ea0e0a159c09d1161024e15986bf0d7a024a11ec2df05c20c6c11e44759e3a4b2c0eb447185060ee2236d3151db111ae1a0809a88d300dc0d48c0888cb116c960445d840a22b416f8111005107ce0f986a884cb345c1328d6683e70df433986a083e3023c0f981f112890f661ec833888b337542b48d9c82cb0594629423d82ca08f222bc1652411039e0b280e6889f05942ce421b82ca086a1ecc16507b10d1e0b2834686b305941ac41f782ca07da182c165060901c60b28070813b059404e444b82ca363203bc16500ed0ac60b282b0849b0594126443982ca12e21cbc165072d07360b281cc835f05940d742f982ca0be201fc165007d05260b28148886b059461d442982ca1232088c165022106ae0b281aa869305941a4442182ca30b220bc165185510560b28daa881f059468e440d82ca32ba205c1650f99100e0b284d687ff059462240cf82ca033a1fdc16511bd0fde0b288fa87e705943ce43d782ca1b3a1eac1650bf50f4e0b286c28227059408943cd82ca15421dcc1650a050c760b28474860f059421c42d782ea2002156c1650dd219c436b4093a11e118c987404f809e45ea00fc165042e0c1a008c87302ca024c16b8bb31e8a0c7431f800709fe0ab404d83b90bee463c008801f07aa15b42aa8651096e30c40b58c2b224e422c1fd42ad855a0c7431f8007079a1c6c14b43cd976618fc00384ff1efa0f32156cf45055a024c5d9831d000e13fc31383d50ada0f4c25b87ef0b3e40b47f98f3887ab)) (q (ReplayFast.packedGroup 6 0x25c40d78d2b046210ac1d89318835f0ffc4758e1b0826382c7db80bd12ad06ae17584932271060e17182eb042637120b9c525003e38820b7c4731c3505ae24a852482c3058470c41659ae6385c1678e1882c335cc1aa8dc4827f0fac76340e7814e4ba41fe8ced0712045c010816302c205bc00e85c302ca0f6419b8d810a52039c1dc83a881cf0584374838306fe039c0d582d90d95044e376811b1ded03f60e1825c81f709fc21c40a98b4a1a5202bc28b0306015c06781af0151007e00f80fa80eb03f417e401f80ea1954018801f04a503ee32a811301f60a5a089c01f0caa05ca00fc00709fe195400f807502d600dc04088a71862441a03ac655061e00c200fc65502d601d4328801f0022044a00fc6550b26162c6c7800709fe007c09f81e883fb39c42048e7c83eb1a3c788406380c63c441b041dd9a1a343a0e3c2ab05bd067636e84db09cd032606492c1095a4062052c1bb0149066e0ad867301a10636135801d2655061e14b84ff09ea0a120bbc31118ca14340cd414385aa180209fc695052904e6125826282530a5c0948a96825b08140ee81b6825304a40188073154504a65518129155e0c048aa8ab909da003c3f382cd22f904a6180838d22aa2ae4251800f1815048e2f187ff04ad046e00e84ff0c9e285a089cf9706b104360c4820f023503d62f682c50d0a061a049ccd50b42335a03dc2a50126063c58c84dd00f5024e57b812f15fa023c049810d1639024e047812f1346024c58884f11f5a2c6425180f5074a133425f8014821b04347ec8b18821b136c07a407b95ee024c588812f1346128c7b7807b01e903ce27088be8127043458181131632024c0798a670b1616442788af7062a03d4266829700e600c432a84db18822c72079c6bd0d8208fc12b40938c7a044c58c80f325e6024c58e896b060212ec57b40938c7a4bcc58e81131632024c35e906315ee2c5c26880f506020c444f28ad482273f64049c08f03de044c58e8af7031a048c570830b02522c6412280928253137c07a412382262c740478af71fce1dd43b58143073a048a049c093162d048e7658465162d044e047811315ee2b5431286e702462c6410588d3162e0c0426980f48247415414b411394822c640478af70622137407acc0b01ea2c44251810d825e268a07acb030a1613c43f380f30b220e3c0c440f3859601cc1f583c5031101ee57b822315aa289c0c68b0300f64814570830914cd01ee18084f103b603cc03d89a281e70c2c2808ae081d709442d340cd9c3e34ac2158e1a81070bac19a847080c70d4c72a8e5f080a396a007c4cd01d6018c45e80cd01ea0dec079810d06f20dec08b80d9040a003c158801d1f5a03ec99588d8801f18fc08b820504e2009c45e813f0276020c00788b8810704ec1bd80070106333c81082fb23da14e42008d3c821b0dec1bc8117040a001c00e8271004e1334190863f0dce188c091824d0226043409d90828247001c0108205016a002a089c0070c461b9c31f8021022e081400e8271004e1334126810d0516002a086c117044a2fb414740f581d6018c08b80cd01b20814003801d04e2009c266903709823d7c006801701ea0434112828f08664be4038410d91020c8207ac0cd091a13340dd80ea81e703ac0318fad0ae629e2066c063099a0a5c045c11704e2009c14240638226136c07984ff01d6133409c8123127a2a540c08297038e07d412a8219033a26240458a950dbe07f42cd87710eea1e843ae8062811704a4096839d1559018e3ca8715131218ac3768a95070e07f44318aa10cc6164c24286a508fe320c55384b118de0ec41e4845b155a033431a8a8307de12440bb80f508623ff485a90012066158c1dd808b021a018c2524219863e086212ac62b0dda0c0410c82e9018a31fa10cc62b065a121400d839a83eb03cc09c829700aa198c13541c78272044c26d836501e6136c49e81c70b5e29920e3ca950dbe07f453280af1f8d06761b48a64827303cc14b8ee501d5044e0758fd901e603ac0918f73157a2a9437686630b26044a079c0eb099a007400388910246060409c886715762af42288aa501e620d4231906307961af412a887c81e703cc71c41399122048c07584cd09b62a8400e8ab9000e26242db886103022a5407981f9043245f414640f3840a23ca075c0eb0ade13349a740eb948222f422f40c99fce071c7ee40c794ca031c03cc45308a201e449940c7818e29942668a5b1f8213a405d40c7811e29940fa84cd14c613dc0638933003a001c533845111ee1f143bb8a5b0fce2eac180807d0272296431f8f56818f03a40478a65015a02fc06386e514b5031e532845314c605d40fa8845109213340ce83c30f721eec3df87a90f1a1c4c07980f1208a032406580c701d6297c5298455087e261c1f78d39095e10b47fc85990c3e091a142c6231db221c4236427980e608ca133c3031cc909961f2801b07d5098e2d58a5484c3099c1a840c3814e030a12ac52f0585028620b80a083af149c0eb418b80760d6a0a4c5930291020e00e808281bf178c0c540198032037a0f0c05703c1079e01681e6830700340c141d78a660f1a043c0ff05dd00562858015003a021c26e804a810f0054266850b076a09540eb8c4b01b6007424191c914924a4c04341d784aa142c1da84cd002a060422b8205019e) (ReplayFast.packedGroup 6 0x1bc477b83df0a3a075478f4025803a48940424011805633b2004c0091c3a039c008801d004a16ac04b8cab004a039c00f83e31bf2014470f8e211bd235cc342805d006a17ac70b910101b9014600880250b56019413e80510bca178c11580a901b9019600880250b562ed406e402580ca039c00e80251bf1019602885e3003e018416981f680c338846b981031b8901762128e1a80a30174028807500610146008805d017201942b6805100c24ba400e8bdb04ea02fa032c06100ba00c403a801d1b1e0552030c05d003a13fc01880e7006e01d404b84d911ae05a202ec0091c3a01740628dd480bb00441fe85ab012e007427f8031006e30c424d4011803a02e400f808701ce029c008808d096a0b844a1401180c21334032801103fe407c3df8713010e038c078805d00fa02361808061099a02e4008850b024501f66f481730d0a387a032c0870172018426680650022007c57c87e706020b8403e408780c2007408b91bf0135018605c85e5003e007427f808700c2019476c867110b2043c2678afe80c3018405c801f0b662c12043c0e30002039c1d6801d05a2089c0ee4061811a018203ac07501cd018605c801f0bca007403085b3021d018605c8011003e01841c980e70b26021a030c06104cd043e5e58f691601038e47a80b980123872032c81b022e007c04d80650b26043c08e40658136007c37480110a16007427f8301263216242c78c8b237e3102008c01d00221ba408b83a9013601947d680be80cb164c5804011822e026c1b9811f00ca02e45328315061226840088ade8173007409280be80cb047c1b985e50136029c00e84ff0ba2296c0718af515f20494883808f03e2019407887110e520d7c5719225017104960f280c480cb01947b08996823f0dcc08f81238b264c6208fc2db013502e617e81228013039c6b9801d0af602e408f81251bf2017c17980bf237e063c70c8ced066200241868e1725fa0f8c0a1824a824b46fc23c82f307c6054c70c411f823e375205cce1b1c3e00742128df904b602e2090c14f0625047e180857b1ae1039e08b809b813602b62c98372813734ac04d80ad01ce003c213800081cf039c52e81199a561ac400040e7803a34ac97483fd015e0b041a5811908b24bd40734119926a3f0449e40ad813600746958c37075a422c000800f015a386c27a803106020eda04dcd2b013600741d680011dca02b204dc1bf003e007427f8149022e170c091825710e200c400e811900220c6c04d837f07fa2f2c68341198dda170c0228119063e047c64992e8823f00745e58cd682330fdc1bf83fd07f22b2a087c08700610426101840b007d020e00e93050105005600a8f6e820f0d2c0cd8c7681c30df434c80a5089601dc92740bd8696066c24b8c76816703440bf809a814b093c182409182f22c02041c01d16fd01fe1bb8c1480e335b4136814f026d018634484c280bf152470f404d85264b2417f400385824bf2000c1171bf2017c00180611ae60d8c701908b1c3a157c01c804d00fe051c70c80011c2e001c04184ab00e21c7c3f184771c420534239808d89b6386a038c039009a386403f81472116387400383631ae6380c2af800100e2385a041cd730f5a1c84038c121031e11cc05f8bfa800312247a087a50f5a1bd43908001071501866fc811700be422c22c83730711000e84583631c0600e415d806108b2367470c80030042051c0b180711b8a483c08784771c2d01c651c8e17023235340de80e10895000e0308d7300720d8c1f1824b0ab200842fb848b1c06367415d814702c6000c07092a700e2272a001cde91c3e09c408381190222385c13e890d1b6616ac3c585990e421d24001824706ae047a030c039009a01fc8458373025d017e6fc816b022e37e402f80611c2e020c0488ced1ae609c40138e19029e007c710835d011a0cac14b829308e6195c0c1819f252e04ec558409180be018470b80831c3e007c7108de90d0a0f8c05280910b560dbc56b40a582b64c6c04d409199da017c70f801f1c4237a434283e30a9e058413f833d0771020e0308e1700be007c6b9801b01060ff423980a481070aec70f801f1c42153c67682d31b8a0f440848e1921de1fa2030c05f003e38846768d7300c2387c2a781e71c31018602f801f1c4235cc15d920f07c6020c030808d8b8607da030cd9d065638645ff8e0280bf33b41ae827125fa09ec030805f0576387c0468f15043a04fa046d20f0ab211e470d80bd0171017e6d982111c3e35cc69592e9049202343a3870d0122385c1d1810b0df6017c02180b31c062fec78a8479241d024615d860108ee483a030d2fd04f636cc1088e1f1ae60d741388091024a34ac124808d0e8e018470b84730199018638f8ced0746042c37d80610001049697e8d7306ba38640c88de902a6156423c813f1c3611dc78a8eb3032e385c6e282e30249054e6f48ced1ae6053c70f8e2102ca054c0b741919c3e46fc12d8e1b0173104c7054091a5fa09ec04885ab25d200ec14191c507fe25c40f08527027d024697e827b1b66387c70e854919da09c40d781e9017a382c04887470f564bf409f8e190172053c0c840bd817a04fa0f4c007042233b470f8d2b0016092404682050e8a1d0c04782610f4e2fec6f484731c2e0e8c085860f0dee388403082d9132106be70f83010a4e))) (q (q (ReplayFast.packedGroup 6 0x2ec41b4807a80e301841a584e90ce21442030c061175a114c07480711762061c4548a3c80e301844038bac80c325745bf806117624154038406192ba001c4ee800100c208140c084eb03720d2c1e78015840a001c4ee800100e614145d683b5045e005422b80b7016a08e2038c4e90ce201c41a5851080e32dfc0388001002a2eb2038c00713ba2eb4251820b1749000e51e806103f21b7c34083711d621dd400180f312b901860fc86df0d020dc475887750e561f043b88725147a01840ef8071175a25bc26f90b302ee128c0d1835f03922d0c5d28151029e2db4315839d08c612040778c7912ba01cc11d407180c21a040ef84e3269d018651e80b100f500be03e8079005e076404380df00ea01c40398fdf234e02ac13c81170c9e195c14881c304ae03ec460867500c204d2043c07900ea00bc039807100020074044827922f901e603a802f03b201c40398fdf0156036c0eb8117008a10fc4b482511eda23048f9407580e600bc0ec80711fbe469c000801d00ea045c6c38045049e01e412b801f0d2101e60448129261205646f940758002021c1da402f80e20004039802f00ea026c03c82332431026e08b864f0cae03ec1f44079800209e40c44075805e007c16f406185220d140be402f80c201cc7ef91a7000201d40438079005e021600e8001000e07048d9824114b901e6047801d00f60c04039800700f22d8c4be80c714b604ac0c9853480f3023c00e807b060200042e985d51be201e41808d610256023c0f7826103320ebc1c887250a1e2bd203cc073000e03a4193847d11120664605899680eb01cc0388061000200bc52b407180e6002c106800725923f7c28091a70002007403a81d9039e3b3427e89e1021a01c203ac0730016083496480610a02000403a81cf1d9a13f40c4407580e6002c106811700020b9c0c4406180e63f7c8d38001003a0184759807d05d645c439a834103b208c403d8075003e1a9a03ac06908a22892034cdf10ba637ca033c07914c90186039811704620b0408b8f930002017e0ec8188808301cc000802f96c6108c4444027800201cc1f583b480230f4c23f4001802200041d68c3700fa009c017865522aa01cc0088001075a386403e8ced0602001c6b98485029e133430e402f804e387c0398ced005e38646b9814f0c460452017c011000201cc97e807d005e010416980608083004403e807325fa009c017831b1d66388400e882300020eb470f8de90b561a1458280dd0dce22640fa402f80fa01cc003832100ce01d2013c01100020eb403983ed0022040407c800100e633b4017807d0026195432b85911c42045c8f4877f0f4e009c6f4806105a60212013ce1f0d0a03d421d814d1b8a17a415d848b01390046039835d022e09c4008802700823672013c271004e01cc676807d01d209ec0348e1d00be0a047018eb31e2a0c6c033813880d301f403980070caa15b41a38e1922aa01a418d84371d66099454e4069810a04e2020c07319da01f400e80e9008201a438187e5190a1594110821f1c3a380c29182e30caa0cac1498e211bf20aec3f9401180e6002c08b820d040a026c13d8d9d00e633b40208271003a34ac00880e9186e01a438187e5190a159470e832b1c05026e97480c70199023603983ea80cf03e410a807d000e045c190806705060e14172837c810f01cc119408580fa03e4003832100ce01f408080f90caa001c08b8321070a18fc041c6e701c207ca03ec03100e70bb403980ff186d01ce039807d0c4e43d203ec3290cbd01d66f4801d00fa020c1758075104602cc235408380fa149425a801d1046098a03ed2fd062e01d6055806b0d520814207800a8007007403d8007025200041d68075000616ac1a580211ae633b403e801f0cae12147e68e19099a053c4e88fc113d101f600e8075000e00846768d73025200041d68e19000e00740a783ed13b9000e00e812900fa03fc001807d012e00740e58075060204a400080130cae0ee407e8fcd1c3e35a4212808280fb007408c812880eb0074094807b091a4ba4160845906524c0a036c66f0cf60e0a035c10701a1019e05b8130808737bc6f4802d0832378a016cdf300ce11e46f7804300ce007c6f885491ada15640358deb1bda01b46728de90ba614343998de5005a0cfc763827b00ea348a016c06d19ca00b46f88ded1b2a18bc09040678086019c6f890850109019e0358deb0af637d42f58ded00da33946b68067021608dc6f2406b9ada01ac02184771bea11cc6f7807d010e348a03ec07d00cd01ae23b8de5011a37c46f6854900da33946b6802d02ae37340a784731bde010c6fa86a922321a0c0358dc113be36545e28600811b01f40424087899a1a0c0ca86a9037628fa03ed0850087010c03683eb00fa11e4033407d9bd2107c6f740679bea37c46f6806d19ca35b432f806b2232365478a8dc0808737b40368ce507b637946f4804300fa37bc23c84731ada37d46f5802d029e1ccc2f5810b091211843cf879b0e161e1c033844d077d02166f484231a4501f620f8de880eb07640614051803a014201bc03700cb164c6b84051830e0ef2027cf1f00b900de015805d0b82014401b804f166901460a4805080bb0ed4004405180561bb401ac0091dee0ed2015c02b211635c2015c6f11ed600940159225003a239484882728057) (ReplayFast.packedGroup 6 0x3c0028fd9040a03e405a800100e600748be80590ff9004e0028fd90002362c28f84450a41003e00181171022003a008c0f9000a02d405b820500fa01cc32a801102be016421480568023001403e8073022e195407c80b5016e081413282930c7e01c42a08225024d003e002820500e63c6405a807d016e036c00381171b0e10fc7c9801900b20a2c03882e702220c84022837506cd0016007802900fa001c08080f9022e004c00283210c7e00441c280d70105004603e8117001e004c00280070642005c0398011005a00f200bc0bd01a1004603e8029000a045c00780130caa01ac0018017057a00b48aa8001003a12142408d4d116208045fa843e800b003c0098029000a006c0088003002f045c03e8073000e16446b4825703960db4245401180fa001418d800f002600a48aa8001003a005c00180110219005e03980168037001403e831b022e003c0398045004e006c00bc62f005a3acc00b401b805203e4080807d0caa006c16f86af0479009e8aa8078802301f418d811701f2040400381d7008a0fa46c3935d04a20064314834d05bd001603e831b000a3acc16c802900e6099400140058052001402381171f6e10fc8aa80270052011c01d807d05b2003c00980f90202012c04b818b036a191c008404b800a00743f5828e808f016c002c07d05b200a400d8005005f01cc1f28002800b01f401482d9003600147008001083638d2002c56b00fa003c01482d90036193c16982bb0026045c03980051b86119c0018eff0b2217a421088c109160e0c036844f01d500162b5800300fa003c01482d900360aec0ae90df0fc61e043ef87570bda193c009859108420e0c191829f055e00141cf8d6e801f003c023802f003a04a401480a722aa00040038451152a26244fd8abb0dc606945b48a7906ee2a22023c00122aa019c0149281003a45f406d818d0252029c0038451152a26244fd86e3088606945b48101022e2acc53c8a8926ba011a017c68122aa15bc003915524fe00bc1218681003a04a401480a700fa0c0400080bb08a21a0454a8a650b6a1d2c2cd402f8d0200a4053915500fa0c04003927f005e2a544fd836b0b361dd4395872d03422a240b88175156619f469b915a805f007402581288053000400e802f0252114403f807d005200bc0268c71000e455493f801d025215ec18085b5152a2aec2ec86b30ade0e62026c07d005e01fc8aa830114b629945348085240e023a017c0030026018401781170052057c03f915500023e4c1c2805f00fa193c32b807304f6070c13f8075009900be03e80290c9e195c03f802f00d2045c052838280d300a4039801300fa00bc001807f1fbe0e0c6b48d3680c301f40148655090a120403f915500022fdc3db402980fe01f401480ed00b601fc01780d10059016e039803d87da000a014c00300fa0184039802f00fe0e0c08b8fdf158234dc1278251001607448aa807300fa00bc16087eb05a63f7c964803d0116016c27e84a100510186043808900c2000c000801d011a1cd40ec806900f5022603f80d080c301fc068808700e601f40008ce51be201842e9808905c60a4a030c073003a0182044ce6b1c7a152c0994087870a01fe311807f000602ac208407f80fe01f4665811701b217d41be82d9010e3b34160843f01121a648aa83b90117000400e804122f902268aa8001076a21049af408780fa045c06c807f19960a241be82d90bea0c6c759800300e60fac03e801d0c9e0ee42068875050e121203fc0731fbe455403e8001000e00743398623022e002c0e88c7700fe1b3413f81eb07422f9a00bc07307ce000e00e80170005011e8ad896d05420d3200bd15500020ed403e830100e6001c00b8a4724fe012c4ed8b7d14761b8c96b87750ede1cac3b5874d010e022c0238baf012203245d3825f035a02c41218088808f022c00b804b16fa1b8c0398a47117a011a045c04b1601021e1048b00809711440004017893e029c03e8301000201cc00e8451046a4bac1d586e30eea1dbc395874d002e021c01d80b703da012c10480470b5a097c12180890832342c6c2814f1cf502260d292dd168209bc8ad401781b6000400e8017012a026405a939903da10f402386c9200d021e03e800125d60c0411a83ab0eda1d94228801d03da03040448141010d022606d820507fe16ec0c0817b0d1e3f140a58454810f00042288ba30182081400e81ed0b5a01f49758301046a0eac3b8875d0eda036c0ed854116b218dc7fe8299010e3e4c21f805307a60d9c1ad80a2810f1b8c1c380a704522c7c2dc8277068619945b540798002007404f407587aa2302038c0f9016e103c0988c7280c318bc0944015811600748de4003852e01840388b7f000628f45d686e500ea2ea2001c00100e601c45d68061175208141da822f0d1e02dc05a8b03000605ec0bf814b16da11547e18b20800701c400180f706960052001c07100f22ec4043800700e600044ee8b7f0006081411781a9002a0da4581408780c22ea403c8bb10cce01c45d686dd099a25740ff846f0112240c2598b9d07de10fc59080cb010d02260388bad03fe0724043c19d015e01ea03cc4f5147a01c45d6806117522c0c05882d716fd01c6038807880eb110c03d406180c201d403cca41176101d603080719fb204bc4ee800316fd01865bf806100e2)) (q (ReplayFast.packedGroup 5 0x4c4c765801d004e151c01984bd073e1dfc3cc8485029e1a640d884a70a160bd200dc0190e8200d47664019806200560038149000e003c331874103b2005401d8020802b003c3318009000e00ac00d816d04b232d2008c2a300b9003e0078039000e30da007c0810092003c012804e800f004401b800680230bcc003c3a70b2600c401680070012045c16d85c3002200c41d3856d0bca00640d5401180620e9c32a82df00620e9c32a88b105722d02003c031005a004401883a70046001a008c031074e006401883a70c9e161c2c686ed0052002400a85e307ae0044190802f089e3b9c9a2805c805f004c32a8c9d18b20bfc0ed81d303c600fc22080d3056d00461d385e30dda00bc20a8010805f0e9c0188655063600a432780090a72113c1da81c7005d00a601883a70de23b040e990851ed648942f1801900520c6c01883a70caa43ec1f940298bc6193c32a832105fe4b0c1cb4001800200a201ac5c1022500be33181c4804f178c10d40238046164c0024023800a008c37681e5040600bc0138149006900be0f2805d0dda14fc2e08ef708823cec0844023805e06ec00a81e5004500be028837b005a06ec10181b702fe0c7c1bf40238082080c0118319005e045a020c041069602cc64640418406010c1bf817f005a06da00fc01f0b6500f601e80930846342a01ec093083a335a016c005022e00b42e18373015a07dc08d805d0636011201dc1170b860dcc18f81f6805f011402e402d834e0012000c001027900a60008144804f0004234401d8536073200dc00100a9006614d8a7e802f00045e54013853621f2008c29b10ad003e000933880170a6c18e4007800202fa002c001052d000e4a38001801e002c0028fd90002004407c818900263c4400185ad000e0ad400b84071ce5001e0028fd9000200440c48003088e114407c80130016007427a81b3177e018c1b48b868007004407c80131e2200147ec8001031201f4003801d13c20c0400181fb088a2ee4267801709ea2f044528b86802f002c00082b503f9004e0028011016a02dc009800b040a005a001c0050026000c00c84f5097d006600e80051fb200045e98b87000a3f640008011031203e405a80b70026001c00e89e10016081403e830103f222945e78017830213ac2ba83d3005d00460058005040a01cc082806f1a7e0354694400b800a0814039800b0022085c10a801305ce045a008c0030022000c002820500fa01cc00383eb002e11cc23c8019016a06cc0d480ab019e03e4038845d06410066001807307d600147ec8001003a291c8be85f30081005e002820500e6005c0968104802f000c03983eb0766) (ReplayFast.packedGroup 3 0x141d3801f001a00242f180070006161c2c6864f0772002c7ec88d100260002006c59300060042003c0650031000e00d8663000e4e5c00a80030011001e00d8663001200540019225003600740048663001e00540038017022e3e4c01e801b0cc609a4013800d12c6438a00ec0090036198c00a80038006114c580401b802a002400d800308922bea00dc593002a002498a854d0312061408b4019801e00c200ac3a7000e006432a801b03b2178c00a859300ba007499a83b8803b41d4116832e802b001c00d801903b2178c08b82e707d20bc40b380e50bca198c7c980530c92028415f8417090e01dc00a82070caa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29350 : (runProg 6 (evenMask 217) (s29350,get4 s29350 0) p29350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h18 h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29350 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4012 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z768 15),(R Z5074 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1922 u102 102),(R Z6076 u104 104),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2958 113),(R (R Z7256 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4300 u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1161 88),(R (R Z5237 u36 36) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z6583 u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3177,(R (R Z7780 u104 104) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u88 Z393 88),Z4628,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1394,(R (R Z5378 u36 36) u86 86),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6823,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3327⟩,⟨⟨(R u79 Z648 79),(R Z4924 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1549 u96 96),(R (R Z5716 u36 36) u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R Z7121 u74 74) u104 104),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4092,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R Z5128 u36 36),Z940,Z940⟩,⟨(R u38 Z1939 38),(R (R Z6164 u74 74) u118 118),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u124 Z3002 124),(R (R (R Z7277 u18 18) u82 82) u104 104),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4378 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1262,(R (R Z5273 u36 36) u84 84),Z1262,Z1262⟩,⟨Z2241,(R Z6640 u104 104),Z2241,Z2241⟩,(R Z3224 u118 118)⟩,⟨⟨(R Z482 u42 42),Z4718,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5470 u36 36),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u49 Z2511 49),(R (R Z6905 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3420⟩,⟨⟨Z695,(R Z4948 u86 86),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5774 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z7184 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4168,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z996 u18 18) u24 24),Z5167,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z2028 u104 104),(R (R (R Z6208 u18 18) u82 82) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3056 127),(R Z7571 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4472 u96 96),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1292,(R (R Z5317 u36 36) u86 86),Z1292,Z1292⟩,⟨Z2341,(R (R Z6684 u108 108) u118 118),Z2341,Z2341⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z556 79),(R Z4783 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1494,(R Z5547 u36 36),Z1494,Z1494⟩,⟨(R u113 Z2538 113),(R Z6980 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3517⟩,⟨⟨(R u15 Z727 15),(R Z4992 u36 36),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1788 u36 36),Z5836,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2840 127),(R (R Z7216 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3762⟩⟩,⟨⟨⟨Z149,(R Z4238 u84 84),Z149,Z149⟩,⟨Z1084,(R (R Z5202 u84 84) u86 86),Z1084,Z1084⟩,⟨(R Z2107 u42 42),(R Z6515 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u124 (R Z3122 u108 108) 124),(R Z7714 u104 104),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4538 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1340 u74 74) u82 82),(R Z5349 u86 86),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨(R u38 Z2368 38),(R (R Z6749 u18 18) u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3272 63)⟩,⟨⟨Z599,Z4877,Z599,Z599⟩,⟨Z1511,(R Z5655 u96 96),Z1511,Z1511⟩,⟨(R u49 Z2598 49),(R Z7028 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3578⟩,⟨⟨(R u79 Z750 79),Z5032,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1860,(R (R Z5964 u18 18) u82 82),Z1860,Z1860⟩,⟨(R Z2885 u24 24),(R (R Z7237 u18 18) u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4038,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z789 79),(R (R Z5078 u36 36) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1927 38),Z6088,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2983,(R (R (R Z7263 u18 18) u82 82) u118 118),Z2983,Z2983⟩⟩,⟨⟨Z194,Z4322,Z194,Z194⟩,⟨Z1181,(R Z5254 u84 84),Z1181,Z1181⟩,⟨Z2191,(R Z6604 u104 104),Z2191,Z2191⟩,⟨Z3197,(R (R Z7801 u104 104) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z414 1),Z4638,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,(R Z5393 u86 86),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6841 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3357⟩,⟨⟨(R u79 Z659 79),(R Z4933 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5738 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2679,(R (R Z7154 u74 74) u104 104),Z2679,Z2679⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4106,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),Z5137,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1943 38),(R (R Z6184 u18 18) u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u124 Z3006 124),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨Z249,Z4400,Z249,Z249⟩,⟨Z1268,(R Z5289 u84 84),Z1268,Z1268⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),(R Z6655 u108 108),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,(R Z3228 u118 118)⟩,⟨⟨Z512,Z4747,Z512,Z512⟩,⟨Z1464,(R Z5521 u96 96),Z1464,Z1464⟩,⟨(R u113 Z2526 113),(R (R Z6909 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3452⟩,⟨⟨Z706,Z4966,Z706,Z706⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5780 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2767 38),(R (R Z7190 u18 18) u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4191 u84 84) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1046,Z5179,Z1046,Z1046⟩,⟨(R u38 Z2034 38),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3063 127),(R Z7638 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4492,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1300,(R (R Z5329 u86 86) u96 96),Z1300,Z1300⟩,⟨Z2345,(R Z6696 u118 118),Z2345,Z2345⟩,(R u127 Z3254 127)⟩,⟨⟨Z574,(R Z4791 u86 86),Z574,Z574⟩,⟨Z1499,Z5563,Z1499,Z1499⟩,⟨(R u49 Z2542 49),(R Z6990 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3525⟩,⟨⟨(R u15 Z732 15),(R Z5004 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1798,Z5857,Z1798,Z1798⟩,⟨(R u127 Z2849 127),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3773⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4254 u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5207 u84 84) u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u106 Z2115 106),Z6540,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3128 63),Z7731,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z353,(R Z4550 u96 96),Z353,Z353⟩,⟨Z1366,(R Z5359 u86 86),Z1366,Z1366⟩,⟨(R u106 Z2380 106),(R (R Z6755 u18 18) u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4889,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1515,(R Z5667 u36 36),Z1515,Z1515⟩,⟨(R u113 Z2622 113),(R (R (R Z7040 u18 18) u74 74) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3595⟩,⟨⟨(R u79 Z754 79),Z5051,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1868 u108 108),Z6007,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2912,(R (R (R Z7241 u18 18) u82 82) u104 104),Z2912,Z2912⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4062,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5084 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1931 38),Z6099,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2990 u42 42),(R (R Z7268 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4332 u36 36),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5262 u84 84) u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2215,Z6616,Z2215,Z2215⟩,⟨Z3201,(R Z7813 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z446 65),Z4680,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R Z5405 u86 86),Z1406,Z1406⟩,⟨Z2478,(R Z6868 u104 104),Z2478,Z2478⟩,Z3393⟩,⟨⟨Z681,(R Z4938 u86 86),Z681,Z681⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5747 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u124 Z2687 124),(R (R Z7173 u18 18) u82 82),(R u124 Z2687 124),(R u124 Z2687 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4126 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R Z5144 u96 96),Z969,Z969⟩,⟨Z2001,(R (R Z6192 u18 18) u82 82),Z2001,Z2001⟩,⟨(R u106 Z3010 106),(R (R (R Z7288 u18 18) u82 82) u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4430 u36 36),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1282,(R Z5302 u84 84),Z1282,Z1282⟩,⟨Z2318,Z6663,Z2318,Z2318⟩,(R u63 Z3235 63)⟩,⟨⟨(R u15 Z531 15),Z4762,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,(R Z5534 u96 96),Z1478,Z1478⟩,⟨(R u113 Z2530 113),(R (R Z6914 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3464⟩,⟨⟨Z713,Z4973,Z713,Z713⟩,⟨(R u106 Z1752 106),(R Z5787 u36 36),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2806,(R (R Z7194 u18 18) u82 82),Z2806,Z2806⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4210 u84 84) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1064,Z5189,Z1064,Z1064⟩,⟨(R u38 Z2044 38),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u124 Z3108 124),(R (R Z7671 u104 104) u118 118),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u15 Z318 15),Z4510,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1314 u18 18),(R Z5335 u86 86),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2351,(R Z6711 u118 118),Z2351,Z2351⟩,(R u127 Z3259 127)⟩,⟨⟨Z581,(R Z4828 u36 36),Z581,Z581⟩,⟨Z1503,Z5581,Z1503,Z1503⟩,⟨(R u49 Z2547 49),Z6997,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3536⟩,⟨⟨(R u79 Z742 79),(R Z5009 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1812,Z5865,Z1812,Z1812⟩,⟨Z2859,(R (R Z7229 u18 18) u82 82),Z2859,Z2859⟩,Z3799⟩⟩,⟨⟨⟨Z172,(R (R Z4270 u86 86) u96 96),Z172,Z172⟩,⟨Z1129,(R (R Z5225 u36 36) u84 84),Z1129,Z1129⟩,⟨Z2135,Z6555,Z2135,Z2135⟩,⟨(R u127 Z3153 127),Z7744,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4568 u36 36),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1375,(R (R Z5365 u86 86) u96 96),Z1375,Z1375⟩,⟨(R u106 Z2387 106),(R (R Z6760 u18 18) u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u127 Z3298 127)⟩,⟨⟨Z618,Z4898,Z618,Z618⟩,⟨Z1519,Z5699,Z1519,Z1519⟩,⟨(R u113 Z2633 113),(R (R (R Z7045 u18 18) u74 74) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3616⟩,⟨⟨(R u15 Z760 15),(R Z5059 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1873 38),Z6019,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2940 113),(R (R Z7245 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4078 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5104 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1935 38),(R (R Z6151 u74 74) u108 108),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u124 Z2995 124),(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4354,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,(R (R Z5267 u84 84) u96 96),Z1235,Z1235⟩,⟨(R Z2236 u108 108),(R Z6624 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3213,(R (R Z7828 u104 104) u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u65 Z452 65),Z4694,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1423,(R Z5412 u86 86),Z1423,Z1423⟩,⟨(R Z2503 u108 108),(R (R Z6894 u74 74) u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3412⟩,⟨⟨Z691,(R (R Z4942 u36 36) u86 86),Z691,Z691⟩,⟨Z1629,(R Z5763 u36 36),Z1629,Z1629⟩,⟨(R u49 Z2707 49),(R (R Z7179 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4146 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,(R Z5152 u36 36),Z990,Z990⟩,⟨Z2019,(R (R Z6200 u18 18) u82 82),Z2019,Z2019⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7343,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4450,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1287,(R Z5307 u84 84),Z1287,Z1287⟩,⟨Z2328,(R Z6675 u108 108),Z2328,Z2328⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z545 79),(R Z4776 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1482,(R Z5539 u96 96),Z1482,Z1482⟩,⟨(R u113 Z2534 113),(R Z6939 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3500⟩,⟨⟨(R Z720 u74 74),(R Z4980 u96 96),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1765,Z5829,Z1765,Z1765⟩,⟨(R u63 Z2815 63),(R (R Z7199 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4230 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),(R (R Z5196 u84 84) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2055 u36 36),Z6283,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u124 (R Z3118 u108 108) 124),Z7694,(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4524 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1327,(R (R Z5341 u86 86) u96 96),Z1327,Z1327⟩,⟨Z2358,(R Z6729 u118 118),Z2358,Z2358⟩,Z3264⟩,⟨⟨Z588,(R Z4863 u36 36),Z588,Z588⟩,⟨Z1507,(R Z5613 u36 36),Z1507,Z1507⟩,⟨(R u113 Z2575 113),(R Z7014 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3566⟩,⟨⟨(R u79 Z746 79),(R Z5016 u36 36),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,(R Z5934 u108 108),Z1817,Z1817⟩,⟨(R Z2881 u24 24),(R (R (R Z7233 u18 18) u82 82) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3830⟩⟩,⟨⟨⟨Z180,(R Z4282 u86 86),Z180,Z180⟩,⟨(R Z1154 u24 24),(R Z5231 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2179 106),Z6567,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3164 127),(R (R Z7752 u104 104) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4578 u36 36),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1389,(R (R Z5372 u86 86) u96 96),Z1389,Z1389⟩,⟨Z2401,Z6819,Z2401,Z2401⟩,Z3320⟩,⟨⟨(R u15 Z634 15),(R Z4910 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1536,(R (R Z5711 u36 36) u96 96),Z1536,Z1536⟩,⟨Z2645,(R (R (R (R Z7051 u18 18) u74 74) u82 82) u118 118),Z2645,Z2645⟩,Z3620⟩,⟨⟨(R u15 Z764 15),(R Z5068 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1917,(R (R Z6035 u18 18) u82 82),Z1917,Z1917⟩,⟨(R u113 Z2952 113),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z3986 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4018,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z785 79),(R Z5075 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1923,Z6080,Z1923,Z1923⟩,⟨Z2961,(R (R (R Z7258 u18 18) u82 82) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R Z191 u84 84),(R Z4302 u86 86),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1162 88),(R Z5243 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6591,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3194,(R Z7792 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u88 Z396 88),Z4630,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1395,(R (R Z5379 u36 36) u86 86),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6824 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3351⟩,⟨⟨(R u79 Z656 79),(R (R Z4926 u84 84) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5727 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R (R Z2672 u36 36) u60 60),(R Z7125 u74 74),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4098,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,Z5130,Z941,Z941⟩,⟨(R u38 Z1940 38),(R Z6167 u74 74),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u124 (R u106 Z3003 106) 124),(R (R (R Z7278 u18 18) u82 82) u108 108),(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4382 u36 36),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1264,(R (R Z5274 u36 36) u84 84),Z1264,Z1264⟩,⟨Z2249,(R Z6644 u104 104),Z2249,Z2249⟩,(R Z3225 u118 118)⟩,⟨⟨(R Z483 u42 42),Z4726,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1447,Z5499,Z1447,Z1447⟩,⟨(R u49 Z2515 49),(R (R Z6906 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3432⟩,⟨⟨Z696,(R Z4949 u86 86),Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5775 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z7185 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4186,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,Z5168,Z1023,Z1023⟩,⟨Z2029,(R (R Z6211 u18 18) u82 82),Z2029,Z2029⟩,⟨(R u127 Z3057 127),Z7574,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4476 u36 36),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1294,(R Z5323 u86 86),Z1294,Z1294⟩,⟨Z2342,(R Z6687 u108 108),Z2342,Z2342⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z557 79),(R Z4785 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1495,(R Z5548 u36 36),Z1495,Z1495⟩,⟨(R u113 Z2539 113),Z6982,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3521⟩,⟨⟨(R u15 Z728 15),Z4998,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1789 u36 36),Z5853,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2841 127),(R (R Z7217 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3763⟩⟩,⟨⟨⟨Z152,(R Z4239 u84 84),Z152,Z152⟩,⟨Z1085,(R (R Z5203 u84 84) u86 86),Z1085,Z1085⟩,⟨(R u106 Z2110 106),Z6519,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u124 (R Z3123 u108 108) 124),(R (R Z7716 u104 104) u118 118),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4540 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,(R (R Z5352 u86 86) u96 96),Z1341,Z1341⟩,⟨(R u106 Z2375 106),(R (R Z6752 u18 18) u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3273 63)⟩,⟨⟨Z608,Z4878,Z608,Z608⟩,⟨Z1512,(R Z5659 u96 96),Z1512,Z1512⟩,⟨(R u49 Z2606 49),(R (R Z7029 u108 108) u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3585⟩,⟨⟨(R u79 Z751 79),Z5033,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5991,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u88 Z2892 88),(R (R Z7238 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4054 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z791 79),(R Z5080 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1928 38),Z6092,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2986 u42 42) u60 60),(R (R (R Z7265 u18 18) u82 82) u104 104),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4326 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1218 88),(R Z5255 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2198,Z6608,Z2198,Z2198⟩,⟨Z3198,(R Z7806 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z415 1),Z4646,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,(R Z5394 u86 86),Z1400,Z1400⟩,⟨Z2454,(R Z6846 u118 118),Z2454,Z2454⟩,Z3359⟩,⟨⟨(R u79 Z660 79),(R Z4934 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5740 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u124 Z2681 124),(R (R (R Z7156 u74 74) u104 104) u118 118),(R u124 Z2681 124),(R u124 Z2681 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4112,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z965 u84 84),(R (R Z5138 u36 36) u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1944 38),(R (R Z6186 u18 18) u82 82),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u124 (R u106 Z3007 106) 124),(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),(R u124 (R u106 Z3007 106) 124),(R u124 (R u106 Z3007 106) 124)⟩⟩,⟨⟨Z261,Z4406,Z261,Z261⟩,⟨Z1273,(R Z5291 u84 84),Z1273,Z1273⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),(R Z6656 u108 108),(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,(R Z3229 u118 118)⟩,⟨⟨(R u15 Z518 15),(R Z4751 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1465,Z5528,Z1465,Z1465⟩,⟨(R u113 Z2527 113),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3456⟩,⟨⟨Z707,(R Z4968 u96 96),Z707,Z707⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5782 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2768,(R (R Z7191 u18 18) u82 82),Z2768,Z2768⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4198 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1048,Z5183,Z1048,Z1048⟩,⟨Z2038,(R (R Z6219 u18 18) u82 82),Z2038,Z2038⟩,⟨(R u124 Z3099 124),(R Z7645 u104 104),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4494,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1301,(R (R Z5330 u36 36) u86 86),Z1301,Z1301⟩,⟨Z2347,Z6699,Z2347,Z2347⟩,(R u127 Z3255 127)⟩,⟨⟨Z578,(R Z4795 u86 86),Z578,Z578⟩,⟨Z1500,Z5573,Z1500,Z1500⟩,⟨(R u49 Z2543 49),Z6993,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3527⟩,⟨⟨(R u15 Z734 15),(R Z5006 u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1799,Z5859,Z1799,Z1799⟩,⟨(R u127 Z2850 127),(R (R Z7226 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3793⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4258 u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5218 u84 84),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u106 Z2116 106),(R Z6544 u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3140 63),(R Z7732 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z360,(R Z4552 u96 96),Z360,Z360⟩,⟨Z1369,(R Z5360 u86 86),Z1369,Z1369⟩,⟨(R u106 Z2381 106),(R (R Z6756 u18 18) u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3293 127)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4890,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1516,(R Z5668 u36 36),Z1516,Z1516⟩,⟨(R u113 Z2623 113),(R (R (R Z7041 u18 18) u74 74) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3613⟩,⟨⟨(R u79 Z755 79),Z5053,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6011 u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u49 Z2920 49),(R (R Z7242 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4066,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5085 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1932 38),(R (R (R Z6104 u18 18) u74 74) u82 82),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2991 u42 42) u60 60),(R (R Z7269 u18 18) u82 82),(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4338,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5263 u84 84) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2229,Z6619,Z2229,Z2229⟩,⟨Z3202,(R (R Z7821 u104 104) u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z447 65),Z4682,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1408,(R Z5407 u86 86),Z1408,Z1408⟩,⟨Z2479,(R (R Z6876 u108 108) u118 118),Z2479,Z2479⟩,Z3395⟩,⟨⟨Z688,(R Z4939 u86 86),Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5749 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u124 Z2690 124),(R (R Z7176 u18 18) u82 82),(R u124 Z2690 124),(R u124 Z2690 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4127 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z978,(R Z5145 u96 96),Z978,Z978⟩,⟨Z2002,(R (R Z6194 u18 18) u82 82),Z2002,Z2002⟩,⟨(R u106 Z3011 106),(R (R (R Z7290 u18 18) u82 82) u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z268,(R Z4432 u36 36),Z268,Z268⟩,⟨Z1283,(R Z5303 u84 84),Z1283,Z1283⟩,⟨Z2319,Z6664,Z2319,Z2319⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z539 79),(R (R Z4768 u84 84) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1479,(R Z5536 u96 96),Z1479,Z1479⟩,⟨(R u113 Z2531 113),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3465⟩,⟨⟨Z717,Z4975,Z717,Z717⟩,⟨(R u106 Z1753 106),Z5824,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u63 Z2808 63),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4214 u36 36) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1065,(R (R Z5193 u84 84) u86 86),Z1065,Z1065⟩,⟨(R u38 Z2045 38),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u124 Z3110 124),(R (R Z7680 u108 108) u118 118),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4514 u36 36) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1315,(R Z5336 u86 86),Z1315,Z1315⟩,⟨Z2352,(R (R Z6714 u18 18) u82 82),Z2352,Z2352⟩,(R u127 Z3260 127)⟩,⟨⟨Z583,(R (R Z4849 u36 36) u96 96),Z583,Z583⟩,⟨Z1504,Z5583,Z1504,Z1504⟩,⟨(R u49 Z2549 49),(R Z6999 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3538⟩,⟨⟨(R u79 Z743 79),(R Z5011 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1813,Z5870,Z1813,Z1813⟩,⟨Z2871,(R (R Z7230 u18 18) u82 82),Z2871,Z2871⟩,Z3823⟩⟩,⟨⟨⟨Z174,(R (R Z4272 u86 86) u96 96),Z174,Z174⟩,⟨Z1141,(R Z5227 u84 84),Z1141,Z1141⟩,⟨(R u106 Z2167 106),Z6559,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3154 127),(R Z7746 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4572 u36 36),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1376,(R (R Z5367 u86 86) u96 96),Z1376,Z1376⟩,⟨Z2390,(R (R Z6761 u18 18) u82 82),Z2390,Z2390⟩,Z3317⟩,⟨⟨(R u15 Z621 15),(R Z4904 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1520,Z5702,Z1520,Z1520⟩,⟨(R u113 Z2634 113),(R (R (R (R Z7046 u18 18) u74 74) u82 82) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3617⟩,⟨⟨(R u15 Z761 15),(R (R Z5062 u84 84) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1886,Z6020,Z1886,Z1886⟩,⟨(R u113 Z2943 113),(R (R (R Z7246 u18 18) u82 82) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4081 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R Z5105 u36 36),Z917,Z917⟩,⟨(R u38 Z1936 38),(R Z6159 u74 74),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u106 Z2997 106),(R (R (R Z7274 u18 18) u82 82) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z232 65),Z4358,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,(R (R Z5269 u36 36) u84 84),Z1236,Z1236⟩,⟨(R Z2237 u108 108),Z6627,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3216,(R Z7829 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R Z455 u74 74),Z4696,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u124 Z1424 124),(R Z5414 u86 86),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2504 u104 104),(R (R Z6901 u18 18) u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3413⟩,⟨⟨Z692,(R Z4944 u86 86),Z692,Z692⟩,⟨(R Z1630 u24 24),(R Z5764 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),(R (R Z7180 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4148 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5153 u36 36),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R Z2024 u104 104),(R (R Z6203 u18 18) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7346 u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4454,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1288,(R Z5309 u84 84),Z1288,Z1288⟩,⟨Z2329,(R Z6676 u108 108),Z2329,Z2329⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z550 79),(R Z4778 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,(R Z5541 u96 96),Z1490,Z1490⟩,⟨(R u113 Z2535 113),Z6972,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3508⟩,⟨⟨(R Z722 u74 74),(R Z4981 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1783,Z5831,Z1783,Z1783⟩,⟨(R u63 Z2826 63),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3759⟩⟩,⟨⟨⟨Z139,(R Z4232 u84 84),Z139,Z139⟩,⟨(R Z1072 u86 86),(R (R (R Z5197 u84 84) u86 86) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,(R Z6287 u118 118),Z2083,Z2083⟩,⟨(R u124 Z3119 124),(R Z7695 u118 118),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4530 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1336 u82 82),(R (R Z5342 u36 36) u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u38 Z2362 38),(R (R (R Z6731 u18 18) u74 74) u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u63 Z3266 63)⟩,⟨⟨Z589,(R Z4864 u36 36),Z589,Z589⟩,⟨Z1508,Z5643,Z1508,Z1508⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7017 u104 104) u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3572⟩,⟨⟨(R u79 Z747 79),(R Z5017 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1847,(R Z5947 u118 118),Z1847,Z1847⟩,⟨(R Z2882 u24 24),(R (R Z7234 u18 18) u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3831⟩⟩,⟨⟨⟨Z182,(R Z4290 u86 86),Z182,Z182⟩,⟨(R u88 Z1156 88),(R Z5232 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6572,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z7761 u108 108) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4580 u36 36),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1390,(R (R Z5374 u36 36) u86 86),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6820,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3321⟩,⟨⟨(R u79 Z645 79),Z4917,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1545,(R (R Z5712 u36 36) u96 96),Z1545,Z1545⟩,⟨Z2647,(R (R (R Z7052 u18 18) u74 74) u82 82),Z2647,Z2647⟩,Z3632⟩,⟨⟨(R u15 Z765 15),(R Z5069 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1918 u102 102),(R (R Z6036 u18 18) u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2953 113),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4028,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),(R Z5076 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1925 38),(R Z6083 u108 108),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2965,(R (R (R Z7260 u18 18) u82 82) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z192 u84 84),(R Z4310 u86 86),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 Z1165 88),(R Z5244 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z6592,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨Z3195,(R (R Z7798 u104 104) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z401 u104 104),Z4634,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1396,(R (R Z5381 u36 36) u86 86),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6827 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3352⟩,⟨⟨(R u79 Z657 79),(R (R Z4927 u36 36) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5728 u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R (R Z2673 u36 36) u60 60),(R (R Z7135 u74 74) u118 118),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,Z5134,Z960,Z960⟩,⟨(R u38 Z1941 38),(R (R Z6170 u18 18) u82 82),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u124 Z3004 124),(R (R (R Z7281 u18 18) u82 82) u118 118),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨Z244,(R Z4384 u36 36),Z244,Z244⟩,⟨Z1265,(R (R Z5276 u36 36) u84 84),Z1265,Z1265⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R Z6648 u104 104) u118 118),(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,Z3226⟩,⟨⟨(R Z484 u42 42),(R Z4734 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1452,(R Z5510 u96 96),Z1452,Z1452⟩,⟨(R u49 Z2524 49),(R (R Z6907 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3434⟩,⟨⟨Z697,(R Z4951 u86 86),Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5776 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4189 u84 84) u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1025,Z5169,Z1025,Z1025⟩,⟨(R u38 Z2032 38),(R (R Z6212 u18 18) u82 82),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3061 127),Z7585,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z300,Z4482,Z300,Z300⟩,⟨Z1295,(R Z5327 u86 86),Z1295,Z1295⟩,⟨Z2343,Z6692,Z2343,Z2343⟩,(R u127 Z3252 127)⟩,⟨⟨Z562,(R (R Z4788 u86 86) u96 96),Z562,Z562⟩,⟨Z1496,(R Z5550 u36 36),Z1496,Z1496⟩,⟨(R u113 Z2540 113),Z6984,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3522⟩,⟨⟨(R u15 Z730 15),Z5001,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1796,Z5854,Z1796,Z1796⟩,⟨(R u127 Z2846 127),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3764⟩⟩,⟨⟨⟨Z158,(R Z4242 u84 84),Z158,Z158⟩,⟨Z1086,(R (R Z5204 u84 84) u86 86),Z1086,Z1086⟩,⟨(R u106 Z2112 106),Z6536,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3124,(R Z7717 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z346 79),(R Z4542 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,(R (R Z5353 u36 36) u86 86),Z1343,Z1343⟩,⟨Z2377,(R (R Z6753 u18 18) u82 82),Z2377,Z2377⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z612 u74 74),Z4879,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1513,(R Z5660 u96 96),Z1513,Z1513⟩,⟨(R u49 Z2610 49),(R Z7032 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3589⟩,⟨⟨(R u79 Z752 79),Z5042,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5999,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u88 Z2903 88),(R (R Z7239 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4058 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z793 79),(R Z5082 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1929 38),(R Z6095 u118 118),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z2988 u42 42) u60 60),(R (R Z7266 u18 18) u82 82),(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4328 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R (R Z5258 u36 36) u84 84) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2204,(R Z6611 u108 108),Z2204,Z2204⟩,⟨Z3199,(R Z7808 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z423 1),Z4676,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1402,(R Z5403 u86 86),Z1402,Z1402⟩,⟨Z2465,(R Z6865 u104 104),Z2465,Z2465⟩,Z3378⟩,⟨⟨Z669,(R Z4936 u84 84),Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5742 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u124 Z2684 124),(R (R (R Z7165 u74 74) u108 108) u118 118),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4122 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z5140 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1948 38),(R (R Z6188 u18 18) u82 82),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u106 Z3008 106),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u38 Z262 38),Z4422,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1274,(R Z5299 u84 84),Z1274,Z1274⟩,⟨Z2300,Z6659,Z2300,Z2300⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z519 15),(R Z4752 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,Z5531,Z1470,Z1470⟩,⟨(R u113 Z2528 113),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3460⟩,⟨⟨Z711,(R Z4969 u36 36),Z711,Z711⟩,⟨Z1712,(R Z5783 u36 36),Z1712,Z1712⟩,⟨(R u38 Z2769 38),(R (R Z7192 u18 18) u82 82),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4202 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1049,Z5186,Z1049,Z1049⟩,⟨Z2039,(R (R Z6220 u18 18) u82 82),Z2039,Z2039⟩,⟨(R u124 Z3101 124),(R Z7650 u118 118),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4498,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1304,(R Z5332 u86 86),Z1304,Z1304⟩,⟨Z2348,(R Z6704 u118 118),Z2348,Z2348⟩,(R u127 Z3257 127)⟩,⟨⟨Z579,(R Z4796 u86 86),Z579,Z579⟩,⟨Z1501,Z5574,Z1501,Z1501⟩,⟨(R u49 Z2544 49),(R Z6994 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3528⟩,⟨⟨(R u15 Z735 15),(R Z5007 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1800,Z5861,Z1800,Z1800⟩,⟨(R u127 Z2852 127),(R (R Z7227 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3794⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4262 u86 86),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1100 u24 24),(R Z5222 u84 84),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2121,Z6547,Z2121,Z2121⟩,⟨(R u127 Z3151 127),(R Z7741 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z366,(R Z4558 u36 36),Z366,Z366⟩,⟨Z1370,(R Z5362 u86 86),Z1370,Z1370⟩,⟨Z2384,(R (R (R Z6757 u18 18) u82 82) u104 104),Z2384,Z2384⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R Z616 u108 108),Z4891,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1517,(R Z5669 u36 36),Z1517,Z1517⟩,⟨(R u113 Z2624 113),(R (R (R Z7042 u18 18) u74 74) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3614⟩,⟨⟨(R u79 Z757 79),Z5055,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6012 u108 108),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u49 Z2921 49),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4070,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5087 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1933 38),(R Z6131 u74 74),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u124 Z2992 124),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z225 65),Z4346,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5264 u84 84) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2230,Z6620,Z2230,Z2230⟩,⟨Z3203,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z449 65),Z4684,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,(R Z5408 u86 86),Z1411,Z1411⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6879 u118 118),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3397⟩,⟨⟨Z689,(R Z4940 u86 86),Z689,Z689⟩,⟨(R Z1627 u24 24),(R Z5751 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2696 u84 84),(R (R Z7177 u18 18) u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4138,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z979,(R Z5147 u96 96),Z979,Z979⟩,⟨Z2015,(R (R Z6195 u18 18) u82 82),Z2015,Z2015⟩,⟨Z3018,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3018,Z3018⟩⟩,⟨⟨Z275,Z4446,Z275,Z275⟩,⟨Z1285,(R Z5304 u84 84),Z1285,Z1285⟩,⟨Z2326,(R Z6667 u118 118),Z2326,Z2326⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z543 79),(R (R Z4773 u84 84) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1480,(R Z5537 u96 96),Z1480,Z1480⟩,⟨(R u113 Z2532 113),(R (R Z6916 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3467⟩,⟨⟨(R Z718 u74 74),Z4976,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u106 Z1758 106),Z5825,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 Z2811 63),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4216 u36 36) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1069,(R (R Z5194 u84 84) u86 86),Z1069,Z1069⟩,⟨(R u38 Z2046 38),(R (R Z6232 u18 18) u82 82),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u124 Z3112 124),Z7689,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4516 u36 36) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1318,(R Z5337 u86 86),Z1318,Z1318⟩,⟨(R u38 Z2356 38),Z6721,(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3261 127)⟩,⟨⟨Z584,(R Z4860 u36 36),Z584,Z584⟩,⟨Z1505,(R (R Z5598 u36 36) u96 96),Z1505,Z1505⟩,⟨(R u113 Z2569 113),(R Z7009 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3542⟩,⟨⟨(R u79 Z744 79),(R Z5013 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1814,Z5915,Z1814,Z1814⟩,⟨Z2873,(R (R (R Z7231 u18 18) u82 82) u104 104),Z2873,Z2873⟩,Z3827⟩⟩,⟨⟨⟨Z176,(R (R Z4274 u36 36) u86 86),Z176,Z176⟩,⟨Z1142,(R Z5229 u84 84),Z1142,Z1142⟩,⟨(R u106 Z2168 106),Z6560,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3162 127),(R (R Z7749 u104 104) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4574 u36 36),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1381,(R (R Z5369 u86 86) u96 96),Z1381,Z1381⟩,⟨(R u106 Z2393 106),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3318⟩,⟨⟨(R u15 Z622 15),(R Z4905 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1532,Z5704,Z1532,Z1532⟩,⟨(R u113 Z2635 113),(R (R (R (R Z7048 u18 18) u74 74) u82 82) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3618⟩,⟨⟨(R u15 Z762 15),(R (R Z5063 u36 36) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,Z6027,Z1911,Z1911⟩,⟨(R u113 Z2946 113),(R (R Z7247 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4082 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,Z5114,Z922,Z922⟩,⟨(R u38 Z1937 38),(R Z6160 u74 74),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2998,(R (R (R Z7275 u18 18) u82 82) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z233 65),Z4366,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1259,(R (R Z5271 u36 36) u84 84),Z1259,Z1259⟩,⟨(R Z2238 u108 108),(R Z6632 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3219,(R (R Z7832 u104 104) u118 118),Z3219,Z3219⟩⟩,⟨⟨Z471,Z4710,Z471,Z471⟩,⟨(R u124 Z1430 124),(R Z5416 u86 86),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6902 u18 18) u82 82),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3417⟩,⟨⟨Z693,(R Z4946 u86 86),Z693,Z693⟩,⟨(R Z1631 u24 24),(R Z5765 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2738 113),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R Z4152 u36 36),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5154 u36 36),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z2025 u104 104),(R (R (R Z6206 u18 18) u82 82) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7351 u118 118),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4466,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1289,(R Z5311 u84 84),Z1289,Z1289⟩,⟨Z2330,(R Z6679 u108 108),Z2330,Z2330⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z551 79),(R Z4780 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,(R Z5543 u36 36),Z1491,Z1491⟩,⟨(R u113 Z2536 113),Z6974,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3510⟩,⟨⟨(R Z723 u74 74),Z4987,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1786 u36 36),Z5832,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2834 127),(R (R Z7201 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3760⟩⟩,⟨⟨⟨Z141,(R Z4234 u84 84),Z141,Z141⟩,⟨(R Z1074 u86 86),(R (R (R Z5198 u36 36) u84 84) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2104 u42 42),Z6428,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z7705 u104 104),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4534 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1338 u74 74) u82 82),(R Z5346 u86 86),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u38 Z2363 38),(R (R Z6746 u74 74) u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3267 63)⟩,⟨⟨Z590,(R Z4865 u36 36),Z590,Z590⟩,⟨Z1509,Z5647,Z1509,Z1509⟩,⟨Z2594,(R Z7018 u104 104),Z2594,Z2594⟩,Z3575⟩,⟨⟨(R u79 Z748 79),(R Z5018 u36 36),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1848,Z5955,Z1848,Z1848⟩,⟨(R Z2883 u24 24),(R (R Z7235 u18 18) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3832⟩⟩,⟨⟨⟨Z185,(R Z4294 u86 86),Z185,Z185⟩,⟨(R u88 Z1158 88),(R Z5234 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R Z6576 u104 104),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u127 Z3166 127),(R Z7764 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z390,(R Z4586 u36 36),Z390,Z390⟩,⟨Z1392,(R (R Z5376 u36 36) u86 86),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6821,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3324⟩,⟨⟨(R u79 Z646 79),(R (R Z4921 u84 84) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5713 u36 36) u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R (R Z2668 u36 36) u60 60),(R (R Z7111 u74 74) u104 104),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3633⟩,⟨⟨(R u15 Z766 15),(R Z5072 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1919 u102 102),Z6063,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2955 113),(R (R Z7253 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4034,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z788 79),(R (R Z5077 u86 86) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1926 38),(R Z6084 u108 108),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2972,(R (R Z7262 u18 18) u82 82),Z2972,Z2972⟩⟩,⟨⟨(R Z193 u84 84),Z4314,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1171,(R (R Z5248 u36 36) u84 84),Z1171,Z1171⟩,⟨Z2189,Z6599,Z2189,Z2189⟩,⟨Z3196,(R Z7799 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z406,Z4636,Z406,Z406⟩,⟨Z1397,(R Z5391 u86 86),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6832 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3355⟩,⟨⟨(R u79 Z658 79),(R Z4931 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5729 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u124 Z2678 124),(R (R (R Z7153 u74 74) u104 104) u108 108),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4104,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,Z5135,Z961,Z961⟩,⟨(R u38 Z1942 38),(R (R Z6172 u18 18) u82 82),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u124 (R u106 Z3005 106) 124),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨Z247,Z4390,Z247,Z247⟩,⟨Z1267,(R Z5288 u84 84),Z1267,Z1267⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6652 u104 104),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,(R Z3227 u118 118)⟩,⟨⟨(R Z485 u42 42),(R Z4741 u36 36),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1455,Z5517,Z1455,Z1455⟩,⟨(R u113 Z2525 113),(R (R Z6908 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3437⟩,⟨⟨Z705,(R Z4956 u36 36),Z705,Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5779 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2750 u118 118),(R (R Z7189 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4190 u84 84) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1045,Z5178,Z1045,Z1045⟩,⟨(R u38 Z2033 38),(R (R (R Z6214 u18 18) u82 82) u108 108),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3062 127),(R (R Z7616 u104 104) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4490,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1298,(R Z5328 u86 86),Z1298,Z1298⟩,⟨Z2344,(R Z6695 u118 118),Z2344,Z2344⟩,(R u127 Z3253 127)⟩,⟨⟨Z565,(R (R Z4789 u36 36) u86 86),Z565,Z565⟩,⟨Z1497,Z5562,Z1497,Z1497⟩,⟨Z2541,(R Z6985 u104 104),Z2541,Z2541⟩,Z3524⟩,⟨⟨(R u15 Z731 15),(R (R Z5002 u36 36) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1797,Z5856,Z1797,Z1797⟩,⟨(R u127 Z2847 127),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3765⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4250 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1096,(R (R Z5205 u84 84) u86 86),Z1096,Z1096⟩,⟨(R u106 Z2113 106),Z6539,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3127 63),(R Z7728 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z349,(R Z4544 u96 96),Z349,Z349⟩,⟨Z1364,(R Z5355 u86 86),Z1364,Z1364⟩,⟨Z2378,(R (R Z6754 u18 18) u82 82),Z2378,Z2378⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4880,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1514,(R Z5662 u96 96),Z1514,Z1514⟩,⟨(R u113 Z2621 113),(R (R (R Z7038 u18 18) u74 74) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3591⟩,⟨⟨(R u79 Z753 79),Z5043,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1867 u104 104),Z6000,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7240 u18 18) u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4060 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5083 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1930 38),(R Z6096 u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z2989 u42 42) u60 60),(R (R (R Z7267 u18 18) u82 82) u108 108),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4330 u36 36),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5260 u84 84) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2214,(R Z6612 u108 108),Z2214,Z2214⟩,⟨Z3200,(R (R Z7810 u108 108) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z426 1),Z4678,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1405,(R Z5404 u86 86),Z1405,Z1405⟩,⟨Z2477,(R (R Z6867 u104 104) u118 118),Z2477,Z2477⟩,Z3392⟩,⟨⟨Z671,(R Z4937 u86 86),Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5743 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2685,(R (R Z7168 u74 74) u118 118),Z2685,Z2685⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4125 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R Z5142 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1978,(R (R Z6190 u18 18) u82 82),Z1978,Z1978⟩,⟨Z3009,(R (R Z7287 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u38 Z263 38),(R Z4426 u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1280,(R Z5300 u84 84),Z1280,Z1280⟩,⟨Z2317,Z6660,Z2317,Z2317⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z524 15),(R Z4758 u36 36),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1471,(R (R Z5532 u36 36) u96 96),Z1471,Z1471⟩,⟨(R u113 Z2529 113),(R (R Z6913 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3462⟩,⟨⟨Z712,Z4971,Z712,Z712⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5785 u36 36),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u38 Z2773 38),(R (R Z7193 u18 18) u82 82),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4206 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1063,Z5187,Z1063,Z1063⟩,⟨Z2040,(R (R (R Z6226 u18 18) u82 82) u118 118),Z2040,Z2040⟩,⟨(R u124 Z3106 124),(R Z7665 u118 118),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u15 Z315 15),Z4502,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1307,(R Z5334 u86 86),Z1307,Z1307⟩,⟨(R u38 Z2350 38),Z6707,(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3258 127)⟩,⟨⟨Z580,(R Z4816 u36 36),Z580,Z580⟩,⟨Z1502,Z5577,Z1502,Z1502⟩,⟨(R u49 Z2546 49),(R Z6996 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3531⟩,⟨⟨(R u15 Z741 15),(R Z5008 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,Z5863,Z1808,Z1808⟩,⟨Z2855,(R (R Z7228 u18 18) u82 82),Z2855,Z2855⟩,Z3797⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4266 u86 86),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5224 u84 84) u96 96),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2128,(R Z6551 u108 108),Z2128,Z2128⟩,⟨(R u127 Z3152 127),(R Z7743 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4560 u36 36),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1371,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1371,Z1371⟩,⟨(R u106 Z2386 106),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4893,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1518,(R Z5671 u36 36),Z1518,Z1518⟩,⟨(R u113 Z2632 113),(R (R (R Z7043 u18 18) u74 74) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3615⟩,⟨⟨(R u15 Z759 15),(R (R Z5057 u84 84) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,Z6016,Z1871,Z1871⟩,⟨(R u49 Z2932 49),(R (R Z7244 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4074,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5103,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1934 38),(R Z6147 u74 74),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u124 (R u106 Z2994 106) 124),(R (R (R Z7272 u18 18) u82 82) u104 104),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4350,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5265 u84 84) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2235,(R Z6623 u118 118),Z2235,Z2235⟩,⟨Z3210,(R (R Z7826 u104 104) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z450 65),Z4692,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1420 u60 60),(R Z5409 u86 86),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R (R Z6884 u18 18) u74 74) u82 82),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3399⟩,⟨⟨Z690,(R (R Z4941 u86 86) u96 96),Z690,Z690⟩,⟨(R Z1628 u24 24),(R Z5762 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2706 49),(R (R Z7178 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4142,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,(R Z5149 u36 36),Z980,Z980⟩,⟨Z2016,(R (R Z6196 u18 18) u82 82),Z2016,Z2016⟩,⟨(R u63 Z3037 63),(R Z7338 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z284,Z4448,Z284,Z284⟩,⟨Z1286,(R Z5306 u84 84),Z1286,Z1286⟩,⟨Z2327,Z6671,Z2327,Z2327⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z544 79),(R (R Z4774 u36 36) u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1481,(R Z5538 u96 96),Z1481,Z1481⟩,⟨(R u113 Z2533 113),Z6935,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3498⟩,⟨⟨(R Z719 u74 74),Z4978,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1761 u102 102),Z5828,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u63 Z2814 63),(R (R Z7198 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4222 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),(R (R Z5195 u84 84) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2050,Z6255,Z2050,Z2050⟩,⟨(R u124 Z3115 124),(R Z7690 u104 104),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4522 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1321,(R Z5339 u86 86),Z1321,Z1321⟩,⟨(R u38 Z2357 38),(R Z6724 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3263 127)⟩,⟨⟨Z585,(R Z4862 u36 36),Z585,Z585⟩,⟨Z1506,(R Z5604 u96 96),Z1506,Z1506⟩,⟨(R u113 Z2570 113),(R Z7011 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3553⟩,⟨⟨(R u79 Z745 79),(R Z5015 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1815,Z5930,Z1815,Z1815⟩,⟨Z2880,(R (R Z7232 u18 18) u82 82),Z2880,Z2880⟩,Z3829⟩⟩,⟨⟨⟨Z178,(R (R Z4276 u36 36) u86 86),Z178,Z178⟩,⟨(R Z1153 u24 24),(R Z5230 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2170 106),(R Z6563 u118 118),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3163 127),(R Z7750 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4576 u36 36),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1388,(R (R Z5370 u86 86) u96 96),Z1388,Z1388⟩,⟨(R Z2398 u102 102),Z6767,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3319⟩,⟨⟨(R u15 Z630 15),Z4907,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1533,(R (R Z5709 u36 36) u96 96),Z1533,Z1533⟩,⟨(R u113 Z2636 113),(R (R (R Z7049 u18 18) u74 74) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3619⟩,⟨⟨(R u15 Z763 15),(R Z5067 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1912,(R Z6031 u74 74),Z1912,Z1912⟩,⟨(R u113 Z2947 113),(R (R Z7249 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4084 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,(R Z5127 u96 96),Z938,Z938⟩,⟨(R u38 Z1938 38),(R (R Z6163 u74 74) u118 118),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u106 Z3001 106),(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z237 65),Z4370,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1260,(R (R Z5272 u36 36) u84 84),Z1260,Z1260⟩,⟨(R Z2240 u108 108),(R (R Z6636 u104 104) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3222,(R (R Z7844 u108 108) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R Z481 u42 42),Z4712,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u124 Z1436 124),(R Z5469 u36 36),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u49 Z2509 49),(R (R Z6904 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3418⟩,⟨⟨Z694,(R Z4947 u86 86),Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5767 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3706⟩⟩,⟨⟨⟨Z88,Z4158,Z88,Z88⟩,⟨(R Z995 u24 24),(R Z5156 u36 36),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2027 u104 104),(R (R (R Z6207 u18 18) u82 82) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7381 u104 104) u118 118),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4470 u96 96),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1291,(R (R Z5316 u86 86) u96 96),Z1291,Z1291⟩,⟨Z2338,(R Z6680 u108 108),Z2338,Z2338⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z555 79),(R Z4781 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1492,(R Z5545 u36 36),Z1492,Z1492⟩,⟨(R u113 Z2537 113),(R Z6975 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3512⟩,⟨⟨(R u15 Z726 15),(R Z4991 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1787 u36 36),Z5834,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2837 127),(R (R Z7215 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3761⟩⟩,⟨⟨⟨Z147,(R Z4237 u84 84),Z147,Z147⟩,⟨Z1075,(R (R Z5200 u84 84) u86 86),Z1075,Z1075⟩,⟨(R Z2105 u42 42),(R Z6466 u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u124 (R Z3121 u108 108) 124),(R Z7710 u118 118),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4536 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1339 u74 74) u82 82),(R Z5348 u86 86),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2364,(R (R Z6748 u18 18) u82 82),Z2364,Z2364⟩,(R u63 Z3268 63)⟩,⟨⟨Z591,(R Z4867 u36 36),Z591,Z591⟩,⟨Z1510,(R (R Z5653 u36 36) u96 96),Z1510,Z1510⟩,⟨(R u49 Z2597 49),(R (R Z7020 u104 104) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3577⟩,⟨⟨(R u79 Z749 79),(R Z5020 u36 36),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1854,(R (R Z5962 u18 18) u82 82),Z1854,Z1854⟩,⟨(R Z2884 u24 24),(R (R (R Z7236 u18 18) u82 82) u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3842⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4298 u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1159 88),(R (R Z5236 u84 84) u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z6579,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨Z3175,(R Z7774 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u88 Z391 88),(R Z4588 u36 36),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1393,(R (R Z5377 u36 36) u86 86),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6822 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3325⟩,⟨⟨(R u79 Z647 79),(R Z4923 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5714 u36 36) u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2670 u36 36),(R (R Z7116 u74 74) u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3637⟩,⟨⟨(R u15 Z767 15),(R Z5073 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1920 u102 102),Z6068,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2956 113),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4008 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29350 ok29350)
