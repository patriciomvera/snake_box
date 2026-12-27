import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s36002 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 90165322481676) (lf 57349)) (node (lf 516119) (lf 13691543628) (lf 8560280149878373056580) (lf 516119)) (node (lf 11806492703664705601568) (lf 927843783054671916) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258149) (lf 1004410480049553444) (lf 7047258149) (lf 7047258149))) (node (node (lf 22541666230281) (lf 3244363) (lf 9002776801278559600660) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 9664692240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980293) (lf 12214829110) (lf 13758980293) (lf 13758980293)) (node (lf 131957100675276) (lf 1004423675128807474) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 1204243) (lf 3539321) (lf 7305757420083579682852) (lf 1204243)) (node (lf 133603213615283) (lf 10469343260) (lf 133603213615283) (lf 133603213615283)) (node (lf 2007189) (lf 16644014200) (lf 2007189) (lf 2007189)) (node (lf 16443547829) (lf 111057050402890) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330320810210796666888) (lf 1116999920441557020) (lf 9002857878166480322602) (lf 10330320810210796666888)) (node (lf 136901614280857) (lf 11677319208) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725987057693) (lf 122607492284428) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007711) (lf 6272640657369000624136) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1335431) (lf 3162407) (lf 101167015542796) (lf 1335431)) (node (lf 1826967) (lf 1597564) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 16643981356) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274567) (lf 1004396186532397094) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885804043) (lf 3342675) (lf 7231970434992514236436) (lf 2885804043)) (node (lf 32438747504683) (lf 83567179038744) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998051014) (lf 918836586887086138) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943823) (lf 14966784080) (lf 16040943823) (lf 16040943823))) (node (node (lf 7748434236364146507923) (lf 734172510832263184) (lf 8560280132286187012132) (lf 7748434236364146507923)) (node (lf 64325524299813) (lf 8264979100320919928860) (lf 64325524299813) (lf 64325524299813)) (node (lf 14430036119) (lf 9150593986731289870426) (lf 14430036119) (lf 14430036119)) (node (lf 16577650871) (lf 134155384815696) (lf 16577650871) (lf 16577650871))) (node (node (lf 6789122479188201341064) (lf 10939760680) (lf 1098976173398556722) (lf 6789122479188201341064)) (node (lf 138001394393259) (lf 117653516058664) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826911) (lf 115455096930316) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 7748434226463977652232) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630683653) (lf 3309875) (lf 103359462211596) (lf 4630683653)) (node (lf 10805813393) (lf 123158389555296) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575395639430) (lf 112161863598126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500754985) (lf 990896932522786854) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81000834017446539126980612) (lf 3408225) (lf 8560280123490093989908) (lf 81000834017446539126980612)) (node (lf 1351112876580225060) (lf 1008889885857677336) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 12396644407632502292496) (lf 981902372551442496) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17248952553) (lf 990895278490615868) (lf 17248952553) (lf 17248952553))) (node (node (lf 86321931657349) (lf 89620398735384) (lf 1098979475289178150) (lf 86321931657349)) (node (lf 134702591025317) (lf 10469998620) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133398278219) (lf 122604673400840) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712114361) (lf 765686706262343688) (lf 16712114361) (lf 16712114361))) (node (node (lf 1286173) (lf 13087653934) (lf 1044943977549987910) (lf 1286173)) (node (lf 33539064504365) (lf 112158508154920) (lf 33539064504365) (lf 33539064504365)) (node (lf 12987084341976450596896) (lf 860285395295158292) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17248952545) (lf 7748479262460251439112) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 6125057704176870785044) (lf 4764917767)) (node (lf 88253503491431971867082756) (lf 79173159026704) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8634058124478226456770) (lf 12080611380) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136355549880548) (lf 105014769614890) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 11745222791) (lf 3285391) (lf 8560054952304818077732) (lf 11745222791)) (node (lf 1425552) (lf 981868289972715544) (lf 1425552) (lf 1425552)) (node (lf 8929206034056095482002) (lf 131955220676686) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 1004418178778546244) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691175955) (lf 878300893853155356) (lf 801734197529428010) (lf 3691175955)) (node (lf 101717107957927) (lf 98959536521256) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855771) (lf 1004423672310235144) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250171) (lf 6936642379230459625480) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730843) (lf 102265520652346) (lf 9002893916859104002108) (lf 121508719730843)) (node (lf 103916399665309) (lf 819754091852234796) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990885) (lf 1044916484390510612) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 9003001974662858768392) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 90119) (lf 3522845) (lf 101166210138124) (lf 90119)) (node (lf 86441664369572614215221262) (lf 14362632278) (lf 1044950569250865232) (lf 86441664369572614215221262)) (node (lf 565315) (lf 524332) (lf 565315) (lf 565315)) (node (lf 1908965) (lf 1004413778584485924) (lf 1908965) (lf 1908965))) (node (node (lf 9740061028098951421956) (lf 3490127) (lf 7453286327881157722132) (lf 9740061028098951421956)) (node (lf 127005338427527) (lf 8265123208911926280208) (lf 127005338427527) (lf 127005338427527)) (node (lf 1695823) (lf 918836583665762362) (lf 1695823) (lf 1695823)) (node (lf 15705342156) (lf 1099000916571226162) (lf 15705342156) (lf 15705342156))) (node (node (lf 5570207763) (lf 3391869) (lf 8560136017098110894116) (lf 5570207763)) (node (lf 8929061901273753084066) (lf 1008892084880769052) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443285653) (lf 8265123241897275113548) (lf 16443285653) (lf 16443285653)) (node (lf 8121147447) (lf 1004423676739420234) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261025489527668744) (lf 10939105320) (lf 846777896961278002) (lf 1261025489527668744)) (node (lf 1116994424628740248) (lf 918833285130780712) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12839492372788972978204) (lf 122608163454988) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2105595) (lf 8117315064743311228936) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597579) (lf 3244331) (lf 103366441533452) (lf 1597579)) (node (lf 1318945) (lf 113262784905294) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1008918473160097836) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 122607895887910) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3490135) (lf 8560136008302017871892) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 963853888912719896) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 1008908579434659898) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 127556168122472) (lf 16040714415) (lf 16040714415))) (node (node (lf 29138736029701) (lf 9663963152) (lf 6936741474914936373286) (lf 29138736029701)) (node (lf 101716973740197) (lf 927827290380304412) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843415) (lf 122606552866852) (lf 1843415) (lf 1843415)) (node (lf 70926621122665) (lf 1044957723190165586) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3959644171) (lf 100060054863916) (lf 891816092660973628) (lf 3959644171)) (node (lf 138001260109979) (lf 8322023464) (lf 138001260109979) (lf 138001260109979)) (node (lf 778319) (lf 122610311200780) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 882806691161735176) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221568645) (lf 3522871) (lf 1098981670956531724) (lf 13221568645)) (node (lf 1008894837687255184) (lf 83572547584016) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 58829979623499) (lf 1008901982364893230) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196226605860044900) (lf 1098983323579875366) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1171471) (lf 3514795) (lf 828753601907441700) (lf 1171471)) (node (lf 61026049777679) (lf 123155503644696) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 123153624596544) (lf 1728595) (lf 1728595)) (node (lf 7986896979) (lf 1044957721713770556) (lf 7986896979) (lf 7986896979))) (node (node (lf 10268876933) (lf 963877532842246168) (lf 8117414160427787976742) (lf 10268876933)) (node (lf 134702859460757) (lf 7896134290838605381660) (lf 134702859460757) (lf 134702859460757)) (node (lf 50033349713947) (lf 1004396184519131144) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712016057) (lf 882780298318807048) (lf 16712016057) (lf 16712016057))) (node (node (lf 51129505521685) (lf 1008913530995081268) (lf 115461069619280) (lf 51129505521685)) (node (lf 68723570860077) (lf 117656066375720) (lf 68723570860077) (lf 68723570860077)) (node (lf 843877) (lf 1004406080929234964) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 7453367386077380771848) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 7231862348601457147924) (lf 11208302727)) (node (lf 125906229436549) (lf 7527082309176361648144) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634058124478159274122) (lf 8265069185507607035956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 1044940128319766570) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 3506545) (lf 801730898994544676) (lf 1187857)) (node (lf 1466419) (lf 837755296490520604) (lf 1466419) (lf 1466419)) (node (lf 1728661) (lf 123159664394326) (lf 1728661) (lf 1728661)) (node (lf 68727597867061) (lf 1044942872669577284) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10268893319) (lf 878304192388087836) (lf 891813892698193962) (lf 10268893319)) (node (lf 135802102669479) (lf 360488) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 1098953083654496264) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084797) (lf 8117233999950018412552) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 846764701413228692) (lf 981886984287633466) (lf 8560199080687033729084) (lf 846764701413228692)) (node (lf 12685099164) (lf 918833285130780716) (lf 12685099164) (lf 12685099164)) (node (lf 1990887) (lf 1099000914557960212) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 101165002031116) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 91264834125836) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 15033720928) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 123151745286188) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 1004418176631062564) (lf 2007269) (lf 2007269))) (node (node (lf 684626317392527492) (lf 3244369) (lf 846777894948012052) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 85772107743256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 43435743043599) (lf 102262903406650) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210991) (lf 107764488331332) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 3359103) (lf 8560172045895129923620) (lf 10134659219)) (node (lf 1482805) (lf 810733699129049116) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 8043744299713359953998) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130803) (lf 1099000918181838922) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416393367) (lf 10939269160) (lf 1098979476094484530) (lf 12416393367)) (node (lf 33539064487979) (lf 12214255656) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853197) (lf 108858027065356) (lf 14832853197) (lf 14832853197)) (node (lf 2105535) (lf 7231889363602151653384) (lf 2105535) (lf 2105535)))) (node (node (node (lf 872488965) (lf 3506477) (lf 12348686348) (lf 872488965)) (node (lf 6509830173) (lf 1008926174237950042) (lf 6509830173) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 113258019799084) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257831) (lf 882796792805621798) (lf 15638257831) (lf 15638257831))) (node (node (lf 909820593553129611) (lf 3440987) (lf 9002893894868871446548) (lf 909820593553129611)) (node (lf 1053944579064422562) (lf 95667712540696) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62128917192783) (lf 14630469696) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657395039200723048) (lf 882808887433527356) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10182836931262867980292) (lf 107212048400400) (lf 6936777503711955402790) (lf 10182836931262867980292)) (node (lf 103915996995733) (lf 85770228989980) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101255833) (lf 107764958093380) (lf 15101255833) (lf 15101255833)) (node (lf 136905775554745) (lf 1044957723861254236) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550643867) (lf 1335340) (lf 1044938479991849020) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 14630469672) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 134153237331980) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 945857085945036808) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 882795696851320965) (lf 3506491) (lf 1044942872669356044) (lf 882795696851320965)) (node (lf 417827) (lf 85771570872336) (lf 417827) (lf 417827)) (node (lf 99739700883462732043010058) (lf 918833285130879028) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605860028456) (lf 122607895920682) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5301723143) (lf 3260771) (lf 747687703466000420) (lf 5301723143)) (node (lf 11745452199) (lf 7600977376260437671960) (lf 11745452199) (lf 11745452199)) (node (lf 12470512451469747699730) (lf 119860458373196) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846332147) (lf 1004411581708681284) (lf 16846332147) (lf 16846332147))) (node (node (lf 12147990677) (lf 83571205496856) (lf 882796791798988838) (lf 12147990677)) (node (lf 9002857885867424759956) (lf 8265105201110486532124) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510733439179) (lf 1004406080123928584) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615723) (lf 990866690986311688) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569877) (lf 13087719478) (lf 1044950574619754578) (lf 51131384569877)) (node (lf 68723839311925) (lf 123153624596520) (lf 68723839311925) (lf 68723839311925)) (node (lf 942183) (lf 1004411578487455764) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 7748542312855034740744) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 6936723450620822208532) (lf 11208417415)) (node (lf 1026919682161262724) (lf 1008885487811166224) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388921869) (lf 1008905280899776564) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925291) (lf 122607895986226) (lf 1925291) (lf 1925291))) (node (node (lf 18143082815497) (lf 3277173) (lf 882806693040783396) (lf 18143082815497)) (node (lf 92487031319406406334308386) (lf 927827290380107804) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16443400389) (lf 131956025983066) (lf 16443400389) (lf 16443400389)) (node (lf 13724936101522781798452) (lf 1099000917779185732) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14429642899) (lf 927831143905607708) (lf 1044936280029069354) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 123151745122344) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817037) (lf 105014366601228) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020102025499227619388) (lf 828752500516749320) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 990895282651873428) (lf 107214866972730) (lf 8560280145480326545468) (lf 990895282651873428)) (node (lf 516155) (lf 837769590141796396) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 1004396186398179364) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 990873288056143884) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 882798990016725004) (lf 1335429)) (node (lf 1564827) (lf 16107044931) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 14362001452) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1044957720103157796) (lf 15369543845) (lf 15369543845))) (node (node (lf 83572548509828) (lf 3195219) (lf 101165002522644) (lf 83572548509828)) (node (lf 57727112241161) (lf 83565836828696) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644899552838074382) (lf 131953878499386) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194347) (lf 111063493705802) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161207443) (lf 3506559) (lf 990882084149657636) (lf 14161207443)) (node (lf 29140480991253) (lf 837755296893321244) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248573974) (lf 8265123247394833252438) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880279) (lf 122610311200848) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715631349897) (lf 117658683621416) (lf 9002857882564526833714) (lf 101715631349897)) (node (lf 103916399648939) (lf 102262903357480) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101304989) (lf 12818448396) (lf 15101304989) (lf 15101304989)) (node (lf 2056383) (lf 828760197098258440) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 134152767569932) (lf 1409392645)) (node (lf 4362346513) (lf 119859854671962) (lf 4362346513) (lf 4362346513)) (node (lf 127007486173319) (lf 123153624596524) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781927) (lf 105014501179430) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 3244381) (lf 990873288056635412) (lf 42333143965709)) (node (lf 33538124898341) (lf 810731504132325400) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750395921) (lf 1015872) (lf 53331750395921) (lf 53331750395921)) (node (lf 1974511) (lf 103360469008444) (lf 1974511) (lf 1974511))) (node (node (lf 10268876947) (lf 89620398571544) (lf 909828290939273254) (lf 10268876947)) (node (lf 103916265447589) (lf 119857237147676) (lf 103916265447589) (lf 103916265447589)) (node (lf 2039961) (lf 122610311200831) (lf 2039961) (lf 2039961)) (node (lf 17249018101) (lf 1099005867393450088) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550627467) (lf 123156241842220) (lf 990899682509815876) (lf 12550627467)) (node (lf 35738222026805) (lf 1015848) (lf 35738222026805) (lf 35738222026805)) (node (lf 12987084341976450695248) (lf 860278798225293332) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8657969217) (lf 7231970428395444469768) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 120952453726220) (lf 2617319431)) (node (lf 1466531) (lf 9664004112) (lf 1466531) (lf 1466531)) (node (lf 113813212455051) (lf 119858847760436) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621465828) (lf 882798991828877354) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11745239183) (lf 3211625) (lf 6936741473815424745508) (lf 11745239183)) (node (lf 16040452263) (lf 8043744270026546003992) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 13691224140) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 107758515519556) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910035) (lf 85764591607836) (lf 990883183661285414) (lf 1677910035)) (node (lf 1499191) (lf 9150593952646429409308) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 1004411577682149384) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 6124985639985762959368) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280076) (lf 981891933365026870) (lf 7453367414664683094076) (lf 85837127663781805736280076)) (node (lf 33538661785629) (lf 837765192095219756) (lf 33538661785629) (lf 33538661785629)) (node (lf 876579) (lf 122605479264276) (lf 876579) (lf 876579)) (node (lf 3211529) (lf 1044909887320621064) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3293511) (lf 6936741465019331723284) (lf 1122313)) (node (lf 25841275035655) (lf 119856431841296) (lf 25841275035655) (lf 25841275035655)) (node (lf 51132727140421) (lf 113261912113206) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846250155) (lf 1004411580500721714) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389081661512728584) (lf 3408249) (lf 990893084097871908) (lf 10035389081661512728584)) (node (lf 102816619602099) (lf 85770228793372) (lf 102816619602099) (lf 102816619602099)) (node (lf 2007261) (lf 136354475212896) (lf 2007261) (lf 2007261)) (node (lf 16443662517) (lf 1044957722384859206) (lf 16443662517) (lf 16443662517))) (node (node (lf 7896026202252887867526) (lf 981891931620196380) (lf 7453331375972059414570) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 810743593928343592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398229021) (lf 122606686879756) (lf 51133398229021) (lf 51133398229021)) (node (lf 14020102025498824769596) (lf 738665111048454152) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 270351) (lf 119857706909760) (lf 8117477227315245695044) (lf 270351)) (node (lf 1564855) (lf 1008906378532012076) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 860290893927120932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 101166075904012) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90117) (lf 3522841) (lf 990882084149297164) (lf 90117)) (node (lf 778263) (lf 13825064995) (lf 9003056050843736145988) (lf 778263)) (node (lf 11806492703664705601568) (lf 1008908577555300396) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564549) (lf 891802892548751396) (lf 7852564549) (lf 7852564549))) (node (node (lf 9739988966106397196292) (lf 3260747) (lf 828760197903564820) (lf 9739988966106397196292)) (node (lf 88859811120682653817520134) (lf 8043699229632225706000) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832738507) (lf 8265060179407863906358) (lf 14832738507) (lf 14832738507)) (node (lf 16108044516) (lf 1044932977064927282) (lf 16108044516) (lf 16108044516))) (node (node (lf 1543675923) (lf 3187075) (lf 7453331372673524531236) (lf 1543675923)) (node (lf 102816619585683) (lf 918820090991181852) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443482309) (lf 8043708269816829296716) (lf 16443482309) (lf 16443482309)) (node (lf 1117027414004498612) (lf 122609103142986) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1261025489527685140) (lf 85770228752412) (lf 7453367404769078444074) (lf 1261025489527685140)) (node (lf 101717040857240) (lf 819754091852234792) (lf 101717040857240) (lf 101717040857240)) (node (lf 68725718491165) (lf 12819300364) (lf 68725718491165) (lf 68725718491165)) (node (lf 974943) (lf 828753600028393480) (lf 974943) (lf 974943)))) (node (node (node (lf 1597575) (lf 3309863) (lf 846774590507466764) (lf 1597575)) (node (lf 1564815) (lf 1008918477656555596) (lf 1564815) (lf 1564815)) (node (lf 11953940561512599404548) (lf 1015852) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 860285396503117862) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033287691) (lf 3359063) (lf 7305757411287486660628) (lf 5033287691)) (node (lf 25841543503883) (lf 10200907800) (lf 25841543503883) (lf 25841543503883)) (node (lf 999912930287337614) (lf 8265069188806141919290) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943791) (lf 115461069725778) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 89619861667856) (lf 9003001990056021557284) (lf 1220629)) (node (lf 64325524299797) (lf 8855274910680699322396) (lf 64325524299797) (lf 64325524299797)) (node (lf 16577650839) (lf 1117012562677792858) (lf 16577650839) (lf 16577650839)) (node (lf 9150697582724241866934) (lf 990907373118521426) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 95662008287276) (lf 9003001997752602951730) (lf 1269787)) (node (lf 138001394393243) (lf 119852807749672) (lf 138001394393243) (lf 138001394393243)) (node (lf 794719) (lf 122609640030220) (lf 794719) (lf 794719)) (node (lf 1827007) (lf 8560090965708674318344) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 945859281344233484) (lf 4630814725)) (node (lf 15100813469) (lf 131954482577520) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 123156980039726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454227497) (lf 1004423674323501094) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81000834017453136398098442) (lf 3440993) (lf 9003056024455457079316) (lf 81000834017453136398098442)) (node (lf 1351112876580225036) (lf 112160387203096) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12396716465226540220432) (lf 1008923970718318656) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1990771) (lf 1004423675799896124) (lf 1990771) (lf 1990771))) (node (node (lf 99516339658901) (lf 10939990040) (lf 7231970444888118886438) (lf 99516339658901)) (node (lf 134702591025301) (lf 8043699236229295472668) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398278171) (lf 1004384089891045384) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249018089) (lf 801715503818178568) (lf 17249018089) (lf 17249018089))) (node (node (lf 15944730714125) (lf 107214061666350) (lf 111063023091786) (lf 15944730714125)) (node (lf 33539064504349) (lf 981897974504865832) (lf 33539064504349) (lf 33539064504349)) (node (lf 17248821469) (lf 1004400583371014164) (lf 17248821469) (lf 17248821469)) (node (lf 141303889133792) (lf 8117414143935113560072) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 6567779561946705330196) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 9664036880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8043708269824413548682) (lf 8043699249423435006004) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925227) (lf 122606955659306) (lf 1925227) (lf 1925227))) (node (node (lf 13892706439) (lf 3441009) (lf 828760198977306660) (lf 13892706439)) (node (lf 1966254) (lf 9150593950447406153752) (lf 1966254) (lf 1966254)) (node (lf 1810643) (lf 136353267253326) (lf 1810643) (lf 1810643)) (node (lf 2007157) (lf 990899676537126980) (lf 2007157) (lf 2007157))) (node (node (lf 5838659603) (lf 819744752848519196) (lf 9002812842170206535722) (lf 5838659603)) (node (lf 101717107957911) (lf 100059182366760) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407790235) (lf 1044940126038065160) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 7231790284410349322248) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638229) (lf 12483584058) (lf 8560181066288524214332) (lf 103914654638229)) (node (lf 103916332548252) (lf 837768490630152236) (lf 103916332548252) (lf 103916332548252)) (node (lf 1876163) (lf 1044957719029415956) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 738671705165299724) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3359007) (lf 846767993437601804) (lf 155655)) (node (lf 1319067) (lf 14362894422) (lf 1044956066809086032) (lf 1319067)) (node (lf 581699) (lf 112155286831148) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 105014366961700) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432583) (lf 3539279) (lf 801722102901522452) (lf 84122371432583)) (node (lf 819750800901554310) (lf 981863891926204432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535523139655) (lf 927843783054721082) (lf 44535523139655) (lf 44535523139655)) (node (lf 16107995340) (lf 105015978426428) (lf 16107995340) (lf 16107995340))) (node (node (lf 5570224147) (lf 3416479) (lf 9002857874867945439268) (lf 5570224147)) (node (lf 8929043885775664726162) (lf 1080949679992438812) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269451923604) (lf 981896877275037772) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986896983) (lf 1044946171204460618) (lf 7986896983) (lf 7986896983))) (node (node (lf 10268893333) (lf 4496654376) (lf 101167015788594) (lf 10268893333)) (node (lf 136351858475160) (lf 981883680853491752) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101305051) (lf 107764957872140) (lf 15101305051) (lf 15101305051)) (node (lf 2105591) (lf 6567806576947399835656) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597587) (lf 3309867) (lf 107764488110092) (lf 1597587)) (node (lf 2214830105) (lf 1008923977362178134) (lf 2214830105) (lf 2214830105)) (node (lf 47834057990151) (lf 1117004865827602476) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040927463) (lf 860290894061338662) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3539287) (lf 9002857866071852417044) (lf 11476885643)) (node (lf 90068884532267569981440010) (lf 981868287690637336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750412365) (lf 13690830912) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 127558315606120) (lf 1974385) (lf 1974385))) (node (node (lf 10182728842672787832836) (lf 10939924496) (lf 7305676356389798494246) (lf 10182728842672787832836)) (node (lf 101716973740181) (lf 981870486714056732) (lf 101716973740181) (lf 101716973740181)) (node (lf 2040023) (lf 122606687084582) (lf 2040023) (lf 2040023)) (node (lf 1693423836756623476) (lf 1098993765584724050) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 6107389979) (lf 102265520603180) (lf 909830491170488380) (lf 6107389979)) (node (lf 138001260044443) (lf 13690830888) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843423) (lf 127556167467020) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 891813890416492552) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 909834881834975244) (lf 11074183301)) (node (lf 303139) (lf 8264825971336519286800) (lf 303139) (lf 303139)) (node (lf 58829979639883) (lf 837768491032854580) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282160193960349040680) (lf 1099000915765919782) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3154255887) (lf 3539297) (lf 6936723459416915230756) (lf 3154255887)) (node (lf 11142112669538808283150) (lf 131951596797976) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033618214931) (lf 131949717749824) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332403) (lf 1098983325056270396) (lf 8255332403) (lf 8255332403))) (node (node (lf 12147957909) (lf 981874339165716504) (lf 8560136018197622521894) (lf 12147957909)) (node (lf 134702322458773) (lf 8043708243428550230044) (lf 134702322458773) (lf 134702322458773)) (node (lf 67626072694811) (lf 1004400582565707784) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445854497302812360888) (lf 909801896485683208) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521677) (lf 837769597188259894) (lf 120958627840080) (lf 51129505521677)) (node (lf 68723570860061) (lf 1008926169741606952) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 882810540257738772) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 882780299124572168) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 738671708118220820) (lf 13355786375)) (node (lf 98967120789636) (lf 100065222246416) (lf 98967120789636) (lf 98967120789636)) (node (lf 1679437) (lf 8265105214304626065460) (lf 1679437) (lf 1679437)) (node (lf 1958123) (lf 1044928579018416170) (lf 1958123) (lf 1958123))) (node (node (lf 9346855575561) (lf 3539313) (lf 8117369123332002562084) (lf 9346855575561)) (node (lf 32439284441139) (lf 85766202261532) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832787653) (lf 131955757547606) (lf 14832787653) (lf 14832787653)) (node (lf 66528306044981) (lf 1044957722250641476) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12282175639) (lf 89620667170844) (lf 909828291207708714) (lf 12282175639)) (node (lf 100617327796375) (lf 112155286667304) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1099000913752653832) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558109) (lf 8559955857719852957704) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 990879889489084564) (lf 1008908582051905594) (lf 990895278289190972) (lf 990879889489084564)) (node (lf 103916332548252) (lf 981883680853491756) (lf 103916332548252) (lf 103916332548252)) (node (lf 1892547) (lf 860278799299035172) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 846758097832804364) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 990883183660941324) (lf 1106053)) (node (lf 1826977) (lf 15033983072) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 8322023468) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 1004423674189283364) (lf 1876165) (lf 1876165))) (node (node (lf 79174032212100) (lf 3260753) (lf 882806691967041556) (lf 79174032212100)) (node (lf 8486322024707295297670) (lf 8043483061248158040088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028197556239) (lf 112162668904506) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449960527) (lf 122608701341764) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403094675) (lf 3383707) (lf 9002893903664964468772) (lf 10403094675)) (node (lf 33538661834789) (lf 98966515908636) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422856248672326) (lf 8265105228598277226574) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130791) (lf 115455096930384) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715094446217) (lf 1335336) (lf 846774591849726002) (lf 101715094446217)) (node (lf 94905178124558541550665770) (lf 102258876825640) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853149) (lf 122608834625548) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 765686708812726280) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 115461069619212) (lf 1409359877)) (node (lf 2214797329) (lf 1008926176385433690) (lf 2214797329) (lf 2214797329)) (node (lf 12027736550504384708614) (lf 1008923970718318636) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 1004410480183771174) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740152582155) (lf 3490139) (lf 9002902902068126203924) (lf 24740152582155)) (node (lf 1053937981793255562) (lf 98966247473176) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53331750412305) (lf 15033172032) (lf 53331750412305) (lf 53331750412305)) (node (lf 1657395039200723024) (lf 1004410481660166204) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10182836931263069331460) (lf 734172511369134104) (lf 9002812839971183280166) (lf 10182836931263069331460)) (node (lf 134702859460787) (lf 112160655638556) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711868569) (lf 122608834625599) (lf 16711868569) (lf 16711868569)) (node (lf 16712130793) (lf 1098999263142862940) (lf 16712130793) (lf 16712130793))) (node (node (lf 14698127515) (lf 1597484) (lf 1098981675520393276) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 15033172008) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 134148203995148) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 990893082218823688) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1105927) (lf 3522875) (lf 111056043720716) (lf 1105927)) (node (lf 1351843) (lf 7600761199080276983824) (lf 1351843) (lf 1351843)) (node (lf 99740291179273090748661770) (lf 98964368523316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803303) (lf 860290894329774122) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5301985295) (lf 3309923) (lf 8117315080136474017828) (lf 5301985295)) (node (lf 11745452175) (lf 8043699234030272217112) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668770955282) (lf 123158993305676) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662547) (lf 909834889686761540) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147925125) (lf 89620399226904) (lf 8117450189224807006246) (lf 12147925125)) (node (lf 9002839869819446395028) (lf 8265123215508996046876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 138003542139091) (lf 882810539452432392) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 1044909887320064008) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569869) (lf 918841538581725238) (lf 1044956072177893468) (lf 51131384569869)) (node (lf 35738221912093) (lf 131949717749800) (lf 35738221912093) (lf 35738221912093)) (node (lf 843843) (lf 909808494965243924) (lf 843843) (lf 843843)) (node (lf 3318163) (lf 8117477194329896861704) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 7305658332095684329492) (lf 13355901063)) (node (lf 1026919682161262724) (lf 112159850332176) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 51132458688581) (lf 12214337590) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 1004406082942500914) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 3309941) (lf 891813892295540772) (lf 44531361882121)) (node (lf 92487031301390908245950482) (lf 963856087935942684) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14161584277) (lf 136354072559706) (lf 14161584277) (lf 14161584277)) (node (lf 13724936103172250566708) (lf 1004413780866187334) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12282159239) (lf 927848736091652124) (lf 1098979475557613610) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 131948911886376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 90166329114636) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 6936714436824497684488) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990895282853224596) (lf 1335360) (lf 9003002003250161090620) (lf 990895282853224596)) (node (lf 516151) (lf 12214255660) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 1004400584444756004) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 1044916484389896204) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 93463857414156) (lf 1597573)) (node (lf 1826971) (lf 16107724912) (lf 1826971) (lf 1826971)) (node (lf 1459221259950268482) (lf 14630469676) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1892455) (lf 1098968476817285156) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3227987) (lf 990893083024130068) (lf 1138699)) (node (lf 57727112224777) (lf 83567179005976) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717255) (lf 136351925076026) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194343) (lf 122609103994954) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 3539327) (lf 1044925280483409956) (lf 12013756563)) (node (lf 64324987412517) (lf 102265050841116) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134471) (lf 9150566962934502342742) (lf 14430134471) (lf 14430134471)) (node (lf 16577880247) (lf 127550328922192) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805780617) (lf 119857706909736) (lf 9002893911361545863218) (lf 10805780617)) (node (lf 103916399648923) (lf 524328) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890863261) (lf 6375997452) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023663) (lf 6936777487219280986120) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483134469) (lf 3506479) (lf 882808885621522444) (lf 2483134469)) (node (lf 6509830161) (lf 1117015863829921888) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575865442498) (lf 136347764326444) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15503777959) (lf 122606687223846) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 3277149) (lf 1044916484390387732) (lf 42334217707533)) (node (lf 24741897609229) (lf 102264782405656) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418129) (lf 981896874993221696) (lf 62127843418129) (lf 62127843418129)) (node (lf 17248952553) (lf 122608163618876) (lf 17248952553) (lf 17248952553))) (node (node (lf 99516339626131) (lf 107212584615960) (lf 101166210482214) (lf 99516339626131)) (node (lf 103916265447573) (lf 123155772080156) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711950489) (lf 127558314950719) (lf 16711950489) (lf 16711950489)) (node (lf 141303956283577) (lf 666607512983797768) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111115) (lf 131952334995500) (lf 1044942878038360132) (lf 14698111115)) (node (lf 35738222026797) (lf 927853678659469352) (lf 35738222026797) (lf 35738222026797)) (node (lf 12986944728738600452128) (lf 1004393986301149204) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8657838145) (lf 7305757404690416893960) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764803079) (lf 3440961) (lf 127550328799244) (lf 4764803079)) (node (lf 1351717) (lf 918813493921382416) (lf 1351717) (lf 1351717)) (node (lf 120410282221707) (lf 123157382692916) (lf 120410282221707) (lf 120410282221707)) (node (lf 131957033582820) (lf 1004410480452206634) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13892722831) (lf 3260777) (lf 7231889378995314442276) (lf 13892722831)) (node (lf 131403384971407) (lf 8265105198911463276568) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309248211) (lf 117661569302606) (lf 16309248211) (lf 16309248211)) (node (lf 16846315731) (lf 122608700489796) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677910023) (lf 89620666974236) (lf 1044926379995037734) (lf 1677910023)) (node (lf 11437512784544503578662) (lf 1008892086760243228) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 138003542139035) (lf 1004413776705437704) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315739) (lf 6272559592575707807752) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663780156267462668) (lf 1008913531129298998) (lf 882808886426894396) (lf 85837127663780156267462668)) (node (lf 68723570810925) (lf 11677319212) (lf 68723570810925) (lf 68723570810925)) (node (lf 106994141370981130044981282) (lf 945837291984273428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 1098953083654373384) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13745036271623) (lf 3342663) (lf 7231889370199221420052) (lf 13745036271623)) (node (lf 30239321546759) (lf 123154966773776) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535388872717) (lf 117659958689846) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 1004413779524010034) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956873) (lf 3424633) (lf 1044936279626416164) (lf 9731956873)) (node (lf 100617462112403) (lf 810733698323677212) (lf 100617462112403) (lf 100617462112403)) (node (lf 1810581) (lf 15033401440) (lf 1810581) (lf 1810581)) (node (lf 16712114405) (lf 1098987168514957382) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253401) (lf 1008895937198424092) (lf 846770193803214890) (lf 1253401)) (node (lf 101717107974297) (lf 819750793317302312) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725718605853) (lf 105014769303564) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 7748371176069194350600) (lf 1056891) (lf 1056891))) (node (node (lf 778273) (lf 123156241842240) (lf 8560199085085080240196) (lf 778273)) (node (lf 1564847) (lf 102258876825644) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 1004406082002976804) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 846766893925957644) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 1044925280483049484) (lf 155653)) (node (lf 516111) (lf 13825761358) (lf 990902974870585418) (lf 516111)) (node (lf 1441222253865320480) (lf 1080966172666970156) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852564517) (lf 1004411579561197604) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740061023700435124228) (lf 3293515) (lf 6936777493816350752788) (lf 9740061023700435124228)) (node (lf 100617059360903) (lf 8265060158517142978576) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832738501) (lf 1008906380411404342) (lf 14832738501) (lf 14832738501)) (node (lf 131957100675276) (lf 1044957721042681906) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 1812111379) (lf 3219847) (lf 846766895268331556) (lf 1812111379)) (node (lf 133603213631667) (lf 927827290380140572) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832672917) (lf 8265069198701746569292) (lf 14832672917) (lf 14832672917)) (node (lf 2023543) (lf 945866978798223434) (lf 2023543) (lf 2023543))) (node (node (lf 1261021641035644936) (lf 89620667662364) (lf 990885382684540970) (lf 1261021641035644936)) (node (lf 136351858475188) (lf 98960341893160) (lf 136351858475188) (lf 136351858475188)) (node (lf 12839492374438441861196) (lf 14966784012) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 909407) (lf 6936723444023752441864) (lf 909407) (lf 909407)))) (node (node (node (lf 1204363) (lf 3424553) (lf 97861903990796) (lf 1204363)) (node (lf 1826959) (lf 1008918479804039244) (lf 1826959) (lf 1826959)) (node (lf 15369609413) (lf 963882476215304236) (lf 15369609413) (lf 15369609413)) (node (lf 7449927751) (lf 1004400584578973734) (lf 7449927751) (lf 7449927751))) (node (node (lf 5033517067) (lf 3424599) (lf 7453331363877431509012) (lf 5033517067)) (node (lf 58827026554891) (lf 918817891967926296) (lf 58827026554891) (lf 58827026554891)) (node (lf 1071978770998050958) (lf 927843786141843514) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911055) (lf 122609640865874) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944596496403) (lf 837759150552727568) (lf 9003056033251550101540) (lf 15944596496403)) (node (lf 64324987297813) (lf 10469507100) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 1117015861212676192) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 1004423677276291154) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 98960543219756) (lf 9003056040948131495986) (lf 3959660571)) (node (lf 102816351084699) (lf 123151745286184) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 120959097602060) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 9002812823478508863496) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 990895278289027084) (lf 10000343173)) (node (lf 10805780625) (lf 136352529088632) (lf 10805780625) (lf 10805780625)) (node (lf 1663051) (lf 131953073193006) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 1044940128051331110) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81000834017453136196747268) (lf 3473761) (lf 6272640672762163413028) (lf 81000834017453136196747268)) (node (lf 1351112876580175884) (lf 113259898847256) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 12396716473473078771728) (lf 119855089664064) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7852679251) (lf 1044940129527726140) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537345173) (lf 13087473688) (lf 7305757421183091310630) (lf 10537345173)) (node (lf 103915996881045) (lf 8265060165114212745244) (lf 103915996881045) (lf 103915996881045)) (node (lf 67626206978123) (lf 1004392885984198664) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956185273) (lf 101164196659208) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51129237069845) (lf 837768497676632116) (lf 945866984770912330) (lf 51129237069845)) (node (lf 68723570860085) (lf 1008919572671741992) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101304993) (lf 101165002383380) (lf 15101304993) (lf 15101304993)) (node (lf 3162371) (lf 8560136001704948105224) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 828752501322055700) (lf 9597689991)) (node (lf 88255274414891845003001860) (lf 95667175669776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634004080183119200394) (lf 8265060178308352278580) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960523) (lf 1004418177033715754) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892968591) (lf 3457393) (lf 6936777502612443775012) (lf 13892968591)) (node (lf 16107552912) (lf 1008889887736987672) (lf 16107552912) (lf 16107552912)) (node (lf 1728709) (lf 13825441870) (lf 1728709) (lf 1728709)) (node (lf 68727597867123) (lf 1004423676336767044) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838921751) (lf 878301993364799516) (lf 846777896424407082) (lf 5838921751)) (node (lf 135802102669491) (lf 102258474057768) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 1044909887320743944) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1130536563082215610) (lf 7453151213295266594824) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 121508719763613) (lf 13087752250) (lf 909830484191166524) (lf 121508719763613)) (node (lf 12685099188) (lf 98960341893164) (lf 12685099188) (lf 12685099188)) (node (lf 1876131) (lf 1098983322371915796) (lf 1876131) (lf 1876131)) (node (lf 3260685) (lf 765693303332175884) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155659) (lf 3408159) (lf 882796790993436684) (lf 155659)) (node (lf 1319063) (lf 14631329882) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 113254932676652) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 122606553006116) (lf 15638241477) (lf 15638241477))) (node (node (lf 84122371432581) (lf 3178833) (lf 8560090972305744085012) (lf 84122371432581)) (node (lf 1035927981531652258) (lf 1008885489690476560) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 61028331806791) (lf 1008908577555349562) (lf 61028331806791) (lf 61028331806791)) (node (lf 1957999) (lf 122608164470844) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 3506557) (lf 7453367401470543560740) (lf 5570256915)) (node (lf 8929061900174174208146) (lf 85770228826140) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761367) (lf 9150593979034708475980) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 1044957722653294666) (lf 7986798679) (lf 7986798679))) (node (node (lf 101715094462601) (lf 100066497314856) (lf 990893085037396018) (lf 101715094462601)) (node (lf 136351858458776) (lf 1008905279020367912) (lf 136351858458776) (lf 136351858458776)) (node (lf 123709890977997) (lf 107758515421196) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105583) (lf 828755799051681800) (lf 2105583) (lf 2105583)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 108863999754252) (lf 7158066364012550996100)) (node (lf 2214830097) (lf 1117010368419266646) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 112158508154924) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577798375) (lf 1004406082137194534) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624369291) (lf 3359067) (lf 7453367392674450538516) (lf 13624369291)) (node (lf 102816082649227) (lf 1008889885857513496) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434573) (lf 13825065024) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 134155385372788) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182836931263069331474) (lf 13087408144) (lf 7453250308979743342630) (lf 10182836931263069331474)) (node (lf 134702591025331) (lf 1008892084880932892) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761433) (lf 122608163479612) (lf 1761433) (lf 1761433)) (node (lf 1693423836756623464) (lf 1099000918718709842) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10537361555) (lf 10939269164) (lf 103366441697340) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 13825065000) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 127550328922124) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 909828288926007304) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 107757508788236) (lf 13221666949)) (node (lf 319523) (lf 702640709391581200) (lf 319523) (lf 319523)) (node (lf 58829174300683) (lf 837768495059386420) (lf 58829174300683) (lf 58829174300683)) (node (lf 13282196222757368004648) (lf 1004400584847409194) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5301739535) (lf 3162467) (lf 7231871364596804927524) (lf 5301739535)) (node (lf 11142328850567594852366) (lf 136349643374616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512453668972421186) (lf 113263388508236) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7718199347) (lf 1099000917242314812) (lf 7718199347) (lf 7718199347))) (node (node (lf 99516339626117) (lf 981891931351760920) (lf 9002857875967457067046) (lf 99516339626117)) (node (lf 6936804533563976614036) (lf 927827293467426844) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 104576584825608357357961242) (lf 122607895642120) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 74772159496200) (lf 2056315) (lf 2056315))) (node (node (lf 33537050976269) (lf 100066497396790) (lf 127555697705040) (lf 33537050976269)) (node (lf 35738221977645) (lf 119855089664040) (lf 35738221977645) (lf 35738221977645)) (node (lf 942181) (lf 882786897200971796) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 8117450172732132589576) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 9002749779680795328532) (lf 11208351879)) (node (lf 125356406513826) (lf 102264245534736) (lf 125356406513826) (lf 125356406513826)) (node (lf 44535388921925) (lf 8265123228703135580212) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056427) (lf 1044957720505810986) (lf 2056427) (lf 2056427))) (node (node (lf 44531361898509) (lf 3178869) (lf 9002812838871671652388) (lf 44531361898509)) (node (lf 32439284424723) (lf 10469310492) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443482323) (lf 14362312790) (lf 16443482323) (lf 16443482323)) (node (lf 13724936103172250681444) (lf 1098986074036666436) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429659287) (lf 10469269532) (lf 101166478917674) (lf 14429659287)) (node (lf 135801968418983) (lf 113254932512808) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 105013292728332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 9002677715489687502856) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615939732) (lf 1080966176089964602) (lf 1044938474622943292) (lf 8117414157133615939732)) (node (lf 12685050012) (lf 1008905279020367916) (lf 12685050012) (lf 12685050012)) (node (lf 1892515) (lf 1004393987374891044) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 882786895388639244) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 1044926379994693644) (lf 1138821)) (node (lf 1269911) (lf 16107044899) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 13690830892) (lf 1663171) (lf 1663171)) (node (lf 1876133) (lf 1044940127917113380) (lf 1876133) (lf 1876133))) (node (node (lf 83572078723204) (lf 3293521) (lf 891813891221798932) (lf 83572078723204)) (node (lf 22542605918217) (lf 8264843990133075312664) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197523471) (lf 117660227125306) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449960495) (lf 108864470450246) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013707411) (lf 3408255) (lf 909817290051633188) (lf 12013707411)) (node (lf 33538661834773) (lf 810733703155580956) (lf 33538661834773) (lf 33538661834773)) (node (lf 12617996332616565440534) (lf 8265123242996786741326) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130775) (lf 122609640030288) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268876937) (lf 1597480) (lf 8117414167024857743410) (lf 10268876937)) (node (lf 94905178124558541550665754) (lf 12482723880) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733389981) (lf 111063492804620) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056431) (lf 8560054936911655288840) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483101701) (lf 3408175) (lf 120958627840012) (lf 2483101701)) (node (lf 4362346521) (lf 1117012567442522202) (lf 4362346521) (lf 4362346521)) (node (lf 127008023109831) (lf 1008926169741606956) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 1004411579695415334) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957888523) (lf 3539291) (lf 8560199058696801173524) (lf 24740957888523)) (node (lf 1053944578863022218) (lf 8043591147639215128600) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434513) (lf 16107044928) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323209296) (lf 1004411581171810364) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 86321931657363) (lf 878287699444989976) (lf 846777896155971622) (lf 86321931657363)) (node (lf 99517816152213) (lf 113260167282716) (lf 99517816152213) (lf 99517816152213)) (node (lf 2040033) (lf 122609103093823) (lf 2040033) (lf 2040033)) (node (lf 136905775456441) (lf 1099000919389798492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627475) (lf 119857706909740) (lf 909834889216999492) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 16107044904) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 70925010313297) (lf 134155384815628) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658034753) (lf 1044936277747367944) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 990902974870536204) (lf 1006706695)) (node (lf 1368227) (lf 79167790317584) (lf 1368227) (lf 1368227)) (node (lf 99740291233316286277107722) (lf 112162266251316) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136905372803301) (lf 1004406082405629994) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9731956875) (lf 3342691) (lf 9002758795676143108132) (lf 9731956875)) (node (lf 16040452267) (lf 8265060162915189489688) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 131955086458956) (lf 14698602707) (lf 14698602707)) (node (lf 16443662515) (lf 909834883244310596) (lf 16443662515) (lf 16443662515))) (node (node (lf 6641530511650192507012) (lf 83571205759000) (lf 8560181054193896308774) (lf 6641530511650192507012)) (node (lf 9002857884217955877012) (lf 9150566931048665137180) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733439131) (lf 882780300131205128) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 1098953083653816328) (lf 8389615675) (lf 8389615675))) (node (node (lf 85835946946058649289785356) (lf 963877534855512118) (lf 1099005864776204392) (lf 85835946946058649289785356)) (node (lf 68723839311917) (lf 810743593928343596) (lf 68723839311917) (lf 68723839311917)) (node (lf 843811) (lf 1004413777510744084) (lf 843811) (lf 843811)) (node (lf 3326211) (lf 9002920909869565952008) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 9002758786880050085908) (lf 13356032135)) (node (lf 1368103) (lf 113259361976336) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 100063880151094) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 882810542271004722) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035172900632860393480) (lf 3252619) (lf 909828290805055524) (lf 10035172900632860393480)) (node (lf 92487031319405306755432466) (lf 981870486713860124) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443400341) (lf 14630748250) (lf 16443400341) (lf 16443400341)) (node (lf 16712114419) (lf 1004418178912763974) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429642887) (lf 963877533110681628) (lf 7231970447087142141994) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 136347495268392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 122606552645644) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227422780) (lf 7231862342004387381256) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270363) (lf 1597504) (lf 9003056046445689634876) (lf 270363)) (node (lf 516143) (lf 918834384642424876) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 105015709827108) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 1098959680723648524) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 990885382684229644) (lf 1138823)) (node (lf 1237135) (lf 16644595832) (lf 1237135) (lf 1237135)) (node (lf 1459208065340948484) (lf 15033172012) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7449944167) (lf 1099000915631702052) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885787659) (lf 3277139) (lf 1044936278552674324) (lf 2885787659)) (node (lf 1333122667058085896) (lf 10200875032) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 113813078204559) (lf 12483264570) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194319) (lf 12819300432) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161240211) (lf 107212852977692) (lf 1098968476817162276) (lf 14161240211)) (node (lf 64324987412501) (lf 7527109337371195686940) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577650899) (lf 981902374833176662) (lf 16577650899) (lf 16577650899)) (node (lf 16577781975) (lf 127558314950736) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458905) (lf 123156241842216) (lf 9002902918560800620594) (lf 12416458905)) (node (lf 138001394393267) (lf 112155286831144) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832738461) (lf 14965932044) (lf 14832738461) (lf 14832738461)) (node (lf 2023647) (lf 7231925392399170682888) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630618117) (lf 3162419) (lf 891816085010481164) (lf 4630618117)) (node (lf 6510092321) (lf 1117015865977405536) (lf 6510092321) (lf 6510092321)) (node (lf 963883583311200390) (lf 11677466670) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266164902) (lf 945860936248999974) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 3318163) (lf 1098959680724140052) (lf 42334217805837)) (node (lf 33538124898317) (lf 10201071640) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192721) (lf 112158508154944) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974505) (lf 945859282216828988) (lf 1974505) (lf 1974505))) (node (node (lf 10537312403) (lf 878301993096364056) (lf 990893084232089638) (lf 10537312403)) (node (lf 134702859493557) (lf 131951865233436) (lf 134702859493557) (lf 134702859493557)) (node (lf 136354475983000) (lf 134155384815679) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712114409) (lf 738665108095467528) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698373275) (lf 10939760684) (lf 1098986073566904388) (lf 14698373275)) (node (lf 35738222026781) (lf 981896874993221672) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695200) (lf 765693306889125908) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018097) (lf 7453331357280361742344) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2617368583) (lf 3473729) (lf 134148203872268) (lf 2617368583)) (node (lf 29140078370853) (lf 927820693310341136) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314800843) (lf 131953475846196) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355080093924) (lf 1004411579963850794) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11745222795) (lf 3309929) (lf 765702101975515172) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 963853891463200792) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 119860592590926) (lf 14698569875) (lf 14698569875)) (node (lf 16846315699) (lf 945863686705791044) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 89620667007004) (lf 8560280133385698639910) (lf 3691192343)) (node (lf 11437512784544503578646) (lf 1116978477817331740) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 138003407855819) (lf 74773166686216) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 6567707497755597504520) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736230924) (lf 100066497888310) (lf 8117450201319434911804) (lf 85837127663781805736230924)) (node (lf 68723570810909) (lf 918829986595848236) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 1004418175557320724) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 9002956938666584981512) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541666164743) (lf 3162443) (lf 765693305882492948) (lf 22541666164743)) (node (lf 30239724199943) (lf 131951059927056) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132727140365) (lf 123157516910646) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175161549) (lf 122607492530226) (lf 16175161549) (lf 16175161549))) (node (node (lf 10805715081) (lf 3449251) (lf 1098979475154960420) (lf 10805715081)) (node (lf 133602945179827) (lf 837755296490553372) (lf 133602945179827) (lf 133602945179827)) (node (lf 2007237) (lf 136355548954736) (lf 2007237) (lf 2007237)) (node (lf 136905641205941) (lf 1099000917913403462) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13745439023113) (lf 1008913529384468508) (lf 8117414162626811232298) (lf 13745439023113)) (node (lf 136901614297269) (lf 837765192095219752) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725987057741) (lf 122606955347980) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056863) (lf 8117306057544056471560) (lf 1056863) (lf 1056863))) (node (node (lf 221207) (lf 131952334995520) (lf 990899676335702084) (lf 221207)) (node (lf 1441187619047702560) (lf 12482723884) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7852597349) (lf 882810541331480612) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 882795691481792524) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 286725) (lf 3490077) (lf 765703198936973324) (lf 286725)) (node (lf 778255) (lf 13826023502) (lf 1044946171204337738) (lf 778255)) (node (lf 1597507) (lf 102262903357484) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 909817291058266148) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740061028098481635332) (lf 3457359) (lf 7231925398996240449556) (lf 9740061028098481635332)) (node (lf 127005875364007) (lf 918813497142902800) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960038027460) (lf 12482773050) (lf 120960038027460) (lf 120960038027460)) (node (lf 16108044492) (lf 1098983324385181746) (lf 16108044492) (lf 16108044492))) (node (node (lf 3422724115) (lf 3375485) (lf 8117414159328276348964) (lf 3422724115)) (node (lf 6863008549520194945170) (lf 981870486713892892) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443482261) (lf 8265105227498765598796) (lf 16443482261) (lf 16443482261)) (node (lf 8121147479) (lf 1004418179181199434) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261025489527685128) (lf 107212853706780) (lf 1098971775352045610) (lf 1261025489527685128)) (node (lf 1116994424628740248) (lf 12080021544) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12839366271999406604316) (lf 105015977410572) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 115457138689183988937637950) (lf 747672310303211528) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335435) (lf 3162411) (lf 1098976173398310924) (lf 1335435)) (node (lf 8191210140627507527822) (lf 112163273277516) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1026932878448541828) (lf 981896874993221676) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798663) (lf 105015709843494) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 3473751) (lf 846758099175309332) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 927825091356885016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998018190) (lf 8043744288718243676218) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911023) (lf 122610311954524) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004497941) (lf 89619861864464) (lf 828755801064947750) (lf 29139004497941)) (node (lf 103916265447603) (lf 918820090991345692) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798001593970114710) (lf 122605479125012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393833) (lf 1044950569250971730) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107144219) (lf 107214463729708) (lf 882808893406216252) (lf 6107144219)) (node (lf 138001260109995) (lf 131948912050216) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 120952655151116) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 846777894142705672) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074084997) (lf 3506487) (lf 1044938474622779404) (lf 11074084997)) (node (lf 15100813457) (lf 684626312492679184) (lf 15100813457) (lf 15100813457)) (node (lf 50033081294923) (lf 11677958190) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 1044957720237375526) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000834017453136398098436) (lf 3490145) (lf 6567788577942053109796) (lf 81000834017453136398098436)) (node (lf 1433647) (lf 119856968712216) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078755344) (lf 1080987063388209216) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7852679219) (lf 1044938474623066172) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190661) (lf 963859940656201752) (lf 846767994779959334) (lf 99516071190661)) (node (lf 134702859460773) (lf 918820094212669468) (lf 134702859460773) (lf 134702859460773)) (node (lf 51133398212635) (lf 1004393985495842824) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018041) (lf 846751500762972168) (lf 17249018041) (lf 17249018041))) (node (node (lf 51129237069837) (lf 13087703092) (lf 1044946176573243466) (lf 51129237069837)) (node (lf 33539064438813) (lf 1008923970718318632) (lf 33539064438813) (lf 33539064438813)) (node (lf 1153045214564941984) (lf 122607895740436) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3187075) (lf 9002857859474782650376) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 6936714443421567451156) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 98965710602256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8634058123378647646346) (lf 918833288352202804) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255266891) (lf 1004423674591936554) (lf 8255266891) (lf 8255266891))) (node (node (lf 7600842263877932630150) (lf 3482023) (lf 7231925407792333471780) (lf 7600842263877932630150)) (node (lf 1966224) (lf 85764860084252) (lf 1966224) (lf 1966224)) (node (lf 2007251) (lf 119861129461846) (lf 2007251) (lf 2007251)) (node (lf 68727597867109) (lf 1044942878508122180) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268893331) (lf 837759151358033948) (lf 882806693443436586) (lf 10268893331)) (node (lf 101717107859607) (lf 4295327784) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 1044957718224109576) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084829) (lf 666607517010395144) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121508719730837) (lf 927843788759089210) (lf 8117477222917199183932) (lf 121508719730837)) (node (lf 103916332548252) (lf 12080021548) (lf 103916332548252) (lf 103916332548252)) (node (lf 1925351) (lf 1098959680724262932) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 801722100888010764) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286739) (lf 3440927) (lf 909818389160312844) (lf 286739)) (node (lf 1319055) (lf 15033172003) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 119852807749676) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 945846088077295652) (lf 15638241445) (lf 15638241445))) (node (node (lf 684626317392527492) (lf 3211601) (lf 9002812830075578630164) (lf 684626317392527492)) (node (lf 1035923583015338118) (lf 702645109048705048) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 61028197556295) (lf 1080966172667019322) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211023) (lf 107764958822468) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570453523) (lf 3539325) (lf 882795692287361060) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 6862999529118679597084) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426781003847) (lf 1008918475039309900) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986667575) (lf 1098989367538212938) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893321) (lf 102265520603176) (lf 1044936280565940274) (lf 10268893321)) (node (lf 1531963) (lf 98964368425000) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 122608700391436) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105567) (lf 6936741458422261956616) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1089541) (lf 3457325) (lf 111063023042572) (lf 1089541)) (node (lf 4362346525) (lf 117660831416406) (lf 4362346525) (lf 4362346525)) (node (lf 12027664488512300269574) (lf 1008919572671741996) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257863) (lf 882810541465698342) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 3391835) (lf 8560172037099036901396) (lf 13624500363)) (node (lf 837765199679471754) (lf 83571205570584) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523155985) (lf 14362001472) (lf 44535523155985) (lf 44535523155985)) (node (lf 70926084153425) (lf 882810542942093372) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10182836929063844724740) (lf 927820693310300176) (lf 8560054953404329705510) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 1080949679992602652) (lf 103915996995749) (lf 103915996995749)) (node (lf 16711950551) (lf 122608700391487) (lf 16711950551) (lf 16711950551)) (node (lf 16712130805) (lf 1044956066809110620) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361547) (lf 360483) (lf 990895284463304764) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 14362001448) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 127558314950668) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 101164197216264) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221798021) (lf 3473723) (lf 990899676335603724) (lf 13221798021)) (node (lf 352291) (lf 702640709660016656) (lf 352291) (lf 352291)) (node (lf 99740291233317385855918146) (lf 12080119860) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13282196226605860044840) (lf 105015709876266) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5301723147) (lf 3195235) (lf 7305658340891777351716) (lf 5301723147)) (node (lf 11142328850567594819598) (lf 10201563160) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470404365078690807826) (lf 117661435084876) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577896691) (lf 891820484734795844) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 1116999920173121560) (lf 7453367402570055188518) (lf 10537312389)) (node (lf 9002857885867424759972) (lf 8043744272225569259548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 104576584825608357357895706) (lf 846751500964691976) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615731) (lf 945830694041518088) (lf 8389615731) (lf 8389615731))) (node (node (lf 51129237020685) (lf 12215148598) (lf 134152767570000) (lf 51129237020685)) (node (lf 35738221977629) (lf 1080987063388209192) (lf 35738221977629) (lf 35738221977629)) (node (lf 876647) (lf 1004410478975811604) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 909801896888844296) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 828753600833699860) (lf 13355835527)) (node (lf 125355399856260) (lf 9664200720) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132727140427) (lf 981883683135504436) (lf 51132727140427) (lf 51132727140427)) (node (lf 1925323) (lf 1099000916034355242) (lf 1925323) (lf 1925323))) (node (node (lf 44531361898505) (lf 3195253) (lf 846777896021753892) (lf 44531361898505)) (node (lf 63225878470707) (lf 918820090991149084) (lf 63225878470707) (lf 63225878470707)) (node (lf 14832787605) (lf 123159932829786) (lf 14832787605) (lf 14832787605)) (node (lf 13724918087124272316468) (lf 1098986069003329604) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12282159251) (lf 13087506460) (lf 945857088226738218) (lf 12282159251)) (node (lf 135801968418967) (lf 117653515894824) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 122605478772748) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619420) (lf 6272631650169745866760) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 990895282853224602) (lf 102265521143866) (lf 1098981670956695612) (lf 990895282853224602)) (node (lf 532543) (lf 98964368425004) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 765702102982148132) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 81369229328396) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 846770192460890124) (lf 1204357)) (node (lf 1269903) (lf 16107462768) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 13825065004) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 1044925280483532836) (lf 16443547813) (lf 16443547813))) (node (node (lf 83572548509830) (lf 3162451) (lf 909828289731313684) (lf 83572548509830)) (node (lf 57727112241189) (lf 702645113075236888) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465358) (lf 119859250413626) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 122608835559494) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 3441023) (lf 8560199067492894195748) (lf 12013723795)) (node (lf 64325524299827) (lf 6863008536317934354460) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104422856248672278) (lf 1008919574550937678) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130743) (lf 120952655151184) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416393365) (lf 113260637044776) (lf 8560136024794692288562) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 1008908577555300392) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305037) (lf 122609103093772) (lf 15101305037) (lf 15101305037)) (node (lf 2056415) (lf 9002776794681489833992) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630585349) (lf 3440943) (lf 127555697704972) (lf 4630585349)) (node (lf 6509830169) (lf 119857707188314) (lf 6509830169) (lf 6509830169)) (node (lf 118211393151111) (lf 119855089664044) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 1004413778718703654) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 3178845) (lf 9002920916466635718676) (lf 24740957921293)) (node (lf 8633913991695749628042) (lf 8264952076524132401176) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192781) (lf 16643981376) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194345) (lf 1004413780195098684) (lf 16175194345) (lf 16175194345))) (node (node (lf 99516071190675) (lf 89620398538776) (lf 882806693175001126) (lf 99516071190675)) (node (lf 134702322573477) (lf 117658213859356) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843353) (lf 122609640030271) (lf 1843353) (lf 1843353)) (node (lf 16712130745) (lf 1099005860212703327) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698111123) (lf 119859854393388) (lf 107764488208452) (lf 14698111123)) (node (lf 1548349) (lf 16643981352) (lf 1548349) (lf 1548349)) (node (lf 53332555735073) (lf 1004392886789505044) (lf 53332555735073) (lf 53332555735073)) (node (lf 8657969249) (lf 1098979473275912200) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1543577607) (lf 3375425) (lf 1044946171204288524) (lf 1543577607)) (node (lf 1400995) (lf 837748699420753936) (lf 1400995) (lf 1400995)) (node (lf 120410416455883) (lf 113261777895476) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621465828) (lf 882810541734133802) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9731956871) (lf 3178857) (lf 828755800930730020) (lf 9731956871)) (node (lf 11745419407) (lf 927825094444171288) (lf 11745419407) (lf 11745419407)) (node (lf 16309215443) (lf 136353133035596) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 1004413780731969604) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 107212585271320) (lf 8560199068592405823526) (lf 1237015)) (node (lf 9002857885867424645268) (lf 981870488995971100) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 138003542139083) (lf 1004410478170505224) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255266907) (lf 6051198663690790535176) (lf 8255266907) (lf 8255266907))) (node (node (lf 85837127663781805736280084) (lf 981884785264377910) (lf 7305793462074738245692) (lf 85837127663781805736280084)) (node (lf 68723839311901) (lf 819750793317302316) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 81370236452884) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 990866690986868744) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3260743) (lf 828755799856988180) (lf 7305658333200028598407)) (node (lf 30239724216359) (lf 117657408552976) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458688525) (lf 112162400469046) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250187) (lf 1004410480989077554) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035389081661512728588) (lf 3375481) (lf 101166076264484) (lf 10035389081661512728588)) (node (lf 92487031319406406267060242) (lf 1008892084880736284) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1810629) (lf 131956428636256) (lf 1810629) (lf 1810629)) (node (lf 136905641320629) (lf 1004423676470984774) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429905047) (lf 981874339434151964) (lf 7305757423382114566186) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 8321859624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605901) (lf 105014500835340) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050675216444) (lf 7453223270889304653832) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 270359) (lf 113260637044800) (lf 909834882237677636) (lf 270359)) (node (lf 1564859) (lf 963870381587218476) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 122607895871524) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 747687700647411724) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 1044928579017981964) (lf 1204359)) (node (lf 1564823) (lf 1335420) (lf 1564823) (lf 1564823)) (node (lf 11953940561512599404548) (lf 16107044908) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986815079) (lf 860280998456541222) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033271307) (lf 3293523) (lf 1098979474081218580) (lf 5033271307)) (node (lf 1400875) (lf 1008889885857480728) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 8265060181606887161914) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194287) (lf 12348809296) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161436819) (lf 107214597963811) (lf 8560235096289913225252) (lf 14161436819)) (node (lf 33538661720085) (lf 7600896313666168111132) (lf 33538661720085) (lf 33538661720085)) (node (lf 16577650887) (lf 1008923972597448790) (lf 16577650887) (lf 16577650887)) (node (lf 16577781943) (lf 134148203995216) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393353) (lf 131952334995496) (lf 9002920932959310135346) (lf 12416393353)) (node (lf 103916399583387) (lf 113254932676648) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008927827197264028) (lf 115461539381260) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2023615) (lf 801715505831755784) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483200005) (lf 3227955) (lf 909830483788398604) (lf 2483200005)) (node (lf 10805813401) (lf 123156242071648) (lf 10805813401) (lf 10805813401)) (node (lf 1035941177349128326) (lf 95665833639982) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 1004418176765280294) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 3375457) (lf 8560235087493820203028) (lf 81000833945388945089052676)) (node (lf 33538124849165) (lf 963853888912883736) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716473473078771788) (lf 113258019799104) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2105585) (lf 1004418178241675324) (lf 2105585) (lf 2105585))) (node (node (lf 12147925139) (lf 837759151089598488) (lf 1044936279760633894) (lf 12147925139)) (node (lf 101716973625493) (lf 136349911810076) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 134153237332063) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 747672307484426248) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8043618171440365453450) (lf 11678277678) (lf 945864785747656774) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 1008918473160097832) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095471648) (lf 1004396185324437524) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018081) (lf 846751502105542664) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 1044956066809085964) (lf 4764852231)) (node (lf 55528357437477) (lf 1008885487810969616) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410416439435) (lf 136351522422836) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355549880550) (lf 1004413778987139114) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 13892706443) (lf 3342697) (lf 8117333094534983532580) (lf 13892706443)) (node (lf 16174669969) (lf 8265123213309972791320) (lf 16174669969) (lf 16174669969)) (node (lf 133605361377491) (lf 123159127523406) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 945863680263340100) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838675991) (lf 107212853051420) (lf 828760199379959850) (lf 5838675991)) (node (lf 11437512784544503480342) (lf 95660598984744) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 120410684874907) (lf 1004418174752014344) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 828743704423596040) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386186389) (lf 107214598537270) (lf 8560172059089269456956) (lf 103914386186389)) (node (lf 68723570745373) (lf 1008901980485435436) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 1004423673115541524) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 8560280116893024223240) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271621) (lf 3195211) (lf 8560054943508725055508) (lf 13745036271621)) (node (lf 56628540203047) (lf 136349106503696) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458639373) (lf 131953610063926) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175112397) (lf 1004418177570586674) (lf 16175112397) (lf 16175112397))) (node (node (lf 87970662170760) (lf 3506553) (lf 7231970443788607258660) (lf 87970662170760)) (node (lf 102816485367955) (lf 85766202294300) (lf 102816485367955) (lf 102816485367955)) (node (lf 1613973) (lf 16107143280) (lf 1613973) (lf 1613973)) (node (lf 16712114357) (lf 111063492853834) (lf 16712114357) (lf 16712114357))) (node (node (lf 18143619751945) (lf 1080953531236483100) (lf 8560136020396645777450) (lf 18143619751945)) (node (lf 136901614297241) (lf 95661806960680) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555702301) (lf 105015306240012) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007735) (lf 9002749773083725561864) (lf 1007735) (lf 1007735))) (node (node (lf 221199) (lf 10939760704) (lf 1044942872669454404) (lf 221199)) (node (lf 1441222253865320508) (lf 918836583665713196) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 7047258181) (lf 882795693293994020) (lf 7047258181) (lf 7047258181)) (node (lf 3473689) (lf 909817289648668684) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p36002 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49da958c66925614a2e20a928aa5271b7c949525b8812496a04cc253013149b6205926c809b1044026411387ee044a135c04b04d50b761fd82dc84db094c13644a98b6212a2157c257055d0ace12b82b28563095c15844278822109a2b2c5ad0ac911a620a846888c710542314461882a1182251c5b1094512862d884a0894f16c4253437387f20dca1bbc3f906ed0de61fc8378876b0fdc1da43af87ee0eba1d6c3f707590a4612a8290851b0954146429384aa0a4a15ac25705690c1e12c83068617096418544e1882e1382145c2550515110620984408a4f16bc293437187f20dc21bac3f906e90c3e12c830e86130964184430d84b20c3215bc257056d110e2098442887f104c21f443b882610ea21ec4130879119620a846488cf105423352238d3a488a2b6c5ad0ad915a62d685688acf16b42b3456b8b5a15aa90cc4152431171e2d585c6a5ff104c97f52bd84ae4af21a5c61706954abe12992ae83e709640f9525d87f2497298cc183262f230c3fec8fd0ff9075611680b7243a07fc0ea428f8c760a3a406c80d04114c560208420a6274aa4210531182124b6a987c5e90e05209647e8824a61b211c454c8c91151211647e8844a61723cc377427185160a3400985dd04e14c26377842111e721b44795307820e4b6a982c2d3014e0aca981c7f511e54c0631c86310e954bfe03a863b0885038607080dd005910862048420a5fb006c2f1826ea5f717ac0119284a5f3168c3dd85bca5ef177413752f584a618c491b801305214bce0dd80d5044d4bc6304865c9013218c40452d9847a4b62977c245034117062d185c0a5db18c432e52eb8d361a642fc52e987f205ac1b852e7918623ee47e88faa5cb3f147a981cd1ed54b869708f699ed207440e98f3a9ed33da40e68f50a5c718c432c52e19ec23d1c0e78fc2a5bf0b4415852a78c324a9a96ec83d10c94b6e2048041025e4aa421052d98b461eec2de927b243d4b5e20a867b0bf10ec61fb83b0a5ab082c10a81a09eb33e147ac81cd1e7d4b4e109822103414b4600d8023011d4b3e96592cd80d20a42965c6390c6a1e92179c25105e54b2611f81a0a58f185413752c591ba1f7645e87dca58701140ca809487670fdc1d952c1836207ba95ec67b015e0ad2139c2530c2e0cdc13952b7a56e4af295fc5ff0c991a9e35386a30bf14af6127809d05514aee5398b33016e305295cc5ff084147e623e847b08e247e295bc8270fc14ad60258154a5670fdc36886d507694ac612780a5055121b645e886ca55f186402782708feb22f43fa52ad8c221c0a955c40908fe073c92d9271255321bc3fbc8550fed4a9e027826ea54b179c2f48764a547177c2f08764a44b18ec91252998f321e543c9828706f2087416e44038f5a0fbc11e83d5080510063d784008697094c1a59298a54320f43f84745882616c42d784428e6b1cd43a287a4a53f0b7405480e508c94a7605282a6907b240c41e529b84a60cfc94cc04b04e14a5e122929581b603fa949c11f09c10d761f9835c883f00dc20f80830fb31f64433527787de49da948c037083d4a3e209806f01ca110a147c25500ea0b641475281882616c49408e3aa51b0d84912528b836606bc231528990ae20ce4898832a50f084411180fe900b242c402528584aa0a3a912c25524494a0e0d3854e894b16c407284a4a50301d4221527f8cde1a1293ec5a3047a49dc2df927b90be231e46488c6a4f30fcc93bc23d080949d61fb87610d321e92939c5ad07ee1d8c3d2404d809a109a0f9c6df023e0c2a0f8c1f1041607ca938c31d020e04c2937c60104c949b63148063086549ae90b9269810a499e40b87d9920a1f62932c17b010d498e14d9216a4c31f1c432441b8812106a92fc24b06420ae413344238812108a3e7c7cf11e21bc292ec72102ee0dd243ec87d12062192131c03d049e0aec3038262a4b7180c0208422a4b31aec35b87a4a4af042409852558c0a0c941335253846208242de880b122622fa928c40f0d8a0424269524f8262493640d87f391c21fca925c15f0e0e061c39692499002232447f47439086244c47b40998c1e09b204bc0990026025a399c7330e861e92923c4150cf602bc232523da47a42ac1a09090a47b0d1c19c909e82271d841d74111822604441134821a47a2082252c6a9094949162d886a90951490e0b5837b034149062d884a490f322f443c523f920621f2438c61724651f1e3e38870800f001c0008623050148f648188d6904f240c413523b90e621fa91cc16d044d22763e7889c91b3188421847c98f922362439c7c910e509ae129833f04d548de307826e910b094c13547d38fa6221291ac19702a909be129826e907f240c4104829907e23d4414523384a609ca918c6230c9948be46287ed91ce1fb2916c24103d51a2e0b8817500591a1e34585df0d0d48ae0b9816f005948a60b481670059489e06580f8a44b01d414852238b5a115c2524205840a07fc3aa83970eea48864258913120d487e1f78402a43b02dc07a521b841a08540f75219835e06cc23352178496098a90ac7910f1206c41d85213a426485418b832121c5485687e83132321484e8779189063646ca908ccd3097a29ca907ccf7097229f2906c4b7095a337a20ec40908393f8e906920f006200d47f1520fa41a3d5c01d8f3aa41b00cc01c803f1e79) (ReplayFast.packedGroup 6 0x338a330c4ab097229d232fc65f0bba198207bd3b3245e03da0a4c1650e1e0824423835c827304e40a4802c81f308ec99f80f8a837506c0db8306a83f0164141541b83e6506c184541d8cf20ad2a0dc6dd0ad150660228090a82f06b409e81eaa82b045418354138b7a4c9c3b9484990921e1aa08c4e10a1508161508204a81f13543c98568a81b105c20a8566a8171b5495654098b3a08549b254078e1e0d72a02c4572801222e407888aa80706dc11354018f121e342b593ff842e49029fec80903b14e1e0d28755270e07629fdc7fd10154fe610b856aa7ef03049fac7e910dd4fce3e48866a7e315cc97c53ef84864eb29e3c3f7278d4fb602292b900594fae2c092d8a7d31ff442d8404a7cf19ec92053e58c6e11029f1c22f2772217c463858125f14f862ac8226a7bf20140ec53c1847a4f029eec1bd0761479630b826c9fb311d48f24f879fb23de414b8f86a7b7120c25253b7a45e4eda9bac2430f824dd29ecc8550a9d4f5e121859b27594f5690f81d9100e217a9e9d39708414ebe0d293aea7a306b40d7802ca75f0f2c9d753cf82ba061a9e6c22706d60b729d1c7af07aa4e8a9e0c7bb27814f2e38c87a4a7931a5c24b53c78eba0ec436cc6d90f494f1634b82cca787012c91953c1a6aa100a9dfc64d277b1f2440b53bb8f8a205413353b987ae10029dbc0cb01ed4ed602581a0a76716043d685bea76306949d7c755072d4eb63e085c6a75719c415852398b5e48e29d4c7af274f487c3ba93a591e221629d1c23901764d429d0c2a1072d4e7e46988a50a314d1e11e9346a73b170498b8186a737053c0f5539984ca4e5e40f886ea72b08740d053938eb2111c2a75391a43e20040c3538f8ec615b29c6c70f02ca14629c5c16b06e94d4690f935101ed4e2647586b2a70f1dd4404c809121d4e160d58759072d4e0e2be92d8a70305ac1bb537f8c624df60349284a6f7067c04b5379a6a2487a9bbc15f030d4dd62cc85c6a6e706cc2b553718c7611029b7c1eb26db085c07f536b834e15ec9b4c7530a9d4d9e42a890ca6cb08fc0a281eaa6c7115c2525337a66e1aca102c7550eea0814483883305994d86121859b0b8d4d7e123935d8b2e171a9adc1bd0ec615aa94fc753253d4d6648688c70b794d5e9a6935590be231c2e053538f72487a9a8c7ef10bd4d3e90f82c5105e21729a6c7bb243d4d2e25282e4a693011c91953478f76487c93d85bea68b036c91148e58c16197235ac8e50d6923ae43088eaa6871f144325341848e171a98dc04726354cfe3f688c50b814cf609181eaa66f4cdc2e047eb858a20b43f548019002217a99dc7550ee94ce62cc81eaa66f231c47453358d2e0b3a999c63125994cc644e886a8f9b23843e6532f8ea61532996c475221d4cae43387c90c924ca635582e6922323c4488532791e22302992d22f01f14c8e42f88c725f14c863a98774a63f21b4408531d80964c6e3079232a5e7185413652df8faa22fa967c0a7015e490295cc06500ce089a955c7ad253f16f446088f10ee94a7610488d4a5231a7425352838c064c22940c60925c549f606680f8a4f3011c44252718f5a49be2c085bca4bf047c36f830ca4a7168c929525584aa4b3a20fc409083d489e20a929ea43b0fbc93e491b845a487248cc5ad25e5245e01b92b8922b095496f440187de1002489c5af2501242e20492909213010495549058cd24a72481c5a52505236620588d891fb00fc92a48f58c0a497a473c24b24dd23263dd9278917b0104938426184960982202c3ef08090b361fa82cc8553093c15442ab849e0aaa153c24f054d22ce11c92268b7f168c2df442d881610b2219c40b08650d7e1f9835e850709341414281849a0a02167c3f5059d0b2e1fa82ca88a71034229435b87e60d6a1c9c3f107250996125826484cf092c13342f784a20bda17ac25105e90bc612882f087ff0fbc1ff43fd87de0ff2431c0410839134620784d0885f102c2174431881610c2266c40f0999133e20784ce8a9f16942a744978b52125a407c863101d2186431886090a7218c429484990c62122401c863100508264648208900f232440348899192222242ac8c911651fbe46487ee90032324400401190aa004240fc855103d1fa642a87e88fbf21543ef47d1917a1f4244ac8bd11291f9e45e87e6913f22f444f48e591ce2392443c8e7110d20e64738838905f239c41748a591fa2292478c90b121122be48588ae909b242c426482d921620b2468c91311a11f5648987d4915b244c45648a39226228a425c9131095210e489884291c3238447848bb91c222ea45cc8f51171224647a8890910323d444047e391ea1f8a447c905111d233648188cc8f8b240c3e248979206225a3c3c91b0f0d244648a878691ab24643c348d3922e1e1a468c9110f0d176e46885da919f233c2ed48cd919a176a409c8d50bb5204646985da84132044104480f90260822405c80f04111f56405820880231f5400847d18fa200423e6c7cd00211f2e3e580108f8b1f14008439587e20e521cbc3f1072d15362d2854c8a27169c28945178b4e145a28ac5a70a2914662d38518893316a424c4451881a114222ac40d08a9113e206844e89a7103c26945bd8b4616f22dcc5a30b7116ee2d185baa60b095c98252f9847a4be2966c25525994b5e12b92d6a51b18ec94652778f76)) (q (ReplayFast.packedGroup 6 0x30fc14b947d1b55537e90f8dc1a9a61caa409c8131b820c9474354dd87ee0cf41f253d58c0a1b1c13282f3107a205261fc03f0c0a30fc1324d7ba7721f5442b4c75845e4f5261fc3f7103a1fd4a55813090270c6c18c8de485df043c36684d2856f37ac46a427f872235ec083840907f20fec1e583bd18ea30fc1778503049a0fdc1fd827f04fa204c3e2866301360adaa6dc2b9292a35eaa6cc00d05e9535e3378688a9ab0efc5f254d390c2240202ec7b50809004612680a100ba0042a4fc54109a53b2e7658d711b06520e19494829d973b2c3038d8a9d973b2ca4f8daaa9a31784a67c5ef0d113b2e28183f707f20a5c6c580431d96505418894ce9d9735b46c58ecb0086140c14b94cfa7a6239a765c3f707f20c44192831f06121b541f28ecaa99b150422a54c58c42016c3258085096a10c2a5ac05b2989140e2819473250e52d2a65c085258a192aa64cd8b0576395aa63c0a50cd2122c22954c5891610c2a61c6210c9548ee91d8452a9830fec1714e3d9c7a0992933c53d0d8a1c943774ed3813a027c72b92671da552fe01b84210fb20212a5ec4e30ad521e643c8810a5ef0fe41fd828b00260fe41fd92f7051952ee2f38688a973004c13754b7a96e18042ff8dfca96f3b9c3038e14a96b0fec17054b388da3332453c1d10261221e44388a6a95b057ca1b9249a492060a3c8c7910f3e529e37f874aa94b016c04354a182f60e1a9dfc043277d51de1fc9476a937010ca4cd3d304c9524e1fb83f91dda524c73a5497813a0302a3cc39117f94efe9e99216a4cf0fdc1fd867b015e0ada926c8a911a9392600984269c8319a42294e398c024efc4734e2fa4ce485a6f5c5a901a608226dcc107063249326bbc7d1103919863308cdf095e29ea282c63b00ea0a4a281c5031b72141427f8e2e8a0b14147208e4908f238e2282d49b1bd651e418894a70a0a38bc303804304ce207443684230a0a38bc71c847b1aed141628185051b713926a53949b1bd651e41888e458c0e010c1338e3d903a21b42114e2b8c4210b2713c51b1c4701ac2204e1f814a19a422a45039c7a391440a883d10362384a3c8311293637ac01f881d0fea04c409785031c46387c7244e23a93208bca3c831129421bc437783d70f5e38ac90f8e2710b60c9c4228e2328860bca70fce1f09f23902281d49b1bd6387c72086070c0a38bc2818e489c8b529ca4d8deb049623f47228e489c3f526c6f5824b295a3924a4b8e1f11f9525ea4d8deb1c7a00fca3c8311294a2072722d49b1bd600fca4b86011c8a389ca58c73f295f1af432f5497a93637aca3c831104ce525c715833d1c4d52b6a4d8deb007e51e418884fd1c5e181ca56881d1c3e099aa56d49b1bd638f401f9479062252963fa94a4a93352b4720949b1bd6527c722860128f20c44a539499007e099c40e87f51c7a5296a528130a95b526c6f5949f1c8a1804a3c8311294e526401f8267103a21b427b84211c5d52ae0e083e8a953073409854999b7251e4713832b1c460ceca4c8e2aa94f526c6f58e1fa92a387c15d8d76a94b07041fb81d107d238aaa50c6c72942388a71ec109020e38f471183f707f2047e08f86df061d528e0248426a9430fdc1fc86c30d8a0c3c08f8e3ca93f0feca3e5499a92e0fdca4c8bfaa92f526c6f582b9292d526ea4d8e26a93b0054137549ba8f20ce41a08329067e38ac7248e231b7235dca4d92a71c5d526e0e686c7020e51e418888bd0fe220f417a94998722525e70f949587ee0fec9d554938daa0c22a48c09d018920663f18818a91f0fdc1f2524d825e493447343878e4a0e1aa46c6212917016c2195489807e2ae6097924d04c92ade31092be956b2adc55a85731571521e13386ef290b238440d548387ee0fe418483070bc2520600b9232a8ef51dc1c2547f8d8e1bbaa3ec6bd05c54c369868518a8f351e41fc8e2728f714e41c1547987f20e1471354778f220fe43cf874b032e0e0aa3ac04710e151ce1fc83fb28e301a4145546f87e21d5446848439086215aa36c7b926a308e49a8546ba8d651b466f84b514f551b625e84b114e951ae53e8ce1096633daa34c04308364e5c90b46d98dba1b62a33d099239e0c9487b54658f824d029e4c0d32791176e44e85daa8c71c1c0af8518a8c309040f7545f80b200dc04387d9083951760de87630ad1504e3d69412a8b7035406b802ca8b306bc0d69457811a022c0164395834a1d541ca54558e3e0de22dfc7ad0ae616faa29c571088e12ac90254518e1e05941af544f87be0a849d8544d82be1c1c28b53878b064e1aa25c6e306a951263038420a70f0f2c9c35447a45600b417d837499c733f42588ce2a88b12c459e544382ba1c241af5441a87e30dc2ba8b0ca87f15cc2c08b06a87b05dc2934a978ae62a5aa1dc237030d50e611b9376a86f1c1c3954bf782ba057c5fb4119823a04641134b578afa15fc2b88b56a58307bc96081af056950d63d9939d846e4e72a19c1b107c207a2a18c235285f0f44200542d8f5e1d4c2bb93a6a8570fdc0d88226a82f163c2e3539b8b3a4e6ca0b802ca7cf0acc35093e6a8531aa407284a6a80f0594a03538587760a849c24335866a4f0aa13c1e302214d361cb9427243d1d6615083bb0eb206ac9a68397284f213442c54258ce20acaa11d2890599508611e934ca67f33e4917ca7f0966) (q (ReplayFast.packedGroup 6 0x54c615e82bb1d92546c70c5499821200e4a89848108d6120c7758f31039e04ac77cc7f315c321ac20e44918a22143c248848f253925464a884fb1bc613e479c84e31e52042427b8eeb00822b84235925b10de1fdc09783251c323aac5678ef907ba545c764533d8b5e16b494984ef1d0a0c746f14ef989f613dc27184f91bc63bac7948f390082496c084949895c316b44a885ab0b3e070427d84f709c613e46f18eeb1e523ce4020860315b3042456bd3130255034606780d10f89254679885ab0b5a2a4c109821b03d614044a84ab58daa1d043814aa98426086c9e181ea92a33cc479c933d1bc654c455a95331b5e4f0c70c831b1d0a254415d8e6d12ab0e641f249519e6225442d589550ae62ab24aac5ad1555254699e8de31e6216ac2d68a931b5e54c455a8f3903822aa42d88ae112a2255456b8ae50ae204f4a9a8e19063600ec742952f1e52132c2a08f0d2a6e0c342f485ef08d2026c00e80af0e8a39b477c82bb292210ac56c55379e6254c455a8f392a6a386418d8e852a6636bc1cc8aaf057639b2a9ad33d1bc609ac75555339e6254c455a933d1bc63ce47558ec9064209ac70c5531a67a378c79885ab0b5a0544549533d84263cc42d585ad1526086c99e4ab58b5616b455a552f8b5e16b4a93552d89fe3baaa95c47f08454c0e98186f095bf05440f54a93952654ac56f858115c154ae2ba857b15c954a65558573155d548e2808de295532aa47555521aa263c329e2c0d32789547ea93850aa9c316bc2d685730b022d3aa4cd2a902552aa65548f1d0b5616c42d78a7719d212cc66d4aa9955208941099423833e03fa56ec0d30d2e508a56dc7e30fb51ad635a840495b31f8c3e54abf8f720ffa554c5af155216bc2d58adb0b5a2b6456e8573157e4ad611e8d7d87aa4e9a35ac6b510b9236e47088da956f0d841c148f59b5e17fc55b8d8911ea35f495a8d6f0082108443787f7103e3604a4c8db509f236a40e88131063e548aa4ccd8906460994a914d818b5e16b40808109020e368c6c086df09c14ad66be8daf11ea2adc6c485ff0426086c27d850109d236a40f78db51b461db43629499084221bc43587df11c254843788321062e35d46c08115256952666be8043278635d26becdaf156e36242ff8d7d008635d4a708d849afb36bc6c2831111ea2adc6c485ff29c252646ba48f5956e36242ff8d852a3e0c44a708d7500860a5c14d8d791a8201a447a8d6f06860cac6da8d810d8e108443588e10de213ec3b68da891eb3624a708d75008654a419683611b6a0a2c16884211afa21bc40f88f4aa53048c6c494e11aea010c18883551b02041c27c84211b5221bc0e887f702615386188833f06820ca46b78db51b020104363810708422194437886b107a1fdca70551faa3e350414d9523a5e635d2a8fd2791aea010c93c8d75052e35e46c2819f156e36242ff85af0b5a547c6b7831f2a461c943a08db526121b143638da31b02549e20b9292aa4736243cb821b07121084437881f1ac60ae41b08d7d076219c448a551f808a4b1c6ba82971af2547603492c2956f17fca8e8ab71b0a545c6ba8297053635e46a0819f2a3e0e0c1c683610e4a1d046c08db506361b1c984551f86220cec19e83271ade36d46c081070d8e108498488650e4a20f41c5835905e5545e30a950f867209b2959c047258d2adea8e85ff2a3e11aca8b951310ca21bc433950f112e207c3e48da9156e13ec39292b2aa3f54742ff842310ca21bc4338897103e1f2455b87252a3e4ace6c292b306220ce4a9152b39ade4acc6da92f31aea54961928264a567084c10d85ad0b624ab427c85ef0da61b546d481eb1b46360417785411b2e11a405792b307d5548e1328d74aa3f547c19d8d84aa3f54742ff842310ce1f2455b872510de1f7ca90838d1b09364ea8f8d92aa4316bc2d8817b032a3504a5280871b260164a8fd2ff1af14f0e30a93c2aa3b010c0208d751ade546e30a9519868a4f0aa8bc46b2a26543c6d484fb084254560208d6eaa2716b42d895118cde1182918c06b08792ade2ff85af0b622adc6c992ff246235e2a87c47308fe365aa86c7ad0ef151163b181bd07654e9e3d78753274d1b2e365875505e94dc603a9370952f511459a4a9395262a5c54a550b820e1b1c18e812f25420bd2a84d3f30c954db6105936caa0f1efc9a0550580c60a02a81c2d12509533604f84772999540604f8109039e11dc2a081310fe248fc44b845529ff175c26954fd871e0f9aa7ac67129e953ee317843ea9d30afca7454f9863a0bd244fc89f108153de268800b086553d61cc82b4a9e70c8c0e69256a9e319c434454ef8ce21a12a76c2d1284953ae2f48290a9d30c7c0e6924f04cd539e3378464a9cb19ec233419d833a064411354e38c42016c21854b58c4252d2a6dc361052136c6311941e9b4b18843264d9f86c20c2a450c8a11aff1fdc0974d6d8e4250f26b1c04304cd30fe01d80351e91204e28183f9052e0a541c1838503261cfc6b1427f9ae23b2c6c580430c0e30fc4098d7f1ada361ca6d8319020e099c40a881d103e20f43fa813103a209fc6d282f509da1b346cf48139026181c0218d7f1ada361ca6d8db1020e099c3638815103a206c41e87f529c3238417a88bd1b570f2c3784c3f9b0635c47658d7f1ada30fca6e8db0987f0c64083850307f6) (ReplayFast.packedGroup 6 0x3b9423a8487160e3c642d585b10c9233342588cd29bc716ac2d78ea71b5f065c29e4d679ac230de4a88ef6969700f427f8ee4866b185419a4b078b5e16c4311862115c3390c97f8ef6920719c434147b78f6e4cda27ac00f0426086c2808ddf1baa07ac23b809f12062b8458384f11b9e17fc01e952b10ca21bc3f480c503a613d46e44b079bbe084c10d81eb1bba15042d585ad186a50fc61b4ae1813e11dc1888ae1112e2c1c6db860100762b6c40e87e710da031421181d31b9e372427883331bba17346e14b0795c2225c19b8dc30b9a139c6ee4ae18622027c23b87e1102a2b6c6db83471b92074c062803d09fa373a56dc6010076099a481c50112062b6c19e8dc695b7084c10d81eb07da240e3088dc9057a0afc6df8db704da19c4308879704360cdc1d8949d056917362a082ee89eb225c91f83eb09ce37742a094cd05de19a46e183991b7d124e3e4864880f7185c1a39232801f124c56d8daf09ea003c6f185070696386415d8e6d2a72184424394f0801f003c56d8eeb1b5e00f42498b071e622d2c2738f2902121734211886510de48fc44b87f70fd2134c03d85d71cda533448145cd8926003c58384e71e5204247988b4b15b63bac6d7803d0b9a2b842694b0789f2124a27ac49309f213d46b3800f0426086c2d681eb160d359e280849289eb124ca918daf0926073c27a48718c0e358a007c493001e13d627c8f30801f2b6c7758daf007a003c23a841d10de1fdc24985af0b5a15047948417252613d43698e851bc6138408381cf002e04c41888870801f124c2d785ad0b623c340078f290da613840128d3b8cde11a2007cf0d001e22d4798400f9b5e54e47368adb1dd600f45a5841d10ca21bc3fb87e900f6378c5a58daf2a7239b404e8adb1dd600f4249800f02f616b42d8866f2a6211a40628015004a07040e9815506923b2203dcb4b1b5e02741278adb1dd600f42048493001e073c0848131292202fc3e28311057601ec70c94751acd2d3667484b119d52b8644e8ae090e30c644388e1896972b6c775846b08e6548256dc4fd0925260e56d8084920754e478648b180c618a421847f38d8a4c0c92b44939e3a124c2358daf08e25482249c4931dd61fcc6d78213043616b427b84e509fe3cc47948de303d6073c4588f0d0a822ce2458c5ad0b62120423085df2945214e2d685b1091615045a547f389263bac6b384f71e6236bc1128213043613fc6f181eb039e3c7407f80f314a1124e249803d1b5d124e79c8603084621ac47088530d8a22c424987f30ddd124e0078f3910a61b14301842310ca225c458810909a2057c09184c92a0210642048d3b0b561c1c285856f09261ba409388b51e1a15244818d0f046e1ecc2de92e70e59240e2b785ab0b4216c42ce8b5b169a260c11b87b30b7a034496f48b58906544a249c56f001e1b14301842310ca225c08484d10e0e057c43588e110de1fdc91f8d3b0b42495c378822b0ea61ea439681a711fe23dc42a820911a2240c05184930cca114a458c8b511614ec602f87c4916b1c94007817b0b5616bc29e48b19bc63ce442986c52a02180c211886b11c221bc3f486ed2a6616b42d885410af63c34a9c866f08d239b46d7809b2a620312429d5011e72180c211886b11c2219441e886f001e34ec2d785a10b5a3ca420b92931d0a54fc008c6c70fee180c204831d117a041c37886ef0456069c36582f505e615ec2a683cb02ba22c445a884510a6203ca2180112761540679c8603084621ac470886f0fee219441e8409001e34ec2d785ad2a023ca420b92931d0a094436384e31e6213a46f1831d117a041c377822b038a0bccaa085810de155062d585af0b4216b42d88d191a2a0594a2680d12a7b229440555339e6213ec6f1552d82be08dc3d693190b79540679c860308461b1443588e1001e05ec2d585af2a0252ec37755018c06108c43288970d8a134c084800f099a057c4359501001e16ac2d68cef046e060c3fe885b286232c2a80c8e10c0605ec2d585af0dda52ee392853ca93301ac3a2533d80b21f124a8c5af0b6248c23e7c7cf10d51f962ee94ba801f36bc00787e509ce3ca23f2c4f90a023cc4a4c8f0d0a82254410d93650b5a378c0e78b38801f003c3f28f309d5711d421147e589f63ce42d785ad1bc600e43f28eab082e4a4c275933d1d0a3bac0838d7f24b53aae79c8de30fca00e4794810909ee3bac92d886f0fee04bc3f9c311064a4bcc70c47e5a9323c342388f1c801f3ce4a4c8f0d013e11dca9695011d56378c0e780c50fca1fa43f387f310de2074095800f2a6554b601c803d2a5a378aa80cf392a023aae4a881971d5554062b794991e1a16bc109821b0b5a378c0f5953d1dd610449538e19057e0c9476495011e524a4c742950b071e0fa2a9ec1cf29323c3423b890924b63a14437952f0fee3ca4084812aaa67526478684770072073c92d813311fa3bac18892af1c315266a4c8f292a7a54cca9fc4e91bc554f62d785ad0b62118c23080252a7717bc27055339b5e16bc2d6841529323ca49498e850b6219bc240848308d23bac7988025121213843698f389aff35fc43754999b5e2544a4c95331bc554e62d685b12a6f02bc33d8468aa6b1b5418655338b5a16c4a89866f090211ac78e84691dd6026c057803d1cda107443787e92a62030407981951acd)))) (q (q (ReplayFast.packedGroup 6 0x7ac6f4840d013e11dc2fe80eb1b9e00f4a95886510de219c41f923f0fbe1fa43e48335039611542ec86650cce112c6e892ff12a236ec6a1805901e20a643e292bf010e0a0c0b087270e52200c0c1444b9bd2377c6e785fd007a54ac432923f08ee027c109821b03d6072c228848b1bb1072e19a85fd007a54ac43588e110ca1f1c2068d270b5e16842d685410a8a377420b92931b86094436381cb0e4e1ca4466866508962354454848f0a26145c0308430891f16ac2d785b11a2615d45a443358b5e16c431186211b764bfc6e841cb8d8e1bb4377876d063637246e395171b6d043659f857519f103ae2728ddd0a82089410985ad1bb2042c6e889511a8603fc075410b8b5a16c42458cdc81a313fc06840eb81e629e2068cb4b09ea003c2748767081217fc01e847f01a203ac7838f110d8a108c43280f9119a092c1288e09066a39ea07cc5af0b62188c3108e3725fe3bca075c47f007a003c2ff840909d216bc2d085b1013e072c69b8f2d0216245c075886510de219c3e3883f247e1f7c3f487c908aa114c078854501f2043477a92ff1c7e188c02c8db10502517c326864b0e121a440ae87291d910436310805b091e043421941cb88fe00f4a66816390fa108a085c00f0bfe13a46af895108463bd4432923f08a6122c78a40d1969613d43b3847f007a003c2ff840909d216ac2d085ad0b62173c0688d371e0e3cb404f86650cce108c432886f10d61fa447088bb0216357c0ca89511dea058c02f8061090e3c542458d031a0a2b442a385b70faa1fe40c3416389d2254477a87c71e0e027c79685d90bae173c3e2843311b204040b1844b0ed5042e274810b01e63c52086c64d010e1c9c394924d2899042e23f80eb007a17fc211886f0fd203c443387c91a6e168405f81d3038e3afca8d8e1105363baca5f87270e52015c94e40eb8bfe015407594bf01f30a6c708826b1d4903462eb8b4b09ea1d9c23f803d001e17fc2d0842310ca21bc44b87e901f234d478880d11ab6132c269800d0016042c08687570d261f4c07881cb01d652fc14d8e0904d63a6a0e5c88b092d03c623f803d039603c405f47d3844a084c079848701fe29ca3abc5ad0b6233ca265cd3508fe00f42ff842310ce1f24432883f0f8e173c2d785a10b621d5c2a184cb29c63bcc97f8e3700b20a646d8828128be1934a5f864b0e121a440ae872901d603c494e44cb9a6a11fc2d084cb0b56121c66944cb8d26150c3ab847f007a17fc211886b11c221bc3f48865112e1f1c2eb85730dda1c9c39488d111aa22fc44487d30932132c2888f0c8fa707e406787d30b81132e44482090b6e125a068c4f501f23c4469a8b4b0ece11fc01e800f0bfe108c43588e110ca225c3e385d90bae173c20485a115a61d5c2a189511de634bc3498f0d0996143c28880d1090e3c742b986ed0e52235410485b71e053c762d58cd29007200c3c34f0d8bae173ca7b47d388fe00f42ba87d29a5f2544779819500f234d42d585a10b6210b4218851100be121c7818d0515a216dc9fd818095a711fc01e85ff084621bc3f48865112e16b42d882ef09a639ec006810115a633ce2438d0295a7065402285ab0b5a3a6c19584871e06055468481c10fa712cc05f40f9969613d43b3847f007a003c2ff842310ca225c41f85d70b9e1e3c2d585af0426086c3ce809f0cd215042e684cd09a6002c08080f91cde3a2419a8e1d0fa635ac02281950a7a1d2c1958e8502aa392c0f7829705060e641ac83068fa7219c3e4886f0fbe11fc01e85ff05363bac32587d3010e1ec4a5640f98bae13d45a5876708fe00f400785ff0846219444b854109a613340b18101001648fc04f84510b9a19a443387c910d622ec470886f0fd2198c2e78d2f0ed62b4c376876d19e63bac6a58d511a9203e41cc801505693bae2ff829b0c9933ce3c7879d0b5a065c3a58cf295a717fc211886f0fbe3bac0bd81971a9a0a6c043476b813e16ac2d68079008a065407c8727090e34245699435030a122c3fc88a30a3103e637686ef0ed60c440aa81c1017e161c25980cd01f134be2eb84f516961d9c23f803d001e17fc2118865112e1504269810d099a058c080923f013e114443588bb11c221bc3f48213043616846978045032a3c3437686ef0ed60c440aa81c103de02fc2c384b3019a08ec2e088bf0faa546c6944f0d832a3bae2d585af297534be27a8b4b0ece11fc01e800f0bfe108c43288970b9a150404f88670f9221ac470886f0fd216ac2d785ad1dd633bc78687251a5e14f2786c5d70b9e1bb4679864d0a7216046d78ac69dd7352c19a8d449b5f020405f4d2f832e37dc19a8e708ecf16ac2d78ed70ece1c946d78e92930716bc2d886230c4223be71992ff1da11f4e0e580f1130602fa3b3cef109d23b84362800f0bfa34bc2d08eeb1cee3c34700824b0ece173c3348e5b0fa623bc3e4864d052e0a6c7198d571d2601a41b082d105151f4e37686ef0eda0c444aa8eb28ecf150436285fd081a533444187d311c2227440886ed099a134c30e861f0c421d9c3b58163273d3c362fe8eeb066a39da775c6c50b9a225c47686ed0dde1db418d8eb32a363802764c5470a8a4a72742c045032639b603480949c3316bc2d88e4b25fe3bf26f1c11506192d2e78484f5001e3cd45a584ff1dca11d42fe842310ce1f246f187251e12) (ReplayFast.packedGroup 6 0x340c06783110c3638d41af82f7269251d42f08e19063a33cc19a80f886bf0c6407c8d4719e50cd671a83610616007ca6d40a18c42188c31f80a1021b034461840a18c42188c0508e191a4e033c188861b064a0c7417b80f9021a004c442410d8e8a536c71a40f98b5e16c469740a18c42188c1af8983006e34cc30f85c90ba2174c2ea85af0b4216c4280833509f2139c2108b071a262194084889709a2134c2a0854301f254e4086817f02fa1464455880f00aa1f1405088b0821b0434311862109ce344c27c8b070ba2349c280833502120d7c4c180370b921084432889709a6150c268886f0fbe1fdc3a08d330c3e16ac2d0812b0aea2e0c3208ae2821b188c31084e71a2613e458385d11a4e140419a810906be260c01b85c90842219444b84d30a86134443787df0fee1d04699861f0b5616840bd812b03822e0c320810c97070224043822d00ae0154a9e851886bf18843118cf30c7e398c30d8b830c42188c1af84fd1c310d7e067862106460c9448982f6819f1884311861b0c7e349c0678983170638d46348d0306be398e27f8ad098d3067c0248e6c86bf1884311835f1c32033c4c18d330c3e18742e485d10b4200cc63482f706b6205440e881b112e1fd44708dab09ca344a6d5c10909a204bc26986ef0de2057c3948753273d31a63108623019e260c2728d130c46188469380cf1306186c5c1891306be38642e488d309ee2c1a5c1c5af0b6210ea489ceb506724aba469c1d10eda1fca1afc0cf09fa260a1adc29b04c9033e73180410c42188c6938d330c3e17242e885d30baa186c2d785a10b620d6c70c842110ca21bc44b87f711a64bfc3a2895100a6340c1af8e252a5e0cb4689810909a6134496d81310f8a069c0af851902fe31a4067953c91a7398c02085c91a4e1884311835b1c321084432883d0c3e174430d8e350ed24b34681835f1cf21b54196830b003e0a421afc0410842219444b883d020e4b6c179817d06be211c27388a91a261464268476986b20d8473c810705e50d6e73180411b560bdc31086231a4e187c30e85c90ba2186c98487290c820d6c71a874512a2244c0298d03297e03cc618435b8082108443588e10de24c2469985af0b4216c497f876911a6211475d8e7906b60ca41b08b829d7701042108865107a041c179944325b51da62d885af25fe16b43a9876917160ce475a4d338b5e16c469992ff1a5536ae2e485d11b55398e31086230b92174431f80eb15a20bdc28080431c3236ae98484210c824e626c9d48504c9356671a8d4780d2536a69bc03f025d34d675a92ff1c5934be73c92ff1c49349e311862119e5344e2d785b11c7e4bfc77a4d058c7e2b4a634c5ab0b6231a427c8575160d340e2d785b11ab24bfc6a34cf38b5e16c474b92ff1c5130c62d785b11b252d2e1b0832b07052d2641f87d695b70a5c14d8d4685ef16bc2d882f690f71f7c43d48f591ea363a569c50115a303446b74a4f833e023a401c6ab0d0d144e0c184559002487a075c0d1089635ba068c5ad0b620344a9c81932a2619bc2408469002a2b440758455258e37c222aca4f0b5a16c43378469003a026c00a9513090211ac45a800f08aa151443787e90a26525c05f82bd03824b1c401451381d24b1c6a28195011d132e23585ab0b6203140e08513187212cc618445588d63804772951b1d660af40e994910fd221bc235800f09961152527d513090211ac45a800f044a084c10d807901fe2b4c3f4886f0a8a38047728edb2a3603cc75981ef057a074c5274ad38b5a16c433784690136544c23588b515a603cc7068f192a363aec15e81d301892b4ea8985ad0b6219bc234809b08d6525c05f82bd03822b4c401cdfb100637da569d51b27860cfc7464ad1a58e36da458ce5d25fe3882445c6c50ddd144e2d585ad0af650fc61a41938076003c30080d12a7216b42d895130cde11ac2408469002a026c00e819305760afc6df8e5b1cc6108c43787e91116070405f80e901e635242898e50911754e472a8e51100716b42d8866f08d2009400a833b2469064e068951308d600ec0078601032621bc2118802832716b406885b10cde11a4012801d01360054a89846b116a00ec00787e9103e03140608adb0a8e0704074831111160fb40e088b102aa064c6b081d31aa122c66ef81d31b91222e0498d4c900716b406885b10cde11a404d9513090222d401d800f0c02373c77288030fce207490b8547052e355ca8e8e32900711ac01d80c50382074c75984f51d251f4e15f832115b51dae08a81548ecf122c45843c3878636aa3abc4230ccf4fd406244938926219a332c62300b20a6414045478c02498a2a2c5ff0845144e0c9808e89eb0cec1f644cb8c0217fc2fe8e0106963bc2075c02f007a4b1c70040d181a213ec075448f8ce20ad222ac4231c02112e02592c685ef188c31081cb9bda4bfc7024161847a1eec991840481d703440078dd5066a027c07584f71b9e17fc01e8475084621943e3883d247e376424584311162114c00580531b76175c33186691b7e0b4448a828b071e0d6417b8dc306c2371a078c19f0a7903ae0688dd101d6373c30984850b5e16c4724843c81d7003c6e885ff0b6216bc97f8dbb01d625446a18059297e03cc6ec40eb852e0a646db92b31a85034600785af0426086c2d085b109ea03446ef8dd51a4e)) (q (ReplayFast.packedGroup 6 0x33c2ff863f01a200e4084842110de1fdc4698df711de3534a3a861f062252a474648ef814217fc31f80d10072108443387c90c9a192c3d8886f0fbe219444b923f0f8e0424371805b29c6531421994bf0d1e50dc06684f911fe3a9c4448519092d234e05085ff0c7e034401c842110ce1f243258769024616ac109821b0b6213e47068e1303d6073c57884b115ed22ae050864d0c961ec409186e30b56084c10d805b294a5314219817f286e23fc27c88c703d6170457b812717191b7e06785ff09ce1b8c0c980a10c7e368c06880390842219443788670f8e1f7c40f87c91d4a1d04455864d0c961ec436f8e110a86357c02d94a508665134a1b88b1914623da36fc63f01a200e436f826491571d0431f80d10bfe139c3b48e110536357c0cf81c91d7e0c7c15f8d628ed3185c393c34104d91b7e188831905ee39fa320c611255a17362f7868287130cb417b41c9867a0e320e2c1c51be60c7c73941c586320c546fd41938c7e064c0688d7883270e24719863f032617fc210886f0fee071471f85cd1c8613e472581c90c820c941918ded1c52545c71646418b5616b492b85d38382167a0e4c0cf071238cc31f81930bfe108443285cd1c86071471f84f91c961b1445a8e3710de1fdc91f883d08d616746bc8e3b29e6027c2458e2d08a619a471083e903920e3c1cc94f91c4917361c48e33038a38fc091856f0a1617342e995131c6d174e2d6854108e633422e6c1c51c7e0e2431f8e33032617fc2108865247e225c43787f70fd211ac0e485ad0b6235e40e781310622184428c8e372a7219bc71084692922005415d92331bd914662a094ff29990e260e28e3f09ee390c0678e3b071238dc256c4812a250e262d685b10916150466e41c5838a139471941c5819e102c31f85ff0326108443588e110de1fdc432883d0b5e16b420b92931c4a094426481c91a56168427184e71c86392c18e86c703890cd60bd94ba839316bc2d68109020e38fca938e248327010402180eb1bd904362568bc481f3185c1af40cf819e17f470c85ff09fa1d12067c0cf1a0618fc08681cb01d600cc2d785b101f2186402781c91c3213dc2728d1319e60e2497f8e43066a064c19c923287133bdc48983358646234a0e4c4fd01f303e468984e701f2344c2d885af07124bfc3a28409019e340c48b886b11c221bc432863f021a072c07580330392138c72140f98e8a033c681863f021a072c07585d3066a03e428c86411c31146627c810d03961d1420480cf1a06245c43280a1066a03e412886cd119a198c2d885af07124bfc43787e90fee225c41e863f01d6174c01985ad1c861da42e6817d1c6e1b7c2348461024e026c618846b1c7603cc05f4335821a072c19a8337021a47940e54335899216c42d7838925fe104c3a28409019e340c48b8867111e21ac470886f0fee219444b863f021a072c07585d30066048c69985ab0b4216b470c81c90a160cd426884d3116205fc0be88ef2612495c39487270382069c6d585190b3e22ac451846b1c76203c45f86ad01de16f426348ef821a072c31f88ef01d522c63a2863f021a072c07585d313050e263a28409019e340c48b886b11c221bc432863f021a072c07585d300660e2470c81c91dee138c689864101f222c44c1d2db11df0c8c6799517032522c671a810d039605ec6798329156d1906204891710ca225c41e831d25b605f436f41c99c321fdc41e87450812174c0918d330b5e16842d6856f0a16105c2649293066a03e4128831d038b22f498492db0de20bcc0e281c900221604aa043899c6a1d1420480cf1a06245c43787f710ca18fc08681cb01d600cc050861709ce344c27c86411dee1da4679834124660054458817b07120d8407c48b1912e16b42d882510d9a17344668ef30cc611a23b4c5d30256073c61846418e8233ca0e5c5af0b62072a086c63f0c8204323a2c5af0b6223ba320c5d30c821d1236fc6cd05e61344a28870f2619174e08481070ba6344c36f80f88e8b033c681829b006a180413288170f922ae40bd80a10b5616bca5d864c8c830c4419283191c3233cc07c86d50e824ab217bc3610709064e2d785b11a69033e61880cf0c7e0344091895103263ad417b85e70bba084c10d868907da16740f540cf92a2033c0c98eb5067a33ca30fc34728e9064e4a882f70bba30c40c9835f1c09064e17b85e90c7e18040c985d30bab00fca7445d38b5e16b4080810909c2344a067c2f70bd6386419a8951019d0cd62d785ad0d8a1b1c689929301f1033e31f810d19e638d40348e190ba63814067883d064a1da414585fd05ee179c05082d11cba0cd46348ed0866b00fc12585ad0b62102446686691de61184618846b0576108c9cb88fc819f38d42fe8865019e00fc6798c690669174e17b85dd06bf011c13742f785ee0d7c07c433588423b4217bd4991c6a01a4110879d05d20bdc1ba829085ef526471a92cd26fa033c17b8e050a86386418e85431c3217f419a4543868251d219ace350d8e1da4420886d18d24c5476842f7819e00fc18c8601058e38d461882d11cba0aec04e8267102a209c41e82a70bae1da2067c63f0219028631f861b0c46188406780a11a06526419a80eb15a20bdc2e980f90636150a2e9c61b0c4618840508d0306bf0d7c67945438a0238621afd4991ab10cd631186210142) (q (ReplayFast.packedGroup 6 0x4d669ac933aaaf723ec47886e92ac955beab7853caaf31eb49ce557789ca149aabac3d7161155ce60e8c1709563052ab8c22b249521263aa8848aadf13546b65249a4921caaab6c7b30b8155ae05c8b00aad305dc1bc4f1d8b6612e478e550d84561ea42c093592a19559e0b2851690f7016ca46887b010955963b8877f0e55558e03584a290930fcc387884928a134ce1208d32aac305749ce555f842a0de2aaec15d06b9556e1e6949c91f323c447c52c580b64b14a615559822205e29fdd3fb0305115611a8127079e11540c2555789aa14f2aaac10909a1554e0bb8376aaa3010c1325505803e0242314c6292a0953fe08d94fe915f22bc42c53fd8b3a4d9240cc03b292e206490b41f7834e4ff499041dd8e92197a0edc39906a506260ed81f503b906160c481f70309553e0fe81d6aa9b21141ae554ba7e6106aaa4c39907d1551e29e84e30a4d55163da9390aa872e7c2588ba4a72308d49c8554180ce149aa9fcb872a7b2a740938aecaa6713640165531837a0ed2a95c0752509548e19e8741071902263ec8088a93f01c4a4f552180b250fa410c6230cca208432548438f6a08d4421551d846a546e90f94d30e59540e374943687d706f40d983eaaa0301cc2908440a9ff0e6c18654fb8ffa211447d835d03060c7439554f98fae0212a7bc7a90dd21caaa79c015003a0252a74c06900ce0de2a66c7b3295308dc2e0549f86ce0a42a4ec23d26ad52664229450a87b0054a1e4843a886210c90f549180663dd2a42c39f056951de0888154a6af1eec9ab52c5a58a021208cc11909c1031e384872c8187031c00180c2a87f00dca1f531fa63e496aa3ac06b29f550fe04287d91215301e04d80c091c723ec4714bfb90da3ca21e2c3c507a20ee460343c597f60f14609543d803a0242a1ac03700b219945a4cb490109505e12081e8a80701049ecc6c725054f56035843e800f188c32588d711ba20fc436800708452f4e5e983d5174d4ee6363810705e94ecea848422a73f2ea41ef8aeaa7330ca41d85397820e2ad29c9c01d056530c63d78c308293169c0a4534980823aaa99bc31b27a936e601f8db8a4ab51cc92a522787f6489a6a3c11b1a8d25261188948960f15d4583435b8c020d6a991c6110d054c5601e8eaa902717fc98a43438686204a986c03929e54c2601e952a9bd70fd46f5530383564e4a138c25304e14b9e303924c86970cfc1a54d2b8e4234aa2a3c0350a8d36c614c8db0987f010c61f439587960e5296fc243282d4a7611793b8a52708c49d949178812245a482c24f120923f612588fca523011c91b5263824603aa927c0db2521391e0c98e46a49b010c211523584b2095c90ec3e51e730fb4798c1b107693ca62ff890a9e3b2eec2598bbe9e1b15442334ef380d64b0a764c60b0e7a4bb275ac62b0c5a1e9272ec6312a0538ee2c98e3a86bb1c241ae458f8b1e4fba71dc4d51c6938de6778a790966337271ac1b30ad138863ad8e209c6701cc21e4e2d842a08340f54e218366137c2ca85689c3318cc21f4dab80de089a6bcc24101ae089a6b1c6230501356628182971d510d2e1a5929b0c1e51da6a3c21b043234d636c830c9a6716c406d82269a5f08d40c14d2b89ce50f24a4c5750b79251e4a389490bf1349e35085f89a27163422b94051a0b171c105820f0ad61e549204d038f764872679c0ad0ab2119a48cc2451232515c2d69402986315dc3a99321285a24340fa93d89707090494a4b07834e2c1a2dfc23b096616fa583c23103b12b8e3d994368fe700fc19287f295733c44a9c8e6e956b1b1c17949838b5616b46778b390b0233d2393c325063a37ca265c109293d0e262588c16838b04240838e7e825718fc56984fd025618442658e010c02139c77081c50212363c1c4861f06220c647498ab51ced1b7e36a87028c3f00fc9278264899713f409587691d250e260e784f91dc9071609581c50c2e13f43938e92838b04ac68281c509fa3804749829b0e82355c0cf81c8838b04ac0e28601007e139c27e8ee11d66363c08494e8838b13f4700412b8dbe17fc0c9863f0c3e132c3a0850115a20104084842110de1fdc0e2833d09f20e241c6817b033e4b6c09591e512260a6c18c8d4a922735d40e78e1287130cf417b41c58c7e132c2808ad1008217fc210886f0fee1b7c08487410832064c1c4891304b6071409884f9130636240e78ec2930753a447a4913821201043b48d751bf60714a5444cb8dbe17fc31f8d8501a200e4084842110de1fdc2658df70c2e23dc74681cd02620c4413648f78c2e0d1c13644cb8c7e361406880390bfe108443787e910ca209c36f81090c3e064c14d94e91a9a3a3403484ca91570b441cc937d0bce0ac2265c63f01a200e4110879d0c2222ac3448ea109963944168891505160e641ba44cb88d60aec04e9497099613e475348ab8496179c3378671250a3a6c72882c70576241230fc5ff0142187c02188ab1b0a10844378867103e1f24131864b1ca21aac469c611120522ae30f80430bfe18fc3a0850115a21084437881f04ca0c4418c88ab11a623bea058d4a91a70c440cf838c9157187c02185ff019e18fc2808ad1084221bc40f82650622219c3e487df10ca1f1c455461f819e17fc31f861f1aea36140758543068201046a0842110ca21bc43387c70fbe1f24455461f8dbe) (ReplayFast.packedGroup 6 0xb8a315c6b70c55596e67b8cf10aea2cf2b2cc5270a79595e8e6913b052e43dab2ac7b30b79060611b8180aca740c48b682bb21ed59468a0829721f9593e23f84792061301689e91d3052e43e2412c017003e025214ec29d104a216a581cc0b180a2c0ab26cbb5176612dc5d5564b8032008404a56498962285a70cc06b1c31591e8849645a08e0aec8bf5643a57a121ab20c52b071558fe86d90dd057a4002b1ed147220a0a5c8f64801830e20041fe563b80d258522c2c58520a722e4434447388e6414aab8c2bb22f538f630380431c79431632395709fff40042368ffe9fef3fdc15e90c4a1b70afc15c9007052e407a80cd0db05720afc80c51ffa28643fc14b91de801b073c098800d017d443e8879151052e47fa5ddd00d1ffa0a5c828410d977612dc08646b3845e1acab0fc24725293e267c4961f05360a548ae46358c6a0a32359c6b32be50e2660f8389183958e66048d03183958de5cd8d03176549a6300805b24d12d260188b4897772efc2588bbaac6b3e9c89a829923612cb65d68bb309622ed2590cb21165958ce12280feac632e6c5b4962f87a62bb2b16c6b326a558ae5b3949d16e158a6ad28acaabe357c466a56278f6e32ca359c8eb0d6539060528e40a1b7436c15e8ffca00f0afc15c90069e830ae47a04f899f123df414b8fdea02b401414a9014ac4b402415d91269ea73d4c79e9623857a3dba7a9cf3f05763e0279fcf3f052e3d4ab10d00505323fdab0fd1210532434a9e9c8710c0e010c9e95617ac2e0e2a96dc1090c064b6ab0ec6032249586e01b93d8ac330d5cb0bc36106a95846b0b8f712c223ed2b0bd61721920a6487d561785360a5489f56158c6a4a12b09c63505b24a12b08c2971f05580e01b9282a86b0a64a1a4fa18d8a1b1c7d04f95852a580a7c0cf95052e3e028a5c6c50de13e168a58fc51ee60a5c7c2514ba296442414c90caa2970a5414d914a90fb21f4229475995922a8c55e8abb15621d64563560f975a12ac5d9560d99ee527465a462b8c56582e304865aac1335b429e55f9abf2334ab03cb7125b22d9a5e7cbcf25b22e9ab02d13b21ee0a547d7515ba39a44ec14c8faea1a30e2c19395689f0f43447c3512f8956338288dd11b05320a6c862511ba1c20a5489750d1a2360a6414d90d0a237446c14a915aac070164934c03524d20992044c90b006e0222b00c0412505455e8ad848b22ad57f6afe8b2518122a561e38c86951f2a5454755ff996a32ac25b8cb2abfb57f41e983bd17f957f65808b1b87762c6aabbd5770a79325e0d381a5192d570e427883927892a3e54795c2980b0ef41e98bfe96470f1c6444b0b980a2c2c1dd8b22abf708f411a8ac8abf3483467b55f7846a08bc54855ef996657bc65a55f58c022062af9c7b9080951a63039468abe312c466646b38f721aca9aad35524ed57be2588cac91c7238c35855ed8f721ac28f3c457094530161e983bd1809206615d88189953083410e80fe96b72d6c23c846f23b12d6e8f3846d23b92a565478235045e2a52590cb5b077e0f5c5904b5b99520ef45ad55eb89b214f29b3c57726cd075e3aa81a503ad15363a981a70af615320ebc1d70ee9338e6718cf8abd311d48e155e7842a08740589228abcb06cc9b253678f5e0efc98193672675578e2598cacabc3534ca7b55df82a207c2aeec1512b2d49be3d4926eab5b56b49d755cf8f6a573aaedd4d3286d576618f90bc965715cc5955189a122462418c90ee8edf23c43b755d78cc229caaeac1432591574e10585c69c5f38bc04355d183de13ec0f45581ab022b22ae7c7a919915696ad28ac8a6b316049ac4c8d8f6a487a596cb2d191a0f2c6644ca5877a3292ae6d1a1062644728c9d10523260c6c8f755cb877e2c6aa5ed4bd0ad921262d38848ab93036c2514cc78f661ed4663551b8f6a546a935c03524d554763da951c951f08f41188237151d571e6308c5b0ae63162647c63308752cbe6658b2f0796323aae2cb310aea331263dc15f02ba31eaae1cac104562cb278ec15f2731297678e8a5d0956296a073c013002a039aae0c11b07360c1aadfc06f087d56f61f4834cab7719d415955b98156089aac4d2292b1200b2adbc32f076956d6264945caa67105ca99557f996655fc65555b38afe4b62ad8c59928c956bea2795ada4424cea631c57d0ae6318aad5c575034e494aad4c41728ba28e2ad3c8a910bd56962588ac4ab4708dc3d994fb079a216ca1054fb82ba1c24a7d55a18ade142aacfc9b3136217e2ac4c13703411b861bd958889bf137c370554f847612cc2e04afd824e0f3c115921f10b6217c3fe88072a9d0ee61dc8afb077a2f8a1dcc3cf07722bf2aa6c7ad024e1604ac9480baa9a202aaced4310dd23702acdc43f1ad949260939248ab3319ac34155978b3a07c2acac25504b20dcaac9c22b0b7a230c46087fd100a553eaa78182a7bb0be49ee55918cd61a12693c6a51a4d060698b818095ff0f7457f558f837a0fa29ccc235273156363719436a733049c1e7851292770ce49cc4939927224ec2fc558b85fa0dd2ac4c2fd271516e63d685b8960f06cc0f545b98afa16e22ddc2310b76230405e8805160d561e05382b2901333642558ce483af20240eb558582be4e42488c9112641560e426880cab032b0c2558ac4aaff12ac65643938eaa0e4aabec3d50801))))) (q (q (q (ReplayFast.packedGroup 6 0x29600180a50c123ba2052c0031dc6023c052847d1b19081e27a8e90814b3b8c2d485a50b4e168c0528edf0d8a133444c889b10e6223c45c8e2b0982161c7678d8d01e6073c6b48d54814b3b8c103844f09de38ac767851b014a3592277cd8d0b4a168c43b88bb0b0e073c2748dcc889f16a42d188e90a363b3c71588751122200c25f42079daa3634243878511d221fc28d88731c563b3a001c08f040e13bc00140a588ae246a001c00308f611e46d340038bf616a42d285a30836219443387c7247e223c71584bf16a611143c28451089e000c04d80a50bae34446c885fb1dde36842ef84e90a3635949ad82b51b7a0c9471e8647250535962d285a719cd34462d485fb0c2a106c43287c71c56177c2d285a71c0636cc6f7851b056a0acc9ad84a51a212d4e30a8b531ae6380a5a9c5fb0c2a35946d68b531b66010c7778da09b67383c45b9331083536b67038d739c363cacb414d658bf6185401e8eef084621bc435881f117635945a9851b090e23a26b2c5a50b46383c79187d30b0e3af475181c1039e13d46ed4b538b4a169c28d88e91236115c673491b8b52169c66d48e98b4e333a277c08f0bf613bc474803d1dde246a474c4ef11d1246e30a84e31c1d23a630a8d7289df023c27785fb00863bbc2718da089df17ec0218eef08f6108c70d968310ca21bc355923f103e1e144748f050d0e16442d285a309de374c47e80b70b2e16745a948e989061a1a3c2c5a90b4a3bea103c08f040e18243c247ef8d8e0c6c17847858bf635943c28f2f08f236cc0798dac8f0b17ec01b8eef09c63c9a103c207011d1ac616382e4840f385c6f38e1b2d06182470b92e710ca21bc40f87f7247e01e41038de10bf6010c77784e91e4d081e3c285a90b4a07ec103877d11fa1ac447487ef01ea246c15d80b3057e22f473584511d8e3a0c1cc92bd1e15385e30486151c2d379e23d8de69ddf108499888b69bcf18246d64db38b52168c2608869083535a67798dcc808f011c04a48b78d8a16942d384cc912701a472e442f8d8a16942d388970999023e0478893085e3bba449c08f09ee36cc23e8f328caf184ca51408f8cae3bbc0478de7116e224cb4a8db2916f22dc6b485a90b465a42715c5a90b4e38aa45bc6571dde012404788b71bcd3cae3558f0f81d20b9a32bc5a30b52023c6f380410cae17ec21188671a7f223c26080e9265212fa32bc08f1bce01042d285a30cae3ccc20e886b1176161c0e78db28caf023c6f396971e5616a42d1865710ca219c91f888f097e1aac69f85a50b42169c2d18f0f19a2334c66785530b861474ac887a49e1f16a42d284831e1e36cc77dc09f08a1195e0478de72d2e3cac0208d3f0b5216942d385a30846172c2e485ff1e6e195c2418f0f1b66113c43f8873111e10b42608efb01e618bc28d8e231ad1195e2d285a10b4e168c6688cd3199e154c2e1852f0a3a496432b56978082107499884cead2b16942d1889d1176133c79584eb1e665a4e0e78586899f16942d38109099d22de2d485a50b46184c2138db3090a12047998f0f039e027c2c38451247e22dab47c7c72919023e047968e9c3716a42d19694811f10bcb498e1b011e35a42d485a325ce219c4479691ad221302047c08f085f11ec6d9408f808a5a4c70d85a90b464b9c43288670f8e223c26080e9032a023c2d485a700a601ac2178efaad2b4b9c43484c0ad0716a42d19682ad275a4c9598d68ad27012c2d485a32d2236cc23d84c1111e219c79492371e6d5a460798db2ad1f13fc77755d78d9a0bca967c031010920ee34e92cf2849202e069883a82070414081810710151986aeb866119a612cc66654e587f21c5c3d2541d815e539232ac0752839194e32a86530bf15a3638a874aa10f1f0434e85c7041e129a834d069064a0c6c843556b817655aa559cab30102299aa0ec63b087d439e1d0941ca0d341a418e90e6a90f1814a43568b95da02045485689972a020455d46d78db61b5c3d256878e321e9436d8526ad0b184c2135683a5ce21a425f568186720262910d221072d59fe5618a7301022eaab3ec4c710d3224443446cf8da21b3c3d255db8f6a576c20241d9845a0f7c05b81d8acf708e41ea921eacf304f40a780e0acef04ec0a680e0a66b034c99a56758e261c442fc56738e0e1cb22a5c69707ea169442d885f10ae22946f588d10a96145ab38d29101fd59be12080fea0a70fe41c58d599ab237d22c4d25b20a61622b36c14d03e159ae31b87a48caf3ad432b566984aa0b72037c06f08794f2611c921e90771a5c9e4883b059d599e0b581a0a6f308e49bc80f4a9a7534c1ff54d5a8da2f9c60483d1184551b6a368c4f07aa3182a36c3cd07b632e24d9c14503d926c64d889b300594e262ee85e70d054d5625a946c97c72f8ca6a8beea69b19dc23048358cda1a0a166c23d26a907e61dd82a10f721a4441a82cd03f207fc9a64835906a20cc4268857072e07d49a9483b911220ea56ecadd284104ce095800e825b1ee49c483fe800b04cc002812caccb1af40ee47358c12179c33687350cb1598e6bb8260acc30efc5744b9395d62ea41e58b92acbf09140a1945903d11fce30287f2ab9f1eccae74cc78f62331aac5c71b2b150d6e01a835a8dc31c6c37055538e42554aa95c63b2a5512462d48490a79b0fec9e6554180d65502b2ec6a90d3a) (ReplayFast.packedGroup 6 0x12b47724783aa72399c04e86050076014c3c1850914474fdc485487d89e23cd43028da90076014c04f887d03260a547218631166e3b9423a8a22966f1834570c6bd0cb521f63e5803b00a6485c40e87dd0f060212278c4f10f9716bc2d8805900b62b82278cda909e2142478484711e311426235951289e336a43e58f092a72399c04e8b371dca13c4792840f0a111f2e6d4840d013e2cdc77285098f961df428447cb8076014c12587cb0fc621f259bc03b00a6181c511c90b10de1fa443ec0c10f0703cc78c405384961e0c5118ee50812010c3038b4f1ac22d4c784887d1b522cdc068809f08ea1df4485934300a601640998e5d1c852d4ea9c887c969f30dc43e8783169e04cc031800f14463b9402195391e123c64236848b0a8a498446c4b4f9b522cde15d8e67147719c443945098a12377a511c4fd0f071e0c43ece67057636a243bc46d10fa4b9a420c46d1c791e0e79a87810c0a54e478488770f061df401f83251b52027c33888411dca4c54432886f107a207c5118265122a390c4398297001d21063388325007e1df4a9c8f09081a1e04302824b044216bc3ce85b1147620541328b371c864bfc48a82d129da3bdc1cc8a23003a210414587d106ea016c6348d60966f0a5c0078ad5acca3a9a51dd5391e12103441e87c514462454721806300b2359a511c38f07320bd474047ef90ca20f43f748e9a62a23cc8a547839bbe19c43c1800f0c121af4342953909fe121a44cc6051b26452a44ac059052a50fa3c1c63f0f0521de76182bf1b5121ce30486bd0d051df608481070ef9064e007829b052e3a9c6b0813303263cd43c1832527a631a4772478381a236a23c0c6c70d8a1df6740952f1e4910063d7840110b655ec42c47018d8a134a37dc61324fd06de0db81208da7180414d8547277a36922d3d52b01ca19522b6c5810462504a101c6fb0dea17e2001c203000622622a8c62f0875127e0dd8d108407168c001887683f735a43b8400390e6127c00181fb09f250120fdc003093e1ce436988730aa21e343c4878b0f0607ec101877d0b4e168c3c08d071446289437184e70a5a38ec2b684ef112a117421a87010bf11e06001849f0e721b4c43985510f1a1e24371878103f61df42d184e709f215b4a2e85691c6a105422e82170c222c8456a8d3f0bf228ec4fd8a3f12f6160c4744ad58b461b4c59085a716a2325468f46d390e6344c24f87c10006162c6c894008aa3127c00186e30daa1b4c2a887bf0a521e0c2d281fb0efa169c68e8cc11a36537c2d285a7076e0f5c1df8b4f242a329a474c773274a32322a8c5510da7000c369849f0f1a1e242b68457166e517471a88e88d031afc34048e98bc234c400186f90b4e168c4748d1f1a0e2d44635858307ba0f9c76048e980061bd437c86e30f0607ec101877d0b4614b427e889507ce2c8475884791d8122565a28ad518ca492468646d196762b240938c5a8adb12842b6924089df2d4c253449f966e23a42a88d65093e135444a449f9aca23a42778217093e503c6aa44ef88ae11746b280031a7e13bc3688da11b4f17943444da1885e000a277cd650b4213542b48215043213bc3d2851f094d364622e86818c221a026b2c8e91ac9363630886889acb168c2d38ce8992b52ac2d385a30b4a34640018ec10b06341c22b84e7112923a64748b3789f2000a474c5291aca4d046898c95166e23a264ac5a714ed2cde2e38243166e02e400181fb0efa169c273945d19da4e1c64a4b378b4e2cda6b9c1bd0ec60ec26b4c90f10c2487a6aac223043a16843d28d55082610d400185a3142218443ad4d558a4e15742504d3f8d4a10d4253442f882a18442174d318f8249fa688c1b7005915b610b849d0ad93416337846696a70874293491b8942128c3ca93f8912b15942b3879527fd21fe0de938e8007246c2d285a319de246c2d485a319be000c43f891b16a6168c68284a10826284444a4d05800621fc5a987950d3a13542b285912b212d4e2d385a319d2246e294891b0b16359248dc5290b4a169c673887f1132500468248998a52246a44ac4a12482146c21a82170ada1d6e3ad875f0bf1224634e924090ff21fc00194d690ff16a42d3887f10e6115c66d487f90e614a42d1845710ef16a466f48739aca14a42a848038c064c223e9c0db094d163e295865c8aa316942d18cee89df1e6c24d8526899b11ec262c03d0845113e168952a885f19bc2fc4207912221d20b1c03d02c61e120f3c6b90f49011e0cf80468007184c00140a5911e21fa047c06b0129000e0478003014a081c30486151dd237fc6c684711daa079c75887d3102a1f1c7158ecf089e3b7c30a8dff0c123ba475887d3085e2052227c5510a3635920f3c6151bfe36342388ed508d6177c2d485a30d0e1aac22781e701760aec2628e59111a02bc786842f1dbd113e35585a90b4a168c40e8895098a02ecab58c1d0b1e306a103c0a50006023c6c682071d6218546ff86091dd234c42ee85a90b4a16842d187d3102a1f1c91f8e2b0f0a3b3c76a8483199a334c6689501093a17149f042078c2a37fc1038d8d0b52168c0f38815103a48fc44a84bf0d561e1434384831da9079e47e81e6840f18546ff86091dd2081c76a84831b1a0aec72c80af29da38c414b8baa840f081c3c28d8c840f16a42d18d3f10fd079e6e681e7040d)) (q (ReplayFast.packedGroup 6 0x3a460d883ac9d1f181c98a4e8381464ec2740c24b0076027c9dd4e758bc617c43444e6b8f5a56aa4efc9df1ada28ba733c59d090d39760a181e89cb3104c20a8e0e948325f452089869caf164c7034bff980e2ffa718c3690521279620a841713ca21fc5064a2bac420a6c80a49db93b635b45154a419c622902721c9651ada25d2718c575147138ae7a38f411e79386e34787b692fb25f42bd8581146525f64be857312f1385e0a8850a89531aa4209841501ca12a2709c413082a1a742544e0f8d3a1282703c1b32819380e07292449bff0be41a14dcb9b962efa0edc1db06ad37f611f942a9bdf08fc5834de7802e00540f081be9bc337841908bfe9bc33784836831720c5378618a832321d9377e24192409bb70f2cad6486990d2130a1f5c3eb07464a926e9cdb306ed37369f18aec9b972bbc9f18bc09b7b0be41c64db38c6e1c847114dad89622eb26d4c3bf2675369e05684689b4318dc38a8e229b27154c3b24d918aba142a6c5c69d1c311f5683487d49ad319ac33687a49acf0574a1d43dd87ba55326b2c607277d2d6e5ad91eb23b611fc8204b2f96e22d9c57393e316ed2c2e5858b2e9ac3188ca844d55807a4fda6a9c09f018134e62578bc49a63036c06a84649a3f1a2433788e49a3b180c2ff91d49a371b1c17a40078bfe001a688d1cd08f640da686c03d1a0f17fc31193b2935326a482342a9872253641544cc18c0e526a443c0db112112d611d956c892f1c1c0af84b50d1e033424b88870a2d329e989800499472da453180811545328639095688fab1f548894c958c1e4a6a646d56b14c531ae33b855708cd19ee057867b056530de2ab934c980f0c6c190832521092ffe5ff8319063e46625ffd0ab0626423a5f8d5b50a2d07de2bd81f6886f1a7421b84a6818b027c0e9847701892f862f485e10cb92f662d793ca97af1b641874bd5817a31d25bfc2d725092df61cd830e96f709040f6480f87e605744074b798f5e069c2bd8c7496a703349aa42fd8e360ddc1bc82fd07192d3e3d5933a966f0a3414585e727250abe15780a72b712c5e0c28ae9846a4fa256ac10f2bad292e808846d201d26a68f4847123d926964d2932d22292696238847b2219268e3cd963b06ed262eaac8226925311ec23a8efe91fb17cc6d348e591ca40ac818846d205d239647291b708e246d2472c47b2bd102fe23d803d08464fd405f487d9a76121a426c84d185a0efc5ff484d87aa0eec6504847846a4e9a3eac25b20d2466c18c90b08f97181c30091ba8f0717fcb0e4659888e30c230cc5e70bbe19621a5c2572cd10d0e38b837485db4f440f4427d809e18642134279852e36e2130c34b1bfa0fe43e5878304f2362c769803b05da372c13e8e7529260c941308be084fb140c1fc83190faa09f45f042ed869637f46c5803b1da61e0c13c87cb0a060fdc1fc94151cea1f5413e8be106363bb4747834316c509f612682ed05d609dc13e89a52cc51f561fc83fb17aa0bac5eb42799b160c441a58dfd07f600ec13c826728fa52da13cc7d51cea09e40838dcb109a1f5473a87cb07223abc19d8e8e84f320541a58dfd00763b4c1fc884713520fec5eb8503049a1f1413c8b62908f1f5473a87cb069637f428183fb05da3a3c4238eaf06760cf46e5827f1dda00fc76988fd102a21f44d18277131521f6281824d07f61f1413e827b16bd211e43e87ca8fab1f546e5832b1d1d1f561fc831104c22d8c1a58dfd0a060fec3ea4261869637f428183fb04c21f5614b82e30d7a3b9a130c3f907ee047c76e840f069637f42818ecb00763b4c084824d07f6098440a87c504fa2d7a3e5c7cb0a060fdc1fd878317b209dc5b247cb87ee0fe45f88783869637f4a4a94c886973a3c3e58e750696372c3ea83391d5e1e0c10882191b1607a40e6884710fb0e44426d4951cad211e28183f707f22ba413b8b168fab0fec1709279250d1f2ea418e8e8f073a3c3c194831ce91e0e3c1850307ee088c10883fb0faa1f2c5be47d58faa3a3c281822304220fec17582e12ce23b9c14c8b7f16f22d7c19c83bb1d5d1f56281822304220fe41fd8b7b0f970a6417096711dcd1e0e9598d528f03188c325477d8e7a23922eac2350472292a0c9c3a91a8d014e0298e1303264acc6b0419380a6384c9538f191b5203cc1098079044a03fc10d80531c262b5493181eb01d600cc3e5877d001e3b9420485d51e52219443787e9032624a452880b50f89175678c847b1b511426025923689e34acc07f44ad849e02743e2442b89162eb20c9c0c1292e027c73395391e11014e6d4803b00a610ac0c984ad1dca13c46b085b128ea3bdc3038ee51b5216b42d88f1908f61754210886f1a7614243f48c06895b16c42788d6100a610ac0c994751dee12b478c85d59e1216c42458c168a1316ac2d880e90d7a51aa215c5091dca10ac2568f0888571424772842b0c0a13f479a442b9b5213c46b085091dca254477b85d509fa10ac79a45d589fe377a215c78100a600ec90b881b11c220743fa8815112e209c04f840b049634e42d585a10b621df419287d10baa522409886f1290e018c030805f1d8608ac0e187d5101a082445f884d108e49bca2193371d020e54a9792b11e4a399c26883990856328a284cda90076014c3039217103a21b498a8f090a12108a278cda909e23cd443e8f090f06) (q (ReplayFast.packedGroup 6 0x235c99a87c7106e52642194029901e251200dc1a909520df420984171ada1d243b78a1b138e178c00d923313ea104c0c3924f05be1dcc01485f105664bec11a802b0046006c20a8417132a282c4d889c1140e446c0af83cd04ba0a841fe89e510be215c6f58833266a0a6488f8549222d1dce11a802b004600a400d8a0b1362057c3b9418793ea08d43fc885b0ffa203c0c3815f1415203e496808113291fe64fa927704010b363dd82cc8ee70f3440044a9943627d43b987f9035221fc37392fb09524b4420984171ada26544a28a0b02be203a43fd2d102ae08747098995128a203e11a880f010224b2407c413082a3eac7d681870ffe1fb4503848b24fa24b23fcc1a90e2e1ef43b987f90d7a1d2a3fcc01b0046025497e81a90e7a0b7c97d961113291dce29c81a88ea315f42ed45c1925a08e424687bb0b821d444628a070fda12a445989c08edf06a429c89448ea3033425993252a9d1d3e35e96108e8714d4509472b87de069c6bd46e78e2e0dda2dec7ad0b791b263a8874f119d1a5637386e5263d1876384872a8beb069c2bc83d317a9176e6d4932725f107d60fa92208b3308d4af9456da00e3fda25ac4b9047612d405d93b6897b12c470d448d925a12cc25e8a071cb2286a203c7b31291100644b88ed22950d7698b965483fb50dc3a1835c835328840d489c7035207f44fa87af080e178c2fa87030802253ca18885b10be1ff4463856d1302123472b8a3d27e228d22b6c02b0822006c20b81c115fa0554ad0448d8822105c2cc850b0a52048c516844982be34ba200c7af08021124a6994f6889317d42f185f10bd6104c20b87070e12251c6b6893c880308d420041fd835207f4203c9f507a20f544d341fd83fa27d215bc1b12ba107f60d485f50bc61c0c29b801b246600ac20a841703fa21fc72b830d07ce0adc90984070ade164496c8ec71449101e2088417032e142a15bc9c927d625820fec5f50bc606a43818411082e07f42b78a41028a142a0fed2d9147a272451982b70dd23af447c94f6835306a429b81fc85931eb4b3d927b2a9d07f65108a1303fa0b2411e89f48593395c3d6802b004600a400d8a0d0ae616f446088f113623b7499041fd92de3b4c0d4814b14260b2420381fd1419101e20884170a16178c2f885910d110b262c082310dc6504c3aa875313c90ade20984170e0e1c244ed41a98352080650985e30be2104420a86890b2e121a0d4c2b7035216043d682310b7a232c430929d13e907f62c087ad04624a7a0d4c945143a08dc15b87ad0ada16cc2d184110826105420b81a90ff21ff445188c3299a16f42b7850b02a21dcc4be887f281a159448d8969042a1e4c4b9946f0a4e1234a31897483530adc2b68413082e06a46b685b30a7906a611b87ad0b46101c2088413082e1a54285856f0b7a230c45f88fb035222b46b3818712ca247c0ab81fd0402057c0ac859d0b2627544e989d90a4e1d4c9b4932f0e0a234422482c90e561cb430e84d10dce176a34ac12302a2060c0ae8964835308dc3d685a30622101c2088417108a06a416489d102ba1c24aae80c72886060c3958251020e17f414c862300b2048c01992570a161fc42b7883f107a23342de8d630ede22fc34a946e85931b24372872a8353211411b83110352060c0ae89d0835308dc3d685a30822105c09180330a1615bc2de88bf11960b2408281310fe220f40d48a0d035627443b7c7092aba346c39541a9880e105420b887f0b2625a448e896503524cf4a2142c9915a15bc0198415082e4cbc506887f0b2625a43b9896528de1cb4aae880f28860b2430e810700aa0a6414081310fea208a15bc957148a08dc3d982b70ade16f4465886112710ade4ab876f148a08dc2b68411082e142c0918151130e4c6415b476f8826105c0af815d13bd0ade3d982370b46104c20a84171292533451c95a9281a15944f8891b034608543c9874d07e228a4293954f096228bc4988a4302be1c1c16f82b7138515b620884150dc615b44ab8a45046e1ecc3b78e751c0e28e447f85bd0ae2121c513476f8ada29143d98957046e1b8c4c3876f0ade16f447fc8c311f623fa3b7c76f13e923fe3d98413082e23fa3b7c7b3046e104c20b876f11ff1cac571870913bd1dbe47f8901118e21844a4921f2b520ef44f8456d8ede13e42b689f527c6257a3b9c413082e1c1c3848e428adb1b8c2b687ad0b66104c20a84170b0225f449a8981281a159411b82150f26149c4ba870713ea3704abe42b78d2e0ada2b6c7ad082a105c2b683df1d9e24d443f8ed48adb105420b856d0e9a1d4c2b28a3512f254344a6476f8dc6178c2f88eb10f5a381c3b785731dbe28d44a6823713ea0f54abe885b10b223ec47895648edf1dbc3b992f913e91dce3d688c1119623c44308773046e55f44fa47739c0e25343a98edd0ee524e693b89f48edf381c3d685f50bc617c42f589390ede26da76fce070ae626da76ec3d513e915b62b69413046e24d276ac9790edf08dc3a985bd0ede2302769c3d713e93b3e1ef83c912d13b2e2098415096257245034b7987ae2de2414c6cd10513b1e2f8846b0bc61a222ccc59913013b0e87e9173057640e2760c7af07fd3af63a987af0ee539d62ce8e7498eb02dc63a4eb18b3a1a22757c21b0f493a9e30395509d471c5c1b94829821e0e4417a88292561) (ReplayFast.packedGroup 6 0x1ebcace47038bd2566a0a4c3f3029116fe14d92688b7b08ac93740c78f6a031a2cdc79306f1153e2f98872872f1cfc38142cf859e4dd44dc42cf83120edc16789ad047a508442f88c7137a26ac2de81a90ae626d2167c9ad071e06241db92d90ade09040c489bd07ca15cc4da8151160d07d606d924083b3096412a815d02be263465089988357508494482ce83130d2c16382e1031215bc0d59465123906ae0d58189116224f4491834b03ea0e5c15081d912390e5e4b3858113d507d64b5858113f5076649e81ab0312233c47e88b11202248c1a587af07fe215c419884b278a4d144f3944f12e106ae0c4856f120224f4491834b04a617942f9825703560a843aa90d911fa1a0c9eb892b28c2068c80b839710e6228c425899d1322215c20141ab91fa0d2c45881890ade0b1c2f285f30d064f5c4f5891f03665184170418991fa248c0fa88b1035627840c48901127a094c0ec81f9a20e0aec82241d98b3607620fac8b1035627840c48901127a17942f9825722fa1a0c47e93d703b316544f589e9047a4e9a0d5c901127a248c1a582530bca17cc12b82a1118a43648be868311fa1214355846b202e45d443988a30c0e45fc311950925cd06264588901127a248c1a5818912d6259c15087550f5e36a40fa93a8831306ac4588901127a248c1a5818913c20a840d2944f10a2213c42588071072241c0ec8b4f124e27f42a789448313248c1a5893d253a215c4198859105a212ca2781f911e2217c40385bf120224f43a786e31162248c1299107101e0aec0c489c48b7f06ac2c888fc8a9f036c91188fc83f306ac458890112460d2c2f285f3278a279c161868311fa4d142df41ab924624f448088b111f20d2c4b5897712ce1d4c1509385035607e4428884f109625fc42a883910ae153c9e28921088a221c4b848f99162240449e8923069623e44fc89e90f5e56ba47cc8b1120224f4491834b0ea6069c47c89e10542513c428884f1096201c42a8839120e07642a78b4f124e11144fe8887128b4f144fb48f9920223e449e490f8ade4d04467c9470b02233a458c8b1127a1ebc12c8257075a082c1d787890e9a06c40d48901128a1dd448788611d8125163d7856f0b8e0ffc42c88f1128a251e4bb857312f525163ba8187119f15ec51848b1919e273448089230696094c2f9825510e6264413b88b12195240649e892304b2095c1ea83df12023a444b5493d9246096412b89ff127a0eec1e989ef1d22261249ec9230696094c2f98257134224f413b89dd119e27bc15090d9052e21cc8bf493d9246094c12a82571273432c89482bb20150d6e6bb835a92431ebc9e4929d1241062612c825303121d3c091944a926b000c75c49318f824d7a440c8811c8124b6272856492570d2c16382e0924b1f4c43e49238bee17942f985ed2b3d247e4f7857313d1246e11f89b291ff15ec47cc22f274d233e12c825504ae0ebc1d687932abd23161a5825504ae0a841e491288b7f259c05b8924869726fc48f88cf069616fc49584b3124516fe46282df132e12c44cf434b919e247c4df85bf12460b7c06c834b131226444cf868d0f2a08f447c898f077658b247cc1a911f2246c4cd83b712b615d49a345bf8b7e247c4c845bf8b7e26fc48f88cf1e560e3c49580cd125a23fc11d9356925b0e3c3dd825504ae1a7c16e8989042e083c1dd934726a215bc05b895b03de07ac0a883e48b7f247c4df85bf076e23e44c745bf937e247c467892b2842217c463898f0352266c2df89a0925723144cb491f937e247416f892b0d7a247c010801904aa094c5278f86925726fc48e82df125626fc462892d119f233c508492d8966281248fc25304aa595a48ec5e50be61a0a475d5ed11d62afa48dc25904ae3cc2467c9bf11fa233c06c834b0f1a4d7a480c9ad13fe0f244f048ff937627f41dd89ec919f26fc47e88cf05cd23e612c8257075a0ebc10b87950695233e12a82570d3e1f0416e820f26b9232e1298255119328ac79f8f3c918b0394354834a918715ec9d348b3836621f2458c2551146402c14b90469147095412b82bb22520a5c8bf487faae2410241bc12701020612407c25904a61fe68f99107063646523bdc0811e891de612c82530eef052c1a941a9837a06a2351c6a305b9050600d82450282516c07f40238c8e008a3b9c24326711dbe0d883e503e11d3e3bc877b0eed1d0e00d965e8d6b146c9b84023847a12c434780228be359cc45894628bd70b4417145e38e5e1ce43d245c1a4c2108a2a4ccfb167615ec67744a9a6e236cc9c0448d80822b5a219c7130c79105e0208ad8882b012404944139f423e943668fdc882341048f581cf214d0806118822f045a29c20d4c25904ae1d8c1da41878b021dd2015c1770e42551a011c7b90d69006e10089f50036008c16640298c061082011cecb0919006e50d8023132a006c4fa81a908262744496924f05be281c4e080d30d2e09dc16788371066211442b94511192282c2978a128047008c4fa80e9035217043a14023835214e403c801b0052286c01185eb0522265497e874e805300a4011801b0bd60a440d484130e92286c4ca894513a20b7c03e89c104ee00ac8aa829b25fa433a015c01b13a2286c16f89c104ee104c9278a07082a061c8ab85ff0055061e2088415229e122c8a8402b84ee06a439286210c92)))) (q (q (ReplayFast.packedGroup 6 0xbac2b785ad0b624abc919801510f9272613a8adb05323512489ce7b1cfa122c73c4513922636da230c603261649321cbc2350a2506ae11e87070405034e069869703550bae4e485ab08c20bac632856f0426086c56f89ce85d70c4423089c90ade277c30889e1139e2aa44f194cf062216ac1cb82eb1905278e3cb821b13a353c41da43978c2208843ce837506f209d41cb813285d716ac6148c9f05d627446f949e1939e16b42d795270b62544418885ab08c227246848c290ade2aa44e88e090a8238424efc461139216ac2d685b12a22273c5df83110b5616b423089c91a1230a42b7825d155238242a08e112a5e13a44e049d787e2034cac193a09393273c4e484610ade084c10d85ad0b6205440f689d7076e527440489dd8ae633424e4c46118aa11842d685b1139227742b988092ab6275a4eec5ad08c233424edcdc70e922b424ecca870ae62a0a4ebccbb0ae632f24eacbc10ae62ef24e9c01d0125274612e8bbe939f11842d585ad139a343c684857b168927364e68b470ae62d0a4e6c5750b02342a4e5c9b318cd272661385731859270e79683251c2127063938de91b6e0c6c6e147278e4e3a2418c8e1c937f17bc2f0868488c3270c2d885ad138211844df49c780b2016c06749c5820e39da4e0c9c1138711bc23b8d9c938319bc4dfcf0308fa365a4dec5fd0c0238724ddc5571b2124e632388ea917f140c76282971bf115b62b68938915b572c59245b98e1e559a255d303095622b445f85b883cf1afc0f349b98cfa19fc2fc46f78dfa1bdc2fc49b7861e0c2c1999444936b0c3c185832728891cfe305873f0dbd26ce6318c650aee31b207bc0b701ed26c67fc9039063640824d6c3252105144e0af851293571934a508086934f0a84ae1944e933302e45bc49978b2a06cc91649958c121a0a4c8c59508b6121a4c7c0731b55263605b93509313252c0f5498792d607aa4c2c3bb2939260696c8ba092ff09d49658631026525f6885831d21c925ee071802c92f30f4c9a349778b5a014c2b98bb09237164c0d9891a92eb54ac252865480030004005812e90f321e421846518212134a327c1a9132105063cd878d0e9504d609a81408b9319442e4864e92e718ccb3549718b3a115c2434203abc250ba00dc01b04051d6e00d875a893f006c24f42ed80360bb24b7c01b2cf125ae00d93d092d3006cb3a4967803659da329c01b0ca5259600d95e692c7006cac449618036349a48cc01b1231257e00d945692bb006ca2c495b8036516a4a9c01b288d04e600d8138929f006c9cd46a780361a9a4a5c01b27d9250600d92ea927f006c9154933803648a2345c01b0d1500b600d802c8bf3006c2fc48cf89065442167c5931bdd06a61a582c705c2008449981a906960b1c16782e2835306241db83e1035225744de89b511fe26b2167c189059e0fa2465c409099a00f49a148c3940a59245084801a13a0a5c832454f84b209541bd92e880430d2c400802112660dec2a788cb04ee24fc0cf88c29197062440089330a9e0cf419d802102f6067c1a5825904a6095446188cb1fc60a8415d90c720c2542c86a48018696094c12a880104ee43242a7894e9003008412c825525d224cc4678801127f06241db834b0542272c4ee83e10352258c4eb88ff1399233e010825904aa4ba44998189069624fc15082bb139627741f081a9119d24fe12a8257224e095c14b854f22e124ce1a582c703120b8c17082cf07d924b62968722921f24b424340218a9e0082467c9cd12c62de44eb480184a6095c86b402186960b1c17182e1059e2004010964b1187095412b825322363e047b7480187da0622010c0210576592c46540218312008419d834b05420b1c17082e3059e094c12a964b1fc61afc654936d1002243c0d488fd118612149a08f89119e261451b8575147d230e12a825904ae0ed43c9837907161c9412981890622548c1a588c3139a09dc86390cd27b24352487c3e90311230e11a825904ae06a41da874d143e06241db890f275120060c483b7127e24cc4a081a9045e254c461894a889308d440040218042094c12a8019012a5842167c02100321124167809492af32841c545f3807a10722f6c5031c8e089a167c2cf04b209542f692e90be5253e12a8257128a0aec893829722e125168048297206d17ce1a5825304aa095c4e782772c4a43222f6c19f0891179635c86bf0bb70864757459b84b209541c2859b12891126224824104a609549b68ca901fe4a1c11285e50a9e584412c82570d7223f435f93d70bda1e4c1da8945028607ac2b78a1f13e628444f187af0bb517b60c485f704b217cc12a87a506f20e140a183e103d616543b245e58a72112612c82530bca09542f684490cba58441c58ca1128756c429e444984824db447e93d713e6250c508927710b61ff42ce852b03d628240918448900f08c4403494d87aa3b024a4c0db1bbd251e1db8de082c711d40b147038f6a3c7226bc4d70e05251691a8188927b0df46ff443781c610da493c11b16f91e0e30387828bab08f42ea46fb89021bea490c0031bad247e0018ed89203000c6ae48f980063c6a462c0031e2d22c60018e9e9147000c6cd484f80063c0241cc0031e25203e0018f1e81c3006c163834b01c100462d28010801b00e400641d78796075a403c7ad26b116ee2b885ba8e9f) (q (ReplayFast.packedGroup 6 0x2b4203dce8d1b9201ec2268dfb192a03aa03dc07b1b9113c618880988997003427d805288c3003427c8052825f141c6db407b801a141c029400d80f604bc09180d1001a3612200c0d11b0909ce185801704e50bae18e930684c714043a5407b89e215bc10d807b09fe084c17581eb0902132c1328dd11baa098c6ec840108c113c62b7821b00f613fc10982eb03d612042658265001a3a5c74d8d851d42073c42944cb80f613940068ea488c315042b7821b00f613fc10981eb044a16ac2d685b110a638dc2788512880301ec27f800d1b8e15bc10d807b09fe084c17581eb090213f41328401039e1fcc77e8f1110a63c82200cdb51b2e1b1430283250802132a131c07b09fe099417585ab0b5a16c46e884811baa37642a0848b0dbe214a095d23f112e146203dc07b0c15032e2848e1c80f701ec280800d05d611ac756860308c20c440658d4d032a011498d8df706364934738886f0ed61fa440f81c11b0a04ac12e809701d2030a095c26314763942065c461062201ec00680cb263a37da065c2eb08d601ec280800d1d5a180c485886b11c221bc3f487df006e1184006807b09d23a942808ead0d8a0bac235856f0b5604ac376877d019607046c2873d12ee2eca39ec25d0102030a095c00d0f1e1c94095805b010a36140798ea088c301ec280800d1d5a13a475286c508c2353401b92830e4a52ba230c501001a3ab42748ea50d8a0bac23585ab0b5e065429e872508c24a446fb407b8c1600342b7807b0a16371ca97800d1d5a39c44848d848dbf160468a460b801a3a4a03dc07b0c16373c01c8d8e8c1700f4a8a41018202010401b8d428203373c0198d5680f7003474982eb08d601ec3d186df114e181c926886f0fee0402095c295025638a2080c73d0c16139c00682210b5616bc3ce853d25da2f840bd83771b8e34dc08081c506660c2a453c00d1bed1b7e03d800d1bee0c4439e860b001a229c18c86df1ce1229e0068dc68f4715bc109821b03da032a03dc2eb08d6239c03d841d10de1fdc3d1833709ce0034175846b1b8e3a340e281d113051e8e00684e70f4622b46e388a71d19239e006831100f61e8c4568dc71d1a0c5473847a38e7a182c00682210f3a1b7c1ba407b85d615bc2d685b100f51e3e132800d1d2d1df62d585ad019605145638ac90ae62b3a3b4d5271de9055602281548b9b17842e6444d938a3b341898e88883718c432d4279992a498a078d53b08d1003600682eb0ade16b42d880f118d2067ca79887c81e303c427f812f8ade084c10d876881e3003413c800f01e215bc09785ff083635ac3be8123089a142ca978d4a8efb09e4097841b01a2350220dc2eb08d609e400785ff0836219c3e480a1001a03c42d585af0efa2b4407581970a7a1c9477589e88efb15bc109821b02461da60f580ca889b0bac235841b10de1fdc45e81c1019504be13c800f001a09d406780f10b5616bc7788d570bfa016c3b48e0124c603ac4f080331cee094418e81070d8e11343f888ed025e0cd4377444d881602842d685b10f8e1f1446688d90136198c22684691dad1da60078769064a03446c74769853600d405085ab0b5e239c71c881d0e4a1f74932853c84f300343a4812b8c624bc2078c2750f461e5c3c7897f0efa04ca006c5ab0b5e0034095874101e104ae09587691a8a37b400682eb08d616ac2d784fd0e8214f4700817b295e003c4e4945e8257003409594b1001d04ae00684fd13de0034095829705d611ac2d585af0e8214f40bd819f04f22794660945f062223ba4f2c5ab0b5e00343a0853d02f627bc095876913ca0cb4a0549ef8c7e2b4c00649ed8ae62bd24f5c041194d279670082791ced229e0e288a69307010477c8130819716ac2d68549130615d406549c586360c8473949c381e6288a40dc90305b91c9e5f58bed0ae62fba379c19f0505187e2d685af1382549c4e18ddc850716ac2d787490a790036b32800c84cb16bc2d8855082931b1436389e51c2104162d785ad1cf6549c783400d8ed2391c00789bd0ade084c10d8727001a35d406881cf024607ac2d585ad16722cec065c57316810036007856f0426086c14b800d1b6a03440e7812303d62bb2006c00f052e00347318325007e36041329489103605ec47084e50b5616bc9338da2801b003c14b80a105d611ac2b785ab0b5e084c10d85a101a2073c01d8123064a07ac30f82650016041c0828815103a206c41f87f50fce23846b18283000a00341fa80cb046605240818b5129c21bca393c00f137a15bc4f482970e4e3bc46c780d1039e048c192850b0c3e54bc4e2472793d2003c4de82eb08d615bc2d785ad249a21bc40f8ea713d636d406881232a3e1c9a4f5c32501a223d24f4c56f1c3a38046ba80d10246242428589e5aa5e37ca4e7c02509c101ee43e801500f522b630b86d529020c2a3b4c769139e498c110879d13c20de4456833913c522b63ce8221139e498c4f0837913c60c443cb821b076215bc10981ed01d6391c00785ab0b5e16b44f2853d033e22b46a8829913cf152457685811771279610d856f0426498c0f680eb0e4a4a9c3cb821b076222b47668e7328063aca456c1d1115a2d024f1d47b070927862b785af0b5a549c19492af0a15273e3a489cf192a0d04953856f0b5e16b42858be109c2005c91b49dfa4b601046bf49cf8c1e) (ReplayFast.packedGroup 6 0x3402989c70bfe093c0bf827109f2138c23584211c3a3844432886f10d60524084923f112e1fdc47096012aaa134c3788131095a1ca40d387531be254e4704809f0f8a176412684530922072a097c12f00f609cc13c821b050652ba152c6bd27110a8e079847b083d0a0e01a807b0e4a1d2400780a1053638e213cc27909e2132c6e7427984e600d4125807b001a014c2d685b1119e13c46c78ed7081a027c27c84e31de23b84302810904f2003c4e3835a84f3003402985b10b5a233c76b840d00f60994768805b1d020aec51d8e5a84e70034029827309ee355a139cd4100f60894109827310de207c7538871057635243388873001e2b6c16880ff05c109ce00680531d1e22d46ad427180f6003402985ab0b5a380427189171c2221bc08487f70ba604c2127c07b001a014c70085ff26223844276952f1c3a03ac6f94221902e1f24a61412f8426088418a81230342003402984f9025d086e00781c585363302075c60305d50266230809901d604be756807b001a014c2d585af09c613ec29e8ea51b8e13dc39286c52c023a4a080c07b1bb23c8478a92db1db503ae04c800d00a613ec9694099813203ac007827900f6003402985a10b5a16c4467951709ee040447a812f081217fc27c84e30436271c48b886510de48fc44b87f7038a34b475b8ecd1d7e11d404f86c5021223a492b87012aaa277cb0087c50f521d4c11581c3264205f438385d9049a243448388d108a6033c24a8208838b01ec0e68131038a0ca4979421b9aa235ac6af8d5b261a4aa420b412f8426086c0f485b10b5a003402988cf001e089447a8eb31aae3b5c0e680ff1db603cc5268a530532122c3a240998e92026419c879704360ca41d8860f0f42089410992c70d7a005430c92e3056a0b7407f82e4819754bc726408790da00a203dc07b06224bca03dc00d00a613ec230807b076e04bc30f82a5010e38746db80cb0e4a1d2400789bd1c1a02840848d29029213c4700881310ca21ac433889711c21f2432884d10dda192428787ab0ea600342d086ad1221032e230861f010e36dc0848e1d00f60c4400680530b5616bc29e84f702f63804301848d016707041f6408788c22704097831101660c9456889db0de613c41398271050605ec04382f71b7502ce006805309ee11846f4803f0c3e042412582a5081e270409782710c0e032c3a486f304e6016c21088650f8a093c6b294bf016636d2127c461025e0c4414a82f71c95032e23082711bd227040978311001e204c432886f10ce1f7c3e483871ad6067c0658297156e391a065c46104e2003c1528de91026219443387c9107e1f1c050803f0c3e0424125840f1382359495f87250196093c723876700c618a455c82a30f890e1e3e382a50c0e11846f4803f0536531412742a5825e0c442d785b1054a100497f826512a2391c0078273014213c41388917010e2194433817b107e1f246d88eeb06b20e1a278c00d09ee014a152c4610c3e103c00680531c3a052470281cb1b6e09944a88109001e35144de8299138e00cc1528865122e113627b8e00854b09343e2809b0142093441f88cd0f8a358c15282c7284a37c2200c4611ba20c9477e427388c235ac1928d4284e3118477883251b9d093e1278dd8810f00d40439448849f118479083251c19032e097831105ed021e3ec808680f71184065807b1c3a3b3418f84cb1bd1032e03d800d00a6032c6fd832509f63722043c03500b20a5404340cb80f60c8419184cb1b6d01ee03d800d00a609c406584ed2a5e3a22065c271025e01ec18880cb1d12150c6a584f1001e04cc12792af1ced093e3ce822104ea0de414c89c7014204bc13c807b1b8600cc18885ff122e21bc43387df0f9226aa065c31101321e5c10d8273076609c41888401255e03ac01c844d001e032c7968e6f1ad63bc42078109049e02744e39343122d1136188927888031e5c10d8273076609c46da80cb8622185c065427384e609c409782790622084c10d81e909e2003c07591e50801105e2ff934888030a7c1888ab91b6a100493c8d6a8803073418889c70072027c7968109081e4abc77885ff08ea245c432886f082e1f143f48daf12b109ce138812f04f20c4475f8dc91d9a103c084873f08023624a9c8eb7013e04bc13c8dc904e23b342a18d5100661b54188800f026602844e38299049a1f44411941f06b209ca200c2711d9a185c188879704360ecc065427189e203ac1918d890b5a16bc09782790802549c27880eb06463afc08486c5081e003c2fe80a1062200e41388e55049e027428388110fa2271c2264507801a014c2d685b10cd2233c75b427189e203ac191831104e24abc759427189e203ac19195391d6e027c01c800f0bfa0c449a48271089b49e46a8427189e2003c4e388650b5a16bc09782790802549c27880eb06463afc084840f06221f141268e4706c20b44138440180f639cc1918dc2825f1184756812f1bee0c9418ac4cb1b8d04be2788311062a04bc1368df6825f11840978eac862b18542308ead1bee04be192840081975204a9a407b862201ec18b8315062604bc6f48e1d0196498a097cad301320034097805280f701ec18e844d08c23b32226c07b063a11342308eac889b01ec09182e9001a014ca8b850680f70ba4006805300f6132c6e3844d0a0f13e44e0444dad02))) (q (ReplayFast.packedGroup 6 0x176610c82f310e5175e33b84688ba715842ed45d187560ad22d8c56308d10a7614e84048b5f29642598bac8b5b29ac2598c788b57578c53741318d7a04c2292ca8119ca12cc67d41318a4a025a095c109039e00e409587f1026116867fc90f9039e41922a2cc5d18ae12c462d45438092025435e85258a72197a28cc5490a2716042b98b388a2306e40da802c8a1f14949f24509815a119a283c16f024113c61e98c5289db256c07f44d3841e4e52268c3f902d6032a265cf39075d13061208132892b04dc0a380e089233f1c07991ee891b091406c80ca88cb2ffc4be906688c72ed452c8bb30fa636b2230c37b2ba9114626a859128b90bd607082dc83ef0b4433d41a580e201b40654107842e4a2c90c86a1094d028e08386c7063a180c92d89df10ca21bc435883d247e1fdc470939705ea390445e947f0de205740d293af04561ea442881f70412028c22841c388f6017e301803d0d8e102c083925b01d60c7420f886510d608ac94181c3107a23849cb82f50de205743aa87a90eea56b447884ad00be2032226c03708f6270a216c0fd0195107e45e92a900510bde02282f6882f014c0b0440f8156032a200c46508c619dc2b443c38c1220d21c3c79b0c6e07d421f400d801a263a1adc00d12e50cd6006898883cf00340f34315801a178a17bc00d28ed0bce0068d6885d700346fe42e5801a262a157c00d0e650676006819c850700341574279801a2f5a139c00d2d0d09c60068d3484cb003436b424f801a1b3a113c00d0e69086e00694e4842700346bc41cb801a3ad20d3c00d0db10526006942682670034a15412f801a252a08cc00d2799044600693c6821b003495c410b801a4b2a082c00d24a90406006927481a3003408840cf801a1e92065c00d044d028600686d70231026625293e680f700344c7843e80c317f437788db0c99014e5ab89cc802300ec01c9064801b132c006400f8b9e114a006c00d0132003c9598db6801b003c00680d10216040423d803d00f6181c265842310de207c43882bb147636fa006c00f001a014c27d8d6e801f003402988b500c2042408580110b620264007947500820404204807b0b5616bc2d684611e2234f477e846d091610744c1886519ba336c66f8a030a223a0c7358ce480c30044006805300c20044065810b019e3cb4a978e890142219443140a1820e040400885b10132003ca3a8efd091601ec3e3883d247e1d9c0508e4b020a0bca067c011019616c404c800f28ea0404006805309da3bd4245812f10ca1f1c91f80a1019e043473f40a18bae1744050412f8022032c431810a821b041c2d88099001e51d477a810100f61f1c41e876705e638fc082c3592665032e080810b001a014c2368061839604bc2768f068023040408580cb00c211b40e580110209032e085860300f616ac2d786c526220cd4b0040618216180c020842110ca48fc3e385b10132003ca3a8101001a014c2d680cf002239e4467810501961d9c03088931c49004608586030082108443588e110de1fdc432883d001e18fc04c807900f616ac2d785ad0d8e03ac0838ab5117a0bd4b0086f107e60f0c11587a90022492c4038d18819f48fc3e385b10132003ca3a8101001a014c2d785ad05d2549c77a88cf020a032c3b38061112638fa065c1010b5e16b40828e411226122c3b440a188a60024218406181963992007c00d00a622d404c821b2566069c080810b0082003c109854510ca1f1c04c824f1a5204040858041001e084c2a28867111e21ac4708865247e1f1c2ff80a1021a01ec06781330916387421881490012002c030805f2c021bc422889830c8e39ac25f41a78202042c020800f04261514433888f10de207c432923f0f8e0284086841900f6003414b8871019e04cc24584310012002c030805f10ee11444c185d7034e23d405b84c309821abc32396011a7a494a10dc00f021a086c7048297026604bc0078e4702160104109854510ca20f420c809900f6391447a82bf05763adc72f86711156245473d838f2771084e085810108f611b40e58d96825f003402985ad0b62233c788410d821a042c020841d020216ac2d8960e821b0434109810d10ca1f1c09781010132003402985ad0b62086c70e8133119e3824127c76712a23812109c099252204bc2308e1c821b0264086929104ca093c0978101001a014c2d685b1119e10ac704410d825e219c3e48265049e042c30188650f8e040400680530b5616b42d8800f01424afca618729043634a44678e09021a122c271859d085a10c45e28bc31c222bc4288821284cb254404c424f825e02649598e048203042c20c8099001a014c2d585af049e14f40ca84f909c605ec080412f825e042a127c4610e4a003402984fb09c63764085807b1e4258043628f14844b09dc405410b89e2042a10dd2b30131084e02f95aa821702644a88ed11db6072c76b848b001a16ac2d8810b19be305c67292b51959072e00688b500a504be03d8cc0813302640068053025e113404c812f1a8a35d40e5800f04ca381402d84cb1b6e10240188d2900f600340298225042616c427c84e31c3a3844301814900520424988960110ca21bc43584ad02fe225c3fb88e11be255542699257229654e40d387530f52382470680ff013e1244079892f0f89072e2658db7083210240188d2900f6) (q (ReplayFast.packedGroup 6 0x331630086c4985b44d461691a6997b094c9778963278532ee13b8842994f0fa41f68c9f85f20ed264ec3771b7a0de264ac2b3015648e4a794c6580863192644c4f728c9320e266847b2cf931b6021862318c9319e32493f309992e866698ba11999319614b86d698c70f549a74c558c022df2628c02b0a7930b601b86c4984f08541b38bd697d70cbc4f44be18dbe06c45274b7d806a2df25ecc93f12660e2a201cbad17022e6c5d9840317711b1614c86c497af0e2c12289da814b11c40524b459cda2d125eac08b12ba2f1628883e8838724240e14bc3aa9619225d0cc4119563364201d3c52512100a5bec29b25892d5e15980ab0d8253ca5a8d0d107192d3e895848b225922563038894814b122c26180a51c81081e3b3848b040d2d1e1f683e9064e27e25a2d4f3127e2702598c27718ed19de33b8764963700844c94a5394a62c6c58c83c916612d0e02d80592289017e484805e965731940b08c50960f2e6ca4e8bb295fb0b34afd93a919f52bd65cd82cd17652bc65788abd196655e465c4af188920b345644ae398b64b646274ae19736112454e4adf8dfe1cd2112c44704492b765c38b9b17662eb45c083cd15b92b6e70a82bb1cd12b665df949d17392b5e1d388528db3003436c80ca95a71c840bb837706523282568cc9d19f6261465c4abf887610f42ee94b895730cbc4fc4ab5851a2ad41454ab7887610f455ac5dd1c912aa613c8352952b58446ac810b05192a1e197833906e92a0e1d585da94d705dc39082f906f1258e122896325dd21364268c89079232f2529c3d31529293e5278cb90792321a527c3d507763272404d57f07aa202467d44f187be13c2523c3cd07b20f6c5984a458cda1a22255ccad197232cc6558c87095632c2521cc7b089129060298548947f2a3c5498abd274e2b3a51ec15d089106ae6678cd918aa32ac66b81ab19a528ee20b8cd2947332ac1668cd2946f069c3294a35915a0dd2519c8ad271528c65378a7f108629aa517c37b07c928b60a2814b07d928a61f495b707d9289e0559484941322b41bc48db849e236a10fc211043e06823d9c3ed14120fa22dec0ab0569061e2de87b3264e061a512c3790f2627a23aacb970eaa2f42396c7b10e59288648883b492c7051c4b145bb995632cc59285bb1961287617c83e8943703544a74a13864e0cec090490d87ee033c1cfc10112190c0e09f802c823f1e7c1fb821f0a4e13a408f84e706a50bee18182fb07c50a0e0c786c1073e0a0a508d42510c6525406a80ca941b1b04a1e4a0b8746156c6f34a09864e0ed2503c68929e219bc0584a05a132472481891c30256472a501c581165527feabb9547090d27f6236905485274c043a5871705250ac633c82b093f7047c28549f98ec654c24fbc2f30ec923be477853c93eb093c9564871803a21c24f9c51f0a7927c6006844293df49749b842b187420ac24f4c3b507d1279622c92408a1f143c24e80ca93c3265c3b249df801a11024edc1a5051527363c9839d06f1272645680ce938f1e4c1ce8374938b0df437b874a938743f4871831d20c927061bb8379137b0c9c1c649ab9736263e5dc8dcd1765262e2c0952c93131a7c163834b07f61ef44b480ce93070dec9c5497f999232f465f9453198925f657c8ba917a256cc5e0497782160a424b9c0cf021622b4148495986d2033a4a8c24907160d9c065494ba1ee43cc24590f48f971f2c71e8fa92376208489b492f8a1657ac0164913a6ce29e2488c66d121b1d742fc490797b21c742fc48f58ae64ad2477c51d0a1523b62ce83e891d3184ca7848e7846e291a255c57d0955236e132850a91a3014c96c48cf87f60d6c94744df8eb6137a0f2c1e50b8a092245ac35b087d22b638f871b0bf122ae33b80ce83030604a5448a781962f640bc48938e621cec06748798dee19b418a48778ce217e2438c02502f121a6291853c829305240f181df0de5218e1cf80ab091d214e39b8747019d214639b872290271b743b24811a5da0df497a480d84261b7a24ac20f043a12540d0450f80e6143a405c2f30d051fce01e86d68fe31a2c71947d9abd659623e8c9690e951f1605e80bb14a11e9605b8b24827704ec4ad47a3a34e46ac23691ac8f430bcc34446cda2e245a48b6916f224e45ac8af91670c46102c031848b0d9a09342ff88788f3b3fac81d904920464e5c96e8028814740fc81186ad01451e5e30a89028f1f18e4718477da2f611c48bc476b84ea140c0d3836d05e617e23b4c29112d624fc0654745970e0f6c5dc473f90d2242a39ec52b26e107b610b820f03d91cd63c987890e951b7e39a86df16491cd61ea83d316811cceb0b838c8e532cf41e98cb48e0358bc9cf4207840e130a379c17901951bbe8d9832521211bb631086d68a87150c8f746df87be32e236cc52108791b5e2ff93b2831b063406546cf8fca4a12362c0590c46532a360c18f0336032a356d03f207a122c8204651834e17e22e0c5c10ecd019603295628c9b4adca4b463f848206c40f5462d842e087409046298dfe0fb230fc75b0bad182e3058a628c330fb4aa483528c2f1d6c2b2460f822e05e2305cc17096630722f1c605007e54922ecc03b1aa5150e19290a682631af409842a587ca2b7c1f441318a8604c407e82a529820432152c60d054a18b457042a58c1a176436082a50cb5) (ReplayFast.packedGroup 6 0x101e5d5960f160d0cce54a830591ca2eaa010c59b1262009c3f7859b060a19f41fc838d067600842f4871f03ce061e1db874d0b760f843b18a8f0666101c6598cb71972061c592440787fa217c46384070a3314649d4440799f6340467a8407168116ee4f083e88043009c3f7859b060a16ec12a8257071a0cec1db8ca926da193c01089c1133a26843c992d90ae61ecc4cb899a8b77009c3f7859b0cfe19f41fc88ad1952270435c936d05be1afc942890d04260fa2182c67f0cfa0fe42dd88ad19520c1451a81e7073a4a941f483e50662265a2ddc25504b216ea182c5f9195228d4ac5830507c9166e01387ef07f2166c12382df28ca1f9457e86bd076e27a44e789bc95fb4a149b681a4939f0e3419382df048e56c44e74a259956336466895f7274d273e654936d142228923f9cb470b3e119c4e7850a8b7732a41b844439076509400e84428b371fbc1fc80270d7a0edc2cd82df0fca1fcc92789bd071a0c9c64f836906ce4a140f3874d05624db41098b47151e28ec2dd957f082e33bca168cfa8b7716ec57e949d0a9128ee51d8caa993f328429e49bd8fca0fe4b089285003a01c49b6942504260fb41f489c7193d1fce16f87ef004e1af4a9587f3137a58423f9c7e505be0fe4a958ca1088210ec0b9883b26da084c51247ef804e1af435587ef08d619f469b9465048e0b7c9eb848501fe4a1c9b6930513b60e2c1f69611147e0dcc18887f29a6f1fbc69b838b004e4db494384850d7e1ae433f867d0a7a13f427f922d07da0fa41a98259073a241c0f34d3787161af401387ef0d7e0b7c1db8c2720a6584454a952b05161e4c92780712a8e00749b6887d04261d8c1f44c2797362ecc54e8b91176e2ee49f192d90ae6568c576856f17622e1c0d98d409787160c57b47ef8fca009c35e83b707160b7c14696110fde2cc64f49464958f091c9b6961f13e127a654e8bab17362ee411a942d0b162ec23f7c6bd004e0e2c3f282df051a58442cd41d9ac2228fc76183731fc60764014886f10ce207c3e485e30fde192a3f9c7f31c7a1fbe31190c88b370edc5d5854f97362ee49c18bb283b341bc3628f5e804f03f407d8027011a07640b584d117aa095412c854f0b364ba20eccb1b03b2009c0468bd50fde0fdc4b2d3fd07d11fbe013808d17aa03ec36041d99636009c32b808d011603f435f86b903b219bc3f286890bc21fbc7118723249e544493983e907ca050c2c989868fdf14b4013428397562cc462041d9910e0b7c013808b0516023407d80fd0d7a1aac07481d912ca1f945ea89e927aa032c016948f04c204dc13f8929033e1fba0ecd4950505009e07e86bf0d720b7c0ec825528e654ac9be924f0bba179c31c810b148a175c01347f38dae1fcc0218ff8947f45c481b82bb21f521c62ff8bc28baf53cc41285d70b6204bc4cb927307d1009e16f81d926fa1774a3986bf0216291412a8069051603ec07e86b9004e34dc0248045090e282c0658c2706d63532199ca3f158d076603c83b703b20ccc438848328ca14f46a5806b012a0114a79833310e2120c24086bf0d72147c28d850b1aa210d443e899708a20fa26a8c67f1372243437c83e49a970ccc438848328ca120435e924f0d7253cc43e853d0e3a229c4dc8e2107d121c66a5808f2c9621c2047c049011d21c61998d4b090a519402486b90d7a139429e80952a821c744384d4b80f20edc0ec8d4a9a9b167427c835307d9352e35f80fd01f60ccc24388871a9601ac2ce83e907ee22d41d186d89a970ccc24386bf0d7a16741f488a7126f4d7c29e48a78cfe1afc35c871d13721c64486471d8e3a18f2438c7191371009e33f867d002a0074012802713d2525451382b11422033c45688a710e21c744dc41d98c9e008449b81d9089134de1fc802d127e34dc0654d49a26e43c414b91ba9a8b26947ff4d4182a248b269ed64f239611ec81a4945928a3fe269bc96b036a0fa24f4c0b112d606e41f447ef819617b474a8e9d040e3a621b9d16720560aec87843338cae0b7ca79942500f21af41db8d37008a34f41ac87e506660e340e483271942388c92794e70fdd0cce69b80451a7a0fe407d80fd0d7e1ae41b9833303ce2704522839d042a0fa4951836f8b2648b2199c3f9034e0dbc19980ca86e753cc69b80451a7a554c16f942506e60dc429e8793042a56c44f44d3d85be53cca12882501fa1afc35c83b7071634f492794e71a6934f63f293d5110e19bc23386890bc2184469e830f124e0fdc28792729a7b0d4c4fc83e49a6f0b7ca7994252c9603f403c86bd076e02540358067249e539c69a835907f22d1417e810d0e420ccc1b881c90fdf14f4ad883e9071e34dc6a187ef221e2eec6a089a48fdf1fbc23d846d1ffe403c14b90568fdf34f43f7905d0576461a69ec9a520011fbe0218d3d0fde51226a1ca9d15c2057c5d74d41857611c48c14d3da04a0aec8b04d37999e335c5618cab11df057caa24333a9fe0e6c198833307d20784ad888ee9a6b0b7c1c58d2d91ca310463b8cd715862eac65d8caa81a709dc0694b9d9b962e72694cbd509a1349e5ea86c09a370fb452288fd12c71ecc4b14d1987ee032a68acd0b1a1e0a648a190712262500c8a64d0fa3be47d48cb94032151342e7e38fb91ec2500c7cd4d09a0e203ac8984cc9a54e3f1c7dc8fa704d60ca47b080eb1f35)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15b4412865729a203ec07e86bf0d7a06241c1830b020e1844217868902261e8a083c8250e961cd4b46879f1b420ebc09081070f450cce3f286bf0d7a00840c4854b0622008416f87e526fa53cc32b94d10d7206243ac842f0dee221c33693d506660c523d1ca4f0f460a0a3acc021104a534407e81510eb1101e5f08b5b05050cce92794e705be509435e802107ee098420383331b2a36644208d708eb30d54a19830e8a970fe428cc71705e62712203c8bf21b658fc426847b1ae1009e5768a9d17722e1c1ee8bb28043009c29c802083b332a497740278d7a009c20381d904aa58444c941d9804e101c0ec867f0cfa00843de86bd0fa21e6431445159f66474c14d90f8804f008429a8b1b0042076420387bd05be1d0439b86b9076e14ac3cc83ed07d213d4547837d07ee49cc429874d0fde009c6598cb914064aaa013c79905be0edc1fe875910b6229428a80270a920ff43dd851318f633b46728cf51902311c387854a8a2b1e641db8887249e1204214850b0992146463d851519d91fbe3cc8a8f076e15bc4a4802719664aac65c402787fa05849d4885717a2345c6428c491066009a3ccc241250e32a49b680ff0426286a3acca9302c24ea457246f3a6da48b2203c1d90cfe19f401087bd0d7a101cb2594f30fa21bfc2ebc3ed07ca09040d883f7021a253a203c6bd0042076416f867f0e6e101c2408485011e1394634852b29e65094b259465110e01e43de83b70d7218f4486861707ca0df46a185d718e632cc55e8cb9195a30f4643827718f61fbcabc45d7abf6290c3ac44078d7a008416f87250d5653cca1284070a06523c13094b7067609fc56d86f30c46319a203c8252c9603ec07e86b900421d0439b81d90cfa1ef4429852b0c9e493c2eb84870b3a101a327cef31c4648c42f4894924465042203c3ed07d20df41d18120860b1844a6e879883bf1d2cb46879f133611020ecc0210a72076430986890cde221c01087bd03be1ae4522821b05be1af41db8305152a14d4203444386164872182c02103b2184c52281df05871ae4943885283b30084182820d04820fb41f4893d048e08a40ef87e50d7a0edc16f828d03b20b0cb08859a85871af492782df076e1aac07484f51fc60b0c5a3859f12c6166a161c3b7053e19eca788ba1080617ec7c3957f07fa216441682c308e211ec8a78fc90d8a47ea0ecc30504820fa435c87e511fa00843de86bd0c9e076438a968d0c2224320ecc64f0d7a077c0108305041a09041f683e9127a1f9416f828d04161aac07484430876221c314866f0e6a1a241da85fb06620762327c021060a09041f683e90fca1ef412382110d72534427a833d0e6e214c17983a10a5610ec3f98886860b193c0ef87e50d7a0b7c94380ff252a2bf406a961129ce0c12327c0210e6e077c35c87e511fa1ef435e82df250e32a49b680ff252a2bf4508807b10a60bcc69889290a56193a4b1c9631475193e010853503be1af416f83b70b36193c7c34929938a27341f2464faafe560411a83fd10ae20cc63d864f1252446c51582bb1349258e7c38f8908fa11e45dd47d5a6da4a1c94a89f08f332914449446f88fa11bc23c904a83bf03ec07e87e50d7a00843de807911fa0edca7988250cae077c3c98799148a19b4308874b0a3a032c0ab9501249e539c4b1812f06c627141f2876315c225944c1825d1a8a1f524c1cc6118b2315c32c8c4e92cb2b0c2248caa92c7032c0ab882500f20edc090852f15e224a6ac084492afd14761d183e903664a8a0efc0210f7a0b7ca7994250cae1ae410d81df03ce140ca4782610a3a0cec13f86f308f60a0a379ce610576382a199c2610a06493ca7383328a3b195c13085030d7a00843de82df29a21f9447e874b085e0d2413f833392520a0a0efc0210e6e00843de82df29e65094a6886b9043603f407d88250f3e1c540908927243a1bfc01087bd05be53cca1294d10d72086c07e80fb104a1e7c38a8121124e48746d0924f29ce195c1a9853509f613a40ef856511ca28ea090c10d0de5009e13b933480430484010802726da1474199879327fa23b61f683e90b770be44c1451d824219fc33e8021048a009c35e86b9250e4db407f929505be035c4ed83330f2614742428a2d245a0fa43ae8b1b0b7617e228ec6bd004e008409083330f260914943936d05be276c07f80d7252a1ae428e85bb8b7618f228ec3330f26091407f80d50d7e4a5435c867f16361d6c48688ed10f90cce16f867d048a03fcac3936d066609641da896486670b7c12280ff2b0e035c06a936d19524ff419941218042009c090851d02d60fe43f282450f260b7c57e89cd145e4e0228ec021024223f4013816b07f209149b680ff05be079c06a80d714220ccc09a92c908c20d9490e433392c60fb2090d4d10fca23f40108245004e1af435c928719524db407f929505be1afc03d80d5051a2844a73851d06661e4c33681210a6e2782090c24501fe4db46548135259248b40288385064e256ca198d930241278601386bd076e0fa4939859f0b3629047c44333a50e033c19987228a3b091407f80d701aa4db465486131382346a199c24501fe4db46548333070a0cec028851d139f284c4ad49c189ee4d924d0ca2b1e9526768c282bb2231266e9b6800c8fdf0a845a7464f8506310499a8ccc8b7714b421e459ba49e) (ReplayFast.packedGroup 6 0x13c62788a4716220f5458a4393a92a2102101c38b056d041e16f82030c26109c00a94250026041c9b68021009a505c2a783f90d7e1af43f28689250a19bc1798809110e0e1c3808bab07262eb22cdc3c71621105eb0c838d056d0b2e1dd83d31639080e20b87ef082e041c654936d05961f942a783f90d7a0b7c0108bb917362eac101952b250a493c00e8213175a539c1c9caed017a1ab2101cbab19524db41fc95530dce0ddc5db870504062a7412284d1252e277c06a942529ce0e4a101c235234e43bc1018cc0882f041c654936d05961f942a783f90d7a0b7c0109611250a007410994250dbe0ada165c7e50a9e041c35e82df00424db4165824509a20dec94b80d501ae56fca1294e7250a2024a368bab0727167c2a542cb820e4db42a782df0042105c1658701048203fc06a9425149e51b4174c2f907590b2e20b81071952153c1fc86bf0d720b7c54e8bb917362e045d582350f5e487ca168857176220cc425839303ce49cc174874d172a09d415093a103fe0b2a1c9c41707262cc42cd43938a9e1c5c0108107082e53443f287d485d30de493982e9172a0a841c94417820e32a49b687e50a9e0fe416f8851082e20349424417820e1af416f802110120a7c41d86710cf6561c20b80ff048e2e82428c10719524db4a6887e50a9e0fe435f86bd05be00847c283692a564a141b081e705e6493c00e8213034a539ca128247075a1d9442895472aae159a428c3f90fca062428c885110f3334c6558cd927c62cca428cb5b0a9615bc12e8ae2909b15f45e147d5871a0c449b683f90f261c841b287d5158e08a41208b9d12fa21341aa84e909f615a445f885119822e9450191dc90a350b44688bca909b062421784f916b520267c28f5322360af4515454f8d7a041c16f87e5051a153cb0880211012184c026868926da505c3388701056d202635e810705be1f94146854f2c22008435580e917722e6c1ea91a71f4e43bc8d886071859153ea6887e5020e1afc2a788090c2614b4344928710a20bca404c54f048a0b7c3f2828d020e1af4010928726da4a5c07f807b01aa5094a73856d0506152c40483850b3e397436f459f9f0a167c3568bac9013041c94b86bd05be008429d838110122b743a2960f05764102404cf8510123e1a3f7cbb907aa2e6a2a7c0210fca0e2c1c182df051a041c35e85350a56153c09181510dbe3e145dc8a9d175e2ecc4c58aec8a9f4db4a0b87ef0e02153c5ce47ef8dbe3e121a6c23527510cce1d4811b061d0bb61dd83d3161d0ade81490ef057645920fcc1f922f906e62969230820f0adc32b810701f603f435e82df0042062435587e526fa0bb4268819f25d2046c4af81b9015625fa176c7e505da0b7c9be8021020e213432b80fb0666101c1a642ed8042041c42682b7011a022c07d818905d9101e3388b568667067c15b42ed8cde1fbc36042b7880e0084176838d05be53cca128657020e0adc35e86ab0fca4df4aa98e23249e539c19942ed856e0fe439282df29e6509432b8407020e01e435e80210d561f949be896528da0bb4013852f1a850bb62b691ff10f20bb4884862310e11df63b194bc86670e342b688fd0e020ccc3be48fd871a23f24bfca5311fb1df41b991ad0ac311ec81441bb837606e43b242b7880e00841c194f311fa158401082df28e250942b686570fca0adc4b2c0fb01fa539c682924f1c46540428f80cb0ac6079a47ec02105be51c4a7994250ada195c203838303121f94a6882b70d7e1af4a73842f249e36843a5477d8ada28fc1b9862318ca3fe486b82bd21dd1d668ed91d922ea02948eb459f85761df22b0d4950716360c74582bd1c9d101e08386bf0d7a00840c487e5109a158402284070a32025403584fb09d25194b04441786661d62029c59f082e014c955897e90f30a5cb224407820e158407d80fd00422134068804505be1f949be81890cae53cc04a9425025e01ac2b6924f29ce13ec20345618042041c42682df0fca4df435f86bd031221e428c856106ae554c47e45618042062435e86bf0fca041c42688790a320b7c9be8561065a328447ec53d09f251922b0c021020e213443c882529e6195c07d80fd06aa0d8c1b282f90196079c0df85610ab6142a43cc2df29e65094412865729a21f94083802111fa21e436f8d3490f31f940108107109a1ae40c488790042041c42687e50d7206244b286f70cda224a4b2c02129a22094083884d01f603f435c8355061e214c1d4852b0241258e29a859e91fb06242178d0506ae26d41aa48bf9ff6441423e910690f321e41ab484d87ee525452988419bf2361c15d8e528fdf127c284434d8ada0ade4728282820f03f40108189056e0d3416f87e526fa041c07e802129e650942b695d129e60e3432b82df0fca4df435f86b9042a06c46a381b306e234143f7434d82a20d323f7c2df07161e8a1a6c02103121d0ca79882529a21f9408380fd282e07c4a1981b3069a341444393d52b6231421a6c38b061e0d322abc5570ec91d662a582bf14962eea199c54b052e0afc199905a8a9726946a28ffc86670a5c15f905108da415a176cd45052e26a2083c0fd0042041c0c482b7811602340ca82ec820f534407e86bf0d7200844128333020e0fe438b821b05e60adc1fc82710eca53a40d992c303d1041e199802105be1f949be94f3284a)) (q (ReplayFast.packedGroup 6 0x61c1c3846b029a1af40259417005e004c07484410a7a493c0bd8292870f008430a826d065205349598ca928aa0e2c2968021258e012c35e8107256618541368329068205346549455071605ec94b818708d64db4a0b86bf005e004c074935f05250b0e8ef90a923ea03ac8cb4293a54e10f44d58cc91686020c3ef886f083a06d48ef41878042185413683410652053495992a7020e4b1c025936d282e4a1c00a82df284a1afc188802f00261aac07486890cda19bc1798387030e0d64569837b0f3a14f4a5e875928ca15bc512847b1fb1061e0a686bf00424acc94386150d120bcca6887e5125a0e2a0a6c6bd00424acc9538107258e00bc35580e9029a44d48d88fa7234e17fc362414d830e11ac39286bd00424acc95381070c2a09b418892c7009600bc35580e906520d046858d0f05261b0c0a686232286580c8a642938d7a008430a8253030e09b408392c7256611ac953804b005e1aac07489b90c3605320c3c6bd00424acc9538107250e4db4963801505be509435f861504da094c3f286890a3219b433783b3030e1e8c89a418780424acc161410780424acc65482df0c2a09b49638013020e4a141458639150d041e1498021258e004c9598ca9002a18541368339197a0cbc94386bf05be012c35c92a706e20a840c3810704e624da083c5e9020e10fa0c3c021254e185416f826d06724b1c00992b31952005465e8293065e0dc435e82a126da509435c82531372061c31e871d0f262fac9eb853c830f008412992a70c2a0b7c1368339258e004c9598ca9002a32f4149832f06e20a844dc867d250e1afc025835b26be061a150c6890cde34b2149c021258e004c95980150c2a09b419c832f11ee4db416f94250d7e1af400b92a704a65a343e8874b0e6a0a4c33185ef0cfa19bc1c383b5297a138447286cd18820a84649436b8bfa1b12101d1fd23f2413a0dacfb90532450a0a6c72506220ca43a08d0b1a1e053414c86c50dae17f48f0414d90e2450a09dd13705323ea2083c94911b50296742961880430084052810726da32a4088c1890dbe293ca368241282e04cc0a6813a820f008405280fd03122f8436f8a4f28da505c1fb8743029a043404a40a5820e1af416f80210d5603a40888481090a221ca3281b526da5184052829f27564d6c20188bf037715242898b410aea33d2052d64703f208f4404952b014a0a6c42041b5820e044401083930cfa1afc16f818901fa03ec02481b516ae080a0dac06926fa51c473685e9021613440dd849f005a06d43b242038042080c0cf82b6840700840c486bf020e19f41c981110902221c33f836b00921ae435e809500ce080c45683790c7a1942101c021022215b435e9647020e1204443836b0d5601e407480a504060a5c2958d4286d706e4047411180420e4c083867f0cfa11ac35e82df03121aac1b5936d0222519424394610cf6167cb2381f9047a2024a95924f0a9e091432488ad03ce193c30d88710e4a14f46b68d2b09d2105a327d285003a187a324c28d0c360adc438872517ad153e16f80210d7a0dac0838111090e19eca32936d28c207e411e88092a56493cb23859f072619fc33e846b03121aac07f89db034a0354456928510fa079c2f4861b0a9e04e443889bb24861c94956454f80421af41b582df020e0444243867b28ca4db4a3081f9047a20241c989db2a56493c07f80d510fa19fc33e8189115a079c2ae8d6d034a4a1430d96470b3e11ac35594bb10e108f65dc8bb30b022bb2088c0210d7a0dac9b68393020e19f423586bf0d720b7c35580e90ade120c4a48111047a153c14f94252b0e007407f828b250a091c122861b0806192432791e3221247b48f48fc50916181c39f464f90e21c9462846499f72477c14d90fe8a9f167cb2380a50bfe21045be8850847b03a47c2864f053e561c2018205848e03fa088c1892a563e145cd8b81175a2ee43d78697040a2e5408889b906b61d349d4823d045e2ecc9eb8aec86d700841c981070cfa11ac35f86bd05be1aac07e80fb0a9e493c4af9465090e19ec324937d28e2042c1b580150b62032c1b382b68c93167cb2385ff0ada188c6328ffb220a4404266886510ce0adc3e387c9033e49b4324850d2975257e07d80fd05be257ca38897d284a02ac26894f292fb257c16f937d0c72186ca3886bf020e4d7c01086bd0a9e11ac355859f2c8e21c439282b706ce067caa3495f820e120c01086bd0a9e03ec1c9846b05be1aac07484070c9d234689a82972361193e2cf96470ada31b4052454f81f600841c981070cfa1afc35c82df031201ac9af854f090e234433d92c311b626e41ad92a511fa005400b808d10fa10d429e864f0e820ada47ec0950a221b022a7d52b00d603ec07e8393129216449ea9231116a4a9464a854f02ee32841d480ca8a9f4f54918806b01f603f40c486d90a9e0234295820291a30084083848700d603ec07e83930cfa1afc9a2845b116a16c436c47f1831207bc0f8804512d502c69ea85e9031216543b281b1026602c4a0b80450fe122fe8838fc3053647c2428d03d057645da420cf4710770aec7c740a5a1b23fec8829101014a440a406d003057a437a3eac2bf057240722cfd03b21fe0aec8ba436b8bd2062433d859f0376116c06592a506d60eb22cfc93f0b62032a2a7c5e90376156c01681b52549) (q (ReplayFast.packedGroup 6 0x19c029802112460b7c03c80fd01f60984a79814b28ca047c1344261811a34a20a5c0670302014c16f853d023f0e1caa940678302014c13080670736047c0a581d8823f019c49892a70042248c16f8799023e5844597411f8a7a54ac1458175023d0e6e029818104c2019c95382df00422ad4b088c8907350ed652281e680cf008449180fb0092019c5ea86c107ee27041f44067a54e195c02480211246023c04a80671262047e29e9577084a047c3c587930f3619f448342618302014c010892304c20ed412281d9028e04dc27643b585be00846048b6917b630845f98cbb15450e8eb088d5926da276a1cdcb7116d609feb03857d16ed0986029829304fe1aac07485b3056209847548e9d1b0617fc64142b1831e023407d80fd0042248c5ea80ca84ff0a4c16f947101f603f402980210d560ac4959827e85630234010892317a909fe0c781950d8217b41308ea91bea31b41308d5904fe11fcb03429380f200846048bf3147a2a8a134c14d11ca162c682422592d62f120efcbdd181630ac5fa8cbb1549060635e85350042248c02987bd036e060456f821a830314ac029802112461ef40c0867d0cfe1bfc3e841818dfe014c01081810e6a0b7c3f2828d03be0fa41129611258e0cbc134936d13a108965b88b6716ee2dac42692d883bf0b7c01087bd0fca0a3412083e103be493c611957322b62dc45b38b6b16ca1eb43a841818f7a1d2c3cf8021124603ec0c0808d1a4d060601089230f7a06dc3a580fb25660ac41f48293249e55cc16f8c2301fa01e43cf8aa3104a2fdc09081bd073608941a987ad02460602158c79f07c20ac44ae86c085631e7c4128151155106de34c869b0dee0502085c50302150636604949d1839014e029853700a60ac4010892307d20fdc0c681b700424a5cab98392831b091407d808d17aa0632158c0530a6e0ac21c9cc1d059a3022158c053032e06440cf824500420ac41f281b103d60cde2b7826c85630084491936f0672078427b84e305610c1609983e4844b30a45ef8b7117f230bc1128c3482230d6c4ef405380a624c408842b181fe01444e742a58d3a2522088c02100a604440dbc2df036e0a860dd826d9812058460e41b787d22d1c0de87630b2219ec2b5411180a6044401089230f31014e029838b071a0c9c19c833b022206dc12394650042248c27b84e326da03fc028850712b506de029826d07160e3416f80210a7a1c84868952b249e55bcab981b684db014c1c6838b0222250c39090d105be09041fc87e515f906de0dd9638830f14742ed41018c7e0f92029c0530f7a044416f80210d72184c4748a450d1214d4295936d043619bc3d98383110e55cc1be83e1030e527460440538f7a0b7c35c94d1060a1cdc0db83e907ee49cc080885312c61d3415894650a562a3c27a80210fe6221c0298c1c836f1cdc3f286b90d7a1ef4088802112460b7c12081b707f2086c1798afd195224a20dbd4d12a2e1ae43de81110042248c1c1833b064e0f84120873726da32a4943805101fe48b442982f312b61d942a981b68223008449194f304da04441c6838b064e0a840248e6d17b2515417e89b8854304441c583f9039209b441294f301f603f401089230d721afc33e867f115a079c15083e90746032c0bb8936822309b419b8049011e493c09887371cda1ef407e80790042248c16f86b90c261204242843309ca5194295890d0c2e0f94152837d0bca308c0c3874d02224aac96c823715410446a948bf702210cde39b87490f7a09b441280fb01fa008449182df0d7219fc19b83ed07d20df41fb890d28e2214c21983a30db210d409043378d721cdca9187bd04da2094a7980fd0042248c150c59d090e0a841fb81b106690a861f282a50676086413b850a84db0b7c15083ed07d20c9c1fb83b507160e4c29e94650b16008403c814d29e61f944b28887181209b419b815f18310ed615083ed06fa1cdc29583e907ee209407d80fd02420e8c0f342a185be0a841c6838b064e250c1c9cca1070f1f949be42a18a561cdc3de94f301f603f403c802105be0534149924f05420df41f281330202055c1b182b313f2302419bc44904d90a86149924f004201e416f838307c214d4ab98c23030e2a8c3d68bf727390a4e03587e5088109de0678265137619da0c3cbdf185e1a5c0c3426d955e2a9c32c8aaa830f30e46088bdf16e230cc5fc8c030f5e09dc424414d954a30940af8aa50892302a088d5290892304c2b98c0e80971ebc3b893a52861008601092b319524db40258107876e0442025c02125664a1c65486bf0d7a0b7c30a826d258e00540098253009654ac942828b0bce17a43f2810b020e32f451a833705f21f440a6410780961afc01092b3250e4b1c00982df250a042c3f285e90bce0a2ca95810726da0054a12861504da0ca41be837b075a05363b2956f0b1a5192025c6bd00424acc0838ca90d7e185413692c7002a004c0a68187197a012c9af853d15a644d48d88fa70532309a025c021258e004c9598ca9002a061c65e814d254e041c025936d282e0b7c30a826d0d120a84336866f15a652f429e94650ade23945124187829a008435f861504a6061c33e83870bf20e4c9af829287270084959928719521afc30a826d258e004c35c8ad304e60e2c94b843e8527008430a826d0682041c96392b326da) (ReplayFast.packedGroup 6 0x2bea060c021018230220a6c717294d03060108047028e56c40608a8f004206d402340c1818200840238193183a0edc0b0856f02990306023802101822a3c0dac1b524ee217c4638c2324e22c02060c52b018105360a49461243608640a640c18042011c1db826d0ade30740608079029106d6aba8c38829b09041db807901f6032c0d9814d02c215bca9481f102462c5a0a6caad029a30e20c9c7b50f5e30ea0a6c3d107ae1ebc1df8bed16122c5c0a68c02830308642ed81b113ed0536091943282934db4a30414798460f5c58041358cde184c240868882530f441e78b0c818349dc42d87fd154650e460c407198720f445f64047808e00845b440539ee639147dc40478d7a014c02380c101624a9c038817b05be03a47d391b1234e0a6401b91352a5646a402d80830fbe21bc48b40718d7a01c4060c6bd025203ec07e804700a6008449182df01d23a2c8d69029236203048d392a700ce51c40b584d11232257429b82a082531af40298047004240a48d682df01d246c406091a7254e01247368066818311ec01e85ff099a21bc3f480c1292e027c8b2867b235501c602980470d5603a409a8070816346c4877829b1f4d01c6b0892a72362469c7d385ff1859019e46890ee808f1af403382df0042011c13a952b249e02c2023c12902f6011c0298f85254e01c497941298d7a019c1c683110716011c0298021026a3e14953826b15a60ca41a08c1902523024551870702be1ed41ff951d0892216c0da8645053221148a6907122621b1c75d41378f6a0ffa08fc147026e00b2069c4ff09fa5862038cf8504d60ca41a082c3199206d414c8d092299011e35e806705be0084023924f01a64acc03840d384ea02c66108c0917b6305c3da933525120ffa038c19f29e6019c1c683110716011c92780530042248c16f86ab01d258f4058804900e22f6408f40b1ac7a47fc9e990cb22123fec88085ff08f6133401e820710de440c3f4867b292e4362023c0fb01fa019c02982df004254ac035819f008e0e2c1c694f3104a414c6c58db301a651943e080cf029219b491893d50db250943f28ca10b62156c05882f9037d052644382a518d5034e0cf838d011e0e2c779853d1942146c19683370a15019e02982df0042019c1bf853b0e9214cc0cf80d32a563e1494b8abe81a7493c6048bdb17e630740698c1680cf1af4392805300ce1d0409a8f8502524bca09ac2df00420e1a094c3111f0a4a9c13583291a29030e3d7845480cf0a4c1be82df00421ae4061952b26fa493c03340c38d720fe4061871703ce01e43de8021124604a421989b90dba0de40ab8aa308923022094c3f901f603f40358129087a1b640c98ca0825303ec07e80530042488c15294650fe20a82061c6b929e60b7c01080c3110e04a4a95806726f904a693c8053004258f429a957281871f944b2407180423224ab94067886609d4109405380a601c4061802102522dd40338b61048a248c0a68b6302d6052409a81a0829b00845b387b507fe216c47d870929ee2dda094c53901870084033807116c22d9c02986ab01d22a6411a83fd10b6215c41981df01862dd43da94fb02520602061c07100422d9c0338a99046a0ff442b883303be014c16f87bd029a2dac061815702ba1b9c5b140c396c208d41fe885b0ffa248c0618183024e1e6457341df80420b7c1348b5e82531ed411a83fd10b623ec4528397286e518cb39958502521bac962414d804214d413f8b70818701e407e80fb147a11245b1815707f20d0c4d180cb034e53fa038c6bd00ce014c03880c3029a0914010892305be0e8cb338135826a0fb20a6c245110a32a49da40c380e2019c061414981f60914010892304c1030e010808d011603ec491814b07c901c603380710562019c97982df00a6019c03889bd074609041f6407180ce014c93c8d59029a01c407d80fd00ce008449183ed07ca06c4099816f0b3a53cc19a407180ce014c038814d01d20084235927905be51c44a283ed0382030c3f4886f01fa35641f281b1021a03ec49186b90d7e27d40ef8d49011e121445381492459077e68e84c4829b014c03392791ab203ec07e8079004201c449182df07da0f940d88133021a077c0bb814d0d9e2514b2b847b1a9201243098a07127d077e93c8d5928e2077c4a2965708f6352435f94d10fca184c3d085230e450ac601089230f320fb2038c6bd0f7a019c02992f31ab20d1412282b100e21c5c1319666868b014c03392f305be00841a29611070f09d4a95924f042730245ed8aa3182e08d499a928907f901c697996111ab21ef416f8a9505160a3439a807107d6084c314434580a6019c9798d5929e620941a2838700a61ef438b874b0042248ca6882f30c221f942fc434581f60b7c1a283878042248c2eb4345a5e6356420394d107ca110c3b08d8d0e6909a613a952b266a493c5b6418196de554c5b1414b87ee23f2033c6bd0042019c5b4411f926214f4390957680cf047c010892300ce24c46048c23183a4f8c3cc8b0080cf047c49880211246019c07e80fb04c253cc16f8053030214f4aa9872102ee54ac4ff924f2ade34ea08fc06700a60b7c08f92a70cae26f208fc06700a6008408f8269029600846048aa3046a51942b78c230b164e9c60d426985be09140b581a1068a26f20a5cc15184630742be826c823f)))) (q (q (ReplayFast.packedGroup 6 0x41209dc13b237515b61688b368ad7041417380d905b9020e01b80828a9700dc0208f5e86f32b2c3238acc86df42748dd91d501d6463a195d1711f1a0a64893430da06e3d1414c90088607085c16e415382a60c0a17bd1cd1f5e0a6c87b42e385aa56ea170d1cf063643da150c02114cd07262eb8994837f1ef417341878dde43ba0b9c2c3061905261508d3d236d029695980a502430fec082c54b05c1030e95e84a4814b030c1c6838b012e008417180fd01f61a1c34c80a503920cec08281770a522d4406587c30d9e0b640c34105812e008434386992c962d1402483b727120b8c07e80fb29e614f449b8e230b2e1e9ca14887d090e142c0a4855f0196055c04b802100f2350c0828cb7164a32bc55e90c5196904169c88acd158a1be456540a5812e030c1c580210d0e1a641c682e301fa03ec41294f32c9604140bb852901961b3c3098611014a328464e832b037d04160108687271214f449b8e230b2e1e243c69429020a21f429d80a505ba4f74247410598d2184c40d40c3820a0df404b802101fa03eca79964b01860fb4023821502e6253c34340c38a561d1c3a48741020a0df438b80970a6a008417180fd01f62094a7985e527121a1c2e6880b1c46184ca14812105ee0dbc065856b06f20c341d280c28ad704141be809701f603f4a7980210d0e1c5c3a3880b0c260b8c29593891c4650a409082f70bca1d243a085350bd6030a1b7c09700420b8ca14836308ca15141844121aba21674459410587061bfc04b802105c603eca79810506760484912871d0d6d0486082809701fa03ec412852b02421cdc3a3802105c601e4a1483b70a6a008440581870d1a18fc2b5812d0ad905261b7859d10f9041604b80fd01f6209429581210e8e0e0c37f802105c653cc08281490e3a3bcc35b41059d0a041419983548293025c01082e3285214ac3a483830a6a4e2434392cd2bba052404b802100f21a6c36f863f2c791ade35b88528aab15542af84868e3b597470c4709996e191c65a41bfabba06fcaab85910a151be634789388def32e4659857319611bae6748ced0ae6339a36cc4b70afa33fa31fd629148657ba2a1c3d704d909de241850a830b120c67940c3951e025c07d802129e601e40618591288a479c2858487004e497c0c2827729d21a34b0985432c79030e0dd80c28a872c2c59087b70962152436c95ee88e71a7c010892b0cfa11bc45682870c790c8619095d8865b150c882420384060cb4239863e845f057c11746e787420f9236ecfeb08e2429236cc3d71949152e01082e288cb251c23243bf877e152c8878bbb052e11c48fd46cf8f86202a366c2c706960892361d41d094911ce23f84728d6f098416e44ed842a13b234dcbb3176a2eb42588af48d331e2c39089368cef1b7c0a446738bba4c3a161c117058519ae01086868cc711bc32dc69b0c790dbe0d9836e8cb32da46108647183d194684e90fb0632463a327c611101519265c282cd17190c2662d82cd189d046e08d81171a320c22322cc5f170e191c62e43dd8b1a541a1e7c6731155030e0618161189e32e455e83dd16490616af7854508d2265c5478549079e0ff442d87fd2c52049c0c2463fa09a11dc8fb46298036050218bc317064243a230ecd550999185e9188e230d4a07d22f6c21b12ed17961fc871705e5140e39d85028b6316c433d457f8afe2d020a3c1471811177e1fc89c8839b47ac82c81cd2171175e2f385df0cb516c6a1492468b3f0d5c50e83528adb32e46598c73157a1eacab042618cf2439c13082b48ad732d41668cf68aa70f84124454fabe2334a26dc4db0c2d152654b8b3a842308440f4453b89f21be4299c42f090d148e4b084a68a3315742a984868a27184c24094a287630be41d885078f263272249c4f9090d10862ff84930841140e39882f3003513b610681e888670f4c4c643b98aee35f2117c22f08650bb617683b88253291c09442ed879a0bb2262c0212b31107e020841e89831ed430e449f8daa26da158c75d05611236118927088c30fec246416b82d61182237c45513710cce36e833288ab0084495410b84ea042a224c02105c1110e01b8a22881b103474044338b4a1caa081c3f30205105e1e98c74844f19ac113440785322082201d59512a50fdeac78ca6879729745df43bfa2a2453c238900c8747250431e439b9a2246ea18fc31f0642427a1c3d4452a4d0dc61a9892706ad0d1600a89d286870c8418b90ea85df0bbc44f8ad4866f28d412a8370865b080c902905908ea47f2101c46f04050c063de82590d6e28da16fc4d70a790a8669e82a108fa40aa161c11b01950ac618083ae854b1b541d842938b02336213fc29304fd0a8669e91b885272e4c1eb83bd173109fe57c966115d509b611793a8818733ec5648cb31676030c62d41fb8f5e07ea134c9fb06a909861d383548427555c2854203840647e44fe420787a22dda0efc907019d064e5f7819317c906d61e28be2825304a457f8c1283030f2c40341499602308c60e93e31811050e34f8634818314f42748d6c80e306cc0c0404787da13041f24021818214dc0108c09008e00840a380c1008e0edc0108143028a246c0a4816100e105261db856f0e4e2dec0d883c4828703041228047076e008449187430286052461c83bf2866300a0a4c3b702c215bc0a4419387ae) (ReplayFast.packedGroup 6 0x464a24ac52f0a620e32236c6db1b250efe7c383bf08f611b44d0441d8f62238c396440fa93e04ca1d4d225051e177a0b9c0cb075205ca1e5c3af075a0ed63c495d287371e0c302860124050e667fd80f322090e3ead39462870f441c72291dc86df26cc638430383120ac41d686a706050c4e18987f886873dfc892829921a909a61aa850b070e09a218bc3172b990c4e1a191230626468a196c7930f361e7c0ef43218cde142208dc11b06150c36a1492250d510b4e1bd80a4843f1aa49128e0282d30d6c2fc4167865a0c8488e832320d5045617c85bb0f260eba003c0ab0ba100060008539000d021e35c881a800300040038145000e000411f808725aa07aa043c001000e05140038001259205a410f823f25aa134c91c9667010e53443f287230882059c9ba8007043e000411f92d509a648e404381ab0d72079c253811482cf001c10f8001047e4b542699239010e5344b3387e50e464b240b39433061e001c10f84f90eee18541da42cb85962c8c59342a3837a1df205dcb3b09662cd2000c0070a6e000435c86bd000e00843558105058e19dc3a483ed07d20a8c05d82d329e20e6427c86150eed0a8e013830c8277085c1d64001871e001c35e817b2c220c3422592f306220e6c19788f722b604ec1b788211a3a133443787f70546138c000439b8d7a041416386ab01da1d221c7c46b0d7a008435588b2800300041c742a38bfe00047af93111f6100062ff829905460004837438f9ebe3e644848fb281ef08ec07b431586a24d1c2f242e58e8e2da2141cb9b17722ecc52c8b6905922eb20b6c16d04e506163378184810f08fc043427b926601da103c2bd292d07964569380822b052461b88e482070fa419889f8814f029c20740bb892a0b72043c1452812068203fc11504e1009e01392ba800f1aac00386bd0736040c23588e50cde36340f285fd00422da452c8a9d017640ac7a2900900fe188c325808711b907968e7903908f646f20a3c7ef16d1040e09d830d08f6456a003c1030d7a008435588a70d7a040c0038021061a4dd495d41038d7a008435588b30d56001c35e87f32c22112c9638015061a04ec2d98449058e165c426854b083a21ac43388bb111e131c25f80f309123d7c43e81cf0a7e161a076c6df028d009e3e28c8c800f001c97981e5000e1af407687bd00421aacb0886b90242009c23583ed020a0b1c42883cb285218fc2528871283a17ec40384790b262132013c021125603b435e87bd0d562eac33f867d0fa213e40818bb9004e2ecc3d385af0ae625c45d841e5840e079423586151a3d081e35e80070d56584408281b7058e1d220f2c1e5000e4bca0f2c0070d561af4b0887b7036f1d145b0820716cd05363a587110e2611ba003c6bd01da1ef40a686bd01da1e4413d80ed0d7a1ef43558021125606dc003874b0e221c4c237968d020a0b1c428828305a622ac1e581e511ca18fca1480e510c653c495e800d0c2a0b940ed4283ac221854a788282800f0c4437e83472c22041418a82c7148a11ac3e590f12192001c87d43518f4a29ba13dc27b0d7a03b43de874b0e221c4c010892b08de06dc3558105058e21443a486610cee129431f88d12bbd0cae1d3874285a7052445542ab8e2e2bbc05b8a5a84f71bfc076418194be2934530818114ad040e8e691b722763ebc2ff8d61122d03b636b802112561af435c86bf0c2a4b1c97988b10896048400a853d2aa60b4c1558ca317e62da46108aa3183a298c4d78fa91f6a3ebc7c18f451f1a3d7c13d82370bfe03b404e810311950aae010892b0d721afc36b861525e6112c09092c7002a0b4c29e95530d7a0aac1418bb314b22edc45584b511ca2e04337922685070c3409d915b08f6198431f828285570084355846b11661afc30a8121004224ac35c867d03be11ac963801500260c3409d832b0be60af404e88652c6a209c08282c70c7e0b7410b820f129e0fa41c78763055634ec42042d38a7a19c4a1282d3056a077c4888763074e439c3f28d3f1a76124c1a848d18b265072467c5ab19651b5e01086ab0d7a58445d98a5916d21b5c05d84b9206122ce52c86d78dae1fca455c0210d56229e3f98a5b0daf229c36b80f31f5234347c146d79e8a40ac01b86d72011229e7da80f3206d227e23d8fe8910f083c4b781ea910b02a40654871a9e21a2452282dd05e6147c46748418cd2210236bc623206e1b5c815484da372474c7d9884d227921468e691b722763ebc426c5ff080d1d268d891a70bfe1d223d3d1b923a63ecc3d3913c90932ae41f64841a38e44e414c8fac904347548a082991f6d206e31f81048fe7456c3f94807a3763ea420391368fe747348db913b1a1a40c23f8c63d12191ede8d88fa7234e44d43d3c0371a0d1e8e26e8e348e9346c47d3840722690f2e3a483ca8ee315ec69047618b0227b23acd1bb1f520a6c87847519f6e0c947af4283acfe0a0c7c1474994ba34e452f474794b202dc57647438cf21d9239fc0d904090dde32a83768e7703349d147319aca469a170c2e1231516be2d78bb28e570c441f64727993632dc4c28cf88e3b3d1481b829b1ff10ddeaa9843b1c6618dc1bb4717817a02ec52646f988d61a1a377c665286a208c05d8bfa8d531aa431f46b797561a6e52c84b917651a660798a588c7f039416e45e594f602dc59d45d785a2)) (q (ReplayFast.packedGroup 6 0x302242ec19d10b91c5e1948d7307f6096c0c481df0bb650a407681bb1356166c36688cf05824b6438b82011675221600b801f012521fe5a08791166521c629a8537071521761c58ad30a790fce1f983ef18e5084e1098764861f0e2c56b830e907729d45368a6f1502244c539428d86d20a323d2ce2b0f4a0afc41d48438a4214f2417c6b50a151f3ea4c8c7c8f6f2d3466d41a996162c8425e81a88f23160c2bb8b388ef30e6c3bc87911c7a432c02c8f728f231de4a1f8e3d1ee51de63bc90fe85db4e2448182ec8ef3450c7ca8fb8834306843bc41e984824db40f447798baa1b323a3d3890c2624744818a208e2f20c441788c710ba0ff465b965519651b3660e92d9181105e665a8b3d19e22de467f407380e605e217fc02505fe123a360c529156d0f1e6108bf31812210c55141a983520f1c58f83bb16510f1e1e383d3191500ce019836a8ca3214c4f9432b834e0cac0674385870a0412327c5bd05b9035606a8b868bb70d6c220459ba3da451c14c8fbe848b02b412285da89e32bb459f86471679030e061830c8953228492843bd84aa01d401642ed83121d1a161ccfb293a32e2122c56308cd06a66068b05077a30020d0c1bb03f1064e0468bed0f224b645f2418b863e07340b38afa82970b644ac4139865a149a045c885024203ec04586c103522572094cb3d167612dc59940d78226229a046c129011903565b483d915d9022e438818b0312022c10e80d501ae04e407d92ee811b13c40c9408b804258cc046818b0312065443881a1258e022c1ab8687271214ea045d633011a4b1c0c581890116052c0ca85390a6e14b4438824500420b0c25481052852193c32081868587048401082c30cbe166c328918905da19622cdc65f0c8a166c8d8464f8cbe1514322859b23d9062e0c5864f01f60b3609086c083b30084166418b90e20764327818a88c321fc5d9418b83161182327d36d011a022c36681048c2f47c47e182992291118e9b882dd0d52323a208c6030f9d0b3694a854e823b0b3457a40f1823a03c21f1c7930f12193a176c2ed0b3503c6056855f01e10686122887107c60684046808b028a13dc4c381a98352264a0d0c145034213dc71643e39166195c459842507c6023413743e389ca13fc459818f0a7214b427b8537011a022c43884fd048a03ec09080cb07c60d5c3bc822487c703ec01081310116185c240871707c619142a2841087c703ec0c782450242032c046808b030e118c0d4814b07c5118e0c3946702f6008407484630f361e54b09890f270257044f387b68c2f120430b48b3848a21c465481a087cf51741f341a189fe0682455c12101951d7e16381048e13517495e82b50ebe1592166c87f059a1c22453c2b10bf12216122887790ee03fa43fccf90c8e33da438c87110ef03640824871848a508a428c61329dd2136242865688c3118408247b7a1f246348e9909b180a36e22ead4410f6d08ee2ea823a90431754410823314e121062bd8581179520862ea823b1581206e2528104901b280cae247f98ff2411a405c03d1e7508ee11d88e6900f0f549d444018802159a0b4c12105e605a23fccf470532402a3f9c19f01491fbe35481048fab417c7a8829b20051f4680c90fe87bf0f7c955436f86de272c4d9857118dd1e8e3d18a890fa22a123d1c7a313b11f462bb8a8c8c7b033c31e875a8f4715f42b88a8a8ccf133423d86668c5b0b7431682f4879b42a483390791ec23fac30086d6878b0f341e2446d8cda11b233ac5930f450b6e33a82da8f97095c43b47c59256008450b476b925600844cf47698042202a0e1c2550ed1000e00181c28b5316a44eb469588121a5212cc2590ed5012e1e8804a8a1f1e7c28747498e9241223dbcc39186a15ec58447a7a2ea0aec81d4749a3020aec88541d183a22d645ae857316a907e63a4880d03f11e96b118f728783476c71e910485db0f6417683c116311bbe8228fc323ba452437791f08f232fbc57d858117d90b8e17180ce879b0f341e083db19211a460a7813d0059074634885810aea348a0e6c1d103991e0e33893048efb42448d781cf20510b2e1658b028d8702e45b543238d861aa218fc31f064621fa2cdc2ed1896166c5f24771816e2fa216dc2db2b0d1d2e19088851a091d263ea81f886470afc15c901a863f400486e82bd2209061e0c3831f21fa0c8c832432d8f160cb2333c03d0ccd1cc639890ee8e8f24441d94307a16e11c47fa42c385860c1a20ec64708391d167e080f320851d0e11c93a68e5b41140798fc2892312448244717a482128c3528440882b01a420a45fb894a54ac2fd4411a41242ec905905b0256481a0e8c1d108211c4e6cf85e929b51c4600b950487370e6c3c191130bfa444237ed1dd1c7a441a1b2c365073a033a36fc509094d1b6e016850913c918ce3198e228a0f0be428383ae8daf03cc40c41d183a2074c7f7427b84f600b2348c7711a4912fe25f920f097612dc53d4385850a0e1233bca311491153eafc854f096e44ba31fcc61189e316c9f18b128bf7128c25080e32c290d8e10b820f03d105ce1b1836502e6176c06545e5996a33fc1eb8b3c896333fc67d84b119c9174604e88ca8277062422b852302764a92298c69111a9142606f897a897f484466a447988fa11e47fe431782ce378c18b44b5894e037c6824317862e) (q (ReplayFast.packedGroup 6 0x89eae78cf90f7632da110c539012d07b653380b71625047e08f941883331f043d040998b3a07b2039c5ff046501967fa909f0132088486192f3246e00549598f6d217a03cc0cc8065216200dcb408329247a01cc0b290810722027415e85cb0885088604c92b31eda42f4079819900ca42c401b86151e5221bc3f4909f25e64b1ca87923d002a01cc10390808333026430a80652162089c23584750d0a19bc85b4099844e0664836909f1eda088486180991fe9019684f822104d63db432b90bd0502019485b4281844e1bea135c22704d61bec85b426ba1864a9c836826b0a8e20743f382811fea111418390bc84d7430c953906d05023fd415d85d7210107f604f803101e6003ca7c40998c020a041138099216607f415d85eb210108cea1f80090885089e1138f6d004208cc35e90c3217a0a6c14c906d20ea4bcc2eb8ff5247a420407982bd14c508ce7fa82271eda42f40108698844f00849bd909e8443379411341fd8536016c01a826b242e49ac3698221046620543d894ad2d1d0666173808b014a427a04cc63b217a066404c90c28333379435e83c325020a3c1574099856601d404c829b16fe0a4484f8f6d0f1e07f41b0836717ce2ffc0528199060a23b2159c2bb089e420204cc601056620743f3886d099a42c4183848101310c1e85b83070cee17640798f6c8133184c12a8a450cde1bec35f83a880cb111433b9075088a3fd4959906d0976430c14b8b690576420433893050132024c0358065085642ca04cd2b320da3fd425d90c3052e2da415d9081088a11ac0098015009202648588bad18da122c3559389087e42ca33bd0b7256641b403485fb012625d400a90b329da3fd424590810576305a25dc6bd03910a0601a90bd20ea0a6431180591fea03cc140408580b20a6c3008035104620fc3ee886d11ae021448584bb0f0115fe2bf85830afa2cea2bfc57f19f515de079867686d703cc1b544df8e32137a2b8c5970a79128e3a985732555118e10b8431841e07aa12cd25d04b2554a007d23f0f8e016c245800f086101be9b886a900de118a1e4c68b02710e8e33f83a308dd0f1617381050d3e0b720dac3c5036a314c5f783bb189906d60da83c907aa312a250c4a117a215dc5df44a18ae2275216dc4a105b6128a325c08b0042192c54d47d79f6e0c6c7cc4731856e1cc23aac12104c907360e68b008237069c08d46f980760aeca4b461da192449c15d809d227e180430e847b226d170687b90f1007a1702326c0210df1172e2e5864c8c3b18746a487548b8343ec87990c921ea17fc2e04755a37643c4afa91668d6300849c446afa7120a421a6c08b00421abc96c8a9f17a21d541a646afaa862e9a325cba7174a2e7c11b84bc851b1e4c3c5810b051912d625a951087bf16041ef45cfa54e000224bc0690092024a169c31103890a9e6d294c329c6523424b94a483fb0b4c9664165908243b415391332342173c8d28601052e05944598fa5006a016481380f3259e1b143eb86ab107e1ac4332409180d602420b2c8b30b9e46948d0864b233a0a9c899806301d2188c42090ed052e18047d28035010a1b1443d87d70fbe1abc41f88df283e36940b281fc8c97192c44a919a8c970a9c899884121da4684459864b1f49225604584ff011e2104876908f007e03a415391330b9e469431182971f4a0164140c0850fae20fc3af828090bb11ec07988948c97192c44a80f3204d192e8d0847b204d173e35e81dd2321089e35e8226854f0a9c8d28631020a0b6474392f1055e1af41e142a7a04e210487688b31f4a0a6c300810505a2458c16388a705760acc40a881d102e209c3f387c9054e173c32586ab10b922ce3f991908443180414d82210a8d217642090ed00761a1c235885d292d229e04f809d114e467a049c09301160252453c1f722c521068c892f3067246648138841057a4b1c8b188a1802a01ca420c841234a3a1c4508021044d22868138a630fe63e9442ec0f323412106979833923321fcc7d29027254e466c2ff92c7002a01cc8b182bd013a11348d0407380e65092405c08b014910b607d842c8fe302b4506476183be176a10cc4231216202a108c21904211d5e01092ed012e0002360c6c10e97195400041118a3e04423a4c2bb22e1193e3a487a52c8e0a6c87f961b21c907be0f5833b03dd05ce10b81b10c9d046e0b9811a83e707cca2e941a81cf0b5c07347178d3e5662307c2352bb515d667b816119690d7611b835d03050b8e87382e28adb00840e444ed86a6167c3074227844e26521d5c0ad10f90c7601e875685d70bac57b8bd1178e135442042eb85d616042ba8bc909aa2f32175caf315f213543b042b58942129c10e874a856700ec90b426b806a38ba070c2b5056603841754249863a4ee2039c3fb03121854338826b25e64b1c00a8017091e1e5c010869f0d7a13b43de838106fa25a44c4856d0fe20eac982868900e6032c29a9597049101ce290807289db09ac97992c7002a123c3cb8671260a0b4427686bf0c2a1af434f81890d121c5c42e83ab0bbe21c242ec3fb0d3e0ca430a893b0f2624443f8885d033a0e2a42ed45514d6083471993db0b8d13b627682eb03620ec41c547178ce218549638015091e1e5c16893050d7e4acc97983fb00421af434f8013053e1c5c1d5885c84db03b45808c2304da) (ReplayFast.packedGroup 6 0xd0419f806506520c440278f5d1e761b1c9538f63007a4a0a027c11306820cfc0328329009e3f9c36392a70e4a019418896031fd90866b448a6c809f0d0419f80650bfa0ce4089810d0c2a0e04052837d0e4a0dac1d492c70026013c08282c7043e0eac1738ca30d56101c1d883bb08ea4cac10c43bb8c361884148843f20e50ec685082bd20f50eae01084c50d5e15aa1b5c03106d6044c1be872506820cfc032833906524b1c0868105061a005418894e71a76120ca22966d2bfa42149ec90a087530cfc1a0832902264a9c0328725062242b4b0d908886d7120413e41d78cde1a0a089c33925660cfc08981e90226070419f83392cca4acc963804f021a0d0403281d71ec23dac79d8f631ece3d6c2fe847b013a0af418e41d7867e0ce4b3292c7009e043419481130382075c74883a906d6422c83e82bd28f10ea67f38fe50722293c5fe436b867e0ce4b3292c7009e043419481130382075c74880f314c629b41dd8a6e83af3fac83c90a12152429c04e85ff01e602fa089c33f06520ce4b3292b30c2a4b1c027810d0682094c1d4811303ad0bc67f590a9214e0dac83841d785ce1aac0768f611fd641e485090a9214e03cc04e85ff190602fc53793e31501044e2358065062200840458113098a0e2c2b581052bfa0d6416b90851ec2428485482050d8e3ca42ff84f1044e2a3c2308865061e20f42c081d705e10ea61d2866b004e57f47f543a58fca035a1afc6c70bfe0c3a1aac6dd214d0d36262856a8553209c41e86c705510c5e0358092861f1bc44798916860f2a8c5588ac5159e2a444d38aba85ff162c9ad42f981b201dc16e42eb8bd21b8414841fd80b607f2119c5e9046507462fb81d08123012404842b380da2dfa11dc8210b6608ea156c56d012d01de01080768277177409d4115822a141a155c4fd0a750a8649e83b0820f2f84083427f86220c5a081c10307d9095e33f84728467178426d41d18bd2137a089c02100ee044c34141a998b6315c2a284b30541059e1558b010d862952097c72d23d5047603b82e6810b4104823900b20763d1c7fd80850cc9043645092c6819704748e64077820a0b441fd82b311a6022c33882570f2e21cc03b87f329e603f4412848f01960434033808d03a2076a086c257144e04bc30c40cb8116041403b882501fa53cc08680cb0b9a1a1c3cb82d507f60acc469829f046608f40b381a88467123c3f98257076e023413f81d1869e0e94097416781162a3c0e84077821a0acc045810501962a3c2e686870ce221cc3cb82d105aa0fec469829f02ce01dc7c481a904fe07460e882ad04662a3c96c87b917a22bdc9d38ddb179611445cb42ad93022f1a13fc3b7011a0bfc13f41d181162a3c0e882338c962ea45d284a326c62e8a0e8d2d90f724d4c5e88af7153e216c9d38ddb2752057c4528bcb172e1dfc5f841a996e62f4c5e7407782ce043408289030c264e24343879705a2036412b9643055a06a49b1945d00a232a422884dd005a10ec03b41a9820a240c309810d0d0e590c15681670566032c9c485cd05aa036446981a90a160bac28684e1003e21f422084a68353032c15981051206184c08686872c860ab40b385cd0ce221cc3cb82d105aa03641fd88d3011658442439537094e10a40d483b705f202320d4d6111526596c5478f8507da0e8442987c303a20e2c1718cc70c8e17c453587052a362034661416789d2043434389030c260414b2182ad02ce0acc06587090375059e086868708d6240c309867110e61e5c08282d1058e0acc07481670352417c890920122ba21747ef41a99f120c1c0d4901322a6434c1198072860f3e247e68f7d28d208ce71e87010e561bba0d4c059286a19945a4904e82cf456490591fd286a3f5a086c8d30566041416887970d0e240c30980cb05aa2524086856f01162a3c235867110e603a427d823307d206a47c2834d02ce1de2119c105055a13ec46982b305a21e5c34389030c26032c16a8949021a1734338887307f6022c119861921ce214c3e1853d07161c84171423389f62a3c11982ff86ae0be61aa82ff05f20c3a119c591011a3e14119410d88d619c4439808b0fe653cc047848f09f618640ed808d00ce0c1a065c6870b2e1a1c4818613271219c44398797020a0b5406c83fb0566234cb2182ad0e7e541c123808b04ae1fcc41285291c461f4c43e81bd0196043409784ed0c32061c046864523610c1e27d83ed011a061c1e04305865a25a429e42b38ce20acc1828687144e167412080d901fe0fec9168241021a4b0a182c2410ce21a1c2ce92c085671a1c481859d0cf6184c243417793ba3362047c08b014a008a015d00521c20af4b234023856614ac04782b30042153c045802307f205dc3908377005655bc045842d075627fa011c079004505d63f4886f25cd02563a490fa80470084671808b2c5257bc6638235080a216c3fe93cf172231fc63e802318f1023e15980490116025415981750116023c295957682eb0acc04587210e2a0e2c182409582ea0252182c0210a9e10941af82b30e421c64182808b0f3e13f4183842d09fe0dc2183c71510d10c1604580212c5257bc159871519c61c142a2874f09610ace04580212bde01e4b1482350f6e4ddc3fe885b0b3249dc67b42819e9a3e4c15d8f7884d7267482c4233976208f45dc93a71735))))) (q (q (q (ReplayFast.packedGroup 6 0x48403f42a582420f8a14bc121079d09e609085ec84ef048418042738242140a138c12113bd099609088da849f04844fa424d82422542124c12112ed08b609088928447048442941a58242069210fc1210f41070e09081c2843304843b4407b824201ea006c12100190846090835a8413048419a41e78242079a0fec12105e50676090819c83d3048413c41df824209c20eec121049d07460909238839704840e541a78242069a068c12101a1033e09080ce83230b64b1d4045808a39b20c0c12112e505fe11a93ce82fb486c50440df81be1a420bad63717722eac2be8bb282db048415741558f260e7a09dc54f00421982097c049062d02aea14867b05b500ee01d846b01563d8432b812e807702ac7b092b320ce3fac01d813b215218040aa8297212241c40348093002a005c02494ed214241e421182bb013a21bc18e8e450fd20c4437c871301d208b460382e7024201a43c781e718461d340fd8c0882af122c53a8c17016e2cd20aac1551fd602ac7b092b320ce04ec85480e900ee57d483c415582aa3facacb82e482ab02ac7b08feb2566419c09d90a91756305414b8105057641c4168907881573fac055906700064242055c155027642a414d825b00f2429c0558157079902ae055806502760554018816d08d60d54428867b0d560b44178416d8156019485380f3027642a40aa829b02da42940fe90a3023a04ec01886ab089e0bc20b6c0770902296a055d0a701e604ec85481550c260a6c300825b006201e40ab83cd0156428c96281fd0d561bec8524157826a0d52055c13b215202ac83886c50d56240a055c671031253b431d8915015617e448882a482ab04ec854829b0c02096c03c90a1214e03cc42e847b287e41c41e6805b089e428a09dc6bd03ba4242097d0a1214e11ec7f5400380064bca089c3f50a6104365748d2e81df17fc26640a1842e06cc0504067811615b401080e91a92595c4a2803d08f604342ff80ef10de21ac43387e911c2223c03b861d052e435c04e9497017e0af40e080670226191c097813b0b421a1c9c4848327aa170209dc82502aa0cc41a4831121c651fc87e412f80ee1fba089c47b01d2320c26185b30912023a086c56d128a03a403b90fb2cae352423d803d22e202540ba949681df4b9c21185ff21f503ae400906e81af0a646834087a44a04141e2830d2b7d017e08484a8809f50a4082402990160b9a001c087009e0ce4194834125660434953800301d600a435e80ef00be035c15e8b011d220af404e8bfd072221047d18f9d0bfa199a06bcf491e86107c7aa405f9f223e5c20f8f8a80530ce408692b30c2a4b1c009811305cd000e9538253067e0d041948339009e185404392b3021a4b1c0098113005e0704480812106220b9c08286bf00061e84014846b01ae0c0c31d828707e603b402f8fc68007041409087930f1e1aa445a80ed1f8e353c7dc8fbf1e8e3e6c0018fba80530b9c35e92e50d7e4b840e0812103ce1e84236846b0906104c0978f59049a188cafe8fc71f723e3c6858fbd005219a434a412f920225d4afe8fc71a9e017e7dc8f471f36017c7dd41138242008426288770ad6091c3c7811281df3f1c7dc841f1f3503ae7cf8fcb1fb63efc7c98391117a4a8412440a394b212bc5d64087867e0ce430a808701d64b1c009810d04220d8c05186870d1219b40f3878f078903ae19f83392b2e021a051c08700f20ce419f81e8810f021c3438339021a021c9538615009e0ca41a0831104a6008435e83a5004e57f481d90492046411c2ff80eb0d8e107cb01817b02fe0c3c3d48219270e59fa043d2a70672043404382b102fa0084afe867d0c2a013c194834104b6094c35c86bf02420994051812f02da09cc19681df03a2064465180c50432055c10e84ef0e9a325c1f882dd060e03bc0bf8a750b522992097c253067e0d0419483390c2a4a9c0be8021021a021c15895fd0d7a1afc09086b904ca028c2f492c70026013c12d812f06fa0e0439b885305220fcc65180c50c7a1d3464b80ef055104be010850b090615c4707837b05d60822051c17d0d72021c95381210d7e09942f492c700260d0419f843f020a09dc252408781da05f410f80a308de0ce40868329025e18ec043412f88de094c30a8941004201e470784a70276120c22b820f04460ebc9d681e7037618e409786170301087e0be867d10e5028e0be867d10e603b40518329258e004c10f843d194214ac296838a843f028c0be846f04a6008419c83a30e3e082603c88711356166c3fc88cf01e6294410f8a8081474a9c0be8615102211bc31d832906724bdc96380130f1e079c076874d002a013c1a0833f0412008403c82a90922142c49a846b0ade120c224826d04ae0fcc16280b7014640ea162cb25168208e49d442a994a22a04285856f0a8629ba104c2090a32079a10fd3e314f50826271887c83234b1c009878f0a4e35b40c8964080531044014417d8c2a0b9c19c810d258e004c03c81050e7e13142b5878f250e044e1d5837d0d9d03be49a8079016e08b4248903b20460b1482080eb106203bc0be8208818b5a2c528404f86720ca41a0833f06220194b32811307020294086804f21523fcc8468f6b20fe00c41b582bd216a20a433490bf05521f8443280c52182087c27590ae843f00c43018eaa809f044c1c080a50e4a) (ReplayFast.packedGroup 6 0x425c0078042802318540eb400f9fd2027420c80572122015484e80111ebe17fc005889f00f20194979832f21061b1c12892c70026242c432923f081219a40078453119a4254244861b087d015e02a909d0bfe00447af889f121621bc3f4854b01e6015c14c906f0bae081c83b40578bfe01cca9082bd20de175c83b400ba0ca3fa40088f5f00aa427414d80090d5611ec005885d1c7a41dc83794ed015e234c1fa909680ab002435581c88087047483b400980123fa201ec0111ebd002e04e860705761132004c00909764272004c01101de21bc3f487df10ca20f42ff847b007a37147af804301e600248378c83053641942eb9077013a525c05f92f3057a08c4188923d21220cbc84186c700aa0d7c3d683df2b261b2c005808280ab17fc2c0830e801317fc0798c8301de219c3e4886f0fbe11ec2e492cf0112002402a805706ba08dc05f81c70699010e7af854b01ad004600884bb015500460978043016611ac00840b3a1324acc83285d720ee3fa415d8043025e427430086572126227c72280b3030d010e95990650bae41dc7f482bb0322055c84c8021025e427420a9093113e03bc60a80eb10de207c02141d3948a0c5a0abc12f213a175c83b92b320ca055c152861100d209e43df81bf0d0619bc84c85fb011d04be2b693330d7a4dfc94083c305b206fc10d4043a1320aec303809d089a3d7c337804304ce0c44241909b03a6019409788651005074e30881d305b21a0c01086bf0442093a0e9c06926fe4a1484e861b271219cc3558725084103ae7f49099212e03ac415875f060d03ae303886d099902ae95980eb01564262008c5d720ee3fa4959801100ca419484e8601055a04bc3f088650df20dac0748415212504be84d92b320ca0aec04e923f025e424c0e980b3212104be240812f2132425ca63909481670aec04e8e45063a0c4405942ada566419415d809d0c0213dc24190932132425c0778e4510ca199c1888187104e0704a7e92b082af3fa415d86588157055c83b80ab21264acc832889f060651a20abc0ab21264acc8329099113e055c8489469057e3fa20abc86302ae175c83792b320ca02ac8499099113e1e0c4318e3d00ee010c84e8d070d56234c0b282f129e9055e3c182cd055902ae5b492b320ca04c484e86012132144c7f4909705760afc83b909100ee1e0c431841520de0b4c84a80ab0ece055c3e3877311ae51ac355878085a70b34048407980f2424c16990770bae000446942d391ee419414d860705a61ce439781fd1b1a11ac1fc909885a7101c1698640880f1ae435f82d3049d0fd612d83f307ea03cc7f443fba96a122c440887487f31b5c7f443f584b60fcc14d80650c0a061c0b2831107ea3fa440c895520ed0fd62388fe8806f00f401b80431e790fce3a88f7087e301dc18f43e38bae329a0e1c63b00ea070a1e7c4810c261bec1e6ca4503cd07563fd87ff100a1fb40ea43c1820a04d425243bbaca247521d8c1410c221c5a1d7ce270a15011e045838306ce011a1d5c53707190ea62be8bca874b0c9c4ab439f804224ac36d41e986a60f840f44391804224ac1f2815524390e2601f85e3103a1fd440a8897064a2264928857b24ad0db625c817686d7180c21140bb817629421b2c36d0c720a4400f81e886b70084495894086ab0b1c1a586a682c70e0c143856a8227058c089434d82c64fea1a4c1630f0d06960d28290862b1f1425b8a008297052c1c540678cae019a0ffc60b00420e2207bc201062a25e465c8a6f252603dc46081ff27bd0d0607680210afe06ec1a08cfb14f62cec6598c1d19a602dc3d79351019203349118cde868306ec2bf80ed00420d042c08c23150232e466c80b70f764d4406480cd244633921a0c0ed293a2c9219fccfb14f62cec6598c1d0f5e10cc0ff841686130f5446741759f0e05d2175c1a90611046e08d846482c7058c19f892082c7058c17584e710710bae0b184f90682133c44d88b90832228c2d285a305d65a4c462434182c613f448f433f8a02058e19f8341101e228c427891f0c06058a19fc341101e228c427833f09ee231219fc5a50b4611dc19f87848683203c4518341026a247a1a0c34911f20d04462834d10d6245c45887f312010d3644e88b709c620e21a0c5a50b46200c23f834110d61db445d89350b0e07040e7892109ea22c21a4c66f10e50d062d285a3100611fc2c2433f9106227445d88b70b0e20e40e784f312410bae45188c508fe247a0e9c47f03a60c72054c0a905d50ce6b08802100ee0cd630a834c8657090443b400f813e11c40074329888212740e8431b891e0c7a033c0671a910c66006843c862f06941244307857624120f6c1ed060d05964e1831700ca0c640b24317863626b2183ca67189e31745a98c5686070aec7f44301a9ea594a0c2c2cd030a2242033c41925661fcc03392b30fe6025c1a281050602595ca14853702750c062968195083248c471186330602179c31b881b08ce127416682450abe1a042854301a462388c2f3881b19e6127416641218fe611ac95986571a92595c23d89448143048405042f3824234ca178c12114190666090819885d704843f840a78242029a171c1210ec10446090811085b7048417142b582420ad2162c1210bb5046e090811a8563048432842af82420caa0a5c12102950aa6090836480ff)) (q (ReplayFast.packedGroup 6 0x1a1c0659389259a16742cf83ed07e2064a065c68705ce03ec0458e6d009201a4b09804529e6041401e84870282142c06587f3007a1cd4045804500ee4acc1438e270fa634ec4cb859f07ee062a0a0c08b0a7a142caab851b124903ee0458e6d009203f40349613008a03ec03b81050fe600f410d808f244a1ad4037897524ba19bc08c850b129233ca011c2e700ee022c01e802300d239b402296130092050410d808f2c9a1ad44a4850a82830b9c045803d00ee008c736804901fa01a4b09804529e603ec08287f32566519c06586870c920d5c1a9859f0232265c0f0887d105e1f4a065d3892599008e17381050fe615ac35481410046032a0b7c39d06a504be04586b702dd03e600490fb064a4752073c671260a289c1664059910a184c02484150e2e0bd201ec1ab09fa016448e84f900790166010817102ee067c35e80e70c2213f407c84f90d1204bc033866d0ce2080c35b84e700b209ac5b541718042025c35c853900420d144428171125619f40cf861101ce07940c7819b032a03e427386bf049e008449586bf04fa120c22480a71a761c246f7945d093e56f2053c30d285218dc053417189fa124a073c17101ce06ae29b81aa82e3184403481ab033e05c429c92ac81cf095427e80e709f21afc01e40e78622087c0d5808b068a01a40498611033e05c4764825509fa13e429682ab007a121c9b885e70c72042c10480e710f9087e0d5808b00d218440cf8171043e065412a84f90fca08bc9be8291085e0964273806f03da2812104c45728521d942dd828a82e309542f48171052106ae27c84fd0356121c0bb868683571844337868302ef008404b41718bde1b54519416fa8ce2e1c1ab8777076e0c04b15412f80ce0084337834508ce025c0ca82cf025300840b386b72061039e49587930ac60e8c07382cc8227054437940eb81d606ac01085b302521b6414940eb835615bc2d9813b02ee06cc07587d30f2a19d406d811308be0c5410440eb8ade16cc09d81770356036c08980210b6a0a5436c80ea822749043ca937281d7008466a81b3085204ec179845f08ba126c0b8820926e2333c33a816f0e9a04bc075938d0e1e31044548112852b287c2be8a0082e30bcc0b88209848208245c1427d83ba10ba0d5c5b3027612fc49581770b6a16dc2b782ad097233642c08b3304fa333c14a8083085216cc655840510b61ff4452938d18ee0adc1bd837f03550ade561967f26ed0a5609d892b097e09f40d9869d009a0adc3f282950862129a15bc69d027a053c28486df11220a5421c845f0d210ab6539857d15010a567119371000109f60d9869d086e135471d85670f26117c2778691086a1d6c3088019137505de2d9817706da00843d141778db205da13cc77114d104360af810c84cf0f5c47f425195662e1a11bc4fd06ad01665df8bc100b2160471a8b32843f0d54b0a404d8c26528c13e86870d7a013405c82f71755013647482370c26109c009827d009a528c34386bf04a21e4c10f42518d7a00840f3878f078a085c1b183b305963e145d5423791d2184c21380130d0e29140f3878f076e09f4a5186bd09ee02e47c38021078a2b6410793ac845f1f943e5407f93de3a8a01bc793138e0dd4198807e806300dc61f8f7500623ff2110c7bd0299072604683ed0391086e3e9808e840f33ec0b08cb883fb33b46748cdb059229da0f6c4bf1c1e19820e5d52b0c6a129a015d64700560ae415f901e81ab2e1c06a953d007507260e584ff09fa4acc0e48077005300a40c3835703bf0adc5f341c9a566072c0e4884d09fe07c427e937b030e0d5c0ebc1ed17cd072e42684ff03e213f401092b326f6061c1ab877d16250726289881a8373023ca354091837202420e3c62f2a01064631886bd2c15014e3d28052814f07f498280a7091e0b5454188aa82db22fc37e4169a2124364880910307f63dca0abc08d15c504be63b8c7f096e31f2020c7d71ee100fe020803f2921047671692c8820305b40e5865c81df04040f840eb88ce31ac2ae8709244d02e627284ff09ee1a1c075813b0a5214dc29a93ad041603bc010809702764fbc05c8ac32cfe2ccc66b8cab199e3da447740b98042025c051812f017229e453f8a510f6a17d453140b9895e2cd466e8ac5017215e40408f508237046c08e812f995a12bc537411d823a29d453c8a8114a2111c1eb8c30823b12bc59a8cdd1332339208dcccd15862ccc6688cab14e6333c66c80cd045d03be20080152d0903ae3438019026a383a06bca8114f629bc9f18a508167383c34e84b481573cf47a78f5507123cea044d035206640e41c48ff88107013c09d40798ace0ed42b240738f12171a02cc4a1177a0ea45e64057819e0e740ef40558622046c0c34043808621fc2bd857919b1010e668879119e9006630984270026006452280430d7e1a1a021c2c50a3e079c4df8168807b1a1c9c485cd0a6500461ce8556801f085c443400980124262005d23b29c500267f4803d0016427435e80f30012424c37d909708e21af495390650c1a106c8378059052a4b3c3ed87e30df2240c83b400b801e002484980f30062184c953800b20ca425c14d8c55198a19bc3b5909520de489445683ce801f002484986ab00161bec84b400b8012424c95390650536180407984710dae41dc03b8a5880130024355800b0022) (q (ReplayFast.packedGroup 6 0x19c35a802d2c1a1f4c3478cad293a337a041c08b014a01dc3ca811126da1eca033c0672bde022cb14823503fe041406c880b2cde15241e983fd10b223c403b936d2bde07fc2a483d309622d1c3d987af0e9a06ec3ba406780060414163834b101601dc25294290d5219bc0378075251a4c8c5c1806707da0cec34380510a161164a994067820a01dc252866f061a0156991805480bf07e445f8b6880ab01dc5c1868708d64d8c9b68129037607e41898386805b58340969626801b017c29b802d042e000c006808b00ce156402a92230d7a21e401380710d3615fc3ea40678a6e00b405681350cde065c10b8003001a022c49584690d3a0144253806707da218c112837b0872021a033c13500a20c8424180ad0cde11a403395fd091e0682033c2170d3a129c2888439029a11ba02fc02d042e224402f80558d7a14dc01681bd01160a0c00695fd07d2065c29b802d00063e1432a80550131017e29c808b001a14dc01681a3042e224403881ff0376089c467808301ad01560cb8537005a000c0068539042e04d44488fe309ee184c10581a3011605ec076807103fe089c46780d7010606ec29f81bd00ce139427e83e906b61d1401d84910d7e015402f40998d721afc10b820b000602641c0874107da015431f40998116085c35c84a70d7a01c4467813b03fe03b435f81050346000c113933f01ae0ffc42d88fb010615bc0dd8265037a14b412b83e92c8607f44f1958d04d1020e0b08417167500b635e8003001a022c01680ed0a6e0414038819d0f060b5c0728f85119e2d1c0dd8e3701ae1d0c103407181da0d0419f963901ee340c592402d801a2e6c29b898e801b1af411f8537001a00b403887e50106000c082817505ae13440d24071811600b4006853703660c840f681b1042e224451c8393107612ac5278ad1293a08e4a168cee805b00340018537032e022c49593fd042e06bc0d681b1036600b4028896b04f601c41f281b502e202643a083848133119435f86b9034e367a038c02d042e0dec0a184a7036619f46d38e66805b06c433e85bd0366085c10a808b047e19fc0018537125604d42428177112207c41bd8381076e089c1e284e504ea04e4038839304d61c9c37b86eb026e527401640719c6e233c305852507fe07f447a802d8f9e216a006c003047e065c045892b00e219f433f81050d7e1ae40b9800d05c605fc10e87830b4e026406e806f0a3600b4028848503de05da016c02d0c5a284c1ce83e482ff08fc0e8817f063105ce10b81af02e625d40e1813500a105fe44888ab090638b2038c1050d7e1ae411f94d10fca05fc21d807b0a3e01c20bfc23f094a19bc90c800d065105de242876f03d505c6ae38ae280db0a2c03681ca82df21241f4415d800211bc318822082af08d41c7805c82ab02041ec8837024e07520a6c6bf04c9050634e84a7041e421c2c582b4800f19e4003413385ee106cb02412f8c2a20d45144129abfa0ba40464121a5b24aac65f84bd1995047e247806e818f18bc978403382ba031c260817f288600cc69741118116029419540fd90c60f1207dcbb90afa2ecc32682e726ea2ee42c18aec81e34a74457936a81cf16bc0d4825d0c15038611c8a7a819707fcb1c40c3a35a3e9c8d5916523620fec8d440a780a224ba050c33b067a142a049c69d073d023e3c4815480731e4c01c4069852e0912033c5f7046501663ab865e80931e6c158403d9256047a01cc78b022100a611883de80470fb40b783e8800b12ec08287f3256600f401180210d721afc04b8885068a05ec0ca818f005201a40478067024200244a28c050cfa053401c81cf0a5a00140248059091e03840ed81c8800b0eec60280092cae0e6c6a4850b04ca108c270886f10d614fc9b187f71176162400285870dd248ba047c0230042025c0cd8029011e01a40c781950fe600f435f85c70042221435c8105058e0d2c95980930cfa19fc14184a528521aa405380c300d64b5c3ae82e28127008435b812928ce07c40f48b86811f008c35f8021012e066c03485c70052063c0ca8345020a1fcc959803d2702374c38d809280d300a40118021012e063c0ca83450d7e1ae408287f3256600f429b852d00d2023c6e9809384ae019c097408f807a4acc3f9810500461ae435f8021012e065401484f70a6e0e6c2b7817b110a0024047831106ae0edc07381e90d520a0c06b86cd1a92251405b89ea811f00f495987f3020a008c35c86bf0042025c0ca80290a6e14b40348885061605945c3965700ce4f6c0d440698bd2069c71187772852059417540298046008404b810505ae00a40c2856f059a01a404986b90fe61afc01e818f033606549598537011e4b3412485e90c72282c1b88071030e055a047c10505ae023c09981e10b3a0d5c09d81b52359023e2cf83ed030e18fa014c0230042025c08282d7059a1ae43f986bf007a10540cd8195110a4acc28586b528521d542e3852d0142138407882a30ba61554101836502762ccc3bb946704f240c2011d2b3007a0b9c045807701fa53cc01180cb00d239b402296130092023c2e3868727121e24966850b0d6a1f4c43e899707ee03b4014408f85ce008c2e1808e8197008c17380770ad61e34047d35f0d0d008e1738077020a1fcc95980230196595c354808e81970b9c04587f3256600f402280fb28ce) (ReplayFast.packedGroup 6 0x59fc07d829b017211e202ac03f005a001c3e0800f0d72001400680470bae2c04651805525c22d2c1e580272bfa3d1a02ac74d0ade09b2007c00726ea00fc0018005000e017c9d6820d00aa184c27f84270a6a21c405c801529e20eac08a831b001d015601f802d0006015202fc005000600fc01684f700ab009c46496310ebe021201fc0070b2e00fa029caed17622e6c5dc82e516f100fe00393ad041e00b401f83c50d7208343e085370cfe19f4495853510e222b42ef82fd193a1d94b2192bd09ca01e201fc007020a1ae435e87c10fe614dc00193d70cfe11ac35585b3005a24ac2eb80470a6a21c41d58287062211bc04781dd07d257f4069839b00a6328c18f802b007e1f447fd8399190500fe0e287a6800f017cb328007000600fc02a80051f0d015603183b7000e175c02a8003005a01bc18f8ca280df1fcc7bc8f9305720e4a031c00700aa00fc3f985d7000600b4024828103190126651804901020b0c53d93c114dd01261618ac927822af2023c0cf0446052c146403f800e2bd2007c1f10399001e0828047005a233c01f823b000e012403184830902017c33f96650e2e003c00a801d004a116c05782f50f1e38dc13a86550d7e079c3a685250132201c3d782570ae6099426b8ac919d2048c086400f805a011c2d7803f000e018c024805f0cfe19f4b32846900de003c2ae89890a79003e024966500be018c003803f008e00b42d7867d08d219fc38b809709061204001892b0e121afc007892b04ea02642ef82870c3d01be33e84690cfe1c5c016809709061204001892b065a135438481e70c3e003c1439640801f0b74404800f01420f9a023c03f0092018c02f9665005a24ac33e867f060a116422b869d012e120c24080030d7e011c29e8105071a0e2c0528ca1055e1aa2023c02d12560c140f386bf0d3a1d04295802d000624ac08282c7285201bc9b892bd21ce0abc4888439008e054c1304047812e24ac1c194d5141202147c2921b05c900fe02a805e800f0124031805f2cca00b43058b69008e116422b8483005a025c35f80070cfe19f4001802d125604141c1838b061a25a40f390e7007e57742ea40078cfe00b4495867d012e116422b869d0906000c0829429000e1cf42ef88ad0d523e2487382af02fa1752003c69d005a025c08294290cfe24ac33e85df08b2000c1c680a50d524af487380070a7a148415040a5a8521a7422c8483090201d4143827d02a6029a031c81b00be1fcc00686b90d7e012433f966508d6000c016860b0a4a018c13a89750bae02940828099050a0df416f825681331494467894d10b621141c5809928a214ac0fe40a592ea182c0d480e707b605a408283e507060aa4143839080c700b402f85250b5e1fcc35c86bf2cca000c031933f014a06a4073824f0dd20d0a052c02d00c6017c292860b0fe60034b3280030b5e233c1ea8f85074a14f2031c02d0092017c29285af0c161fcc00686b90cfe19f4b32800312561c944b481e70e9a0294188837d020a233c11d809907aa25340fd93a91f0a216c42c833b114a21144168fe3015a0a7c87382c10136092c12f852b03fa4e342dc940728a2102c031810f0f9a222a056c56f05ba085c10781eb168e06ea052c02d0092017c29285af0c161fcc006867f2cca000c49581a907b63e1408283e507061b9c1ce9299122102662d68c7c810f16449d38e3680bf00b41734049827600b425f80b900aa017c0244067a88a0c841d640498d7e1a74082881b0d520c8ca1492bd0ec60124939405f8d7e1f94a68869d000600b449585fb293e0acc337842f094e1a2403a93712a561e3c295838d029601a412688ab02a21ccc4dd8553254501560168047a6f6003201fc5d71f1100b604580a5020a03643588205007e15bc088802100ee011c2b5802d0006022c052960b0d0e11ac4a484830caa03b4065831f00561e94596829b02d100fe04580a5008e008403b856b007e0e2c1b4810500be1954b0f8361005a000c0fa83cf0cde015202fc02100ee011c2b5808b007e0e2c001802d00be008403b80470ad6022c01f838b06ce041406c8247115602949b6405f818214f46958732807f011c11180210d0e0444076802100ee011c2b5803f06fa48943e98793005a1e2410c846b01160294001811100be0f0c295861304d22d2c29a8725062205b4033864f0479019e0ff818c80bf0a94116403f804201dc0238105005a0624045838d02c609cc02f802d0006008403b80470ad6022c1c183610222023401d8465020a058cb058359071a0294111866d0d06184c01f953f162622fc0e7879c80bf008403b8105008e022c0b1960b0ad60e0c1b0838d022200b400180a50246088c29585350cda01bc34185e1011a017c6b9863f0fa609fcaf785492c5212c49f187af072e33a202fc08d0376017a023c08b014a0cac0338003005a18ac08282d9011602940238f852cba00847c38083abde15241e981fe808f5974346810501b2022c052804680cf041406c808b014a0812023c021176a2e6c57686b3040a2cb2016c0830116029403b802126da21dc2b5820f0482011c193802d0e8e0fa2016c08b014a21dc041802100ee0904123822926da0edc016856f0d0e1ecc4a4874d04da081c0908807196500b604580a510ee083c041802100ee15ac023833b067a091c11483b70a16)))) (q (q (ReplayFast.packedGroup 6 0x1af4110844905ae007c2f4863b0a46009403983e10b3a084a039c02100e205bc05d8525119e06ec2a140258006008404b80010cfe09bc00992f3065e005487386bd0cfa088400f85e90c761e2422482d71256148c9b0816f0b2e21f200fc0211256023c14883e927ae00d200bc67f002e09bc00180210e22000401280170f2a1e243c9867d0cfe24ac00f83ed07ca4f5c48693010c7614f426c83c8803f000c01087110002007c01280170f26100ca7580030f260084388800108de057431d813f00460d4c9eb81170fb1015681b86ed2059012eafe83e90d59001e01f871d012a0a6c86b894b21ea001c879403f9e8a3e3415d8f708053012c00184fd06a600a435e802d8032000c3e093610a6e02341f681c901620352014c04b0d7a012c00184fd06a600a420c802d035200fc5c34035a4ba28cc29e402d8032120433e8021000613f41a980290c26383c2528891043a0cdc28280350006134cb0882510059012e00184fd06a600a430988350d0e240c242804b00aa132c0da81de80c32e3c5c685731715012e34384850c26240c41a800309fa0d4c014804b243a132c0da81f103ad012e37d934a805313f400184ff02c9006e29a801b005212c40108524803714d409d801b0372230ca3587990a91006e29a813b004202ec00182210a021ef429a813b08aa19fc33e89690006088400d865b02161d3437f81a90dc60084292853900c22b2402588ce80c3008429a85250276167422a87bd2b2e000c33f867d076e08844b4801b0dc61bfc32d810b07d61d340f5822903f616aa014c535027614e40e080610e821ce437a86ff0a021cbc27c81a900e60084331846f021607fc3a68029159229ec3688155016e08f47f84073ac52049c00440618a5614d429c80732b4a08ac35587ab038204ec39295ef01064a749f1885b19d21ff40af937703064e6409186d1024a018403e8cdf0d1e1aacaf7929d10ae20cc42f885510b6211450781c1010608aca3581b90f5604ec0ff88eb001a0a6c321829919de318ca2893350b2202d463e8c430a164db424388cb06fa0ec417c855d07c6469a030d3e319be1a3c94e885f10aa216c45288eb001a33bc2c8850b0992145c3bf870d0e1601840fd40738a6a04ec03c858100e615d203cc535027633dc039c003044101be5288a6f150203c453c406da85201b2032c0030c1204ca031c0eb25b1017e317858f0aa1016e04681b10369015607783ec803313f400c40399de60cac00182e702a24f0c27d84ff027a053c4958ef3028a0704000844f2a560b644b7803903c600041de809b00ea24ac32a86db029259fc7d48f451ee21e94303831c80730b9c779803901a222ac0d7814f09fe0ef4000403980aa3bcc0a28215041a071c2908ca90a7a00e40df826280ab090c02d80551de60c6401c82710bba587c17393d70331015602d8105058e0d2c1218ef3028a14bc29088ab12ce0e3402a405b835e06c4294811f0209015608280d901ca0b9c9eb86c0809b000c02a403f809a00fc00192a700ab58140c882f6809b00fc0018131254e125cb2b4043874e0e841a7403f800646da016c005005900d640d8090805b006427f800307e600d40168043090a1204272803f1f62000c7d9812b0011010e00c848509023f840328fd5025613947ee403f9fa63d941c48fd0806b006427f800307e600b424284811eee3d5c7be812b09ca3dea016c4ff003212147a884e50155006627b80b90032195c02686131fae3d3423b94d71f9d00669538019000602e487b40198cae184c001825b006a006405c86bd0265006627f8003006a0024016825b0cae006430996110e3a470407c91d500b6181427291d10212175ca6b8095081a471a01ac04d01f613dc05c8003239500b6001802d017213dc8e5402d89fe013400c800309ca00fc2b78601053600d412d80090bc60c941c4802d102a207440b91bf088a1f1c3ee87c9054e16fa01fd03908fa473a016c00901120e2423b91c48057085c10780730ad1003e0ab937700b61ebc1f7967328c6183c38385fd2986188437288d70f921f1c46686c911b21a4c1a4400d81e215342a093a68017038c06f8462800f027c334800a800700b41738007020a003ca1480030a524dc2001c007020a003c25287c10fe6000c01f94290852003419186a925be117c1f682db00561cdc1d280428057003c08284a500061aa44319429000e1f0401f832308be0b6c28785c50055010e5db8b9b153a055c5d7400f800e1fcc0068003007e1ae4082800f00aa017ca6880430d1253c452283cd0d46088c391821726ea329a021c02d007e010c023405f807e1f9202ac52b074a1252023cb6917562e6c52c8bb9175a028c39d40438c26177400780070f821fcc00686b90d7a000ca8b83b7007e00b4015856f0b8a2324021802725be12d41df8ac319a233644238caa808701ecadf80fc8057001c3f980032a2e1af401f802d27de009c464400f800e1f043f9800d020a1ae435e80032a2e00fc01685d705ae011c52285dd0a3a527c45582430b8a2d1c01380430faa014a001c6bd000a0034007803f000e1f0435c8105008e0b5c336800304864b7c3f294d1081e1d92001c00f020a0b5c00387c10d72001400680470bae000c01f802d00aa0c7c3d2802b004e017c0fc85c50fca03b4a4f8ffb11560a6c2ad805280bf) (q (ReplayFast.packedGroup 6 0xac53e80f3007214d467e40398bca23bc014402b8b1a11ac29f85b310ae20cc42f888910b622940748005040a1cfc1ee84c7019200ac6228cfd111a132434b93c5266a1f1c91f944d1c3e49b424c4037967a335405e8c1e806b08d43d785e5243e217c4638b3d0063123467b402d846a1ebc2f2921f10be215459e802d19ee344c006c00d19e100b611a87af0bca487c42f88c7091a2cf2014c52919d5009e01380210c2a20d403b800526da28a2013c0210d0e00141298798804b102400980e9013a12b409280be8047008430a82ec803f185403b800500421a0c343866f08d625d406140138006004a00ec247000a21da00ac0050655004e00280150ada2da4009801d22b5005600a807700420cd400ec10501b2001400e85d7004232a49b680ff020e090409791ac803b0014082873f0725005e81b80770129005603b96528027008403282f6800300041734011800646c2005c06319a5000635e8023003a001400580170022008400181052852009429b800118462d045408bb9159e02dc3bd4001806e00440829429004a4eb411485370006000424381f701da09d40108013166a25b45928a5115222bb406280cd0f5e0a749c88fa91f1a4de42ff815902b61742009c037275a08a429b8011020a50a40018001090e07dc076802100262e6c6568c0914de2af400a80cd06a2020412d87eb01e9004e01b93ad045200440018001090e07dc23580210d56004c00a8b690062296200ac0ed090e111423580b10e3a14541f681cf06221d64004801f020603cc037401380220414a1480030002121c0fb86bf0d7203b433e867f004224ac22592c7002600540c0887d0e9a05bc9d4803b039e00fa012c0370042000c05d860b0a4a16bc46782010f5e4a7442f88c7091a29ec05b871d04b6318a00bc00b006e004400e80210ade120c70780ed002e02ec29288cf0402021a00bc5970039002e00e8027003a4f5c01080370006004435e8005005a008c35c800b0b5e1494495867d0cfe0c140f3874d005208ec467802510fa07ec00a86e304de005c058402d828a0472014c023003a121caf280211256007433e867f27ae0c1411d803708ae00944678525004626440018005000204140f3874d0eb607ec14486e30d2226ea005c0211256002c2534027a7ae00dc00880210ade120c2ca8e0f1c6e182c29288cf004a23d43a980e12751008e00e84ff000a1af427e81050d7e1ae49538029034e11bc01b8011026a383c242846b0042000c0139361275a083c01183570059008e011861902160f12013c60b0b5e58441688006803b00d429b8011006a050401a80370032004401c8021004e00f400e80ed05fe0fa4025903f296640ea00ec0350032000c00880390042009c01e85b129ce00740548001007e00442d8866f0006040c1f68d8d0fca05bc2cf8290807f5114afe9028807b00f401b80210a52046a01ec011016500e69ba8035802200dc09d87e50d3a129c00c82b3000600d201bc0370022013a01bc005006e4a9c0108019009a00e452c40378d7a1afc0018001004200dc17b861525e609bc2258015206200f4a738027007e2394b3f8fae807f000c96a816b047e074a01ec00300020bdc979844b0c2a09bc00986bf004224ac35c867d0302175c8b6803d26c203b48d683470a6e005a01ec003004200f496a93fd00e100f61c98faf057a012201bc02114b200dc01cc03905ca4f5c1414039975a03345dc814717361ebc9a840378042011a008c6bf0d72000c0088655000a000400c867d09fe121424084e506ee00dc2e78029034e11bc10883330ace1d941ce8236804b00942924037806e4bcc00880390c12017a01cc00500220084001874b0032121427f865506ee00a4b08802d03e616bca338061239500de008800309fa195400086b90d7e48c4295824e8023001434e800300821afc021863b26e248944ba844f2a02147c12c813503ce19fc30a8069002200dc01c812901621cc2008d3710c76000c35f922504b2185433f925d034e147c0f38021125625d413e81350cde01d49428041089e169c41780112c32061c01e803f05ed010e00183c10001010600186090d760404063866d04ee01fc91280010b9e13fc014403f800619bc3448615016202340da805b00ce511408c82430eb21c741b7847b165500f633786890c2a48940108003007a58640db8b89235a15848d3403d800600e40b39631205100d60028000804b0c24305401f9ee200fc72240178f2a1e243c983b70cfa19fc010892b0d56000c00f80170b664d841f683e9004624343ae804324e6009402c839b006a09d4022803d05ee1c740828759050e320c1e380f3007d00f60108052806300c401f837301e6015201ac02100060004331806b287a00f200bc01f0f2a1e243c9867d0cfe000c00b83ed07d2008c1ce875d008649cc0128059004224ac04b810509f600d4186828303761452012c0211256194c11040178042007c00b87950f121e4c1db867d0cfe000c35e8221004a50f44c8800104ea01cc02b892b02e200d417080410aee26c2039c3e102a2204c1a9402580061af400f801700e61674110879510fa009429e40738ec6165428c8e1707c900962ce8021125610dc00580930d22129c69f83af00a1007e3a6867d0cfe008449580032a32025c13792f30002004c00a832f21ce) (ReplayFast.packedGroup 4 0x22c29e80170eb200ac912828f0a3e002c07680b08017022c00e884306ea0bec1db865500ea0074002825500261c7423d800b0db6014419883ec8017004c010800b2bfd00ae00280170eb200acb2e87d28057022c00e853d0a1a008400680050026483467186471f6a470487d92e710ca1f1ca4586270c4a107200bc08b003a14f4010800d002613940158d6d00da07fc6718647002d00ae00980b9090225d2014c6a10d4a18a2007c0031f4d00361738cb5001e33dc00680292cb6307c39492d88053004c002800f0f8a1e6412081d8801f33fc65a800f167a00341338cf0801f1f140078a7d000a1e640158cd4801f14d467e8cb50a6e2b2c67f8a151432003c014402b996a14dc5658235001a33c467f83b9183d003e11a805d10b623ec45287fd10c24ddc040800e801b3c3c65a8cff14fa022c5658013000a00342c9802b02263172015c08b1596004c00687c5000a1e643d783d12862216c47d802b0a5214d4675950319f900ae009806319ed003611a87af0bca487c42f88c7167a00c459e800d16f205e411a87af0bca487c42b884b10b623ec42288a50ffa218450a8a190a52162c675853519fa23bc0078703289a0204264803328ba0bbc1ca8c98801b08d43d785e5243e217c42a8b3d001a00d411a87af0bca487c01b802d19c2))) (q (ReplayFast.packedGroup 2 0x1e03b8005003a004c010800b0012006437d846b0bf625d400381fe8013095400480130e7a006c01487d28017009c076801e801300240028338801300140058027254e4b1c03b844b26da00bc00480232bfa00840068013000a022c814800f002245948d3847b0be6190c1bc886500fa0092005c005003a) (q (ReplayFast.packedGroup 1 0x2e6c08292d926c6279a004c0072c6200160028007003a004c01080db1659001e00a8006800b090400280fe800f00140108077000e584430a95990ad5) (ReplayFast.packedGroup 0 0x4001856d003a00140038bb2800b00140108007003a004cb268b2d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36002 : (runProg 6 (evenMask 217) (s36002,get4 s36002 0) p36002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h28 h36 h70 h84 h86 h88 h96 h100 h104 h106 h108 h118 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36002 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R (R Z6910 u70 70) u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z736 15),(R (R Z4554 u36 36) u100 100),Z7763,(R u15 Z736 15)⟩,⟨(R Z1629 u28 28),(R Z5355 u86 86),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2545 49),Z6196,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z158,Z3665,Z7081,Z158⟩,⟨Z940,(R (R (R Z4867 u36 36) u100 100) u126 126),Z940,Z940⟩,⟨(R u118 Z1956 118),(R (R (R Z5616 u36 36) u100 100) u126 126),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R u118 Z2800 118) u126 126),Z6436,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨Z406,Z3864,Z7239,Z406⟩,⟨Z1268,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1268,Z1268⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R (R Z5788 u36 36) u100 100) u126 126),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u106 Z3011 106),(R Z6603 u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z587 u44 44),Z4184,Z7443,(R Z587 u44 44)⟩,⟨Z1436,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1436,Z1436⟩,⟨Z2364,(R Z6052 u70 70),Z2364,Z2364⟩,⟨(R u63 Z3239 63),Z6764,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3498,(R (R Z6959 u28 28) u70 70),(R u65 Z26 65)⟩,⟨(R u79 Z753 79),(R (R (R Z4588 u36 36) u100 100) u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5380 u36 36) u86 86) u100 100),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2597 49),Z6236,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3706,Z7118,(R u1 Z206 1)⟩,⟨Z1025,(R (R Z4941 u86 86) u96 96),Z1025,Z1025⟩,⟨(R Z2024 u104 104),(R Z5679 u126 126),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z6468 u28 28) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z455,Z3978,Z7287,Z455⟩,⟨Z1306,Z5134,Z1306,Z1306⟩,⟨(R u108 Z2224 108),Z5864,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3063 127),(R Z6652 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z612,(R (R Z4250 u84 84) u126 126),(R Z7617 u104 104),Z612⟩,⟨Z1482,(R (R Z5262 u84 84) u96 96),Z1482,Z1482⟩,⟨Z2401,(R Z6079 u70 70),Z2401,Z2401⟩,⟨(R u127 Z3260 127),Z6812,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3560,(R (R Z6985 u70 70) u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z786 79),(R Z4720 u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1815 u100 100),(R (R Z5464 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2656,Z6278,Z2656,Z2656⟩⟩,⟨⟨Z270,Z3759,Z7167,Z270⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5008 u96 96),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R Z2052 u36 36),(R Z5738 u96 96),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u88 Z2903 88),Z6519,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z496,(R Z4078 u96 96),(R Z7342 u28 28),Z496⟩,⟨Z1329,(R (R (R Z5156 u36 36) u100 100) u126 126),Z1329,Z1329⟩,⟨Z2300,(R Z5956 u70 70),Z2300,Z2300⟩,⟨(R u108 Z3113 108),(R Z6716 u70 70),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z671,(R (R Z4332 u36 36) u100 100),(R Z7657 u28 28),Z671⟩,⟨Z1505,(R (R Z5284 u84 84) u126 126),Z1505,Z1505⟩,⟨(R Z2479 u44 44),Z6118,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3298 127),Z6833,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,Z7037,(R u1 Z103 1)⟩,⟨Z885,(R (R Z4783 u84 84) u126 126),Z885,Z885⟩,⟨Z1918,(R (R (R Z5550 u36 36) u100 100) u126 126),Z1918,Z1918⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6322 u104 104),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z343 79),Z3823,Z7199,(R u79 Z343 79)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5050 u126 126),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2135,(R (R Z5765 u36 36) u100 100),Z2135,Z2135⟩,⟨Z2961,Z6548,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z524 15),Z4136,(R Z7416 u104 104),(R u15 Z524 15)⟩,⟨Z1369,(R (R Z5194 u84 84) u86 86),Z1369,Z1369⟩,⟨Z2340,Z6016,Z2340,Z2340⟩,⟨(R u127 Z3165 127),Z6737,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z707,(R Z4470 u96 96),Z7696,Z707⟩,⟨Z1532,(R Z5327 u86 86),Z1532,Z1532⟩,⟨(R u113 Z2527 113),Z6159,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,Z6880,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3458,(R (R Z6920 u28 28) u70 70),(R u1 Z8 1)⟩,⟨(R u15 Z741 15),(R (R Z4566 u36 36) u100 100),(R Z7820 u104 104),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z5363 u36 36) u86 86) u96 96) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6204,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R Z167 u36 36),Z3686,Z7099,(R Z167 u36 36)⟩,⟨Z962,Z4894,Z962,Z962⟩,⟨Z1977,(R Z5654 u96 96),Z1977,Z1977⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z6448,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u1 Z415 1),Z3874,Z7245,(R u1 Z415 1)⟩,⟨Z1283,(R Z5084 u86 86),Z1283,Z1283⟩,⟨(R u106 Z2182 106),Z5807,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3025 63),Z6616,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4190 u84 84) u86 86),(R Z7567 u28 28),(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1444 u84 84),(R Z5226 u84 84),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2373 u42 42),(R Z6060 u70 70),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3248 127),Z6775,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3521,(R (R Z6971 u28 28) u70 70),(R u65 Z30 65)⟩,⟨Z758,(R Z4648 u126 126),Z758,Z758⟩,⟨Z1765,(R Z5386 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2610 49),(R Z6248 u28 28),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,Z7125,(R u65 Z233 65)⟩,⟨Z1048,(R Z4946 u86 86),Z1048,Z1048⟩,⟨Z2029,(R Z5704 u126 126),Z2029,Z2029⟩,⟨(R u127 Z2852 127),(R Z6482 u28 28),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z473,(R (R Z4009 u36 36) u100 100),Z7296,Z473⟩,⟨Z1316,(R Z5140 u96 96),Z1316,Z1316⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5886,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3082,Z6664,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z632 15),(R Z4263 u86 86),(R Z7634 u28 28),(R u15 Z632 15)⟩,⟨Z1492,(R (R (R Z5267 u84 84) u96 96) u126 126),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6088 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),(R Z6819 u28 28),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R Z6991 u70 70),(R u65 Z65 65)⟩,⟨(R Z810 u96 96),(R (R Z4741 u36 36) u100 100),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1879,(R Z5505 u126 126),Z1879,Z1879⟩,⟨(R Z2668 u36 36),Z6290,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z300,Z3763,(R Z7176 u28 28),Z300⟩,⟨Z1148,(R (R Z5017 u36 36) u100 100),Z1148,Z1148⟩,⟨Z2083,(R (R Z5749 u96 96) u126 126),Z2083,Z2083⟩,⟨(R u49 Z2926 49),Z6524,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u106 Z500 106),Z4100,Z7349,(R u106 Z500 106)⟩,⟨Z1333,Z5166,Z1333,Z1333⟩,⟨Z2313,Z5972,Z2313,Z2313⟩,⟨(R u108 Z3117 108),(R Z6721 u70 70),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z684,Z4408,(R (R Z7667 u28 28) u104 104),Z684⟩,⟨Z1509,(R (R Z5302 u84 84) u126 126),Z1509,Z1509⟩,⟨(R u49 Z2509 49),Z6128,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,Z6840,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,Z7043,(R u65 Z117 65)⟩,⟨Z910,Z4817,Z910,Z910⟩,⟨Z1923,Z5562,Z1923,Z1923⟩,⟨(R u49 Z2719 49),Z6338,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z353,Z3831,(R Z7220 u104 104),Z353⟩,⟨Z1235,(R Z5061 u84 84),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5775 u36 36) u100 100),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z2978,Z6559,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z543 79),Z4144,(R Z7425 u28 28),(R u79 Z543 79)⟩,⟨Z1376,(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),Z1376,Z1376⟩,⟨Z2344,Z6027,Z2344,Z2344⟩,⟨Z3184,Z6744,Z3184,Z3184⟩⟩,⟨⟨(R Z718 u70 70),Z4494,Z7709,(R Z718 u70 70)⟩,⟨(R (R (R Z1550 u86 86) u96 96) u126 126),(R Z5331 u86 86),(R (R (R Z1550 u86 86) u96 96) u126 126),(R (R (R Z1550 u86 86) u96 96) u126 126)⟩,⟨(R u113 Z2531 113),Z6168,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,(R (R Z6889 u28 28) u70 70),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,(R (R Z6925 u70 70) u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z745 79),(R (R Z4574 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5369 u86 86) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6212,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R Z189 u100 100),Z3691,(R Z7107 u28 28),(R Z189 u100 100)⟩,⟨(R Z967 u84 84),(R (R Z4911 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1990,(R (R Z5662 u96 96) u126 126),Z1990,Z1990⟩,⟨(R u63 Z2815 63),(R Z6455 u28 28),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,Z7254,(R u65 Z434 65)⟩,⟨Z1288,(R Z5104 u96 96),Z1288,Z1288⟩,⟨Z2204,Z5823,Z2204,Z2204⟩,⟨(R u127 Z3045 127),Z6628,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4210 u84 84) u96 96),(R Z7577 u28 28),(R u108 Z601 108)⟩,⟨Z1452,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1452,Z1452⟩,⟨(R u106 Z2379 106),(R Z6067 u70 70),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3252 127),Z6783,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3533,(R (R (R Z6975 u28 28) u70 70) u104 104),(R u1 Z36 1)⟩,⟨(R u15 Z762 15),Z4694,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),(R (R Z5396 u86 86) u126 126),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2624 113),Z6255,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3737,Z7136,(R Z244 u70 70)⟩,⟨(R Z1071 u86 86),(R (R Z4956 u36 36) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2038,(R (R (R Z5712 u36 36) u96 96) u100 100),Z2038,Z2038⟩,⟨(R (R Z2881 u24 24) u54 54),Z6495,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4048 u126 126),Z7321,(R Z484 u42 42)⟩,⟨Z1320,(R (R Z5147 u96 96) u126 126),Z1320,Z1320⟩,⟨(R u108 Z2275 108),Z5915,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3101,Z6692,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4274 u36 36) u86 86) u100 100),(R Z7640 u28 28),(R u79 Z647 79)⟩,⟨Z1496,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6098 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),(R Z6823 u28 28),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3595,(R Z6998 u70 70),(R Z87 u70 70)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4758 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1893,(R Z5533 u96 96),Z1893,Z1893⟩,⟨(R Z2673 u36 36),(R Z6304 u28 28),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u15 Z318 15),Z3771,(R Z7181 u104 104),(R u15 Z318 15)⟩,⟨(R u88 Z1156 88),Z5021,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2107 u42 42),(R (R Z5756 u36 36) u100 100),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2943 113),Z6536,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4117 u126 126),(R Z7355 u104 104),(R u106 Z504 106)⟩,⟨Z1337,Z5179,Z1337,Z1337⟩,⟨Z2326,Z5988,Z2326,Z2326⟩,⟨(R u63 Z3126 63),(R Z6727 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z690,(R (R Z4432 u36 36) u100 100),(R Z7675 u28 28),Z690⟩,⟨Z1513,(R (R Z5309 u84 84) u126 126),Z1513,Z1513⟩,⟨(R u49 Z2515 49),Z6136,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,Z6857,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,Z7057,(R u65 Z128 65)⟩,⟨(R Z914 u84 84),(R Z4855 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1928,(R Z5583 u126 126),Z1928,Z1928⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6404 u28 28),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z364,Z3847,(R Z7228 u28 28),Z364⟩,⟨Z1257,(R Z5065 u84 84),Z1257,Z1257⟩,⟨(R u106 Z2170 106),(R (R Z5780 u36 36) u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2990 u42 42),Z6568,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z551 79),Z4158,(R Z7431 u28 28),(R u79 Z551 79)⟩,⟨Z1388,(R (R Z5204 u84 84) u86 86),Z1388,Z1388⟩,⟨Z2350,(R Z6034 u70 70),Z2350,Z2350⟩,⟨(R Z3199 u54 54),(R Z6752 u28 28),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4512 u126 126),Z7727,(R Z722 u70 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5340 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),Z6176,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,(R Z6897 u70 70),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R Z6936 u70 70),(R u65 Z22 65)⟩,⟨(R u79 Z749 79),(R (R Z4579 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2577 113),Z6224,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3699,(R (R Z7111 u28 28) u104 104),(R (R Z193 u84 84) u100 100)⟩,⟨Z980,(R (R Z4921 u84 84) u86 86),Z980,Z980⟩,⟨Z2003,(R (R Z5669 u36 36) u100 100),Z2003,Z2003⟩,⟨(R u127 Z2834 127),(R Z6462 u28 28),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R Z7274 u104 104),(R u65 Z447 65)⟩,⟨Z1296,(R Z5127 u96 96),Z1296,Z1296⟩,⟨(R Z2214 u44 44),Z5853,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3056 127),(R Z6640 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z608,(R Z4230 u84 84),Z7587,Z608⟩,⟨Z1478,(R (R Z5257 u84 84) u126 126),Z1478,Z1478⟩,⟨(R u106 Z2387 106),(R (R Z6074 u70 70) u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3256 127),(R Z6806 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,(R (R Z6981 u28 28) u70 70),(R u1 Z40 1)⟩,⟨(R u15 Z766 15),(R Z4708 u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1810,(R (R Z5414 u86 86) u126 126),Z1810,Z1810⟩,⟨(R u113 Z2635 113),(R Z6266 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z262,Z3745,(R Z7154 u104 104),Z262⟩,⟨Z1081,(R Z4978 u126 126),Z1081,Z1081⟩,⟨Z2045,(R (R (R (R Z5716 u36 36) u96 96) u100 100) u126 126),Z2045,Z2045⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6507 u104 104),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4058 u86 86),(R Z7335 u28 28),(R u106 Z489 106)⟩,⟨Z1325,(R (R Z5152 u36 36) u100 100),Z1325,Z1325⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5938,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3109 108),Z6708,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4298 u86 86),(R Z7648 u28 28),(R u79 Z658 79)⟩,⟨Z1501,(R (R (R (R Z5276 u36 36) u84 84) u100 100) u126 126),Z1501,Z1501⟩,⟨(R Z2475 u44 44),Z6106,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3273 63),Z6829,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R (R Z7018 u70 70) u104 104),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1901,(R (R Z5546 u36 36) u100 100),Z1901,Z1901⟩,⟨(R Z2695 u84 84),Z6311,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u79 Z334 79),Z3794,Z7191,(R u79 Z334 79)⟩,⟨(R u88 Z1162 88),Z5042,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2113 106),(R (R (R Z5760 u36 36) u100 100) u126 126),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2953 113),(R Z6543 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4121 u84 84),(R Z7379 u104 104),(R u15 Z513 15)⟩,⟨Z1341,Z5188,Z1341,Z1341⟩,⟨Z2330,Z5996,Z2330,Z2330⟩,⟨(R u63 Z3140 63),Z6732,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z695,Z4452,Z7689,Z695⟩,⟨Z1517,(R Z5315 u86 86),Z1517,Z1517⟩,⟨(R u49 Z2520 49),(R Z6144 u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3352,(R Z6866 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z7071,Z141⟩,⟨Z923,(R (R Z4863 u36 36) u100 100),Z923,Z923⟩,⟨Z1935,(R (R Z5609 u36 36) u100 100),Z1935,Z1935⟩,⟨(R u113 Z2744 113),Z6416,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3859,(R Z7234 u28 28),(R Z378 u24 24)⟩,⟨Z1262,(R (R Z5072 u84 84) u126 126),Z1262,Z1262⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z5784 u36 36) u100 100),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u106 Z3001 106),Z6592,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z562,Z4172,Z7436,Z562⟩,⟨Z1393,(R Z5208 u84 84),Z1393,Z1393⟩,⟨Z2357,(R Z6040 u70 70),Z2357,Z2357⟩,⟨(R Z3203 u54 54),(R Z6757 u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4534 u96 96),Z7744,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5348 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2540 113),Z6190,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,(R (R Z6905 u28 28) u70 70),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3439,(R Z6913 u70 70),(R u1 Z4 1)⟩,⟨(R u15 Z737 15),(R (R Z4557 u36 36) u100 100),Z7767,(R u15 Z737 15)⟩,⟨(R Z1630 u24 24),(R Z5359 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2549 49),Z6199,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z163 u36 36),Z3666,(R Z7095 u28 28),(R Z163 u36 36)⟩,⟨Z941,Z4871,Z941,Z941⟩,⟨(R u118 Z1958 118),Z5621,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6439,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,Z7240,(R u1 Z408 1)⟩,⟨Z1273,(R Z5079 u86 86),Z1273,Z1273⟩,⟨(R u106 Z2179 106),Z5791,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3013 u126 126),(R Z6604 u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4185 u126 126),Z7445,(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5222 u84 84),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2368,(R (R Z6054 u28 28) u70 70),Z2368,Z2368⟩,⟨(R u63 Z3242 63),(R Z6767 u28 28),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,(R Z6960 u70 70),(R u65 Z27 65)⟩,⟨(R u79 Z754 79),Z4606,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1737 u42 42),(R (R (R (R Z5381 u36 36) u86 86) u100 100) u126 126),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2598 49),Z6242,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3716,Z7119,(R u1 Z207 1)⟩,⟨Z1026,(R (R (R Z4942 u36 36) u86 86) u100 100),Z1026,Z1026⟩,⟨(R Z2025 u104 104),Z5683,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2847 127),(R Z6471 u28 28),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z459,(R Z3982 u84 84),Z7289,Z459⟩,⟨Z1307,Z5135,Z1307,Z1307⟩,⟨(R u108 Z2225 108),(R Z5868 u126 126),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3068,Z6659,Z3068,Z3068⟩⟩,⟨⟨Z618,(R Z4255 u86 86),Z7629,Z618⟩,⟨Z1483,(R (R Z5263 u84 84) u96 96),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6080 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3262 127),Z6815,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R Z6986 u70 70),(R u1 Z45 1)⟩,⟨(R u79 Z788 79),(R Z4728 u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,(R (R Z5469 u36 36) u100 100),Z1817,Z1817⟩,⟨Z2660,Z6280,Z2660,Z2660⟩⟩,⟨⟨Z271,Z3760,Z7171,Z271⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z5012 u36 36) u100 100),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z2053 u36 36),(R Z5739 u96 96),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2912,Z6520,Z2912,Z2912⟩⟩,⟨⟨Z497,(R (R Z4082 u36 36) u100 100),Z7343,Z497⟩,⟨Z1330,Z5160,Z1330,Z1330⟩,⟨Z2302,Z5960,Z2302,Z2302⟩,⟨(R u108 Z3114 108),(R Z6718 u70 70),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z676,(R Z4368 u126 126),(R (R Z7660 u28 28) u104 104),Z676⟩,⟨Z1506,(R Z5287 u84 84),Z1506,Z1506⟩,⟨(R u108 Z2492 108),Z6120,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R (R Z3316 u96 96) u126 126),Z6835,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,Z7040,(R u1 Z104 1)⟩,⟨Z887,(R (R (R Z4789 u36 36) u86 86) u100 100),Z887,Z887⟩,⟨Z1919,Z5554,Z1919,Z1919⟩,⟨Z2700,(R Z6324 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z344 79),Z3828,(R Z7215 u28 28),(R u79 Z344 79)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5052,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5766 u36 36) u100 100),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z2965,Z6555,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z525 15),Z4138,Z7422,(R u15 Z525 15)⟩,⟨Z1370,(R (R Z5195 u84 84) u86 86),Z1370,Z1370⟩,⟨Z2341,Z6018,Z2341,Z2341⟩,⟨(R u127 Z3166 127),Z6738,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z709,(R (R Z4474 u36 36) u100 100),Z7702,Z709⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5328 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2528 113),Z6160,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,(R Z6884 u70 70),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R Z6921 u70 70),(R u1 Z9 1)⟩,⟨(R u79 Z742 79),(R (R Z4568 u36 36) u100 100),(R Z7827 u104 104),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5364 u86 86) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6206 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z172,Z3688,(R Z7100 u104 104),Z172⟩,⟨(R Z964 u84 84),(R Z4897 u126 126),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1978,(R Z5655 u96 96),Z1978,Z1978⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),(R Z6450 u28 28),(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u1 Z421 1),Z3875,Z7247,(R u1 Z421 1)⟩,⟨Z1285,(R Z5085 u86 86),Z1285,Z1285⟩,⟨(R u106 Z2187 106),(R Z5810 u126 126),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3030 63),Z6619,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4191 u84 84) u86 86),(R (R Z7571 u28 28) u104 104),(R u108 Z595 108)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5230 u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u106 Z2375 106),(R Z6062 u70 70),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3249 127),Z6780,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,(R (R Z6972 u28 28) u70 70),(R u65 Z32 65)⟩,⟨(R u15 Z759 15),Z4680,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1783,(R Z5388 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2621 113),Z6250,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3724,Z7127,(R u65 Z237 65)⟩,⟨Z1049,(R Z4947 u86 86),Z1049,Z1049⟩,⟨Z2032,(R (R (R Z5708 u36 36) u96 96) u100 100),Z2032,Z2032⟩,⟨Z2859,(R Z6484 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4010 u36 36) u100 100),Z7298,(R Z481 u42 42)⟩,⟨Z1317,(R Z5143 u96 96),Z1317,Z1317⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5890,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R (R Z3094 u28 28) u44 44),Z6671,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4266 u86 86),(R Z7635 u28 28),(R u15 Z634 15)⟩,⟨Z1493,(R (R (R Z5268 u36 36) u84 84) u100 100),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6090 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6820 u28 28),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R Z6993 u70 70),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4747,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1885,(R Z5521 u96 96),Z1885,Z1885⟩,⟨(R Z2670 u36 36),Z6292,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u15 Z308 15),Z3764,Z7177,(R u15 Z308 15)⟩,⟨(R Z1150 u24 24),(R (R Z5018 u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2096,(R (R Z5751 u96 96) u126 126),Z2096,Z2096⟩,⟨(R u49 Z2930 49),Z6530,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u106 Z501 106),Z4102,Z7350,(R u106 Z501 106)⟩,⟨Z1334,Z5167,Z1334,Z1334⟩,⟨Z2314,Z5980,Z2314,Z2314⟩,⟨Z3119,(R Z6723 u70 70),Z3119,Z3119⟩⟩,⟨⟨Z686,Z4422,(R (R Z7669 u28 28) u104 104),Z686⟩,⟨Z1510,(R Z5303 u84 84),Z1510,Z1510⟩,⟨(R u49 Z2510 49),Z6130,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3321,(R Z6841 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R Z7046 u104 104),(R u65 Z118 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z4828 u36 36) u100 100),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1924,Z5573,Z1924,Z1924⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6339,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z354,Z3832,Z7223,Z354⟩,⟨Z1236,(R (R Z5062 u84 84) u96 96),Z1236,Z1236⟩,⟨(R u106 Z2167 106),(R (R Z5776 u36 36) u100 100),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2980,Z6560,Z2980,Z2980⟩⟩,⟨⟨(R u79 Z544 79),(R Z4146 u96 96),(R Z7426 u28 28),(R u79 Z544 79)⟩,⟨Z1381,(R (R Z5199 u84 84) u86 86),Z1381,Z1381⟩,⟨Z2345,Z6028,Z2345,Z2345⟩,⟨Z3189,Z6745,Z3189,Z3189⟩⟩,⟨⟨(R Z719 u70 70),Z4498,(R Z7714 u104 104),(R Z719 u70 70)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5335 u86 86),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u113 Z2532 113),Z6170,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3393,(R Z6890 u70 70),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R Z6928 u70 70),(R u65 Z19 65)⟩,⟨(R u79 Z746 79),(R (R Z4576 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5372 u86 86) u96 96) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6220,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3692,(R Z7108 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨Z969,Z4916,Z969,Z969⟩,⟨Z1993,(R (R Z5663 u36 36) u100 100),Z1993,Z1993⟩,⟨(R u63 Z2820 63),(R Z6456 u28 28),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,Z7256,(R u65 Z437 65)⟩,⟨Z1293,(R (R Z5105 u36 36) u100 100),Z1293,Z1293⟩,⟨(R Z2210 u44 44),Z5824,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3049 127),(R Z6631 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z605,(R (R (R Z4214 u36 36) u84 84) u100 100),(R Z7581 u104 104),Z605⟩,⟨Z1469,(R (R Z5247 u84 84) u96 96),Z1469,Z1469⟩,⟨(R u106 Z2381 106),(R Z6068 u70 70),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3253 127),(R Z6786 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,(R (R Z6976 u28 28) u70 70),(R u1 Z37 1)⟩,⟨(R u15 Z763 15),Z4696,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1789 u36 36),(R Z5404 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2632 113),Z6256,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z250,Z3739,Z7144,Z250⟩,⟨(R Z1072 u86 86),(R (R Z4969 u36 36) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2039,(R (R (R Z5713 u36 36) u96 96) u100 100),Z2039,Z2039⟩,⟨(R (R Z2883 u24 24) u54 54),Z6496,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R Z485 u42 42),Z4050,Z7331,(R Z485 u42 42)⟩,⟨Z1321,(R (R Z5148 u36 36) u100 100),Z1321,Z1321⟩,⟨(R u108 Z2278 108),Z5918,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3105 108),Z6699,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4276 u36 36) u86 86) u100 100),(R Z7642 u28 28),(R u79 Z648 79)⟩,⟨Z1497,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1497,Z1497⟩,⟨Z2454,(R Z6099 u70 70),Z2454,Z2454⟩,⟨(R u63 Z3270 63),(R Z6825 u28 28),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z88,Z3596,(R (R Z7009 u70 70) u104 104),Z88⟩,⟨(R u113 (R u65 Z847 65) 113),Z4760,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1894,(R (R Z5541 u96 96) u126 126),Z1894,Z1894⟩,⟨Z2678,Z6306,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z320 15),Z3773,Z7184,(R u15 Z320 15)⟩,⟨(R u88 Z1158 88),Z5024,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2108 u42 42),(R (R Z5757 u36 36) u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2946 113),Z6538,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4118 u126 126),Z7358,(R u106 Z505 106)⟩,⟨Z1338,Z5183,Z1338,Z1338⟩,⟨Z2327,Z5990,Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R Z6728 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z691,Z4436,(R Z7682 u28 28),Z691⟩,⟨Z1514,(R (R Z5311 u84 84) u126 126),Z1514,Z1514⟩,⟨(R u49 Z2516 49),Z6139,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3326,Z6859,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,Z7059,(R u65 Z129 65)⟩,⟨(R Z915 u86 86),(R (R Z4859 u36 36) u100 100),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1929,(R (R (R Z5598 u36 36) u96 96) u100 100),Z1929,Z1929⟩,⟨(R u113 Z2738 113),Z6408,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z366,Z3848,(R Z7229 u28 28),Z366⟩,⟨Z1259,(R Z5067 u84 84),Z1259,Z1259⟩,⟨(R u106 Z2171 106),(R (R Z5781 u36 36) u100 100),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2991 u42 42),Z6572,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z555 79),Z4160,(R Z7433 u28 28),(R u79 Z555 79)⟩,⟨Z1389,(R (R Z5205 u84 84) u86 86),Z1389,Z1389⟩,⟨Z2351,(R Z6035 u70 70),Z2351,Z2351⟩,⟨Z3200,Z6753,Z3200,Z3200⟩⟩,⟨⟨(R Z723 u70 70),(R (R (R Z4514 u36 36) u96 96) u100 100),Z7729,(R Z723 u70 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),Z6184,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,(R Z6898 u70 70),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,(R (R Z6939 u70 70) u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z750 79),(R (R Z4580 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R (R Z5377 u36 36) u86 86) u100 100),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2594,Z6231,Z2594,Z2594⟩⟩,⟨⟨Z194,Z3701,(R Z7114 u28 28),Z194⟩,⟨Z986,(R (R Z4926 u84 84) u96 96),Z986,Z986⟩,⟨Z2015,(R (R Z5670 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u127 Z2837 127),(R Z6464 u28 28),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3886,(R Z7275 u104 104),(R u65 Z449 65)⟩,⟨Z1297,(R (R Z5128 u36 36) u100 100),Z1297,Z1297⟩,⟨(R u108 Z2217 108),Z5855,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3057 127),(R Z6643 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4234 u84 84),Z7596,(R u108 Z609 108)⟩,⟨Z1479,(R (R (R (R Z5258 u36 36) u84 84) u96 96) u100 100),Z1479,Z1479⟩,⟨Z2389,(R (R Z6075 u70 70) u104 104),Z2389,Z2389⟩,⟨(R u127 Z3257 127),Z6807,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3542,(R Z6982 u70 70),(R u1 Z41 1)⟩,⟨(R u15 Z767 15),Z4714,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1812 u100 100),(R (R Z5417 u86 86) u126 126),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2636 113),(R Z6268 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z263,Z3746,(R Z7155 u104 104),Z263⟩,⟨Z1082,(R (R Z4992 u36 36) u100 100),Z1082,Z1082⟩,⟨Z2046,(R Z5720 u96 96),Z2046,Z2046⟩,⟨(R u118 Z2896 118),(R Z6508 u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z491,(R Z4060 u86 86),(R (R Z7336 u28 28) u104 104),Z491⟩,⟨Z1326,(R (R Z5153 u36 36) u100 100),Z1326,Z1326⟩,⟨(R u108 Z2287 108),Z5942,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3110,(R Z6713 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z659 79),(R Z4302 u86 86),(R Z7649 u28 28),(R u79 Z659 79)⟩,⟨Z1502,(R Z5277 u84 84),Z1502,Z1502⟩,⟨(R Z2476 u44 44),Z6108,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3274 63),Z6830,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R (R Z7019 u70 70) u104 104),(R u1 Z92 1)⟩,⟨Z864,(R Z4775 u84 84),Z864,Z864⟩,⟨Z1906,(R (R Z5547 u36 36) u100 100),Z1906,Z1906⟩,⟨(R (R Z2696 u84 84) u100 100),Z6312,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3797,Z7192,(R u79 Z335 79)⟩,⟨Z1171,Z5043,Z1171,Z1171⟩,⟨(R u106 Z2115 106),(R (R Z5762 u36 36) u100 100),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2955 113),(R Z6544 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4122 u84 84),(R Z7380 u104 104),(R u15 Z517 15)⟩,⟨(R Z1363 u28 28),(R Z5189 u126 126),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2331,Z6000,Z2331,Z2331⟩,⟨(R u127 Z3162 127),Z6733,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z696,Z4456,(R Z7690 u104 104),Z696⟩,⟨Z1518,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1518,Z1518⟩,⟨(R u49 Z2524 49),Z6147,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R Z6868 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z146,Z3651,Z7072,Z146⟩,⟨Z925,(R (R Z4864 u36 36) u100 100),Z925,Z925⟩,⟨Z1937,(R (R Z5611 u36 36) u100 100),Z1937,Z1937⟩,⟨(R u113 Z2745 113),Z6420,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3860,(R Z7235 u28 28),(R u88 Z385 88)⟩,⟨Z1264,(R Z5074 u86 86),Z1264,Z1264⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R (R Z5785 u36 36) u100 100) u126 126),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u106 Z3005 106),Z6599,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z565,Z4174,(R Z7437 u104 104),Z565⟩,⟨Z1423,(R Z5209 u84 84),Z1423,Z1423⟩,⟨Z2358,(R Z6042 u70 70),Z2358,Z2358⟩,⟨(R u63 Z3232 63),Z6758,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4538 u96 96),Z7745,(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5352 u86 86) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,Z6192,Z2541,Z2541⟩,⟨Z3433,(R Z6906 u70 70),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,(R Z6914 u70 70),(R u1 Z5 1)⟩,⟨(R u15 Z738 15),(R (R Z4558 u36 36) u100 100),(R Z7799 u104 104),(R u15 Z738 15)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5360 u86 86),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2550 49),Z6200,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3668,Z7096,(R Z164 u36 36)⟩,⟨Z960,Z4872,Z960,Z960⟩,⟨(R u118 Z1967 118),(R Z5649 u126 126),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6440,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u1 Z411 1),Z3868,(R Z7241 u104 104),(R u1 Z411 1)⟩,⟨Z1274,(R Z5080 u86 86),Z1274,Z1274⟩,⟨(R u106 Z2180 106),Z5792,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3018,Z6607,Z3018,Z3018⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4186 u126 126),(R Z7470 u104 104),(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5224 u84 84) u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R Z2369 u42 42),(R (R Z6056 u28 28) u70 70),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3244 63),Z6768,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3510,(R (R Z6964 u70 70) u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),Z4608,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 Z1755 106),(R Z5384 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2606 49),Z6244,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3719,Z7120,(R u1 Z213 1)⟩,⟨Z1039,(R Z4943 u86 86),Z1039,Z1039⟩,⟨(R Z2027 u104 104),(R Z5686 u126 126),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6472 u28 28),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z460,Z4002,Z7291,Z460⟩,⟨Z1308,(R (R (R Z5138 u36 36) u96 96) u100 100),Z1308,Z1308⟩,⟨Z2235,(R Z5871 u126 126),Z2235,Z2235⟩,⟨Z3071,Z6660,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),(R Z4259 u86 86),Z7631,(R u15 Z621 15)⟩,⟨Z1490,(R (R Z5264 u84 84) u96 96),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6086 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),Z6817,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R Z6988 u70 70),(R u65 Z63 65)⟩,⟨(R u79 Z789 79),(R Z4732 u126 126),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1871,(R (R Z5470 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2662,Z6282,Z2662,Z2662⟩⟩,⟨⟨Z272,Z3761,Z7173,Z272⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5013 u36 36) u100 100),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R Z2055 u36 36),(R (R Z5746 u96 96) u126 126),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u49 Z2920 49),Z6522,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4084 u36 36) u100 100),Z7344,(R u106 Z498 106)⟩,⟨Z1331,Z5161,Z1331,Z1331⟩,⟨Z2303,Z5964,Z2303,Z2303⟩,⟨Z3115,(R (R Z6719 u28 28) u70 70),Z3115,Z3115⟩⟩,⟨⟨Z678,Z4374,(R Z7661 u28 28),Z678⟩,⟨Z1507,(R Z5288 u84 84),Z1507,Z1507⟩,⟨(R u108 Z2493 108),(R Z6121 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3317,Z6836,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R Z7041 u28 28),(R u65 Z115 65)⟩,⟨Z888,(R (R Z4803 u36 36) u100 100),Z888,Z888⟩,⟨Z1920,Z5555,Z1920,Z1920⟩,⟨(R u49 Z2712 49),Z6328,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3829,Z7216,(R u79 Z346 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5053 u126 126),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R (R Z5767 u36 36) u100 100) u126 126),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z2966,Z6556,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z531 15),Z4140,(R Z7423 u28 28),(R u15 Z531 15)⟩,⟨Z1371,(R (R Z5196 u84 84) u86 86),Z1371,Z1371⟩,⟨Z2342,Z6019,Z2342,Z2342⟩,⟨(R Z3175 u126 126),Z6740,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z713,(R (R Z4476 u36 36) u100 100),(R Z7705 u104 104),Z713⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R Z5329 u86 86) u96 96),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨(R u113 Z2529 113),Z6166,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3376,(R Z6886 u70 70),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3462,(R Z6922 u70 70),(R u1 Z12 1)⟩,⟨(R u79 Z743 79),(R (R Z4572 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5365 u86 86) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6208 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z178,Z3689,Z7104,Z178⟩,⟨(R Z965 u84 84),(R Z4900 u126 126),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1983,(R Z5659 u96 96),Z1983,Z1983⟩,⟨Z2806,(R Z6452 u28 28),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z424 1),Z3878,Z7249,(R u1 Z424 1)⟩,⟨Z1286,(R (R Z5087 u86 86) u126 126),Z1286,Z1286⟩,⟨Z2189,Z5812,Z2189,Z2189⟩,⟨(R u63 Z3035 63),Z6620,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z599,(R Z4202 u84 84),(R Z7574 u28 28),Z599⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5231 u84 84),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2376,(R Z6063 u70 70),Z2376,Z2376⟩,⟨(R u127 Z3250 127),(R Z6781 u28 28),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,(R (R Z6973 u28 28) u70 70),(R u65 Z34 65)⟩,⟨(R u15 Z760 15),Z4688,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),(R (R Z5389 u86 86) u126 126),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2622 113),Z6252,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3733,Z7129,(R u65 Z238 65)⟩,⟨Z1063,(R Z4948 u86 86),Z1063,Z1063⟩,⟨Z2033,(R (R (R Z5709 u36 36) u96 96) u100 100),Z2033,Z2033⟩,⟨Z2865,(R Z6492 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4012 u36 36) u100 100),Z7299,(R Z482 u42 42)⟩,⟨Z1318,(R Z5144 u96 96),Z1318,Z1318⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5910,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R (R Z3096 u28 28) u44 44),Z6672,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4270 u86 86) u96 96),(R (R Z7636 u28 28) u104 104),(R u79 Z645 79)⟩,⟨Z1494,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6091 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6821 u28 28),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R (R Z6994 u70 70) u104 104),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4751 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1887,(R Z5531 u126 126),Z1887,Z1887⟩,⟨(R Z2671 u36 36),Z6300,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u15 Z309 15),Z3765,Z7178,(R u15 Z309 15)⟩,⟨(R Z1153 u24 24),(R (R Z5019 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2104 u42 42),(R (R Z5753 u36 36) u100 100),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2932 49),Z6532,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z502,Z4104,Z7352,Z502⟩,⟨Z1335,(R Z5171 u126 126),Z1335,Z1335⟩,⟨Z2318,(R Z5984 u28 28),Z2318,Z2318⟩,⟨Z3124,(R (R Z6724 u70 70) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z688,(R Z4426 u96 96),(R (R Z7670 u28 28) u104 104),Z688⟩,⟨Z1511,(R (R Z5306 u84 84) u126 126),Z1511,Z1511⟩,⟨(R u49 Z2511 49),Z6131,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3323,Z6844,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z7052,(R u65 Z126 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z4839 u36 36) u100 100),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1925,Z5577,Z1925,Z1925⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6340,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z357,Z3842,Z7226,Z357⟩,⟨Z1247,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1247,Z1247⟩,⟨(R u106 Z2168 106),(R (R (R Z5778 u36 36) u100 100) u126 126),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z2986 u42 42),Z6566,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4149 u36 36) u100 100),(R (R Z7427 u28 28) u104 104),(R u79 Z545 79)⟩,⟨Z1382,(R (R Z5200 u84 84) u86 86),Z1382,Z1382⟩,⟨Z2347,(R Z6030 u70 70),Z2347,Z2347⟩,⟨Z3196,Z6747,Z3196,Z3196⟩⟩,⟨⟨Z720,Z4502,(R Z7715 u104 104),Z720⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),(R Z5336 u86 86),(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,⟨(R u113 Z2533 113),Z6172,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,(R Z6891 u70 70),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R Z6929 u70 70),(R u65 Z20 65)⟩,⟨(R u79 Z747 79),(R (R Z4577 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5373 u36 36) u86 86) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6222,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3694,(R Z7109 u28 28),(R (R Z191 u84 84) u100 100)⟩,⟨Z973,Z4917,Z973,Z973⟩,⟨Z1996,(R (R Z5666 u36 36) u100 100),Z1996,Z1996⟩,⟨(R u63 Z2821 63),(R Z6458 u28 28),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R Z7265 u104 104),(R u65 Z440 65)⟩,⟨Z1294,(R Z5114 u126 126),Z1294,Z1294⟩,⟨(R Z2211 u44 44),Z5828,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3050 127),(R Z6632 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 Z606 108),(R (R (R Z4216 u36 36) u84 84) u100 100),Z7584,(R u108 Z606 108)⟩,⟨Z1470,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1470,Z1470⟩,⟨Z2383,(R Z6070 u70 70),Z2383,Z2383⟩,⟨(R u127 Z3254 127),Z6790,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3538,(R (R Z6978 u28 28) u70 70),(R u1 Z38 1)⟩,⟨(R u15 Z764 15),Z4704,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1808,(R Z5408 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z6260,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z255,Z3741,Z7149,Z255⟩,⟨(R Z1074 u86 86),Z4974,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2040,(R (R (R Z5714 u36 36) u96 96) u100 100),Z2040,Z2040⟩,⟨(R Z2884 u24 24),Z6500,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z486,Z4052,(R Z7332 u28 28),Z486⟩,⟨Z1322,(R (R Z5149 u36 36) u100 100),Z1322,Z1322⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5922,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3106,Z6700,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z656 79),(R Z4294 u86 86),(R Z7644 u28 28),(R u79 Z656 79)⟩,⟨Z1499,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1499,Z1499⟩,⟨Z2468,(R Z6100 u70 70),Z2468,Z2468⟩,⟨(R u63 Z3271 63),(R Z6826 u28 28),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R Z7012 u70 70),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4768 u84 84) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1896,(R (R Z5542 u36 36) u100 100),Z1896,Z1896⟩,⟨Z2684,Z6308,Z2684,Z2684⟩⟩,⟨⟨(R u79 Z328 79),Z3774,Z7187,(R u79 Z328 79)⟩,⟨(R u88 Z1159 88),Z5025,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2110 106),(R (R Z5758 u36 36) u100 100),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2947 113),Z6539,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z506,(R Z4119 u126 126),Z7367,Z506⟩,⟨Z1339,Z5185,Z1339,Z1339⟩,⟨Z2328,Z5991,Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R Z6730 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z692,Z4448,(R Z7686 u28 28),Z692⟩,⟨Z1515,(R Z5313 u86 86),Z1515,Z1515⟩,⟨(R u49 Z2517 49),Z6140,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3327,Z6862,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,Z7067,(R u65 Z130 65)⟩,⟨Z917,(R (R Z4860 u36 36) u100 100),Z917,Z917⟩,⟨Z1931,(R (R Z5607 u96 96) u126 126),Z1931,Z1931⟩,⟨(R u113 Z2739 113),Z6410,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3854,(R Z7230 u28 28),(R Z374 u24 24)⟩,⟨Z1260,(R Z5068 u84 84),Z1260,Z1260⟩,⟨(R u106 Z2172 106),(R (R (R Z5782 u36 36) u100 100) u126 126),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z2994 106),Z6580,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4168,Z7434,(R u79 Z556 79)⟩,⟨Z1390,(R (R Z5206 u84 84) u86 86),Z1390,Z1390⟩,⟨Z2352,(R Z6036 u70 70),Z2352,Z2352⟩,⟨(R Z3201 u54 54),Z6754,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4516 u36 36) u96 96) u100 100),Z7731,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5343 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6186 u28 28),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,(R Z6900 u70 70),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R Z6942 u70 70),(R u65 Z24 65)⟩,⟨(R u79 Z751 79),(R (R Z4584 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R (R Z5378 u36 36) u86 86) u100 100),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u49 Z2595 49),Z6232,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3703,(R Z7115 u28 28),(R u1 Z200 1)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R (R Z4927 u36 36) u84 84) u100 100),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2016,(R (R (R Z5671 u36 36) u100 100) u126 126),Z2016,Z2016⟩,⟨(R u127 Z2840 127),(R (R Z6466 u28 28) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3902,(R Z7277 u104 104),(R u65 Z450 65)⟩,⟨Z1298,Z5129,Z1298,Z1298⟩,⟨(R u108 Z2218 108),(R Z5856 u126 126),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3061 127),(R Z6644 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4238 u84 84),Z7604,(R u108 Z610 108)⟩,⟨Z1480,(R (R Z5259 u84 84) u96 96),Z1480,Z1480⟩,⟨(R u106 Z2392 106),(R (R Z6076 u70 70) u104 104),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3258 127),Z6808,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3553,(R Z6983 u70 70),(R u1 Z42 1)⟩,⟨(R u15 Z768 15),Z4716,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1813 u100 100),(R (R (R Z5454 u36 36) u96 96) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2645,Z6270,Z2645,Z2645⟩⟩,⟨⟨Z267,Z3756,(R Z7157 u104 104),Z267⟩,⟨Z1084,(R (R (R Z5002 u36 36) u96 96) u100 100),Z1084,Z1084⟩,⟨Z2050,(R (R Z5724 u96 96) u126 126),Z2050,Z2050⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6511,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u106 Z492 106),Z4072,(R Z7339 u28 28),(R u106 Z492 106)⟩,⟨Z1327,(R (R Z5154 u36 36) u100 100),Z1327,Z1327⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5950,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u108 Z3111 108),(R Z6714 u70 70),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4310 u86 86) u126 126),(R Z7651 u28 28),(R u79 Z660 79)⟩,⟨Z1503,(R Z5280 u84 84),Z1503,Z1503⟩,⟨(R Z2477 u44 44),Z6111,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3295 127),Z6831,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,(R (R Z7021 u70 70) u104 104),(R u1 Z100 1)⟩,⟨Z875,(R Z4776 u84 84),Z875,Z875⟩,⟨Z1911,(R (R Z5548 u36 36) u100 100),Z1911,Z1911⟩,⟨(R (R Z2697 u84 84) u100 100),Z6316,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z340 79),Z3799,(R Z7195 u104 104),(R u79 Z340 79)⟩,⟨Z1181,(R Z5046 u126 126),Z1181,Z1181⟩,⟨(R u106 Z2116 106),(R (R Z5763 u36 36) u100 100),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2956 113),Z6546,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4126 u86 86),Z7392,(R u15 Z518 15)⟩,⟨(R Z1364 u28 28),(R Z5192 u126 126),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2338,(R Z6003 u104 104),Z2338,Z2338⟩,⟨(R u127 Z3163 127),Z6735,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z697,(R Z4466 u126 126),Z7693,Z697⟩,⟨Z1519,(R Z5318 u86 86),Z1519,Z1519⟩,⟨(R u113 Z2525 113),Z6148,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,Z6873,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z149,Z3661,(R Z7075 u104 104),Z149⟩,⟨Z934,(R (R Z4865 u36 36) u100 100),Z934,Z934⟩,⟨Z1939,(R (R Z5613 u36 36) u100 100),Z1939,Z1939⟩,⟨(R u118 Z2782 118),(R Z6424 u104 104),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u88 Z396 88),Z3861,(R Z7237 u28 28),(R u88 Z396 88)⟩,⟨Z1265,(R Z5076 u86 86),Z1265,Z1265⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5786 u36 36) u100 100),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3006,Z6600,Z3006,Z3006⟩⟩,⟨⟨Z567,Z4176,Z7440,Z567⟩,⟨Z1424,(R Z5210 u84 84),Z1424,Z1424⟩,⟨Z2362,(R Z6044 u70 70),Z2362,Z2362⟩,⟨(R u63 Z3235 63),Z6760,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4542 u96 96),(R Z7750 u104 104),(R u15 Z731 15)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R (R Z5353 u36 36) u86 86) u100 100),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2543 49),Z6194,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,(R Z6907 u70 70),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,(R Z6917 u70 70),(R u1 Z6 1)⟩,⟨(R u15 Z739 15),(R (R Z4560 u36 36) u100 100),(R Z7800 u104 104),(R u15 Z739 15)⟩,⟨Z1659,(R (R Z5362 u86 86) u126 126),Z1659,Z1659⟩,⟨(R u49 Z2551 49),Z6203,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3684,Z7097,(R Z165 u36 36)⟩,⟨Z961,(R Z4875 u126 126),Z961,Z961⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R (R Z5653 u36 36) u96 96) u100 100),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6446,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z3873,Z7244,(R u1 Z414 1)⟩,⟨Z1282,(R Z5083 u86 86),Z1282,Z1282⟩,⟨(R u106 Z2181 106),Z5803,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3024 63),Z6608,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4188 u126 126),(R Z7473 u104 104),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1443 u96 96),(R (R (R Z5225 u36 36) u84 84) u100 100),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2370 u42 42),(R Z6058 u70 70),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3247 63),(R Z6772 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,(R Z6970 u70 70),(R u65 Z29 65)⟩,⟨(R u79 Z757 79),(R Z4620 u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1761 u100 100),(R Z5385 u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2608 49),(R Z6246 u28 28),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3721,(R Z7121 u104 104),(R u65 Z232 65)⟩,⟨Z1046,(R Z4944 u86 86),Z1046,Z1046⟩,⟨(R Z2028 u104 104),Z5693,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6480 u28 28),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z471,(R Z4006 u96 96),(R Z7295 u28 28),Z471⟩,⟨Z1315,(R Z5139 u96 96),Z1315,Z1315⟩,⟨Z2241,Z5882,Z2241,Z2241⟩,⟨Z3073,Z6663,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z622 15),(R Z4260 u86 86),(R Z7633 u28 28),(R u15 Z622 15)⟩,⟨Z1491,(R (R Z5265 u84 84) u96 96),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6087 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,(R Z6818 u28 28),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3578,(R Z6989 u70 70),(R u65 Z64 65)⟩,⟨(R u79 Z793 79),(R Z4740 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1873,(R (R (R Z5472 u36 36) u100 100) u126 126),Z1873,Z1873⟩,⟨Z2665,Z6284,Z2665,Z2665⟩⟩,⟨⟨Z273,Z3762,Z7175,Z273⟩,⟨Z1129,(R (R Z5016 u36 36) u100 100),Z1129,Z1129⟩,⟨(R Z2056 u36 36),(R Z5747 u96 96),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u49 Z2921 49),Z6523,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z499,Z4098,(R Z7346 u104 104),Z499⟩,⟨Z1332,(R Z5164 u126 126),Z1332,Z1332⟩,⟨Z2304,Z5968,Z2304,Z2304⟩,⟨(R u108 Z3116 108),(R Z6720 u70 70),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z680,(R (R Z4384 u36 36) u100 100),(R Z7664 u28 28),Z680⟩,⟨Z1508,(R Z5299 u84 84),Z1508,Z1508⟩,⟨(R Z2504 u104 104),(R Z6124 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3318,Z6838,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,Z7042,(R u65 Z116 65)⟩,⟨Z889,(R (R Z4816 u36 36) u100 100),Z889,Z889⟩,⟨Z1922,(R Z5558 u126 126),Z1922,Z1922⟩,⟨(R u49 Z2717 49),Z6336,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z349,Z3830,Z7217,Z349⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5057 u84 84) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5774 u36 36) u100 100),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z2976,Z6558,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z539 79),Z4142,(R Z7424 u28 28),(R u79 Z539 79)⟩,⟨Z1375,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1375,Z1375⟩,⟨Z2343,Z6020,Z2343,Z2343⟩,⟨Z3183,(R Z6741 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z716,Z4482,Z7708,Z716⟩,⟨(R (R Z1549 u96 96) u126 126),(R (R (R Z5330 u36 36) u86 86) u100 100),(R (R Z1549 u96 96) u126 126),(R (R Z1549 u96 96) u126 126)⟩,⟨(R u113 Z2530 113),Z6167,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,(R Z6888 u70 70),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3463,(R Z6924 u70 70),(R u1 Z15 1)⟩,⟨(R u79 Z744 79),(R (R Z4573 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5368 u86 86) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2571 113),Z6211,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3690,Z7106,(R Z188 u84 84)⟩,⟨(R Z966 u84 84),(R Z4910 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1989,(R Z5660 u96 96),Z1989,Z1989⟩,⟨(R u63 Z2814 63),(R Z6454 u28 28),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3879,(R Z7250 u104 104),(R u1 Z426 1)⟩,⟨Z1287,Z5103,Z1287,Z1287⟩,⟨Z2203,(R Z5813 u126 126),Z2203,Z2203⟩,⟨(R u63 Z3037 63),Z6627,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4206 u84 84),(R Z7575 u28 28),(R u108 Z600 108)⟩,⟨Z1447,(R (R Z5234 u84 84) u126 126),Z1447,Z1447⟩,⟨Z2378,(R Z6064 u70 70),Z2378,Z2378⟩,⟨(R u127 Z3251 127),Z6782,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z35,Z3531,(R (R Z6974 u28 28) u70 70),Z35⟩,⟨(R u15 Z761 15),(R Z4692 u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1787 u36 36),(R Z5393 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2623 113),Z6254,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,Z7134,(R u65 Z239 65)⟩,⟨(R Z1070 u86 86),(R (R Z4951 u86 86) u126 126),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2034,(R (R (R Z5711 u36 36) u96 96) u100 100),Z2034,Z2034⟩,⟨Z2876,Z6494,Z2876,Z2876⟩⟩,⟨⟨(R Z483 u42 42),Z4017,Z7304,(R Z483 u42 42)⟩,⟨Z1319,(R Z5145 u96 96),Z1319,Z1319⟩,⟨(R u108 Z2274 108),Z5914,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3100 108),Z6691,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4273 u36 36) u86 86) u100 100),(R Z7639 u28 28),(R u79 Z646 79)⟩,⟨Z1495,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6092 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z6822 u28 28) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3594,(R Z6997 u70 70),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4752 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1892,(R (R (R Z5532 u36 36) u96 96) u100 100),Z1892,Z1892⟩,⟨(R Z2672 u36 36),(R Z6302 u28 28),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u15 Z315 15),Z3767,Z7179,(R u15 Z315 15)⟩,⟨(R Z1154 u24 24),(R (R (R Z5020 u36 36) u100 100) u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2105 u42 42),(R (R Z5755 u36 36) u100 100),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2940 113),Z6535,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u106 Z503 106),Z4116,Z7354,(R u106 Z503 106)⟩,⟨Z1336,Z5178,Z1336,Z1336⟩,⟨Z2319,Z5985,Z2319,Z2319⟩,⟨(R u63 Z3125 63),(R Z6725 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z689,(R (R Z4430 u36 36) u100 100),(R (R Z7672 u28 28) u104 104),Z689⟩,⟨Z1512,(R Z5307 u84 84),Z1512,Z1512⟩,⟨(R u49 Z2514 49),Z6132,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R Z6856 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R Z7056 u28 28),(R u65 Z127 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z4849 u36 36) u96 96) u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1926,(R Z5580 u126 126),Z1926,Z1926⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6348,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z360,Z3843,(R Z7227 u28 28),Z360⟩,⟨Z1248,(R Z5064 u84 84),Z1248,Z1248⟩,⟨(R u106 Z2169 106),(R (R Z5779 u36 36) u100 100),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z2989 u42 42),Z6567,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4152 u36 36) u100 100),(R Z7428 u28 28),(R u79 Z550 79)⟩,⟨Z1383,(R (R Z5202 u84 84) u86 86),Z1383,Z1383⟩,⟨Z2348,(R Z6032 u70 70),Z2348,Z2348⟩,⟨(R Z3198 u54 54),Z6749,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4510 u126 126),(R Z7717 u104 104),(R Z721 u70 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5339 u86 86) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),Z6175,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,(R (R Z6894 u70 70) u104 104),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R Z6935 u70 70),(R u65 Z21 65)⟩,⟨(R u79 Z748 79),(R (R Z4578 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2576 113),Z6223,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3697,(R Z7110 u28 28),(R (R Z192 u84 84) u100 100)⟩,⟨Z974,(R Z4920 u126 126),Z974,Z974⟩,⟨Z2001,(R (R Z5667 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u63 Z2826 63),(R Z6460 u28 28),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,Z7269,(R u65 Z446 65)⟩,⟨Z1295,Z5115,Z1295,Z1295⟩,⟨(R Z2212 u44 44),(R Z5834 u126 126),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3051 127),(R Z6639 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4222 u84 84),Z7585,(R u108 Z607 108)⟩,⟨Z1471,(R Z5254 u84 84),Z1471,Z1471⟩,⟨(R u106 Z2385 106),(R Z6072 u70 70),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3255 127),Z6792,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3539,(R (R Z6979 u28 28) u70 70),(R u1 Z39 1)⟩,⟨(R u15 Z765 15),(R Z4706 u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1809,(R (R Z5411 u86 86) u126 126),Z1809,Z1809⟩,⟨(R u113 Z2634 113),Z6264,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z261,Z3742,Z7151,Z261⟩,⟨Z1075,Z4975,Z1075,Z1075⟩,⟨Z2044,(R (R (R Z5715 u36 36) u96 96) u100 100),Z2044,Z2044⟩,⟨(R u118 Z2886 118),Z6504,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z488,(R Z4054 u84 84),(R Z7333 u28 28),Z488⟩,⟨Z1323,(R (R Z5151 u36 36) u100 100),Z1323,Z1323⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5930,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3107 108),Z6707,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4296 u86 86),(R (R Z7645 u28 28) u104 104),(R u79 Z657 79)⟩,⟨Z1500,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1500,Z1500⟩,⟨Z2469,Z6104,Z2469,Z2469⟩,⟨(R u63 Z3272 63),(R Z6828 u28 28),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,(R Z7013 u70 70),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4772 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1899,(R (R Z5543 u36 36) u100 100),Z1899,Z1899⟩,⟨(R Z2694 u100 100),Z6310,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,(R Z7190 u28 28),(R u79 Z331 79)⟩,⟨(R u88 Z1161 88),(R Z5035 u126 126),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2112 106),(R (R Z5759 u36 36) u100 100),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2952 113),Z6540,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z512,(R Z4120 u126 126),Z7374,Z512⟩,⟨Z1340,(R Z5186 u126 126),Z1340,Z1340⟩,⟨Z2329,Z5992,Z2329,Z2329⟩,⟨(R u63 Z3138 63),Z6731,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z694,Z4450,Z7688,Z694⟩,⟨Z1516,(R Z5314 u86 86),Z1516,Z1516⟩,⟨(R u49 Z2518 49),(R Z6143 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,(R Z6865 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3647,(R Z7070 u28 28),Z139⟩,⟨Z922,(R (R Z4862 u36 36) u100 100),Z922,Z922⟩,⟨Z1933,(R (R Z5608 u36 36) u100 100),Z1933,Z1933⟩,⟨(R u113 Z2743 113),Z6412,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3858,(R (R Z7231 u28 28) u104 104),(R Z377 u24 24)⟩,⟨Z1261,(R Z5069 u84 84),Z1261,Z1261⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z5783 u36 36) u100 100),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z2995,Z6588,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z557 79),Z4170,Z7435,(R u79 Z557 79)⟩,⟨Z1392,(R (R (R Z5207 u84 84) u86 86) u126 126),Z1392,Z1392⟩,⟨Z2356,(R Z6038 u70 70),Z2356,Z2356⟩,⟨(R Z3202 u54 54),Z6756,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4522 u96 96),(R Z7741 u104 104),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5346 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6188 u28 28),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,(R Z6901 u70 70),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R Z6943 u70 70),(R u65 Z25 65)⟩,⟨(R u79 Z752 79),(R (R (R Z4586 u36 36) u100 100) u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1735 u36 36),(R (R (R Z5379 u36 36) u86 86) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2596 49),Z6234,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3704,(R Z7117 u28 28),(R u1 Z201 1)⟩,⟨Z1023,(R Z4933 u84 84),Z1023,Z1023⟩,⟨Z2019,Z5676,Z2019,Z2019⟩,⟨(R u127 Z2841 127),(R (R Z6467 u28 28) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3922,Z7280,(R u65 Z452 65)⟩,⟨Z1305,Z5130,Z1305,Z1305⟩,⟨(R u108 Z2223 108),(R Z5859 u126 126),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3062 127),(R Z6651 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4242 u84 84),Z7611,(R u108 Z611 108)⟩,⟨Z1481,(R (R Z5260 u84 84) u96 96),Z1481,Z1481⟩,⟨(R Z2398 u126 126),(R Z6078 u70 70),(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨(R u127 Z3259 127),(R Z6811 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3557,(R Z6984 u70 70),(R u1 Z43 1)⟩,⟨(R u79 Z785 79),(R Z4718 u126 126),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1814 u100 100),(R (R Z5463 u96 96) u126 126),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2647,Z6272,Z2647,Z2647⟩⟩,⟨⟨Z269,Z3758,Z7160,Z269⟩,⟨Z1093,(R Z5006 u96 96),Z1093,Z1093⟩,⟨(R Z2051 u36 36),(R (R Z5731 u96 96) u126 126),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6512,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u106 Z495 106),Z4074,(R Z7340 u28 28),(R u106 Z495 106)⟩,⟨Z1328,(R (R Z5155 u36 36) u100 100),Z1328,Z1328⟩,⟨Z2295,Z5951,Z2295,Z2295⟩,⟨Z3112,(R Z6715 u70 70),Z3112,Z3112⟩⟩,⟨⟨Z669,(R (R Z4330 u36 36) u100 100),(R Z7654 u28 28),Z669⟩,⟨Z1504,(R Z5281 u84 84),Z1504,Z1504⟩,⟨Z2478,Z6112,Z2478,Z2478⟩,⟨(R u127 Z3296 127),(R Z6832 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,(R Z7031 u70 70),(R u1 Z101 1)⟩,⟨Z877,(R Z4780 u84 84),Z877,Z877⟩,⟨Z1912,(R (R Z5549 u36 36) u100 100),Z1912,Z1912⟩,⟨(R (R Z2698 u84 84) u100 100),Z6320,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z341 79),Z3800,Z7198,(R u79 Z341 79)⟩,⟨(R u88 Z1218 88),Z5047,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2121,(R (R Z5764 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u113 Z2958 113),Z6547,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4128 u86 86),(R Z7411 u28 28),(R u15 Z519 15)⟩,⟨(R Z1366 u28 28),(R (R Z5193 u84 84) u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2339,Z6008,Z2339,Z2339⟩,⟨(R u127 Z3164 127),(R Z6736 u28 28),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z703,(R Z4468 u126 126),Z7694,Z703⟩,⟨Z1520,(R Z5323 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2526 113),Z6156,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,Z6878,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z152,Z3663,Z7079,Z152⟩,⟨Z935,(R (R Z4866 u36 36) u100 100),Z935,Z935⟩,⟨Z1942,(R (R Z5614 u36 36) u100 100),Z1942,Z1942⟩,⟨(R u118 Z2791 118),Z6428,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3863,Z7238,(R (R Z401 u70 70) u104 104)⟩,⟨Z1267,(R (R Z5077 u86 86) u96 96),Z1267,Z1267⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R (R Z5787 u36 36) u100 100) u126 126),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u106 Z3007 106),(R Z6602 u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z576,Z4178,Z7441,Z576⟩,⟨Z1430,(R (R Z5211 u84 84) u96 96),Z1430,Z1430⟩,⟨Z2363,(R Z6050 u70 70),Z2363,Z2363⟩,⟨(R u63 Z3237 63),Z6763,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4550 u96 96) u126 126),(R Z7751 u104 104),(R u15 Z732 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5354 u86 86),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u49 Z2544 49),Z6195,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3436,(R Z6909 u70 70),Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36002 ok36002)
