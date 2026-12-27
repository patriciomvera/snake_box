import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s25220 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 30239724216359) (lf 1116976278525247512) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625468941) (lf 105012756414476) (lf 59929625468941) (lf 59929625468941)) (node (lf 17248952553) (lf 1044916484390453268) (lf 17248952553) (lf 17248952553))) (node (node (lf 112710479126669) (lf 89619861667856) (lf 112710479126669) (lf 112710479126669)) (node (lf 6863008549520194945170) (lf 9298086840443081441308) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12617969311018801217558) (lf 122606687289382) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 66527500640313) (lf 1099005860212703268) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1677910035) (lf 1135007172595253302) (lf 1677910035) (lf 1677910035)) (node (lf 35737953558569) (lf 8855274923874838855732) (lf 35737953558569) (lf 35737953558569)) (node (lf 843877) (lf 1098989372571549770) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 7748524321546269409330) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230797) (lf 7600878292670588829712) (lf 121506572230797) (lf 121506572230797)) (node (lf 516151) (lf 9298239982621621616704) (lf 516151) (lf 516151)) (node (lf 1117024664621465828) (lf 76971720015884) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440927) (lf 9002956972751445442630) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1409392645) (lf 1409392645)) (node (lf 1333122668064743462) (lf 85766739132444) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 999912930287337614) (lf 122605479100436) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 990883183660941348) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706439) (lf 918823944382414872) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286629) (lf 864791188308672552) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120901705) (lf 1004418177570586674) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410180968632) (lf 7453313359374526644262) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14429642887) (lf 1135012667535679552) (lf 14429642887) (lf 14429642887)) (node (lf 106115288719541) (lf 8043699249423435006004) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925283) (lf 1044956072647655516) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 101160975827000) (lf 8658067569) (lf 8658067569))) (node (node (lf 10551816850932691550222) (lf 1080943082922901520) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 680003) (lf 1135024762163740744) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 81367887282196) (lf 15772246187) (lf 15772246187)) (node (lf 3326251) (lf 1062977062656868440) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10201727110) (lf 3539313) (lf 10201727110) (lf 10201727110)) (node (lf 1433647) (lf 8855247889082935050268) (lf 1433647) (lf 1433647)) (node (lf 925769) (lf 122606955348004) (lf 925769) (lf 925769)) (node (lf 139104933028069) (lf 1044936275599491108) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570224147) (lf 1080953531236483100) (lf 5570224147) (lf 5570224147)) (node (lf 134702591025301) (lf 112155286896680) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191345281055680184474) (lf 1099000916973879352) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 8560280133385698639910) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416393365) (lf 1135020366734786638) (lf 12416393365) (lf 12416393365)) (node (lf 67624059232307) (lf 927841584031531062) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892455) (lf 9002677717688710758412) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 990893079266000952) (lf 3162371) (lf 3162371))) (node (node (lf 2214830105) (lf 9150666003643397701648) (lf 2214830105) (lf 2214830105)) (node (lf 5973286983) (lf 8855419052257054507084) (lf 5973286983) (lf 5973286983)) (node (lf 132507057823949) (lf 7305712375291212873748) (lf 132507057823949) (lf 132507057823949)) (lf 3522871))) (node (node (node (lf 13624369291) (lf 3506557) (lf 13624369291) (lf 13624369291)) (node (lf 1581201) (lf 9298023790048298139676) (lf 1581201) (lf 1581201)) (node (lf 1089990970954113170) (lf 129757338239012) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 7986667575) (lf 945866977925742628) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 1080959579020197934) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 1135039055815114792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733389981) (lf 1004413780866187334) (lf 121510733389981) (lf 121510733389981)) (node (lf 139105067180253) (lf 1044928579018129450) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550627467) (lf 819734300642836496) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026805) (lf 9298122885732774887482) (lf 35738222026805) (lf 35738222026805)) (node (lf 1908841) (lf 765688906493804556) (lf 1908841) (lf 1908841)) (node (lf 3457297) (lf 115454627168316) (lf 3457297) (lf 3457297))) (node (node (lf 1335331) (lf 8043591147639215128600) (lf 1335331) (lf 1335331)) (node (lf 120410416439435) (lf 9298276025712291807322) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194287) (lf 81369766526996) (lf 16175194287) (lf 16175194287)) (lf 3211591)))) (node (node (node (node (lf 90119) (lf 3473755) (lf 90119) (lf 90119)) (node (lf 56628540203047) (lf 8855355973274968883224) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306960629963) (lf 1044940126306500620) (lf 130306960629963) (lf 130306960629963)) (node (lf 7852679219) (lf 8707854076080038838292) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 837759150552727568) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 8855419025868775440412) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116066455) (lf 1044957720237375526) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554793) (lf 7453250308979743342630) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691175955) (lf 981886984287633466) (lf 3691175955) (lf 3691175955)) (node (lf 66524279136297) (lf 7600923348458071916596) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 1004423677276291154) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 9002920932959310135346) (lf 2056431) (lf 2056431))) (node (node (lf 8117288054694580748428) (lf 8855274904083629555728) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564855) (lf 981896874993221704) (lf 1564855) (lf 1564855)) (node (lf 136355549880548) (lf 8707754992490189996044) (lf 136355549880548) (lf 136355549880548)) (node (lf 3195173) (lf 945866978328461386) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3228009) (lf 2617368583) (lf 2617368583)) (node (lf 10994736874783047434250) (lf 1134992876326158364) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7583948877) (lf 945860935041040404) (lf 7583948877) (lf 7583948877)) (node (lf 68727329300533) (lf 828760191729549348) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1140973581) (lf 89620666974236) (lf 1140973581) (lf 1140973581)) (node (lf 64325255864357) (lf 1135007169977434152) (lf 64325255864357) (lf 64325255864357)) (node (lf 1794139) (lf 1044957721042681906) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 8707691956389057855526) (lf 8389615707) (lf 8389615707))) (node (node (lf 48932092846103) (lf 131948912115747) (lf 48932092846103) (lf 48932092846103)) (node (lf 136902151184567) (lf 8855364995867386429492) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315726437) (lf 1062977068226936936) (lf 7315726437) (lf 7315726437)) (node (lf 1056889) (lf 7453376419664914595896) (lf 1056889) (lf 1056889))) (node (node (lf 1564833) (lf 7896125277042280857616) (lf 1564833) (lf 1564833)) (node (lf 47834058006599) (lf 1117024657037197384) (lf 47834058006599) (lf 47834058006599)) (node (lf 110016824881924623630630988) (lf 81369766330388) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3506479) (lf 9003056064037875679324) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1245328) (lf 3309941) (lf 1245328) (lf 1245328)) (node (lf 11142112669538808283150) (lf 7527091322972686172188) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 63228026216531) (lf 12818284580) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641205941) (lf 111055640952868) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10403094675) (lf 102265520603176) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 131948912115752) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6241869901) (lf 115461539381308) (lf 6241869901) (lf 6241869901)) (node (lf 70926889558077) (lf 9003056034351061729318) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1946378259) (lf 1135026963804553306) (lf 1946378259) (lf 1946378259)) (node (lf 67623924949035) (lf 8855364996966898057270) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274535) (lf 945832893064970252) (lf 7047274535) (lf 7047274535)) (node (lf 3252619) (lf 8560280143281303289912) (lf 3252619) (lf 3252619))) (node (node (lf 2214797329) (lf 8043483061248158040088) (lf 2214797329) (lf 2214797329)) (node (lf 1477237858288345158) (lf 8855401038958056620110) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 139104127590605) (lf 9002812830075578630164) (lf 139104127590605) (lf 139104127590605)) (lf 3506491))) (node (node (node (lf 15944059559947) (lf 3441023) (lf 15944059559947) (lf 15944059559947)) (node (lf 131954281660560) (lf 981870486714122268) (lf 131954281660560) (lf 131954281660560)) (node (lf 2007251) (lf 860285396503117862) (lf 2007251) (lf 2007251)) (node (lf 16712130743) (lf 115454627168292) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836929063844724740) (lf 864790095440904244) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802102669491) (lf 9298023799943902789678) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353181) (lf 1044957722384859206) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131228) (lf 828760193877082162) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1286173) (lf 927820693310341136) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 963875879145504832) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642281) (lf 828739301277106188) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227925) (lf 120952453791804) (lf 3227925) (lf 3227925))) (node (node (lf 417827) (lf 819738699897421848) (lf 417827) (lf 417827)) (node (lf 1053962173263995018) (lf 105012755988492) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16040911023) (lf 1098959680723976212) (lf 16040911023) (lf 16040911023)) (lf 3375433)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 8855401009271242670104) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15906480269) (lf 1099000914021089292) (lf 15906480269) (lf 15906480269)) (node (lf 16846332147) (lf 765703198936973348) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 963859940119330832) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579221) (lf 9298239962830412316700) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553853078) (lf 1099000915765919782) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283577) (lf 801731997163995174) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838921751) (lf 105564055601216) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023605) (lf 9298023803242437673012) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892581) (lf 120959097602136) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 990889780731117618) (lf 2023647) (lf 2023647))) (node (node (lf 990879889489035404) (lf 7600923328666862616592) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11806492703664705601592) (lf 963883575726948424) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7181262891) (lf 990868890010189836) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 1062960569982320714) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1368199) (lf 3244397) (lf 1368199) (lf 1368199)) (node (lf 12550758539) (lf 7527055294175667142684) (lf 12550758539) (lf 12550758539)) (node (lf 5302198289) (lf 1004423673115541524) (lf 5302198289) (lf 5302198289)) (node (lf 13724936101522781798452) (lf 97862440861732) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10805715085) (lf 837759151358033948) (lf 10805715085) (lf 10805715085)) (node (lf 64325524299797) (lf 1080966172666970152) (lf 64325524299797) (lf 64325524299797)) (node (lf 12765696388745191374874) (lf 1004411580903374904) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16980599027) (lf 990883183661121574) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330573028832560988180) (lf 138549404860488) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 136901614280857) (lf 7084387493895012302902) (lf 136901614280857) (lf 136901614280857)) (node (lf 7315693605) (lf 1099008066416705644) (lf 7315693605) (lf 7315693605)) (node (lf 1056833) (lf 8707755016679445807160) (lf 1056833) (lf 1056833))) (node (node (lf 1564827) (lf 9298077826646756917264) (lf 1564827) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 8043708269816829296716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788191944845590604) (lf 6789149498030877360148) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3277107))) (node (node (node (lf 2885804043) (lf 3424633) (lf 2885804043) (lf 2885804043)) (node (lf 11745452199) (lf 7527109337371195686940) (lf 11745452199) (lf 11745452199)) (node (lf 12470512451469747699730) (lf 115461539381284) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549813) (lf 129749620326436) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161207443) (lf 131952334995496) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 1117004865827602472) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 120959097602108) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 828755793951522858) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959644179) (lf 7526956208386795044880) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550600218) (lf 9298023806540972556346) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257863) (lf 6567788564747913576460) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 108857557303356) (lf 3318163) (lf 3318163))) (node (node (lf 270353) (lf 864774695634141208) (lf 270353) (lf 270353)) (node (lf 99739700883462732043010058) (lf 9298140911126400680014) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9298240007368016167116) (lf 828743701202665492) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3375425))) (node (node (node (lf 81000833945388945089052676) (lf 89619861889040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32439284424723) (lf 7600977378459460927516) (lf 32439284424723) (lf 32439284424723)) (node (lf 1810581) (lf 105014501015590) (lf 1810581) (lf 1810581)) (node (lf 16577781943) (lf 120952453791780) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876947) (lf 1135006073083625524) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 7084369478396991160372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 945866985240674378) (lf 1827031) (lf 1827031)) (node (lf 1139548161054703836) (lf 891810587452342322) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51131384569869) (lf 7600842263873569800208) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311901) (lf 1135012667535720512) (lf 68723839311901) (lf 68723839311901)) (node (lf 108807751488355205487820840) (lf 828739303156154380) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424537) (lf 1044956066809086012) (lf 3424537) (lf 3424537))) (node (node (lf 29139809902597) (lf 864774696171208728) (lf 29139809902597) (lf 29139809902597)) (node (lf 7315497035) (lf 1004400582834143244) (lf 7315497035) (lf 7315497035)) (node (lf 62129856946281) (lf 9002902902068126203924) (lf 62129856946281) (lf 62129856946281)) (lf 3244363)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 810733698323644444) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028197556295) (lf 1004393986301149204) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 891803990382395428) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 1134996725959720976) (lf 13892722831) (lf 13892722831)) (node (lf 64325524299827) (lf 864790088797028392) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973401625) (lf 1004423674591936554) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302812360888) (lf 8707664934791293583398) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429659287) (lf 981890282822516800) (lf 14429659287) (lf 14429659287)) (node (lf 35737953443865) (lf 981883680853655604) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 129755190755416) (lf 1925351) (lf 1925351)) (node (lf 1827007) (lf 8707854092572713254962) (lf 1827007) (lf 1827007))) (node (node (lf 221207) (lf 918813493921644560) (lf 221207) (lf 221207)) (node (lf 17248559289) (lf 1135020364117164104) (lf 17248559289) (lf 17248559289)) (node (lf 16040943819) (lf 9003056020057410568204) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 1044950569250914386) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 11208417415) (lf 11208417415)) (node (lf 1400973) (lf 810733699665920028) (lf 1400973) (lf 1400973)) (node (lf 630857) (lf 1099000914557960212) (lf 630857) (lf 630857)) (node (lf 136905641320629) (lf 891813885987192868) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1543675923) (lf 918823944650850332) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 927847081589604392) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510733373595) (lf 122607895248952) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 891803991590617126) (lf 16846315739) (lf 16846315739))) (node (node (lf 101715094462613) (lf 1080976071694614604) (lf 101715094462613) (lf 101715094462613)) (node (lf 1116998273120780440) (lf 8855301946572114755638) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1908965) (lf 7305577262904345001996) (lf 1908965) (lf 1908965)) (node (lf 17249018097) (lf 8560199078488010473528) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826967) (lf 9150512881256066826256) (lf 1826967) (lf 1826967)) (node (lf 117661570228358) (lf 8043744298613848326220) (lf 117661570228358) (lf 117661570228358)) (node (lf 139104127639757) (lf 9002758786880050085908) (lf 139104127639757) (lf 139104127639757)) (lf 3359031))) (node (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 1581231) (lf 7527136358968959959068) (lf 1581231) (lf 1581231)) (node (lf 14430134419) (lf 120959097602084) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 108857557303332) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 864786796906020910) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 1080981565829988392) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832853197) (lf 129755190755388) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792889672658288700) (lf 828755795830571050) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 702640711539064848) (lf 12550643867) (lf 12550643867)) (node (lf 1126004372998078634) (lf 8855355991966666555450) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16577781959) (lf 7748380185467472363532) (lf 16577781959) (lf 16577781959)) (node (lf 3260685) (lf 1098987168514752572) (lf 3260685) (lf 3260685))) (node (node (lf 12953329821) (lf 1116976278524985368) (lf 12953329821) (lf 12953329821)) (node (lf 129206509478091) (lf 9150666042126304673878) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449731119) (lf 9002839851673342902292) (lf 7449731119) (lf 7449731119)) (lf 3506497))) (node (node (node (lf 112709673787531) (lf 105564055560256) (lf 112709673787531) (lf 112709673787531)) (node (lf 102816619602099) (lf 9150503880653881835548) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587207) (lf 1004413778718703654) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077785) (lf 1044956066809085988) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12147957909) (lf 918834390481076278) (lf 12147957909) (lf 12147957909)) (node (lf 35737953558581) (lf 9297978767246163886132) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241853473) (lf 1004423676739420234) (lf 6241853473) (lf 6241853473)) (node (lf 974959) (lf 1044932977064640562) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280076) (lf 9150395787665754980368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11658900736126696718364) (lf 9298077853035035983936) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 108807751488355205353373736) (lf 9002839847275296391180) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3490077) (lf 1099005860212703292) (lf 3490077) (lf 3490077))) (node (node (lf 10773348921001831055364) (lf 927825091357114392) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928551710733) (lf 909832137485139980) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194349) (lf 9002920916466635718676) (lf 16175194349) (lf 16175194349)) (lf 3277139))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 25841275035655) (lf 1134990677303164952) (lf 25841275035655) (lf 25841275035655)) (node (lf 14832738507) (lf 122604942458892) (lf 14832738507) (lf 14832738507)) (node (lf 1153054011731837160) (lf 1062930883168370708) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13758505101) (lf 783715955024183312) (lf 13758505101) (lf 13758505101)) (node (lf 8929061901273753084066) (lf 8043744272225569259548) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104419557713690646) (lf 990896932522786854) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 113643749955258445950943288) (lf 1099008059235991588) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1677910023) (lf 864793393975787578) (lf 1677910023) (lf 1677910023)) (node (lf 35737953558553) (lf 9297996781644673400884) (lf 35737953558553) (lf 35737953558553)) (node (lf 876645) (lf 1099000918181838922) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 9002902918560800620594) (lf 2105567) (lf 2105567))) (node (node (lf 88521223348365) (lf 9150404794865009737744) (lf 88521223348365) (lf 88521223348365)) (node (lf 516143) (lf 9298276011418640646208) (lf 516143) (lf 516143)) (node (lf 131957033582820) (lf 990868890009960460) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490079) (lf 1044943972181147718) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 2483134469) (lf 2483134469)) (node (lf 1333122668064743460) (lf 918820090991149084) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 1071978770998050958) (lf 1004411578487455764) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 1062940778772611108) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 963859940656201752) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286613) (lf 100060390408232) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973286937) (lf 105015306551346) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 828753596807315494) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 112161125400648) (lf 14429905047) (lf 14429905047)) (node (lf 101717107974297) (lf 8855355988668131672116) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990819) (lf 1044957723861254236) (lf 1990819) (lf 1990819)) (node (lf 1056893) (lf 990893079265771576) (lf 1056893) (lf 1056893))) (node (node (lf 1319067) (lf 1116971880478736400) (lf 1319067) (lf 1319067)) (node (lf 1876173) (lf 1080983764853276744) (lf 1876173) (lf 1876173)) (node (lf 9224444023324234301610) (lf 891794094777729044) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359023) (lf 1099005860212703320) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10201727110) (lf 3178869) (lf 10201727110) (lf 10201727110)) (node (lf 25841409253391) (lf 9297969746852769595420) (lf 25841409253391) (lf 25841409253391)) (node (lf 598033) (lf 122607492284452) (lf 598033) (lf 598033)) (node (lf 16980582645) (lf 1062950674377408548) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570453523) (lf 1116982328255512604) (lf 5570453523) (lf 5570453523)) (node (lf 101167217918100) (lf 113254932742184) (lf 101167217918100) (lf 101167217918100)) (node (lf 9224371956933029675162) (lf 108864469516348) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 8707854085975643488294) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416458905) (lf 1080981569252753494) (lf 12416458905) (lf 12416458905)) (node (lf 33539064422427) (lf 1080963973643829302) (lf 33539064422427) (lf 33539064422427)) (node (lf 7449944167) (lf 747674506507878412) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 1044936275599753272) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 9298239956233342550032) (lf 2214830097) (lf 2214830097)) (node (lf 7047028807) (lf 9298140910026889052236) (lf 7047028807) (lf 7047028807)) (node (lf 139104396091597) (lf 7453286327881157722132) (lf 139104396091597) (lf 139104396091597)) (lf 3359035))) (node (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 1974465) (lf 918820090991411228) (lf 1974465) (lf 1974465)) (node (lf 1810643) (lf 134153237332004) (lf 1810643) (lf 1810643)) (node (lf 16712130803) (lf 111056580591652) (lf 16712130803) (lf 16712130803))) (node (node (lf 29139004465157) (lf 1135002774548742190) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407757334) (lf 1135043453861691432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766813) (lf 1004418178912763974) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719085) (lf 1098971775351881770) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111115) (lf 864770297587630096) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 9298239979323086733370) (lf 35738222026781) (lf 35738222026781)) (node (lf 62129454243881) (lf 801717703512834060) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490065) (lf 990907372917112892) (lf 3490065) (lf 3490065))) (node (node (lf 303139) (lf 9150395792063801491480) (lf 303139) (lf 303139)) (node (lf 1053962173398221003) (lf 9298276037806919712880) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16040943823) (lf 990873288056471572) (lf 16040943823) (lf 16040943823)) (lf 3260743)))) (node (node (node (node (lf 155655) (lf 3490139) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 9150503878454858579992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849485) (lf 1044957718492545036) (lf 121509793849485) (lf 121509793849485)) (node (lf 8255332435) (lf 9003001981259928535060) (lf 8255332435) (lf 8255332435))) (node (node (lf 3154255887) (lf 864780748316999696) (lf 3154255887) (lf 3154255887)) (node (lf 1482805) (lf 9150566931048665137180) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951430) (lf 1062954526560845862) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554745) (lf 8117333095634495160358) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838659603) (lf 1080966176089964602) (lf 5838659603) (lf 5838659603)) (node (lf 66524279136281) (lf 7896071253637961613364) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 1044957723190165586) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 945853784188928050) (lf 2056415) (lf 2056415))) (node (node (lf 990879889489084564) (lf 9297996761853464100880) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564847) (lf 1080976068271767624) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 909804096448970764) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 8707809069770579001418) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3342697) (lf 4765048839) (lf 4765048839)) (node (lf 10994736881380117200906) (lf 6641611578635998052380) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302231057) (lf 1004418175557320724) (lf 5302231057) (lf 5302231057)) (node (lf 13724936103172250681444) (lf 97860561813540) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1224996691971784716) (lf 783715955829489692) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64325255864341) (lf 864793387331960872) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278219) (lf 1062972119552196658) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 9002839861568947552294) (lf 8389615675) (lf 8389615675))) (node (node (lf 48932092846101) (lf 131952334995528) (lf 48932092846101) (lf 48932092846101)) (node (lf 136901614297241) (lf 9298086853637220974644) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852597349) (lf 1062977070374420584) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 891813887195267128) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826977) (lf 8043699229632225706000) (lf 1826977) (lf 1826977)) (node (lf 56630687948871) (lf 1135039055815114824) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788193594314408036) (lf 1044916484390027284) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522863) (lf 9003074078436385194076) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1138699) (lf 3342709) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852390) (lf 9150404801462079504412) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 50033618214931) (lf 14965768228) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114357) (lf 5906071588) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013707411) (lf 105564055535656) (lf 12013707411) (lf 12013707411)) (node (lf 134152566751380) (lf 136347495497768) (lf 134152566751380) (lf 134152566751380)) (node (lf 8389369947) (lf 122609640030268) (lf 8389369947) (lf 8389369947)) (node (lf 70926889492541) (lf 9003074048749571244070) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1946378251) (lf 1117024659922944112) (lf 1946378251) (lf 1946378251)) (node (lf 67623924883483) (lf 864793387868880954) (lf 67623924883483) (lf 67623924883483)) (node (lf 6912794663) (lf 76971719819276) (lf 6912794663) (lf 6912794663)) (node (lf 3260675) (lf 8707908139066776682552) (lf 3260675) (lf 3260675))) (node (node (lf 4362346521) (lf 9297861658262689251352) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 9150548944137946316878) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 828743699323617300) (lf 16980484325) (lf 16980484325)) (lf 3522875))) (node (node (node (lf 15944059559941) (lf 3473791) (lf 15944059559941) (lf 15944059559941)) (node (lf 1466419) (lf 1080949679992668188) (lf 1466419) (lf 1466419)) (node (lf 1728661) (lf 1004400584578973734) (lf 1728661) (lf 1728661)) (node (lf 16577880279) (lf 990907372917112868) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182836931262867980292) (lf 918833290969448500) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 927837185985019950) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053652125) (lf 1062958376529264710) (lf 139103053652125) (lf 139103053652125)) (node (lf 1153060609606975724) (lf 8117396152626348228658) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 33537050976269) (lf 1080943082922639376) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 981890277923422272) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129453998121) (lf 7305739392490930634764) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277077) (lf 127550328864828) (lf 3277077) (lf 3277077))) (node (node (lf 1368227) (lf 9150404799263056248856) (lf 1368227) (lf 1368227)) (node (lf 1053962173398212746) (lf 122604942032908) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040714415) (lf 7453376399873705295892) (lf 16040714415) (lf 16040714415)) (lf 3424585)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 9150548914451132366872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472097464460) (lf 105013292859412) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662547) (lf 801731996492808228) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956875) (lf 981874338628845584) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864371) (lf 9298275991627431346204) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 1004411579963850794) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 7453286337776762372134) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268893331) (lf 918839888039215168) (lf 10268893331) (lf 10268893331)) (node (lf 31339638497305) (lf 918833285130944564) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925349) (lf 122610311200856) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 1044932977064869938) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 8855301925681393827856) (lf 270363) (lf 270363)) (node (lf 96718788228421268288241696) (lf 981897974504865864) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 1044912086343942156) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 1098989367538155594) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1630343) (lf 3260781) (lf 1630343) (lf 1630343)) (node (lf 15772115115) (lf 6715425576528734748700) (lf 15772115115) (lf 15772115115)) (node (lf 925775) (lf 1044957719029415956) (lf 925775) (lf 925775)) (node (lf 13724936103172250566708) (lf 1044932977064558628) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1187981) (lf 864780749122306076) (lf 1187981) (lf 1187981)) (node (lf 64324987297813) (lf 1135009369000722472) (lf 64324987297813) (lf 64324987297813)) (node (lf 12765696388745191309338) (lf 1004413779926663224) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980599019) (lf 1044926379994873894) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330573028833030774806) (lf 927853684363739212) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 136902151184537) (lf 7527109351664846848054) (lf 136902151184537) (lf 136902151184537)) (node (lf 7852564517) (lf 6124985642184786214924) (lf 7852564517) (lf 7852564517)) (node (lf 17249050873) (lf 9002902921859335503928) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826971) (lf 7896134284241535614992) (lf 1826971) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 8855365009061525962828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788193594314358860) (lf 747678906030800916) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3326259))) (node (node (node (lf 5033517067) (lf 3449251) (lf 5033517067) (lf 5033517067)) (node (lf 11745452175) (lf 8855274910680699322396) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668770955282) (lf 122609640030244) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443547829) (lf 134148203708452) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013756563) (lf 136350381572136) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796951) (lf 963883575726948392) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389369933) (lf 122610311200828) (lf 8389369933) (lf 8389369933)) (node (lf 68726792364093) (lf 7305739408983605051434) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 6641530507245635469328) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 918836583665827898) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257831) (lf 6789149493632830849036) (lf 15638257831) (lf 15638257831)) (node (lf 3326211) (lf 990900775847247932) (lf 3326211) (lf 3326211))) (node (node (lf 532513) (lf 83567715876888) (lf 532513) (lf 532513)) (node (lf 99740291179273090748661770) (lf 9150666037728258162766) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 8117396136133673811988) (lf 7584210991) (lf 7584210991)) (lf 3408193))) (node (node (node (lf 9887797105876965343236) (lf 89620667195420) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 63225878470707) (lf 7896125283639350624284) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443482261) (lf 122606687060006) (lf 16443482261) (lf 16443482261)) (node (lf 16577650871) (lf 127550328864804) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312403) (lf 1135006070465912884) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 7600878312461798129716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 1004418179181199434) (lf 1827023) (lf 1827023)) (node (lf 1153060609204256988) (lf 945853783786094642) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85835946946058649289785356) (lf 7084360451406527102992) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570810909) (lf 8043699256020504772672) (lf 68723570810909) (lf 68723570810909)) (node (lf 108807456308923179341512744) (lf 8117396131735627300876) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490073) (lf 1062970465587003452) (lf 3490073) (lf 3490073))) (node (node (lf 55528894308389) (lf 8855301930079440338968) (lf 55528894308389) (lf 55528894308389)) (node (lf 5167996941) (lf 1004403881369075724) (lf 5167996941) (lf 5167996941)) (node (lf 7584194665) (lf 7748542319452104507412) (lf 7584194665) (lf 7584194665)) (lf 3293515)))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 819740897712603164) (lf 57727112241189) (lf 57727112241189)) (node (lf 43435743043599) (lf 1004396185324437524) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 909818389160312868) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 734172511369134104) (lf 11745222795) (lf 11745222795)) (node (lf 29140480991253) (lf 98960878764072) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882121) (lf 1044957720505810986) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315284664) (lf 9002812839971183280166) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159251) (lf 1080969474624847936) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023593) (lf 1080962874132201524) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 129757338239064) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 9003001997752602951730) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221199) (lf 927820693310603280) (lf 221199) (lf 221199)) (node (lf 1153027620231119008) (lf 981902372551442504) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943787) (lf 747678904554389524) (lf 16040943787) (lf 16040943787)) (node (lf 3244331) (lf 1062964968028831826) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355901063) (lf 3408241) (lf 13355901063) (lf 13355901063)) (node (lf 1941675) (lf 7527082315773431414812) (lf 1941675) (lf 1941675)) (node (lf 925773) (lf 105014500835364) (lf 925773) (lf 925773)) (node (lf 16980549875) (lf 909828284765110308) (lf 16980549875) (lf 16980549875))) (node (node (lf 1812111379) (lf 927831143905607708) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 1080969471201902632) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855771) (lf 1004423675531460664) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315707) (lf 8117477210822571278374) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416393367) (lf 1117004868713644108) (lf 12416393367) (lf 12416393367)) (node (lf 1116998273120764056) (lf 9150449851752004452406) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 16443613413) (lf 7453151215494289850380) (lf 16443613413) (lf 16443613413)) (node (lf 17249018049) (lf 8707773031077955321912) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564815) (lf 9298086833846011674640) (lf 1564815) (lf 1564815)) (node (lf 126457663250566) (lf 8855401037858544992332) (lf 126457663250566) (lf 126457663250566)) (node (lf 16980484331) (lf 765693304540315668) (lf 16980484331) (lf 16980484331)) (lf 3424567))) (node (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 1433745) (lf 8043645193033766928412) (lf 1433745) (lf 1433745)) (node (lf 16309248211) (lf 122610311200804) (lf 16309248211) (lf 16309248211)) (node (lf 8121147447) (lf 990900775847247908) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 95668450951214) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 1117010363385823272) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980353243) (lf 129757338239036) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672121417788) (lf 8560118005998136262698) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 7526974222785304559632) (lf 14698127515) (lf 14698127515)) (node (lf 1126004372998078618) (lf 9150503897146556252218) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16577781927) (lf 8117315066942334484492) (lf 16577781927) (lf 16577781927)) (node (lf 3293453) (lf 111056580591676) (lf 3293453) (lf 3293453))) (node (node (lf 10805780625) (lf 6715425574329711493144) (lf 10805780625) (lf 10805780625)) (node (lf 113813212455051) (lf 9298276023513268551766) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194347) (lf 891794094777925652) (lf 16175194347) (lf 16175194347)) (lf 3522881))) (node (node (node (lf 10537246859) (lf 112161125400643) (lf 10537246859) (lf 10537246859)) (node (lf 133602945179827) (lf 9298077833243826683932) (lf 133602945179827) (lf 133602945179827)) (node (lf 48934106587159) (lf 945860936248999974) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528306077753) (lf 1062970465587003428) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12147990677) (lf 981884785264377910) (lf 12147990677) (lf 12147990677)) (node (lf 31339772813353) (lf 7084387492795500675124) (lf 31339772813353) (lf 31339772813353)) (node (lf 1056861) (lf 1044957722653294666) (lf 1056861) (lf 1056861)) (node (lf 14093889000144529899582) (lf 1062947375842558002) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 85837127663780156267462668) (lf 9297969740255699828752) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 8855365002464456196160) (lf 1564735) (lf 1564735)) (node (lf 136905372803303) (lf 891789696731414540) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522845) (lf 8707773038774536716358) (lf 3522845) (lf 3522845))) (node (node (lf 88255274414891845003001860) (lf 963853888912949272) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7315628109) (lf 1004413776973873164) (lf 7315628109) (lf 7315628109)) (node (lf 16175194345) (lf 8707809040083765051412) (lf 16175194345) (lf 16175194345)) (lf 3293523))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 7896125281440327368728) (lf 56628003282983) (lf 56628003282983)) (node (lf 15906480331) (lf 990896930777956364) (lf 15906480331) (lf 15906480331)) (node (lf 1990771) (lf 1098959680724205588) (lf 1990771) (lf 1990771))) (node (node (lf 13758603405) (lf 810737552788455440) (lf 13758603405) (lf 13758603405)) (node (lf 8929043885775664726162) (lf 9150548916650155622428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164807) (lf 1004423674323501094) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 6567806593440074252326) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3691192343) (lf 918836589504331834) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023607) (lf 864790089333997620) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 115461539430482) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 7748542335944778924082) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682637) (lf 7084387473004291375120) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581247) (lf 927853678659469384) (lf 1581247) (lf 1581247)) (node (lf 136355080093924) (lf 1044912086343712780) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522847) (lf 1062958370959065158) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (node (lf 32438747488267) (lf 1080949679992406044) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071978770998018190) (lf 909832138022010900) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727329415221) (lf 1098969576328445988) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7600842263877932630150) (lf 1080953530968047640) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524332597) (lf 1080963973643681832) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120901657) (lf 122607492595762) (lf 8120901657) (lf 8120901657)) (node (lf 8389615731) (lf 8117396146029278461990) (lf 8389615731) (lf 8389615731))) (node (node (lf 1253401) (lf 117658683621448) (lf 1253401) (lf 1253401)) (node (lf 136901614297269) (lf 9298077846437966217268) (lf 136901614297269) (lf 136901614297269)) (node (lf 1089999768121016482) (lf 1062972122370768988) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 8658067521) (lf 1044936275599523896) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319063) (lf 1134986279256653840) (lf 1319063) (lf 1319063)) (node (lf 1867980) (lf 1117012562409111624) (lf 1867980) (lf 1867980)) (node (lf 1941613) (lf 909808493555646484) (lf 1941613) (lf 1941613)) (node (lf 3440943) (lf 1099008059235991640) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1179782) (lf 3228021) (lf 1179782) (lf 1179782)) (node (lf 61026049810471) (lf 6863008536317934354460) (lf 61026049810471) (lf 61026049810471)) (node (lf 925713) (lf 105015708942372) (lf 925713) (lf 925713)) (node (lf 139104933028021) (lf 1098979471933243428) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82814444134824463330082835) (lf 1134996726765027356) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134152768102578) (lf 117653516124200) (lf 134152768102578) (lf 134152768102578)) (node (lf 9224371956933029609626) (lf 122608834625596) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 9003001991155533185062) (lf 2072701) (lf 2072701))) (node (node (lf 828750302635278484) (lf 1117010366271782998) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 67624059232299) (lf 1116992771199664182) (lf 67624059232299) (lf 67624059232299)) (node (lf 7986815079) (lf 76969840771084) (lf 7986815079) (lf 7986815079)) (node (lf 3219847) (lf 1062950674377670712) (lf 3219847) (lf 3219847))) (node (node (lf 4362346525) (lf 6715317487938654404632) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745223) (lf 9150666036628746534988) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980517101) (lf 801722103438393364) (lf 16980517101) (lf 16980517101)) (lf 3391803))) (node (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1974417) (lf 927827290380369948) (lf 1974417) (lf 1974417)) (node (lf 16443482323) (lf 134155384815652) (lf 16443482323) (lf 16443482323)) (node (lf 16712130791) (lf 990902974870536228) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182728842672787832836) (lf 819754099167117364) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107957927) (lf 9297969756748374245422) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353229) (lf 122608834773062) (lf 16980353229) (lf 16980353229)) (node (lf 141304224653533) (lf 828760191998033970) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698373275) (lf 79169669365776) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 918839882200711232) (lf 68723839311931) (lf 68723839311931)) (node (lf 62129454227497) (lf 7305712370893166362636) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424531) (lf 1044950569250865212) (lf 3424531) (lf 3424531))) (node (node (lf 319523) (lf 9297969744653746339864) (lf 319523) (lf 319523)) (node (lf 981897982156300426) (lf 122606687084582) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040943791) (lf 1044916484390223892) (lf 16040943791) (lf 16040943791)) (lf 3293511)))) (node (node (node (node (lf 548871) (lf 3539291) (lf 548871) (lf 548871)) (node (lf 88859811120682653817520134) (lf 9298077831044803428376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611405) (lf 1062972117002059788) (lf 15906611405) (lf 15906611405)) (node (lf 7718199347) (lf 9003056024455457079316) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154239499) (lf 918823943845543952) (lf 3154239499) (lf 3154239499)) (node (lf 33538930286643) (lf 9298140883638609985564) (lf 33538930286643) (lf 33538930286643)) (node (lf 999917328870719638) (lf 1062972118746890278) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775456441) (lf 8707628905994274553894) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3691175943) (lf 1116994973108994106) (lf 3691175943) (lf 3691175943)) (node (lf 35737953542185) (lf 8855301945472603127860) (lf 35737953542185) (lf 35737953542185)) (node (lf 942115) (lf 1062972121699680338) (lf 942115) (lf 942115)) (node (lf 2056383) (lf 8707809056576439468082) (lf 2056383) (lf 2056383))) (node (node (lf 990879889489084556) (lf 864770298124697616) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1581121) (lf 1117004865827602504) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 945832893468000268) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 9002956974950468698186) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1171591) (lf 3178861) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 6862972507520915324956) (lf 12550791339) (lf 12550791339)) (node (lf 647241) (lf 105013293285396) (lf 647241) (lf 647241)) (node (lf 112434676557187077582389300) (lf 891810587452260388) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9731956877) (lf 810737553593761820) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 102259413696552) (lf 33538661720085) (lf 33538661720085)) (node (lf 67626206978123) (lf 1099000916571226162) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332411) (lf 909818389160493094) (lf 8255332411) (lf 8255332411))) (node (node (lf 10330428900450345598996) (lf 131948912115779) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115288703129) (lf 8855419039062914973748) (lf 106115288703129) (lf 106115288703129)) (node (lf 7047258149) (lf 1099005865245966440) (lf 7047258149) (lf 7047258149)) (node (lf 1056881) (lf 8117459206319666413624) (lf 1056881) (lf 1056881))) (node (node (lf 1269911) (lf 8855355968876922372112) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 1135043453861691464) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429734148749317144652) (lf 1098959680723779604) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3162419) (lf 9003074085033454960744) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2885787659) (lf 3252619) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 7084387479601361141788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63227757748243) (lf 122608834625572) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980549861) (lf 120952453562404) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161191059) (lf 112161125400616) (lf 14161191059) (lf 14161191059)) (node (lf 134152768102548) (lf 138546787188776) (lf 134152768102548) (lf 134152768102548)) (node (lf 6241869853) (lf 12818513980) (lf 6241869853) (lf 6241869853)) (node (lf 68727329366109) (lf 6789203553321033809962) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 1135039058432458864) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 7527136375461634375738) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16040927463) (lf 1098955282677268492) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 9003056044246666379320) (lf 3285391) (lf 3285391))) (node (node (lf 270361) (lf 810731499300388888) (lf 270361) (lf 270361)) (node (lf 50033081294923) (lf 9298122896727891165262) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676941) (lf 7305739396888977145876) (lf 15906676941) (lf 15906676941)) (lf 3277117))) (node (node (node (lf 42333143965709) (lf 3506559) (lf 42333143965709) (lf 42333143965709)) (node (lf 32439284441139) (lf 1116978477548503068) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443400341) (lf 860288695038050342) (lf 16443400341) (lf 16443400341)) (node (lf 16577880247) (lf 1062964968028782628) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182836931263069331460) (lf 918833285130903604) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 7010591510958326464662) (lf 1080959575597318190) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135028616763637916) (lf 1062972120894373958) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1153060609606975708) (lf 8707691962986127622194) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51129237020685) (lf 1116971880478474256) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977629) (lf 1080969471201968192) (lf 35738221977629) (lf 35738221977629)) (node (lf 66527500509225) (lf 7453313345080875483148) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293461) (lf 129749620555836) (lf 3293461) (lf 3293461))) (node (node (lf 1400995) (lf 7084387477402337886232) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 860278797688422412) (lf 1679437) (lf 1679437)) (node (lf 8855513644349823500462) (lf 7748524305053594992660) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 9298140881439586730008) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 122605478903828) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 828753594659684388) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 1080953530431176720) (lf 9731956871) (lf 9731956871)) (node (lf 33538661834789) (lf 864786790262095912) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401673) (lf 105014769680426) (lf 5973401673) (lf 5973401673)) (node (lf 141303956185273) (lf 8117369124431514189862) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268893319) (lf 927847087293972544) (lf 10268893319) (lf 10268893319)) (node (lf 66524279119913) (lf 927840484519903284) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990885) (lf 127556167467096) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 1098976173398622258) (lf 1958111) (lf 1958111))) (node (node (lf 270359) (lf 9150449830861283524624) (lf 270359) (lf 270359)) (node (lf 11806492703664705601568) (lf 1080977167783411784) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846266603) (lf 1062926485121859596) (lf 16846266603) (lf 16846266603)) (node (lf 3424553) (lf 9003074068540780544074) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 129205167022219) (lf 6862999529118679597084) (lf 129205167022219) (lf 129205167022219)) (node (lf 647185) (lf 1062972117538930708) (lf 647185) (lf 647185)) (node (lf 139104933028083) (lf 1098976173398310948) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1319057) (lf 864776894858919964) (lf 1319057) (lf 1319057)) (node (lf 93091568025198314593337380) (lf 105557948629032) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765696388194831515674) (lf 1004418177973239864) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16980599003) (lf 1062940778772791334) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330573028833030774804) (lf 963882481382768716) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 864792845495992472) (lf 864791188845625398) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15906709733) (lf 6789068428839538032652) (lf 15906709733) (lf 15906709733)) (node (lf 17249050865) (lf 909828285704781880) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237135) (lf 8043708236831480463376) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 9150512914241415659596) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091627) (lf 8117315071340380995604) (lf 139104396091627) (lf 139104396091627)) (lf 3375413))) (node (node (node (lf 9597722763) (lf 3506553) (lf 9597722763) (lf 9597722763)) (node (lf 11745419407) (lf 9297996768450533867548) (lf 11745419407) (lf 11745419407)) (node (lf 14698602707) (lf 12818513956) (lf 14698602707) (lf 14698602707)) (node (lf 9298276040563618513076) (lf 909835981346619428) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161240211) (lf 138549404860456) (lf 14161240211) (lf 14161240211)) (node (lf 65424767508531) (lf 1080977167783411752) (lf 65424767508531) (lf 65424767508531)) (node (lf 6241755165) (lf 127556167467068) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658419804) (lf 7453313361573549899818) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361555) (lf 6862891436130552741904) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 1080966172667084858) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 747674507984289804) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 1044943972181000252) (lf 3178765) (lf 3178765))) (node (node (lf 10805813401) (lf 927825091356852248) (lf 10805813401) (lf 10805813401)) (node (lf 99740291233316286277107722) (lf 9298239990318203011150) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960495) (lf 8560117993903508357140) (lf 7449960495) (lf 7449960495)) (lf 3440961))) (node (node (node (lf 9887797112474035109892) (lf 10939293736) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 92487031301390908245950482) (lf 8043699236229295472668) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2007189) (lf 1004411579695415334) (lf 2007189) (lf 2007189)) (node (lf 2039929) (lf 129749620555812) (lf 2039929) (lf 2039929))) (node (node (lf 99516339658901) (lf 837769597188259894) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 8855256909476329340980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761945) (lf 111063492919370) (lf 761945) (lf 761945)) (node (lf 1007735) (lf 97862440943666) (lf 1007735) (lf 1007735))) (node (node (lf 85837127537679366701088780) (lf 810727102596153360) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11658630518499585720348) (lf 8855355995265201438784) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 108807751456828358694338600) (lf 8560117989505461846028) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375389) (lf 1098999263142838332) (lf 3375389) (lf 3375389))) (node (node (lf 10773132748219717271556) (lf 9150449835259330035736) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 59929625469003) (lf 105012756185100) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242088) (lf 909808494495481876) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 3195235) (lf 1335443) (lf 1335443)) (node (lf 57728185999399) (lf 837755296490520604) (lf 57728185999399) (lf 57728185999399)) (node (lf 113813078204559) (lf 1004400583371014164) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 945847186716147748) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 89620398538776) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412517) (lf 927840484519739432) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106505241) (lf 1004403883919212594) (lf 48934106505241) (lf 48934106505241)) (node (lf 1121531563521933496) (lf 828753594928267302) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429642899) (lf 1116998271643877440) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023577) (lf 1116991671688036404) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892515) (lf 134153237332056) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 9003056040948131495986) (lf 2105473) (lf 2105473))) (node (node (lf 188431) (lf 963849490866438160) (lf 188431) (lf 188431)) (node (lf 581699) (lf 1080981565829988424) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 801722100888141844) (lf 16846250187) (lf 16846250187)) (node (lf 3260715) (lf 9003074072938827055186) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 1941645) (lf 7600869292068403839004) (lf 1941645) (lf 1941645)) (node (lf 630801) (lf 122606686879780) (lf 630801) (lf 630801)) (node (lf 139104664576181) (lf 101160975794212) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3422724115) (lf 963859940924637212) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025331) (lf 1116998268757737512) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407790235) (lf 1044940129259290680) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 8707773021182350671910) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805780629) (lf 1135019267223158860) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 9298023804341949300790) (lf 1531963) (lf 1531963)) (node (lf 1941733) (lf 7748299120674179547148) (lf 1941733) (lf 1941733)) (node (lf 17248952513) (lf 9002920936257845018680) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826959) (lf 8855419019271705673744) (lf 1826959) (lf 1826959)) (node (lf 126458200121478) (lf 9150548943038434689100) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906726093) (lf 9002776801278559600660) (lf 15906726093) (lf 15906726093)) (lf 3473719))) (node (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 1974447) (lf 8855301932278463594524) (lf 1974447) (lf 1974447)) (node (lf 14698569875) (lf 127556167467044) (lf 14698569875) (lf 14698569875)) (node (lf 7986896951) (lf 1062958370958917668) (lf 7986896951) (lf 7986896951))) (node (node (lf 15944596496403) (lf 918829992434565166) (lf 15944596496403) (lf 15944596496403)) (node (lf 93694038668630720082395158) (lf 1080983764853276712) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832853149) (lf 134153237332028) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792886373586534460) (lf 93464394432554) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627475) (lf 8855139796094808195088) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998013082) (lf 9298077849736501100602) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15503777959) (lf 9002758782482003574796) (lf 15503777959) (lf 15503777959)) (node (lf 3326221) (lf 1044946171204288572) (lf 3326221) (lf 3326221))) (node (node (lf 12953329817) (lf 7084360455804573614104) (lf 12953329817) (lf 12953329817)) (node (lf 129207314784459) (lf 9150666044325327929434) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194343) (lf 909808493555843092) (lf 16175194343) (lf 16175194343)) (lf 3547567))) (node (node (node (lf 112710479093899) (lf 734170311808974864) (lf 112710479093899) (lf 112710479093899)) (node (lf 133603213615283) (lf 8043708243428550230044) (lf 133603213615283) (lf 133603213615283)) (node (lf 65426915254343) (lf 1004418176765280294) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528305946681) (lf 1098999263142838308) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 810733705035423890) (lf 1080963977066709046) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 31339772813337) (lf 837768491569725492) (lf 31339772813337) (lf 31339772813337)) (node (lf 761889) (lf 1062960575552520266) (lf 761889) (lf 761889)) (node (lf 2105595) (lf 1098976173398392882) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 7084369458605781860368) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 532543) (lf 9298140903429819285568) (lf 532543) (lf 532543)) (node (lf 136905372803301) (lf 909804095509331980) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359007) (lf 9002920943954426413126) (lf 3359007) (lf 3359007))) (node (node (lf 10773348927598900822020) (lf 981868287690866712) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6241755149) (lf 945860934504169484) (lf 6241755149) (lf 6241755149)) (node (lf 16175177961) (lf 9002956945263654748180) (lf 16175177961) (lf 16175177961)) (lf 3342675))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 548869) (lf 548869)) (node (lf 30239724199943) (lf 8043699234030272217112) (lf 30239724199943) (lf 30239724199943)) (node (lf 13758980237) (lf 1004423672578670604) (lf 13758980237) (lf 13758980237)) (node (lf 7852679251) (lf 8560280123490093989908) (lf 7852679251) (lf 7852679251))) (node (node (lf 918820095555379338) (lf 819744752043212816) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8929061900174174208146) (lf 9298122869240100470812) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 118211661586583) (lf 1044940128051331110) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445145505848) (lf 765703200144965670) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838675991) (lf 927843788759089210) (lf 5838675991) (lf 5838675991)) (node (lf 31339772715033) (lf 7527136372163099492404) (lf 31339772715033) (lf 31339772715033)) (node (lf 876647) (lf 122609640079442) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 909824987169898546) (lf 2056439) (lf 2056439))) (node (node (lf 720662262378037388) (lf 7527109330774125920272) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564859) (lf 963882476215304264) (lf 1564859) (lf 1564859)) (node (lf 136355549880550) (lf 7748524300655548481548) (lf 136355549880550) (lf 136355549880550)) (node (lf 3178789) (lf 9003074066341757288518) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 58827831894059) (lf 1116978477548240924) (lf 58827831894059) (lf 58827831894059)) (node (lf 647245) (lf 1004413777510744084) (lf 647245) (lf 647245)) (node (lf 68727597867061) (lf 93462515236900) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187857) (lf 1116982327987077144) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 1116992771199516712) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426767385) (lf 1004423675128807474) (lf 66526426767385) (lf 66526426767385)) (node (lf 8389615723) (lf 8560118003799113007142) (lf 8389615723) (lf 8389615723))) (node (node (lf 48929945346069) (lf 119857706909768) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719513) (lf 8043708256622689763380) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876069) (lf 1099000919389798492) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 1098979471933276216) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319055) (lf 7600977371862391160848) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 1135026961187029064) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 945837291111481364) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457327) (lf 8707908158857985982556) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1245318) (lf 3277173) (lf 1245318) (lf 1245318)) (node (lf 61026049810447) (lf 7084369465202851627036) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728595) (lf 122607894986788) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 108856349261860) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 98966985670696) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319124) (lf 119852807815208) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810525) (lf 111063492804668) (lf 1810525) (lf 1810525)) (node (lf 68727732019261) (lf 8707908129171172032550) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1269787) (lf 1080983768276009050) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 8855355989767643299894) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274567) (lf 891789696731217932) (lf 7047274567) (lf 7047274567)) (node (lf 3227907) (lf 1098979471933505592) (lf 3227907) (lf 3227907))) (node (node (lf 270365) (lf 7084252369413516525592) (lf 270365) (lf 270365)) (node (lf 7047159881) (lf 9298239989218691383372) (lf 7047159881) (lf 7047159881)) (node (lf 16175177933) (lf 8560090972305744085012) (lf 16175177933) (lf 16175177933)) (lf 3440955))) (node (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 16174817425) (lf 963856087936204828) (lf 16174817425) (lf 16174817425)) (node (lf 14832787605) (lf 860280998456541222) (lf 14832787605) (lf 14832787605)) (node (lf 16712130775) (lf 1098989367538040868) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182836931263069331474) (lf 837768497676632116) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 101717107957911) (lf 7084387489496965791790) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832738461) (lf 1004423676470984774) (lf 14832738461) (lf 14832738461)) (node (lf 139104664527069) (lf 7305739413381651562546) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8043618171440365453450) (lf 918813493921382416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 927847081589669952) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642313) (lf 801717705391882252) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178773) (lf 1098993765584617532) (lf 3178773) (lf 3178773))) (node (node (lf 352291) (lf 7084369463003828371480) (lf 352291) (lf 352291)) (node (lf 1053955576194228362) (lf 1004384090159480844) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16040911055) (lf 1062930883168141332) (lf 16040911055) (lf 16040911055)) (lf 3342663)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 8855364980474223640600) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832738445) (lf 1098983321835044876) (lf 14832738445) (lf 14832738445)) (node (lf 16577896691) (lf 9003074038853966594068) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154239495) (lf 927831143100301328) (lf 3154239495) (lf 3154239495)) (node (lf 31339638579237) (lf 9150666010240467468316) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553951382) (lf 1098983323579875366) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283625) (lf 9002776811174164250662) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838659591) (lf 1135009371618508858) (lf 5838659591) (lf 5838659591)) (node (lf 35737953542169) (lf 9150449850652492824628) (lf 35737953542169) (lf 35737953542169)) (node (lf 106994141370981130044981282) (lf 1099000918718709842) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 9002956961756329164850) (lf 2023663) (lf 2023663))) (node (node (lf 990878240020267148) (lf 7527136352371890192400) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806208975238779568160) (lf 1135019264605519944) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742763) (lf 8707809035685718540300) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 1044946171204403274) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1237127) (lf 3195245) (lf 1237127) (lf 1237127)) (node (lf 15772016811) (lf 7084333436405832597532) (lf 15772016811) (lf 15772016811)) (node (lf 7583948873) (lf 122605479329812) (lf 7583948873) (lf 7583948873)) (node (lf 13724918087124272316468) (lf 945853783786012708) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1187983) (lf 819744752848519196) (lf 1187983) (lf 1187983)) (node (lf 64325524299813) (lf 918836583665713192) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398212635) (lf 122607895019576) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255135803) (lf 91265371176998) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252200188107210772) (lf 136350381572168) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136902151184565) (lf 9150666023434607001652) (lf 136902151184565) (lf 136902151184565)) (node (lf 7852630117) (lf 1099005867393450088) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 8560181064089500958776) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269903) (lf 9150503874056812068880) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768226848834) (lf 7896134317226884448332) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788193594314408012) (lf 6567788569145960087572) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3227955))) (node (node (node (lf 5033271307) (lf 3375481) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 837755297430192156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470404365078690807826) (lf 122609103093796) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104664461493) (lf 127550328635428) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013723795) (lf 119857706909736) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1080976068271767592) (lf 1499191) (lf 1499191)) (node (lf 68725718605901) (lf 14965997628) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366077) (lf 801734196187250730) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107144219) (lf 1135043456478969976) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 8855301948771138011194) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577798375) (lf 6272640659568023879692) (lf 16577798375) (lf 16577798375)) (node (lf 3293443) (lf 9003074058645175894072) (lf 3293443) (lf 3293443))) (node (node (lf 4362346513) (lf 819738698689347608) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385855918146) (lf 9150566958536455831630) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16980484301) (lf 7453313349478921994260) (lf 16980484301) (lf 16980484301)) (lf 3350935))) (node (node (node (lf 9887580933094851559428) (lf 3539327) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 32439150206995) (lf 1134992876326420508) (lf 32439150206995) (lf 32439150206995)) (node (lf 2007261) (lf 1004403883113906214) (lf 2007261) (lf 2007261)) (node (lf 16577781975) (lf 1098993765584617508) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657363) (lf 1080962877555081268) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 6863008549512073887796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 1099000917913403462) (lf 1827035) (lf 1827035)) (node (lf 1153060609606910172) (lf 9002839868166017318962) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51131384569877) (lf 783705504831881232) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311925) (lf 1116998268757803072) (lf 68723839311925) (lf 68723839311925)) (node (lf 108807751488355205487820872) (lf 7748461250260765179916) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326229) (lf 134148203937852) (lf 3326229) (lf 3326229))) (node (node (lf 1466531) (lf 9297996766251510611992) (lf 1466531) (lf 1466531)) (node (lf 6241755211) (lf 1004393985764278284) (lf 6241755211) (lf 6241755211)) (node (lf 1974385) (lf 8707754996888236507156) (lf 1974385) (lf 1974385)) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 9150666008041444212760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 860278798225293332) (lf 5302214727) (lf 5302214727)) (node (lf 16577880275) (lf 91263491948580) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745239183) (lf 1116982327450206224) (lf 11745239183) (lf 11745239183)) (node (lf 33538661834773) (lf 819754091852234792) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120901719) (lf 122606955724842) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410315284712) (lf 8560090982201348735014) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282175639) (lf 963875884313002048) (lf 12282175639) (lf 12282175639)) (node (lf 66524279119897) (lf 963869282075738164) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876131) (lf 127558314950744) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 8560280139982768406578) (lf 1958079) (lf 1958079))) (node (node (lf 270351) (lf 9298023783451228373008) (lf 270351) (lf 270351)) (node (lf 11806492703664705568800) (lf 1117005965339246664) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726091) (lf 1098955282677694476) (lf 15906726091) (lf 15906726091)) (node (lf 3457321) (lf 990907372917162066) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355835527) (lf 3342701) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 7084360458003596869660) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583948817) (lf 1098983322371915796) (lf 7583948817) (lf 7583948817)) (node (lf 16712114419) (lf 101159096746020) (lf 16712114419) (lf 16712114419))) (node (node (lf 1204243) (lf 89620667236380) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 918839882200645672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733439179) (lf 105015709204536) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 1098969576328626214) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893333) (lf 981896879892283468) (lf 10268893333) (lf 10268893333)) (node (lf 1116998273120780468) (lf 7527136373262611120182) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16443580645) (lf 666609714691473420) (lf 16443580645) (lf 16443580645)) (node (lf 17249050817) (lf 8117477220718175928376) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564823) (lf 8855364976076177129488) (lf 1564823) (lf 1564823)) (node (lf 126458200178887) (lf 9298086866831360507980) (lf 126458200178887) (lf 126458200178887)) (node (lf 132507057873101) (lf 8707610881700160389140) (lf 132507057873101) (lf 132507057873101)) (lf 3424565))) (node (node (node (lf 10403029131) (lf 3539321) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 864776895194464284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 14965997604) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 945864778902454308) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 837765199141748782) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 1117005965339246632) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369885) (lf 127558314950716) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658419772) (lf 7748461266753439596586) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361547) (lf 7084252365015470014480) (lf 10537361547) (lf 10537361547)) (node (lf 855786745484361882) (lf 1135009369000837178) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040911015) (lf 7453232280287582666764) (lf 16040911015) (lf 16040911015)) (node (lf 3244301) (lf 1062958370958917692) (lf 3244301) (lf 3244301))) (node (node (lf 10805813393) (lf 1080947480969150488) (lf 10805813393) (lf 10805813393)) (node (lf 120410416455883) (lf 9150566962934502342742) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449927727) (lf 8707691946493453205524) (lf 7449927727) (lf 7449927727)) (lf 3473729))) (node (node (node (lf 9887797112474236461060) (lf 102265520676922) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 92487031319405306755432466) (lf 8855355975473992138780) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134155184259220) (lf 909832139229970470) (lf 134155184259220) (lf 134155184259220)) (node (lf 66528440295481) (lf 134148203937828) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537345173) (lf 864791194952532022) (lf 10537345173) (lf 10537345173)) (node (lf 1515577) (lf 9150404814656219037748) (lf 1515577) (lf 1515577)) (node (lf 8657805401) (lf 122609103208522) (lf 8657805401) (lf 8657805401)) (node (lf 1007727) (lf 990889780730888242) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280084) (lf 8855247882485865283600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11658900736126696767540) (lf 9150503900445091135552) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 108807751488355205487591464) (lf 8707691942095406694412) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391773) (lf 1062977062656868412) (lf 3391773) (lf 3391773))) (node (node (lf 10773348927599102173218) (lf 918817891968155672) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 51132458688525) (lf 1004411577950584844) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507192107241) (lf 8707773011286746021908) (lf 132507192107241) (lf 132507192107241)) (lf 3162451)))) (node (node (node (node (lf 89070240874630) (lf 3228003) (lf 89070240874630) (lf 89070240874630)) (node (lf 57728185999397) (lf 864776894657396764) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071978770998051014) (lf 1004403881905946644) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 91265370996772) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 864780748853870616) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412501) (lf 1080962874132037672) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426882073) (lf 1004411580500721714) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315186360) (lf 7305739406784581795878) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159239) (lf 1135012670153392192) (lf 12282159239) (lf 12282159239)) (node (lf 66524279021593) (lf 1135006070465953844) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990891) (lf 134155384815704) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 891813885987225656) (lf 8658067577) (lf 8658067577))) (node (node (lf 516111) (lf 981863889644355600) (lf 516111) (lf 516111)) (node (lf 614467) (lf 1117010363385823304) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 828743699055018004) (lf 16846250155) (lf 16846250155)) (node (lf 3309867) (lf 1044956066809086040) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10268844167) (lf 3482023) (lf 10268844167) (lf 10268844167)) (node (lf 15839084684) (lf 8043591149838238384156) (lf 15839084684) (lf 15839084684)) (node (lf 7583932433) (lf 105014769303588) (lf 7583932433) (lf 7583932433)) (node (lf 16443662517) (lf 990893079265738788) (lf 16443662517) (lf 16443662517))) (node (node (lf 5570207763) (lf 981874339434151964) (lf 5570207763) (lf 5570207763)) (node (lf 134702322573461) (lf 1135012667535654952) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029675210) (lf 1098983324787834936) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 1044926379995103270) (lf 16846250171) (lf 16846250171))) (node (node (lf 101715631349909) (lf 1080977171206242382) (lf 101715631349909) (lf 101715631349909)) (node (lf 33539064487979) (lf 918834384642572342) (lf 33539064487979) (lf 33539064487979)) (node (lf 2007269) (lf 666609716570521612) (lf 2007269) (lf 2007269)) (node (lf 1157563659344281792) (lf 945857082723811384) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 8191210140627507527822) (lf 9298140877041540218896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575865442438) (lf 9298122895628379537484) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 139104396091621) (lf 801722101559345172) (lf 139104396091621) (lf 139104396091621)) (lf 3506487))) (node (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 16174669969) (lf 9150449837458353291292) (lf 16174669969) (lf 16174669969)) (node (lf 16309182611) (lf 129755190755364) (lf 16309182611) (lf 16309182611)) (node (lf 7986798647) (lf 1098987168514752548) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944596496389) (lf 981880387217866798) (lf 15944596496389) (lf 15944596496389)) (node (lf 93696104730989123407855654) (lf 1117024657037197352) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103053766861) (lf 134155384815676) (lf 139103053766861) (lf 139103053766861)) (node (lf 139105067245805) (lf 990885382684377130) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111123) (lf 9297861653864642740240) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 9298086856935755857978) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266164902) (lf 6789167508031340363788) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408145) (lf 1098989367538040892) (lf 3408145) (lf 3408145))) (node (node (lf 12953329809) (lf 810731500642664472) (lf 12953329809) (lf 12953329809)) (node (lf 120410282221707) (lf 9298239996915272777818) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194319) (lf 945837291111677972) (lf 16175194319) (lf 16175194319)) (lf 3162439))) (node (node (node (lf 10537279629) (lf 734172510832263184) (lf 10537279629) (lf 10537279629)) (node (lf 133603213631667) (lf 8855364982673246896156) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106488855) (lf 105014501244966) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926621024313) (lf 1062977062656868388) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1237015) (lf 1116992774085738550) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 7527109350565335220276) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585337443753328672) (lf 1062972121162809418) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2105591) (lf 7453376416366379712562) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 819734301850910736) (lf 86322065875085) (lf 86322065875085)) (node (lf 516155) (lf 9150666030031676768320) (lf 516155) (lf 516155)) (node (lf 1117024664621465828) (lf 945832893065166860) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408159) (lf 8707809067571555745862) (lf 3408159) (lf 3408159))) (node (node (lf 1368103) (lf 1080947480969412632) (lf 1368103) (lf 1368103)) (node (lf 7315496973) (lf 1004418175020449804) (lf 7315496973) (lf 7315496973)) (node (lf 17248952557) (lf 990873288056700948) (lf 17248952557) (lf 17248952557)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p25220 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bf434f502d9782132c5e3502b8232123a7e0c39f0b223f048135029870e184430a8358a04f079c029822aa04b02fc01282b31fbe408e7eb80e88edb203c3b650218c0217ec38d476f8f9e1dba80fc5190a361b0a80ec7370ddd20ee42e885f1075406e39283928e9314bc3a450198f5a1d9a80bc4f309e20efa80ac68d0d2a1c6a3d6c8590f59404e06b846085c30e04170474d86fa1d32808c05b07c9403e0ad815707c940362228433134d402e1be872d0f2623b4803c7d10f47219c3d1500590261dde42f8776a00312942d9419d8cb606727fbc6b30d621492109c1eb04250f9e02d83e69fe30e141cd4fed8a6e1a4c2c04fe98d6a138c3774fe5829e12ca476c5d30402093a211c4f30146108a418c05b07d1205e35c845b09851fe63ec87999032205a3c9c38106021d360e98396833b0e0410085d3049e067417147438d5e054c1a746a18c861bb20c8c61f01ae0a120c7c18f0346064225bc50f096e16c234ec52d03f50ece2a5802b0765143602f851d0a3208dc242c15d003d003600685391e85095635086ff0d39085e7fc878a83f31b3420085b0801b14fc7a385170a2a144465b81f900260064025800d0a12142c28686070c123cfc774853d1c7a3d1412a8f3500c6016c76c8d7100463fb43c387430f261e641158217067a3a8c144821b059e08340158f2b077a121c24282f284ab07e429e82551e8900367fb800d1c791d2636785b0801b07e412a800c896f20b442c881a84ab16341f88fe4801b14fc0fc8f471e6a016c6b88023001a3a8c10b87990e861e1c7f6421783f23cd40318ed90b1e078c02580130a2e14441148241042500360fc805b1ae2008c0318ed90b1e14fc0f1804b0032004c7a385270a2e1454288854904360a4c3c387430f261e6440d822b0a1e0cf4006839d074208347958f3f059e0eec14483db1dd20a7423583ff059223b20fcc53f1e8e149c28b85131fe238f40f190010a7a3d1400f82551ba200943a482171d4615240fc87870f1a1d0c3a6881b108e3f9c7a084b7073e163428742178a7e3d1c7f885171c7a400400f874904aa3744012853d1e8a078c29385130a22085c3fc82131db209042c781fd0f0e1e343a1874d0f32211c1148fe700a63d0425bcf35080612da3a4c6070c123cfc06b8ee8842f38f412a8dd1004a14fc7a38ff12002078c29381fb0f1a1d34423878b0e9220c429e8f45042e0fb47f390051e813f9e3668630842f38f412a8dd1004a14fc7a38ff12002078c29381fb0f0e1d0c40d87990f1a1d3428b801f0a7a3d142888cb91fce3b642c78fe91e6a0e7c029850f0452151c1208f2b042e0ef422c8fdc9fd3149c28984b7896e0fa27f3cff10a2e14447f342558a7e3d1c7f88e3d2002145c00f80cb1dd21824293853d1e8a095480381f783c607da12ace3d1fe2145c2888cb71972086c751821304aa3fa2804c1e3004607f2803c78d0e9a211c31886cd08e23d02802c4031e6a17cc801c58d0b59400628b82b3053a37447778ee89fff078c15781fc9ffb163c2d64ffb83aa05127f8cf2100623a8c0f2853f1e8e149c71e821b055e14f47a28ff103ed3fe6426883083f307942938e3d043607e27fbc53d1e893fc60198f2b0a8e00c475187870e861e4c01381e504360834167878d0e9a211c29f8f470a4e3fc47908ff5855e3fce36786309fe300547a385170a2a181c3048f3f1dd20a1423582cc9fd3145c00f80c9027a02d402047f98a2e144410d8fe8896f1fe442384b70c621b347a04fef8e9a211c3184fed83c6149c0fe82af1e413fae339812305e13fa67518fe784a2084a7f2c53d1e8a14e47a185270a22012c1cf85f31fca16b43f983d29fcb004c20a841707763caa7f1c13d026e06fa7f0c0bf01d53f7e29982b303f93f763398123091d3f6e0e381a109fe1df44338810896f12a425b8f3f0742181c05f84529fb303ac7ebc78d0ed720e43b5443780e610dc2d647ed8fda21643aa4fd58d121a3c38d4855820e196409986870ee6206442a45b38702041432d82e30d0e1ee4433884e8b5f1ad4261413f8b66140c2d74139827204fc07e4139819206fc09c80fc9fa716341fa85b08193032406381be8de71eb442c8842884717ac21146f18de21bf43794fb383de0afc7d94fc3800e00047e14fd189e6108a3f2c80f0fc93f3e42c87ec8fbf1d0c3ef4fc5800a000c14c8fc49f9b21643cc4fcb8fc21fba7e4c119037d3f1e3a687f8904f151c1d847458e8a209a7e2c33f0c1209da3d8c74d0f611f863a287e09f8716341e94fc187a61d443cf4fbf8b621fce3f6885910591d463a887f28f5f21643c9479b8f5e1d86426879a824320fc3b0411d823a048400f411b823e046c00f4fbd822a044c00f4fbb8d6a056c261419f833e066c35583510db63ee63e1886710b50e561be839484a7017412982369f6f0aec065828485f33edc18882f9061a2a9a7dbcfb716760bec55e4fb785fe0c545504fb59f6a3edc18b82ff13cd3ede7da8b3b05fa27d27dac31105f20c3c4f54fb3819618541424bbd834a06b40c64a0b941612645de4e2982ae056c1f4429383c607e2146c28d1f660a4c729828f1df90a3671482a5051a0a8471a429385260aa47154fb39c523eca777c0cb003d38a67778299055e38a2777ce45052a3bba7d9ce371dca0a747934fb1888a26627d7c43d1341) (q (ReplayFast.packedGroup 6 0x1aa436d50a1a14205da857c61d098542b60658280a157048c24841158232124203ec4e7035a0454089807d206542a61ef81630989429e00a80fca13f427c09950a582be06fa851d06902f142863bc87c8a0d70534355906b02f1427e3b88764a13b06bc262509b88aa3f7284ccfc1003d425e7e08040a12b1dc43ea8396a12715641de50398d6a40e2848c77702f1423e08b8144a11b139480e5077872a05e43bc87d88203040c08082750f621d2a0abc14d20ed05560aa8157003d41de1b59076a1171bfc38386eea11316c4843c75d106d421604285cf2062063437781570d66420e11b823ea10319ac38d46198c321c6a83fc57520fb1d143c447518ea21e0283dc033008541e63a0878703f941761b8905ca0ef1aac1a84fc989e23f2283ac72520e70e5436d9071908e1f4a077c0ef003d41be3ae878289070ea43308111090541b608b82f0a0d71b6c834c77b10c5419e31d86e8963b054c259497992f22c72832c11705e5418e0188212a0c3154c109505f820e04ca82ec7250729416e0ad84c4a0b315741de5057829e1344825c6a9096540e61eb84c4a067075407b8188a04b0f5c211419f8d561b6c0cf885b0f46093280dc72f07294006398839490831f6c42047738ee61f62597cfc1008925e62208443165e09944bc4fff84c201227fac5d9049d3f9e2a98b769fbf02040c447a18f421e0a7e0c02d005e06fa079c0f3003d3bbe3a787809043068441049eb8026010203ec07d003d273e2ef860290df1aa47f2486d8e4621ae26b84fe90d3035c30f828690cf0e2481c419d8612067242ac49f10a916ce18585b290cb14bc7f3485f8a663fd20fcc52f03f12176185900090b307bc777485389de412a426c0531f8120fe1c19032904f273c4f5437d86fa406a40cc1e32049203e1ce8826901700947ef47dd8a663ffa34ec1e30d391e4e39887928d431ccc35041f583c607d21cbc37d072d09361c1824c8457079c115422983ce08a21d7c39d075d0b8e1c082e2841b0794106420b83ca082a127c383049d09261c1824887a70e7c1e942df87020b7a16ec38105b90d361bf834c84970e0c12541fb83c607ea0fec1e303f909de0f4827687270df41c9439186fa0e421c7c37d071d11461d0845087630e741d8444f8742113a3bec7dd0ef91f6e3ee87da8f971f743e547c18fba1f023d5c7dd0f55068640c81a08ef320643bc47cf9032202a3b1c8190ec51dce40c877280231f3c00847918f9e1e423aec7cf0eb91ece3e787b28e9f203c3a7475b901e1d6a3fdc80f0ff520f641f883c8f4f20fc3d34797907e1e5a062c85301891ede42987b69003214c40047eb90a61faa423c85f10b9201642f88048f8b217c3e2481d90ce20723a9c8670ea5200e43388028fff219c3ff47c390ce1f0a3dcc8670f7120e641c88468f9b20e43e647f1909a1fc23abc84d0ead1e1642c87848e8321643a047f790b21fda37dc86b0df5208e43786fa904321b437d481f90d21bea40ec8650df5143e40f850e9037207428747859036143a3c1c8230a1d1e06410850e83431e0c0d0477d8f0a06823b2c78103411d4e3be81a0818b1d9406240118ea600423a7c74f00211d2e3a580108e8f1d1c00847418e8200421a7c37f069d0d461bf835087a30e7c1e843d5873e0f521e7c39f079d114e1d08452a09b074c8265049870e41222d7c4ef0b5d0e6e1c2839a96ef07ac5bb502b89e240aa5adc38716b5415619690348e9b1cc43a650278b22409a809c61f2025414e29890088e870dfc3a143b3873a0eca40bc4ef102d3eee2718fba84af0e2c12b44bf89de12fa7dbc1ef1f6d10862798420883f13cc20f442589e61092177c38905dd0bce1c482f285eb0e2417a435f870e0d7a1acc38706b10d5e1c38356842b07ac10a421183d60842129c1ed04a50a060f78280850b07bc142420f83d6083a249c4f1092512462788490891f13c424742ed87120bb2178c38905e10a260f78288850707bc141428783de0a1a11bc1ed046d122e278848a891b13c424644c389de130a260c4ef0981131627784c49fbb13c47ee419183de06427f5c3891fd51dc642987708eff1dfc0d050518a3619523cac8530f291eee42987baa09f05640c343bf8eda212204fc03d0aba0efa04dc09f0136007a826c73109fd403621d900c93d341344f489d306062a8a4f4c31913d1271618c8301138941364f88b35060e2ad2825c163012606fa3bdc7dd0ef540fe0e9903ea0931adc1ac50478aa61612550c5dd0bb614924f3c389022e0bb2428c85310a1273e4f38aa113a20c144e74aa1863a0c2c55049e7863e0c2418d89e6a08b01fc0c74aa7806201024f5caa713d501ee0ab807b030d410e39a85c50dd541062ad8524a07f1cc427f87f907292cee6da8d5b02d63ac21adc38706b51e863e787a0954f2cec18c8303154d2cee55e8307167527ae4f589d9060227d281ec015008140ee0b0835c96ef00c410a455b8ab6155c38d427583d209d25adc6b706b529e65bb8a7906c62d6a1cdc737073527a64f4830113e140e61798117023e011a81bc1eb0aa6084281ac38503ba0e6a819c08b049d0d761c3835ca06305640c64fb58e3e189c36c4b0f8bd217942924af783ce013411549e39f9a1d524edcfb513b6278c578831d15ed278e181830b161d276e7da89e313b60c144ee502f8e0e) (ReplayFast.packedGroup 6 0x31fa1bbcc3b00ee321c296828105160e1c1c4838b070a31b410f81f70f163fe41bb82bf18e231a436486750cfe19dc5558a95104e0d0419f80f5143e0dac6338c3b00ee321c296837b047644a464591210b551b263648c3b00ee321c636821f070e2b9e1c28aaa8d930a041bb82bf18d231b461d8077190e087c6388385067e1b243228abf06d6287c63381a9036208e4238818c8d9330ec03b8c8718da087c1c28abc86ef30ec03b8c8718da087c3828713070a323c34c867b157901de03b85b31876009406d828105160ddc2828533191e1b2407587670fee11bc574865115cd2ba60d481b103152b9e641838514c211a463d84cb08a51b2661d83770a66323c3648076924305bc63847bf8eda0a041458c3b004a16cc07580e90382078c1c3837b07120e2c1c2864b0ca22e0c4908b51167a2ba4171814d020a1efc0d0808f011a1d3a1bbc377191e30ec140828b00ee00940fe878f0eda16cc07586c998e205bc88542d58c120b5463445b3817e02f463d89ed18d10dde61d8281051601dc01281fd0f1a20e43c7876d06ee16cc63480bd0c1230ec012828105160e241c2862f01d219d409283388b6730ec140828b00ee00940fe878d10721e3c3b687870fee15841c38389070a0b544f68c7118f63f8440c80bf0c6218bc22886c906d6127c2d98b3093db0e1c1c480d781ae187c14446c78b2e17421bbc2810c4601dc06d82cc85ab0e1c1c486050c0e0a2406b8c7a80ef305c61d828105160e1c1c4807718d20aec15f80cb18da323c14485330c0a0b5436381fd0f1a20e41bb862e8d8f30ec011912f17d90dde33e8c7e85ab01dc63483870712032c144860518760a0415f8c8f0a660aec638828b19161b3c16a8fef0f190b5661d8c8f0a660a04145912503ed01de6388c3b05020a2c1c3837b07120e2c1c28377191614c44f68bed0046414c89587870f163f347fc91210b62447c2d687490d8e1b2c63385ef191e09a416080a718da01dc5988ae705aa44a2890c58f2242319a4f6cc7106ee0a041c38389070a08e4633833f16622aac89982c118da0c1c07c89eca267322c638870d070e1c141c28c8f0dd61b3c5a8437784760dda898d11d00e50dde6388c67067e0ddc897c535225b10441d2479b8002000c115879b04ed0dde633853518e230ec140828b07160e145f68023009a17f413480a7225a2bdc281858b03fa1e3c3c6875b0f9a01cc1bb83ed0d8a1742896cc3b00463f343c387dd220d01de61d8281051614c482991210f1e1e2c3ad8ff9225601dc1b585b0a25710042388c82a253174c893c24b0f56208a892cc7118da323c386870507121c4c1c28c8b0dd61b3c59e83090d362e0a891c363160544861c3838b0b16163411b806318ed447e19f858f15ed44763ab878a9487061c0b58a35946e28d41b28a42a23719e44bc5119804a445e0748fd70d39443601280e91fae07ea883c475191d441623a869aa1ff1c14389869e95df1834061845093cb04ac07449e193c2132c4f24281870e0e241c2828118762bbc6348283032242b487f861518f6305c5788a97191e20640928319220d2bbe61d8389070a44141408aef18e1442e2378c8295df0e241c28af1070e2bbc3868705035206c419f836506c6319c57c8a33047608e43778471030d441e19a8c6ca203442419b4281a21630ec88682810a5a14cc880428187120e1488683350282305c1408c3b004a049488380e90ed61e340fe4281870e0e2405b80bd050231a288ac5330c12444e31791119096443e3c881fca21b442c38287130d36443463f84f508e6320a886d107070a31b488681b703520512886d10d06020c1c4ee510d939a0c0c54c510ba20e0e241c28979066e31b418283091531442638287130d2d441e61d90ff18d20e241c29105851e0a6c6368c172207050419a50ff870e0e2487f5101990e1a4c64750ff850642b430a8c17191e0acc61d50fd866203e40a250fb87120e2c87cc031041d43de1bf86ab10392bf687b8b0506ca2bf287bc36906de2d2a4cdd0f7088a10cc4cd50f7934210d45ca50f594722c7c1b58afca1e7110c21689b28c33187430c50f18d561b6a0fac02503e943be03681c302f143b629f83a4a1d702040eb818ca1d3059436084c2a1cf1ccc321869a812b024c04a801ea1cb00fc00f50e3829a1aac1a750e18ce20bd286fc4d702f143761358623059541ae1b5906aa17b42f42208433172d29fe220842d14fd436e2198a6aa1b32e9c2208bde85c70c2c082865b05c5432e8658f4b0cfa3eb2865c6790d023d3a4fdd0cb13f5435e0b781711a7d434e5ed90d3092e2e9486ac4cb1759434e53384d717412f6e250849517ae132c5ed50cb8946432a868c1230925272e26589caa19f073409949fba19a2e7c25289faa19b125c24c8a00a197128424a8a12a19319643424a0b894a282a863c0d501a206fa546c4d309aa132454650c583960dbc392830f0725430e21e84271371430639286a9099e41ca85fc38702b206fa85ecba9085a2f4a85dc5eb0146109285cc28b215a0a323e2c7c50fa540060e99000a16f42dc4dc842d134542de2218435172d26be213843d0872266a2c4c589138210ec4d74589887a11145e245878b0e14442c44661822219840d087bf05c142d6078801ea15f42bc0af8280a15f06448578282a16703840e08176a163))) (q (ReplayFast.packedGroup 6 0x18c2d083eaa29318541435147880a44ba8a2c6031395450e4d48d1708f243cc6745141847a34aa4f0c4ef13c144fe27884ef202543ce27884ef09e60edc1dc851900260faa5dfc6430675285638587030ca21bb24e4c9c9099a135c50a4bb981f6062a5d7c4f109de2ee42658bbe936713c427784cb09ae2a0a4d4d13913521c5438185c70c05267627984f121e6267421a8b90935344e413284f109e62ebc4d4842713652ebe27884f3086a10f45d75139a27213cc2788bc9085a2e72846c5cf211944f6039913b8eae1d1a89cc4f109e610cc2208b90a26f13d468b5071a0e21b62066c0cd08c144d61678274a2672fdc04f8beea25f13bc279859707c544ae01983b88dbb1c8c36e50db820e1cac18e83970faa1dc409950738d8205941ae50598e4a1aa48394a7f807a41624e5ca7f21b629924e4c9cb139144a639c869e868314ac1a051278eda1fec074849f08a1319e02783f718cd182e305860d069d0de61fc804f0b1a0de2892c551077544863b58758a23f1c2425f51178e721a5c885c70f0c053f86158816b1fc1441e156816b1fb207f287dc5a107d143462948bed20fa0a4a83fc3ff0be616b283bc04f07f201ca3e6c58d0be61f327f7c04f0b1a3fba811c2b118e205ac424876d1fc1402e17282149fe71adc3754fef87f20f4a7e5d02320a53efe38386ff0c9f193c3754d2d8ce6434268ac04f0b1a0fe47df83d2997f08c40b08356991f030c14a82771917321c0fe4505804a0cfc05e822b0f3a3f343d8878704ee14140fe4c878f5a1e1a59bc1c520ed1e0e061860d08a5081e03b81e5070e0e2c10482070f061d042c5804b046d2cce41c883290af09dc3d9878280a3215c3ed8396805307940288029002129261c38389070a292459b83631665320e2558452877f18bc1df80ea98ff146c28a858498f700640434c77870e0e2430a82bd050531c63038ff298db09942c14c698cf618ba0fcc58f03f1319e25583d498771e440fb4217842e16b25f6c5470be62fb260bc38b070a09a25f6c3c30ae52f6e0298591082e0f4a5c1c08304d11e6e19f879a967b3f2c1e94077a1f601da598c0912015150e369854295d3147c11b47e58fca1e023d0c5910f42409a573c7bb0ec92a5628c85d0945f147c32a4921870e0e241c5820f002a0a2428d8210916b0134039485f870e0e2c3f1c5a100c608da3e6c3f10b591efe3c2878703ed1b2e83e85728d93163c3c2467f8b220f4a293c52b053e149a33bc4510c5b3f1c3f145b38a5a41fc34e45ab817a0a6c88b45278c120d02232c7fb0f1d0dee38681b108d211bc261428185020dec68e867b1a290dee340867d1a590a0665b8cbd0cf232fa03bc70d036201dc60b837b19060a0423283fb07fa0fbc6458bed18ee016c2cb83e908d6130a232c281074a01dc60b828108ea0dec38687170e0a14e429e8c870c06322c37485f308ca2f1a140cc3b07da0a040118bed0822322c298912108ca3efc61d828100462fb42088c8b22420dec2038c7700020fb464180770b56305a140c3ed06f6320c2938c8b082210145f68c77009e0a043c7875b00ea05c4638428180ee305c61d8281051607f429991068b570f54255846b18f5149e1f6837b190630ec140828b0a4e2fb42038c7708ca150e29881fd042e3f4a232c37b08ca320a293d121187614c41bd8c8305020a2c829878b1ff216c4232c6d318e1113e02184378026021a1bdc07708e2305a1bcc7870f1e1e2c7e7875b1ff210dc1e94377809e1e3c3ad807486eb00cc1de42d580a616441ea40778b660dd464183790f1a20e4140828b187600943c7876d01d60ddc03b837b191d01de03b828105160b54318837118e10dee61d80250b660a04145837519060de43c7876d01d203ac3c387ad00ee31fc0958c6d057a31c4634836304ee18342328c7a86ef30ec1ba837719050de661d802505020a2c0fe83778a4e14c4645840d07490dd661d81e306ee323c4058c3b0b660094140828b0f1e1db41ba4377898e0a040db870d03621c4c29f864b0ca211a463f8c7b0986123c49085b318760094140828b01d61d9c3b587f70f1a0e941bb8c770956113c5ed849717490dde61d82810516101c2028bed20a6322a03bc07718e10dd649080ea868319e4317407786ee036c1c381a903620e143168c6906ea2fb40c3816b149a0cfc633823b0c5a31a41c2837701b606a40d88375030e0e1c5f6816b149a0cfc1a08389148e09cc61d8077190e14b4140828b004a07f43c687cd06f222d41c58a2f0f0e078c1bd8c8b22421b2c3c285430a8a449a1bac62d18d20dd419f867e86eb0ddc140862d18d216ac6478c3b00ee321c296828b004a07f43c687cd0f0e1eb42d9827706ea18340b78c7b08ca320a316c6770c5919fe11c8c668cef30ec03b8c870a5a0a041458377004a07f43c7876d0b6603ac2d58c8f187601dc643852d05020a2c1bb802503fa1e3c1b587be8c5b0e1c2d58c8f187601dc6438281057a31b410f8ae68b5730ec03b8c870a5a0a041458377004a07f43c688390f1e1db406d862305aa0b2c4f68c7b1fc205ac42f8bed047a322a1bbc0770502305c1bb82c1190e16ac64782d5057631a46388c3b0a5a0a2c3168c67067e44cc11e8bed0046444a316c2d518760a04145823904762fb464590530d9e1e3441c862c8b570a041608c8f0cf2) (q (ReplayFast.packedGroup 6 0xa6c1144c8b885a2b52114c24118ea00c41288c930452309c509c0b3008908a6012804d03fa1e1c7e687ad0452142c5094c1b98ea158427c881b17ce309a23ec5610a8215242a3847d0eb245bc40d8c1b191644d48054c8b8ac215042a485470eb245bc40d8c67186a322c896516f8a92151c23e854118ea306c256c29b054e402c2568c34a26b0a748965133903644b623a8ce8a01713c4279912c991711f41548c1a88fb151c2a4847d1a2d284e16782e5193e02f413a447d9426151c2a4854108fa44cc633d13718ea12b6018900a88fb15242a387110ac21c0c645869719d219e427c881b184e11c48a88c67095a11f2899c5470a92322c67486790a02142431788430f5a150489b8c75193e2ddc05e91349917151c2a48c8b08d24332645ca130a8e152428085090a82158460d8c19017e009489b8c7516ee0b3c1728c9f191609d2804c02501d1284e2a485472266433461a85611426306c10f881b09f2309c280850922a211f423a8ce92012210c42587f70f2207ec0018453095611c463351338ac2284c235881aa25b327c04f8c6a942706e40d580db028a151c2a48d17186a04ac38885610e061a7c34084f11426125450050cd89e213cc63e809f19c54026280850918d130d627884f31962027c6374c2789e213cc8994c1b89e213cc86647838f0633925ebc47917ad306623a881a97cf0504553c0b3154d29f629e912c903713e45f3881b047a30d240dc4f917ce206c8a88c2690370eac8048c1503c645cc1d5852d1836306461c916f073e206c3a285f314fa15ba60dc58d0b1e309c8a68c1aa0134024617517388de30c48b8c4f5185d45be27884ef0c0e18246159013183945b62798d0d19e6338c2f9916b882e2e52364c1e70a521b228b4cd311a4e1b4c66f5167825e45963b98392a2c733fc2558d0c97bf2f7c54851618186183442b515f8d9a18aa8aec6070c5d1d763ae88b497bf13345ef44f989f245348a7914709f11b2e3658292a2b7032c07e5159818609da8abc4170ead455620b882d1f9e3fba8a1d1371899450629682929937050402044f989f211c464d50cd8a92151c61e809f1899405e0e98731072e34be3fc904c993713e469783ab0e061c4480b846f187230bc34b867908c6326c23c8c2aa02f0f146174a7d8cf230ba27cc067035606cc53e84f91862062480b4c1989e213cc2a485471832027c611501798720eac3818711185e1a5c33c8ca91a5640261e28d2fa26e308a695c4cd14d932a627884ef179f2f5c24a8ba48f0713bc27983c3082e2e4a27cca7d195211fc27c846b07561c0c38886970f0612b62358bcf095612b41e28d23a26e338a5e7c4f109de2f5c24a84ac8f0713bc2798d0709562f3c2168ba489f332a453e847f08d60eac27c86791a0e12ac27784f30f062e4c20b913719c91e0e1d5874ba26e0f0c67244f99a3e343c25584f109de125c2508b9a89ef13dc33d8679197113de68f8681198112be89b8ce0895b13c42778ba5173e433426680f714d911fe27a8cf688fb13c427985490a8e31e404f8ce0875b112c1d6874088370e7c3c180c30e95106627884ef09e62e5c5d28b9f0836106427c84f7095e12b423f847d1041345e27884f31902027c6724d0b828233ee018804699d313c42798c91013e33ba066c4f109de033266bc0cb050d32a653e83ab1a4e1c0c388846b1a121a5c689867919ae0f146544cd7993611e4654d13719cd326e2788b9e98cf13c427985490a8e321404f8ce698171d740384a7d88ea30c46138c0b186a11a46188067035606cc0c483f709de13cc61584ab184205c453e8a750b8e10cc5444c338a5a40223c1c4ab0f05302e60584691855302e2c683ab18ce3f3c41685291fa61b4c6104bcb8c2a032c15f8286903f214440f4a0b89e210cc5ce43ab99ae0eaa3abc02b0a960ec21d5c75707da0eac60583f307fe33ec8978d2a87571d5c1f683ab0e0613c438884ef09e6404467d83ef1a46118c68b86971936342c1e6913719d211e45e547579a2e1d5c1d587030e221a5c505840f18651d5e6978c0b1a2e1c44381869719361d5c67d83ab1416100c619c4f51a45282e09284f114151d5e89b8ce907561d5c69184631a1611e420b84f109e62f2e2528bca8eaf013c89b8ce9073a0eac09284f109de12ac685901308d632a461981e9053e02f4010816d01d61d9c3b487410eae009c03880a700813f1e27784f3082e12ac53e474b9f8e1d2a7e1c7470fe23fba64dc3ab0e0613c438884ef1a2e1a5c252849917ad215618f885493531ca47ed47598066405a1fac76f01c90eae1d58d0b1352345c23c913719d10f3e2c683f509560f3a1d5c75919ae34bc2978c9b19f616341cf89a909e213bc809846b195230cc0f48609017a0a7c2318d2307ea219489b8843109233a47e787850eda0eac7e180e8a26f13c4279912a8eb31d648a08c0a8eb31d6466bc9a909e213cc2348d0b1a2e11e48958ce88eb344dc6918471228630cc6978cd70eb1450e64d83f319f5335e0b58cd68eb3008464d8cfb009e01d43ac876b01da0ac466b4c9ba286342c8a98c9b08d630ca8a9c4f109de13cc1f283e30032147c2304c9b87da45446058021229a326c02684f109de450c6859013195202f42018d2302da01d43ac876b01c9454627784f3080e40428a7c067047d453627784f32297) (ReplayFast.packedGroup 6 0x44ec03a4feb84f23faa8dac12305e94656380870f0d2d401680284fe9e3b3c748ca91b51d0146e642386dca36f00cc21051b5853e0acc71951b384f20b2a8d8c1d721991fe626b83710ff146be0d682f4a35b041417051ab97a6109c5e251a9820a04ba8cacf1d1b5537066e09194a2cb072c070836d22ca04c28d3c12305e54696700829b1e25468e0e2837d86e20df2402c8050fa5193e27390328327008c45a911d052505f60a790a3216105ee0bd819302f904d638487010c9d04c609a8195026146860cc8176a33f1eec170519d8cea161a8cdc9f716ca0c745c64b3986122ce2552cabb060a2a924f9c31f13e5085601c8214a333275c55d83031549465e1998048942328441d48a0ea32b397c6d1829f1c59464e43482f4a32300bc24944df89be1ba28c7c4991739463601e821296f710b45bd4c8b99162b224dbc9b7084e26b28c5c4a3094a2ea28c4c71f0c4e1a128c3c013008d3456018802f05e91ffe3138d148fd31ffc3f4504d81960a12064c0c901f91fe682687f922f1461633d8fa4a307431c230512581f20b3240fc03322491a1e40f8686a303075c0c3517f80660eea13bc609017a09da3c1c0bd0f0545861d09160883707a420d4c8f8c1a323a7e5c0231f95141614b85048f430e7c3d04c698a5631a2183c4a3060d1f3629887cca2bf008c86850db8a5e457a24dc49b21b531c61588c70a04714bc811507f8a5241fa2d5c0250b55437e0e390dea2df15348b75135888644d2896c0d32259402e0e3900a99071334641517d80460a4a5cfc025173d3f860108fe097db14a45f6517b8a521f32476c38311d92176394885ca1c70dac871505d838a417281cc4df2071202e0f1880aa2f31cc41c850558e6e41527ddc4ef1f75322620c8c88a2ef45dc8bc890f06c623128bcc36506e222c28bbc903123e0dac45950ab8ce642aa8bac54d0a9e1c6a8b6c53907490b8632d82e0936b26d44cf84351725266e8b6899aa19f056c26149b5888610b44da4307860e433a1dcc03b077145ce0d681a5031145be2c985350a4945b62218441085a26da01bc037037d269e21c8443085a269a8a2c443088210e44d65135887a11145c55133a266371414a8da8a2670ab414b8e30841715241054dc19b820a7414d8df09b8337041598f029e3b44cc78e82b31b8d44ce14e829b1c1932f603b821b043232f2896c1b30362441e30c8286a19b13cc04c81bea14b072c097500b899a13fa451c8a30a492a0e24b8a829fb312644a242b784da0ada7ebc5e30a493f1e03084b907d1345e38087090dd133a63998696995f076c42990e509de4292648c1d91fe1320e0a78b769837071c0bb4b77838e05e2541c729219129ce1f8841717651efe2318d128f07182413a440189de29a426b8ba687ef0acc14f8c42875b01641ce81ab036613bc279856108d21e0c3df8c031a0e13e401080db08de0624689816d150629cc1fb8cf7229a0f948978c970096346c0f3840100ea29d453883ad0ea90fde25583f714e92a0e2b084f91a2605b42b08fc716ee33da3dfc4690f7e2a0c2378d08950711d402c847908de158440d80590f060f143df84f1035606cc603818914ce05ac66947bf80b20f143c18c1b0f7d29ce27884ef14e613245414c1b88f2131c27881ab0366306c53384750311306e23c84f109de282e2668b9a8f7f106401887bf024a011a3dfc7830ac211a45ff84f902da008420c8c1b0ed61e3462987bf18651e0e23480590f06282c8764a0d89962832505d15108221c5438185610c060f141d384f109e645b423c8a0b17211e0e02c83a708de344c8a88cf708d2341c25591510f0633da63cc0bf1905319e23c8aee986b0af41424c27817e02f46504c1b81da039414580b7017a184c6508c530c2a0a1415382e51969184e27884ef0c2611825f7c6150ca92f960128fd903f52e7e15381fa883310646404b778e2a1c0c27984052289106602c8561078a106427884f309f2206c5f7846b22a231f463c8479082e2e424f2c4331721106602c83c501b61c0c27881ab03661c44277856113ca321420c8c7922a22fbc0c4816d14ce29a424b84cb1a5629bc321869693cb01641e2870309e21c442b0846f0d2e27945cf846308f231f220cc059078a2f9406d84f1035606cc642841919222ddc2348bef031231f40b6847914cd10661e287030e22158431186790d2e10625bbd15118f213c4277846f190a11a463e847909562e6a4f2cc910cf232023dfc2b3055a337c3df82a7055a32bc14d82ad05161c2c0d9846f13ca1854639803105ca0a0c107825106b9279627a8ca68f7f0ab466742299fae402202cd137198a44dc3df8c27189a016428d85610a5a08a23dfd13718ea1d660188a12845313e411484ad804a441a114c4f109de02dc05f8461219901663ac8c4d0452402c6338c350eb231d42b08059095a0aa489940598452402c6338c35043e14b40f1913f219a0e843ac847d0ac2016464989e5184e4544670859116ee206c23a8ce90c0e1efa4f2c2292016319c61a821f0a5a44fc866856109f2008c4f240598452402c3ac8c75006207ac2b08b7709f2206c61380cb00b2007a5bbc229201644fc8668c67186a009410f852d13cb07ec3c7876d1a2e02fc4f242298eb231d401881b90e2209ac11482f1042908a63ac8c7516ee418c6268c1b0a5a)))) (q (q (ReplayFast.packedGroup 6 0x1d96306827489d713ac92f43d58b1a0f5205cc0bb017202f43b24999933226bc21a8b84a1f70e24334871a90ab072442a455d80c643ea01ec03d0ab94a062be857b0a4915762ae83ba892319bc24851d18a32144c2c246198c320a0a889c53322252f465d383a917a12a061d48a808c37186c30b871a8c1f1844307871a9feb1ae48e84cb981223fd265bccb9196e06fa93fc6650cc6149293ec3310b0d49ee19590648fdb41dc3f68fee95071f543a640518e520c440288a82a4f3006c1f44487890e00ec1de52778cce124293ac371166d49ce1879164a4e3156438d526fa2ea15fa933cafd24cd49b62b48f1ca4d7159c54f526983d6095a933cb7106c22d5a932c0f70315498e022802d00661092930c0330089497e2e786f0a4bb0cb4648525b8dfa1c1c34d519389d21bc2091c12321563f748c69192a4b307741cd52578ca21bc292ac6450de1494e3218ce8a4a315f42bd8ff681db045c19d40e7875a0eaa001c0ed0006039a927c5510b0549361b28a1c9557287c55f836b15552a461b28a9097031cb43918b80a3ab3ef46574c718a5e31c2811c021204540ee118903a8cd719ac8ea51ad861646b2834c66d20d146fe33591bea34f19cc8d3518d8aba463242bc1e910ad449e05f912682030414080508589d642128c8c03323212a8e551921da49a0c2418d8b34a3bb477490e524d968a0c045b752278bee489a925c5690ada49265d184cd14d5491e1ff83f11ad9471e39484fe9fb3087410f8e209d573aac10d8e4496eb3a947a4821b1c7d229e00a80469147228c7ec88a69147129424b88a296b3490c8e34aaf8f2a1f52511caaf14452ade5ba8b5906c629da557caaf06c62ada922ceb51ca2086c7bb52438b9e172c1d25241888210e42168bb2a47f005c023523d827606fa757cf6b1d5e086c7254b6b899a2daa3b9c1330ee60e3a91dc0310aad485e3038dde9d6f3de475b821b1ca501c60b680eb001e01c290ad215242d471e3848701238d48e648d92378876244a551cab515960c145515235956a2b2c18e89d2991711046455223a4462aea6c5c3ff07e2362a240c107090148ce8eb89fe8937072c24d5203a4062e2a33fc0530cfd48c60158eeea45f12645e4522d8dd611bc37745578aae084a2d9c21b0b6548ae3048630a453181c31852278a9a489629a8582a4472ac41b18a24a4130d8c9045221a43e248c21d892aa43f10e42208938a43b2b2c24b8ac4a3bb12848ee521b959248662198ac2972b109c5ca5217959612944e952158942128c4ec5213958210ec56452118ada15ac5e2520f8a6214a4739520d8a6207ea844c0210b1e01348448072a41717cc5c551fda3fa10ec2208b64a413053459b52079aee0fcc79d52059ea23dac7b68d8122be392a5bdc14f099a306a5b3cb7b16ce2db25bdc44116f5249e2668926a40710cc5c25201892227ea8ffcb4308662d025b3c43316cd47f65ba843916d947ee39785f4a037191434d48418e5e17d4420901aa37b1aac0a691bca3df1aa40a784d1096146f68de86da976b2ed48d5499792aa265a2cdc7170e2a166c11b91ef00ba06fa3e5c37f0cb60bfc13688230f821f2c0ccc2e103320d3a26dc4db0dd147e621a8b6692e7265c1b98972a3ef00ac10651db81f6063a4c2c0fb239921ae38f84a510d525564aa895706d626127dccfb902ad29861b3836914c11dbe3b7882a8f7b1e9c3de4fb5a38227ea772c3731f6925561b2837112a9296e2658a5a8c7b372c772829b1c6d04d6384863d0b8a04d45504999935e269c4cc497b84f2476c1ad495392f60dbc1b8895292f7257c1b6897a937710b44dd51f58036021a8acc60922b1419e384870120cd41f683e81f6a14309b485051f39ed60f0c7a851c38046470a8ebc44123ad3c5e1b38b4a9c0f381c73c829b1e2d47c61188064a3df017c8f351ed86ca29425afc36316bd2d3e1b28a4e961b18541424b018132108252ecb01161a2d3c1b38a5c976b10ec2198bb4a3d72f1c26b8a76938f074c0e381cd138d2c6658f84cb163146968d28e72a3d3404c23b51e78b3608da8f2d0ab13f52f762668bdca3c72e0452e836b169d2df653084cd16f918f631e904294ab0d841b6836f14a93ae62a48eb8950b125454251e18942125c5b451df8c9a345a580d1df14820d8c58051df86da0d84529405580ae01540df4969885a25a28eec49515b52f668ec8bd9092a2ea28ecc4a1092e2e72088c4970222476237ac4a10de9476e0d682f0a397472c47b4b5b83462d6a7dccfb921e13ed635484d1029e3ed2590c4d309962c828ecc4cd029e3f6a802c4d7200a437a8ebc43313f1471e32886eaa34315342c150698646471a2f6c51b0a3e17b21c9c0e106da07041c987d50fb21dc43bc91a09f6b05dc8348fb4a3930c3c4bc411f85e20bbc08f8212a33f1c8c07084d723911d968cf8764a3ab115c24746f58e3e1bd28e9c46320551bd60e386f4a2c307a48b051d188b60f5c25f51cf81024736273818ea39707ac0f782ee8deb0dcc37a51c9838213fc40a88130ee21ddc8d0d1a1025d1bd626b86270dea13fa850d0e306d605348504fd78bce3f5a8b3c30f039603841b69166a38f09ec83651c5853e38c28e1c5310525470608e8490a37f115c81546f5902a204c42888470d0a1bd47da4307820a0c1a8ded06902ed46ee05f8be4a277) (q (ReplayFast.packedGroup 6 0xa546e4484b8cd249ea2f8c10515ce46b20bec4d102f9081e2ef83b5084907d639d9034837733340d481b103ea30b410385f1037605bc2378d108be311bc0c541bb909617c40dd870d070e1c141c288f30dde173c2e28a3b08762972479c46f040d212e0fa8c2d055a31522f8c20708de07d461681bb070e06a40d883851a22062c0b78543946a29545308a4c840f07d461681bb070e0e241c58d1d0562315401285330be207f43c3878d0f2220e42a18d190d9e31c458188f315f22b9468289ed194602f4304833f040d150e0fa8c2d1a3a0ac42f8823d0a8517c662a81f5185a3474158870d0e0a1b1437685f108c634122a1c1f5185a06ec1c381a903620e145218c0083eb07d462a42bf810a06320fac47503ea349a103c207192907d668e838703760e248568ca3052a01dc3868705071607d42388d1083eb14cc26386d124521bb457c8ae51096080461d41bb80ee06dc0dd81a903620a2c2a18ca313da34144f78d11199a07d461682bb057e315465b8d1d043248a42998c3b109507d662a8543194627b468289ef1a2233340b780bf051601dc0db81bb035206c401280eb0ed61db43c688492452347463b8cb7043207d24f7cccd08de34742a18ca313da341414589ef1a321b3c2388c2d18aa17c630385f093df29f42378d1d0a86328c4f68d05180211c461680211fc21dac3c687dd18a917c62998025222218c22a1cc5504d63d444f78d11035233342a18c95067e0e1c0d8838b185a062c0b785f1145927be23a80db1a221c146668543192a0cfc135870d070e0e1468e82c50dda1b4417b814116a227bc3988be68a87150c01182391801150e1c583870fc633d411d8d19199a09ac14585431a223d462378d8b88e20b2a693c46b1a093496206916c9a2716942094d0989e242020afc15f08ba130267cc58d07e216c2673c381020a1df2669c1ad06b532ee392814f09a22cda653c66d05e60bd413d833a82231ca40884c318d6e4072125c5d3040230c4125415186d2054264cc73b254132160ad84e31fd2316e11e818c98631ef416f4c0786361d3235ec5310d792f9e09881cb21291d960618764948b1c3c91d82f28b2f165c1f44a1d83da08fa037c02303fa447403749f3863627ca50bca1706322dfa35ec0230d79213e6c58d9507e63e42403cf51082e3d6a3e5c51d0a2e16023e3c5210a2e17423dcc1ed24d11ed633482f08aa314e42a885848edf05540c34757843616aa2f8c077070e0e2450e82011489085e29882172385114e1b58b4c889b15242b9444b822e0e2438d906505ea0c8c1aa912c869b163c2d8407580ea316a17fd12101d103160f2923080eb031403a84f304df02cc4cd410b89e213cc95240c5818a14c42968d250bfa0eaa062c075018a09bc8a88cf909e644dc67384171585031608580c504df44dc67383c11a25042e1d5834d0436087c0128c8508a632ea062c5fd00ea17bc8a88cf91a4a0fc42c685ad105a1f7c89b80b319ce011420b80310eae321203ac4f3180e008c2f8834d103e339c8b68075180e33e402783ed082e104c06280730eaa3f3c33f823b1931031627980a70bfa266a03acc07004617c41a6916d07da13cc40f8ce7073a078c27783cb229a451c64c8d25009a14c42c7876f20a611342f78ffd105a20d47e6875b045601cc03a80a7029a267402289b5004e1abc3a084b305fe09bc085844b018a201a226d14d1932451c692858f0a62301c02680230be20d348b683ed0a7213cc40f8ce7073a078c27884ef0b06266c28c851b0a82154c05383eb190a01cc00c802b0eaa118489c87410f0a1134684476f809a13cc3c7878b0eb63fe40398ffd014e17bc4cd45f1980e44dc67385f119f2451c69291c30f121d143b7916d17da0eaa3b7cc070be233e48a38d2523861e2c7fc914d1932163c29883ed0b5a11140c945f1a26e339c27884f30be214cc69384691a12344c3b4c417078211e45c845f1980e008c149878f0eb617c4027913719ce30c427c846b22da344c68483ed08f201cc053899c8be30bfc2568cd285ff02fc05e82fe869b0eac10f821b1976039c20c8d27069a114c15991130cf2344a229cc3109f22f9c603434d8c12181c17fcca7227e3422170c60708a50ade29e86c6856b101c043419982be03620a8c2ff04da196c355871f0c4e06643da884f10b60adc15a91890d061b6436b80250a520b843e390e3069e0d340a8858f0f9617c425280e50ed23fe426985ac85c3189c355871f04da0bfc0cc885b0dae1b6432d884f0d0614a43da82b723120ad401287bb05be46b4170821b0a9204243e585f109ae1284072876f0ae506663dc87c30331191e32386370a494aa60eb807f03194a9e2e18602a54b15441db529782c64a5a851d0a30db14a8e29d85d0a5430ca4648529f82ca1b041ad5035866640d2431c8630fb60e5294ec40924f14a6e1998268a5331c0420f529782be007a94ac5df23414a4e246848b036a1c3c2125279a4f21492249c41f08421c3c0da8492a13b107c210870921391af61bc90528d731ae435e8524a523177c7e852298a661b441579228a51f0264212528d8142007a2fcc5f90e354a2e01187dc98d30aac63452898e72180a943c5df24c54a1601980469fa720b47e950cd823a1232058c0b121994a0e3c38292a4bf016c00f4b85843e2e7a4d7c6672055) (ReplayFast.packedGroup 6 0x7bc1ab815907223aa41e68201067a148c28b852103d614747458e211ab62cec02680230ef61e1c3c78fcd0eb63ee457b886f1d76175440492790f4e0fb441f80728ef707ac7108d5b00461f7423a8ec48b4f08f4114c35f03de07ac0f68e231d323a3476182291d7a1644029850508e236da0bac35f118e0dc448c84d106e63aa40f781ed06ae05641e685a50d9e08fc205817503860994041891b0b4e244a205c1eb03da3a2c2378e8e82eb07ac0ba8e2108de3892114c5230a2e148428e822882eb163c0f685a5047e019c0f781eb0a6205d474a846f1d3508a6205927882eb0d7c463891903de07b41ab814706b21a8c19e80a30f3612c4406877b02ea141401280bd011a07f467382288f3718343cd8c8e879b23dc1b888ae8723232c1b888a885f7231c051839105f6080465d439183de07b41ab815906b21a8c754835f11ee23ec1e688ae85f707ac70b81ef1d223aa44638cbb07220a2c17d829b1d3a440c6d94cbb83de07b41ab815906b21a8c1af88cb119e22a41e6c1c509a232ec47190748723231c1af81ef03da0d64351835702b207ac1e688b3115a22fc18084cb1d620e4465cc6231b150f360f581ed03de0d5c0d783590e121a8c1af88c70a46145c290851d19723ad426b8eb11e962464206891324f23ab41e68fd112293d2e0e290749973135c463835f03de07b41ab85a5047e019c0a38cb912321c9493a4cb9918e07bc0f6835906ae169411f8067035e1c240518cbb1e961dd43d18803197221bc48a83cb1fa13d2e033814702f202cc0e148c784c2231a77ec1ef03d63d2a754c1ef03d607b41ac83570e0e46ba4a7c1a51fe117d62fa90b091e7098c440844511a10afe26384cb09a6233c466815b057d238e2d2914e918f098c29181ef002e145c02081f511c630ec3e58655129e235446988c70c4e3aa4146814111e5253e28b85230caa07bc7f9828d1dfa05044a7926d12993fce7f988849dfb028c0f781eb051a050414b8eb70c4e27bc77e88fe9fe711144774f4b86523c6a61dc1ef03d630ea77ec2011c2d3aa60f781ed06d20dcc4648efd115128762e8823e91c707bc7f948e189ca495a46dc1ef065e236a451c52303de145c29081eb0a3a28d44418323064a228a441c1ef03d628d429185170a4214744f38f1b1145208608c927685b30cc448e42d786920b5c16c88208147220c12e80a28f73300482c87b891bf195c17a48dd8e6a4a9a46dc64b0589223e445888906c621fa051c8db1106028c44788830146225421a893e911f1114219888e91b7096c44148d99d523d2c10d8e4291af3a8c10d8f428f73224c1af88888147028c2f587b89157086c6c24883910622ac46d908f11b207b439888dd11c646e439a85c511ae08fc0339209098e133437786b511bd237684788d90e62220c45581c503de07b41b884d711ba235c1af835911be1a8c65d907500ce169450e48dda11e236444188ab038a238403392089107220c26388db235a237426984c911c6237c39a85c50d6a1bba8d6c0850b8e2872441d1ad11ae236c84788d904ca220c0e788e1010a10f446e48e191b6423c46c8a1d0b4a171447183650d5641d246dc8db11c146e60f781ed209146d606d829f11e546b60f781ed1df943762e780851439423e13082631106111447048f383de23cc729435f82ca0d7a46dc44111b517962f282569b3b1c1c37f8d9d06b51a1632d81050ee21eec428812f235a1a1406d90dca0e3126484745e18bc229122a4c5490a5a086c2ba46bf8cca157a1c8c72520e20e4235dc6bb0d7e4a028c4c4e50de103162a580c496230dac58846c19d5a0fcc6aa435f83de07b4360835e838707140e1888aa30b233421e8880a247135c36d51219226447621e888aa19324f4852c43d1131425635b84e50d412dee0708b7a999b0d9c2668ccca0171ca4805508f820e4292189c313063e25e2840c4d7207d41e6042818ea06b0dc465d501b83aa061c802c1ad02893fce07c832d05853f8635487250db13ee6027859104551f163e290e284bf097c0224fab83661c6a78dc66905dd3bf60ac83569cfb078c011804f20f131c615782ad1c0929566388a549c6b1c8c8024cd384f20bbc176870719a538ce399901a9b93152c8fb4dc58e0e1baa6dfc9ef11e536760d18ff09a4f39f414d8f1a9a3b07641cd48558ad2215268cc119091934461b590f09a0b177c20f40f583aa03d40c54cf584f21ed2666c14d038e1ca424b900b102a204440988510f861ddc3a1817705220a7c8644ca39c123c6414f8faa992b0cac8474c7186e2150a52ac54314aa448a14bc297055e23ca14bc2971b5a0a646ce4297852e0ac471a46e18dca1b8438d4c558ab219cc1ba4c3b864e279a616c16123e130061b290f096c701841f5437d89ae0df41b88595a3721f4a2c9c5930b2a1c6a5a8c31715312c0e7028da9053a371257cc2a905423dba2e6c5cd0b7a1492573c7330d3d2a4639184d71f71294e8f18a9114a60dc45b14a9186c62a42517c513145d190638787010d3d18d631a86410a492b968c28fa094bb0dcc5a84a4d8e6e3fca4b1cdab052e38ca4b0ce410cf23912363c963060a2582204c4090d8d290e333848e90770c2457846d58daa17d641d85f4842b045c10a4a358ce646d2516c76d000527be14e82af056636fa479c8f305360ab477e48f39bd2))) (q (q (ReplayFast.packedGroup 6 0x253420488411d5a086c724450383da08fc2d288d5014607ac7588e4d1dbe140c122821b04ca47ec4a646a3a0021f440e988d5014607ac0f684c70d4e019c11f85030b4a0994351894c8d4f1cc4051838303de07ac0f68391177a35546b08d63040209141a4890111be20721c8c08500fe4322101c07320021f643e98763108e080c1c880670d4e021403f86d98146074c26984b311191b560ea92648d4f134c45c808310fe1a9622188b68723231c03990010fa6211c10182bf014607ac0f6823f0b4a0e440e984d31172171c46086a38ba618a642085610c4f13d4757439183da08fc463807320021f4c4238203057e131c0f785170a4207ac5de818f0a06099495485d107220bb417a8669028203ec19d439182b6028c0f5862704020e42313c4cb11f5140e0c7801701ee010215fc0a3048222a426982bf119a075c8d6826884071c94039806d04061b6c0f685a5047e074c80087d90ec60f3428182650106169e4608505887622e2281c067014621fc259c08b01550f360f685a5047e01fc160c01700890ae60bd88b08407231c051824103da1aa435589091162056c0bd823f040646b42708205a1d609a2101c5a503a61c9448287c7087a09943dc417b810a01fc0a5c905029310f4444407380da231c05181e102d245dc03982c1033605340a581491206232443b905d09ae40fc3ea87d90fa21f4c3db87790f46211c0bd86f70d4e1a94127824d04020814101822b11ea1e7c3b0888311461d3c28782f711ce07c431480e3057105ee39281ef03da3d2c36c85a50c4608fc033817b01b612ca160c8c700da05a48bb8073003a07ac16087c90fb2218482e88cb120612d435590e30e46071c26b87770db2204c31184ff0a06141447490a10c4e0a7447b83cd1239141605181ef03d60b2c45188f7040211c475845038c4607bc06d829f059623a2160c8c700da05a48bb80730ef20b043e187d110b6417425ac1ed12061aac39190df11c6448a160c7cf0ef2231c036816922ee01cc05182410a2e14840f081eb03da12d443c88cb1206438c0ab84d721be089460d886f00ce0b0401080bd123208fc13485d11236029c1f68433116a24543aa83d70e82080c75644b58ef207bc0f6905d0fa6211c20584d721be306c03380db047e169436e862309670b2c47389ef236a38aa205c4d704510f366d0884b01f90e462028eac86bf1c842fa42fb814609040f68b83047d0b0646381ed00ce08fc2e38d5a845341743e988470e4a05340f68c0111c62cda039c8c700da05a48bb890f00e60534463891f03da1cc459b8067047e05d40bcc94d088224c20bac2650b8e4322039c4cd09aa252449e8073128210d4219889904ca2532039c3d709ea3d6a036c8c703de07b41af835906ae3aa4351814702b205d448f88d512022524462830100da01cc26684b280e720343ed874c80db028c0ba88d51d52240410088c7123e0c040f781ed06ae0564462835f1292051c19e81eb00da08fc033807306da23c426681791ea238820bcc22903de07b419e81eb02f23a2c65c840a82f314c48138fcd105a33e2039c1c503d607b41c78e871c2e3ad43ec90270a621de47e68fd302f101b619e817511aa3aa448081ef03da0d5c0ac88c50796028c10088c703d608f40398e871c2e355481389e300d901ce0ba88d51d5224040f781ed06ae0564462823d014608041af81eb00e6353c0b885a680e705d4463891f03de07b41ab8159118a0db4478833d11aa3aa4480823d0796028c100830103d6409c2c880530f3e1d6c17d839100da35446a98d5d0a0a0b04699406d8a2e148401180730ba224f4132806d11310e460f58d431c2a38940b582c11b350bee19e90271f9a1e1c3ce87b10f3e1d6c0ba88c7123e07bc0f6835702b223141b688f111aa3aa4480823d0796028c100835f03d6188c16582fb1c26350c7e2817100e613b43bd42fb83de07ac3ee8fc5004635420bac1ef03da0d5c0ac81471d52231c05182fb07220f34100817511660c0425a8503047a07bc0f6835702b2231c459836f115a0d7c61986d5081e13b236ac1ef03d607b474a8e8b1c423a94114858f00a61b3c2828ec5058236d2281c35f0a0622fa25ac8c703de07b41ab815905f60e4475483cd02ea22cc18080a306be22fc100814706b21a8c19e823f096a0f2c281c4cb0f26201482544b591660dbc45681ef03d607b425a8d431aa2353c6ab8ce71aa61644029879d1f9a14143d887871a660b046ae8fc50fb912d6459836f014622fc0f781eb03da1b543cd802319763a24749804d15ee140c2ea8c8f00de12d441f87ab101932ee0f581ed204e30cc2d3c5a71d1530ce26588be8f3707ac0f68e11204e386a36ac8bf03d61e7c7e6875b0f0e169c36a84cb1c411b5628b852103d6008c61980730ba222e42fe84cf1d81169e20684ec82eb028c46381ef03da0d5c0ac82fb07223aa41e6820106b21a8c1af81eb06e2246426881750b4e08fc3cd8cbb0daa350c2068d5a8dab07bc0f581ed0daa35446a78d570b22014c28284711a651b561b883730146008c6ad85c700e6246c3ad85d30e421e3c61987dd0da9356e28b85211226174403682651115339e0f581ed1a9e409c6ab4073814609040f581ed07da171c13480a7116a01cc0278e889977148c28b85210a3a4a723cdc1ed06e20d7c48c84d10146) (ReplayFast.packedGroup 6 0x41241c18241003a147448289350692207432b865905ea047c49d81ad022e0c9409c88a111d603846d9417383d6385c0f78e9100da1b140f081ed07da173c11f8eb500ce020c2c7853102e621c42d880bd004a3fe43a343919112099421d890a86d305e40f781eb00da028c1c1824103da0e4413485c5047e019c8fa840b06d212a40e3875301fe0bd4272908a895307bc0f58a35116622f481f8499092e226c42588c286d31dd43e88b7706d1102e03680a3048207bc0f5851d098e422c37882f5023e045c3288bbe872301b413283910b9e48821e6c43b11810e460f683cc86d340044594179802e30ec1308040829301b40f7814882eb05d4131817502f223441308445110105e60ba81ef03da01b4824826102f20d7e4858445111105e603680a303de005c0f581ed008207d482a8c3b0f963fcc0bc820104da3a120bcc1ed11fe05e447e85691dc105e6457836711c905d60ba817905f7067c91c417984ca222c221891082eb05d40f781ed00da41240bc836305f60994352888e85f705d40bc83630583067c2d3417983da389c0f78ecf03d63a1c05182410a2e14740bc8269033e08a410c821b1da23b8405985811fda358433a8ee3057f008c124c29d222908a64688205887623320cfc15700d905e613282c082eb07bc0f6806d209205d448180a3048209a40f781ed00da412446480a31112022c45881c70b8a08fc03381790492080447a81c302f707bc0f5874d180e0bdc78d890c82f3028c444808b02f61ea20bac1ef03da01b48248265121610ec48281578b9e0bea0a4c651058901ce26890b280db01cc03688c7014607840a483ed02ea05e446588d5119213fc392826505f61aac46885a50ba6081482e81c5033e1f443e988410f8643dc42385450dae14ac0ab420591aa231c46582bf03a641d20cfc4d1045105e60ba814900e601b4463817902d245dc102826507da0e7c05181e105f616941b4890312361aac0a685d30e420e4425484d106be42c40cf85650ac6218442d85910f9e1f0c25890e30c1a10cc28787f10cfd0e4605383ed09ae071c54891bd20d60b54010875d0fe90da617d85a506d1055e1cf86ab21c6055c36b86090b221d4416a4369a0ba1f4c423872507da07b489184d70d521aac48589090866213426c8ede840b231c036817902d245dc0ba81490146247c0e2826505f625342d285d3108215ac498417982ea08141328178840b05240ba808300da231c10291770722240c1b4898511d10e461b783650a0508160a4817500da231c13282fb0b4a102c20482051206242435481d3072241d21afc0a3123624642e9835e840b1aac204826505f6169400b8047040a074c83a84c701ee4112102c0a31236246448885d30e4208142b585f48817231c13282fb0b4a028c0f588b31162230435585d303a618a483a4175829201b446380a3048207b413491ad0b8e45dc11f806702ea22cc462887f0e4a022c0e7839503871f640bdc763015505d603680a30482231c1348149235a05d40f685c7047e019c8bb81c302f6243c44c814d011602ac463891f03de1d7c09087770fae05cc1c780db05ee0c3416188f082f7231c03680a3048209a40a491ad22ee05ec051888b0116240c0a681c3048207b413485c7047e019c055875f0eee211c25a417b918e070c03680a3048209a40a491ad03da171c11f806722ee41743ec8763081612cc4444175918e45dc46588d51192102c454414980e601b4463817b0292232c46a88c9119e13fc46684cf045222a40ba8881039e0fc486041758a2e14840f6826500fe28720a4c07300da052413285d08293432446386a302ea05241b2911c82eb05d448946a3814609041348203111a110c4914203879607ac1f983f1040608f47288eb5043645b47bb420383da08fc2fe820282f705ec4638913223a231c489862784ca10ec48d417b82f6174646380a3048209a40f685170a4217441e6c0b3047d05ee0bd893d04ca42920bdc06d04ca07b40bd823f00ce47d40b482b906ca40043ec87d30ec6211c1b287250db20f34878417b80da01cc13291850796231c00b85a5047a17f40bd83f30082080c8bb815b09ba40ca101c1eb0d8222ac6a2417b83d624140ba888d0d56073c313907482971f3c58e407380da01cc10188c722ee028c12085170a4207b40a584c702f609a403f92a9047e056c2e8839106ca0d844c288f08723243c265890882f7231c8bb8265235a05d426990a482eb24f41b289048297080c463917703da0e4413291ad02f608fc0ba8365029505ee864836502f50e4610184ff118e028c1208269118e45dc28b852103da01fc11f85d108120e44487836f0a072614473439186ca0d844a4839111e113fe46a836511910e4639881d306ca1abc58e880d10061f6c408879309fe228c4804203918e45dc28b852103da247c481836911d20e4411f820304ca26142e8440982b6138495442038146090444582690b8e10f4489407380e601b44638203123e22cc4818409040b028c12084c70996134c48c891302b646b41024409918e247c39186ab1196028c12081eb03da0e4411f85a521e221843e78b1d1232056c26e8eb11c9a4aa410d82690bfa3dc21c8c08500fe4482101c07300da080c48788c50d460e4480087d7107a074c46a80a303da08fc2818175129a174c2d2851703d6)) (q (ReplayFast.packedGroup 6 0x10ec47c408f8146022c291851d0a2e148493c806d000e347417b826d011e0384102826d01460e0c0f781e103d607b410088ed1d0a384c74987a50f52089c112834303e607c41cf87bb03420b7c08681090cbe197477740e18146022c03680071a3a0bdc0ca81c901c2080447687bd05b9038646981f51139023e32d808f01461abc1a2824b119d023e32d87270146174c1c188230f821eac0ce843f119902262e7823e803b0c2c34288148037028c1208268800f0224130801d000e05d40f781ed00da412405181eb003610ec222888910fe2234440833f06ce173c10088851d32236c82a85f3112e217443e401b832e0224130801b003a001c0ba81ef03da01b482480a30706242c460889506860cfc1b3808b11de236c82a894b0be22292044c01b05f6006c00381ef03da01b48248089047e173c2d38363011b023c485408983de07b40369049000e006c044836312160234222888e811b07bc0f6806d2092020c047408983de07b40369049000e006c07088c080370074003817503de07b403690490146098c2e28265047e223c033801b011222c4454833f04020c043c987d50fa21eec3d182df0df220fa044c1cf0146022c1b188c903861e4a00dc26503da01b42e2823f23ea0fb413185ef003a001c0ba81ef20921b14051801b03d622cc48188cb067e080474c813f105a3f3c15a840f1d263a5426682d4803b001c0f781ed00da4124051838303d6007404482630b8a099447b88b3120604e44458a3506ce022c48b88e90816228c0468323064a227c48e81071351023603681ef23960b0c16284732115022600e800703de07b40369049011a022448588fd12360d9c47783210291022600e808904c2024422288868123005c61d8040811b07bc0f588b3115e230461d8efd04c228d439688a91136230c43f88551179007600381ef03da01b4824838d003a02344608091047e038621d84451172020c44740918b9e1412046c1ef03da01b48248007003a0d8c485808d0b9e023e21d8904811b07bc0f6806d2092001c1b1823f12160e3422280b3111d00760f6806d0b8a0e3400381ef209207ac00e88b1115e22a41b0840b115a228c80b82f706363c6c461401d83da01b42e2800703de41241c6836306da23d446488e7081605ec4518d2e800f07bc0f6806d2092007400388f5115e023447b8731011e1cd42e2823f00ce482426384cd0dde1ad447d408f80da23f421d815711f102361308263110e111447e4007832e05d40f781ed00da412400388b101220234481826104c60d7a046c1ef03da01b482480a3011a0804464408d83de07b40369049014603844859001087605343ec89050336022c047808d0ef205ca070c1ef03da01b482480a304ca2224045814c812307bc0f6806d209222c40ba80a303d6174c2ec82451216241c13185c504ca240c11f900100ce47d43ec83ed0ef221346418ead07ae2422003c19702ea01b436280a3070607bc0f081eb03da089c0708e911c2e0d1c139826d0122174c2eb824702f240043ec81a1020a0b4c74e819f0b8a099411f8eb523ea14c41f685b1096e20dc003910e833f07ac47788a5066223443e5894b1d6615b4495417980da005c0bc891b11de098482a804082f307ac70b806d0d8a078413185c510f23ad410482d6812307bc0f580e11d2209b40ba8349068e028c11381970706067c048824f0f5208a40d0872902f204141698263113e3a7416c88e884531ea43d381a105b61bea048c06d0146022c04885cf0b8a08a4121843b1129090e13092388453244c130888c812307ac05181750122385c03686c5003607b411f8eb50a6208242d8882d1f9e19fc75680b3056908260f6823f07da47d41308626833f07bc0f580e11d2209b4138827302ea0d241a380a3044a089c1c181ed0e6240040a687d90fa2022c0478779103a195c32f819f047e3ad4033820907da47d413283fb08762cdc460420983d6385c298819702ea01b436281e1096e21cc0b9887a833f07ac70b806d03c2173c2e2823d0b4e3554011819f10f644f20cfc1eb18e601dc03684d508763ac44778b590dc105368009007049d03860ba80a3044e065c03686c5070607bc0f082450412067c71582c104861cc480087d1045203840a6834b07da173c439881d1df6197416bc531096d08a680087d10f86028c104820100da0d3c35682d70b9e171411442d78e6207bc715806d0d8a07840f6823f1df6019c29888a910ea482426a84b68583028c100826111e5090e05182011195067e0518201048609141c1834704da0b5c398817904c6232a0cbc1d303a2071c459826110fd05e639887290e5a246c4a588db11dd00760f781ed00da412400e814701c2173c11f808302f222c443f8153086a22fc81c88ba82f3051c0f781ed00da41240a6814f1112242421a9039120d03860f781ed00da41240708905029a22e2070c43d01c104e6481814d11650386070814d10fe09941e640e183de07b40369049072100760bc80a306d2022c00e888b04ca0bea044c19f246d00760518369011605e400e887f04ca0b0200ec0a302ea0da480087d90ef21f4439881eb0486385c0f78e91011a023c045819700da07b40b9801d09aa10ec59b903f02ee019c451829b047e1714477401d83d605d4051824318e607bc7488247011228d41c481ed00da) (ReplayFast.packedGroup 6 0x1c0c38884f30822180c34b8ccf0cf242f2208c411025d082e40d812f0822082a106c42d1655082e26384b30e161c0c26386ed075604bc1f6871509de101c2358603041607dc8b190d883ef0abc0fb420b89de34c46818d0f1a3e17cc25583c7174507de0fb878d0f1620e47fc86310a161d220e4cc890176002a066c6050c0e033462940bb98ca0eac09784c70e2a1c2c38184ef09e629f4374860318c2266c36685f301022f7a005c3ab06d2131c0d581b300162fac27c816d01b606248a183ab025e1c5427784f3078629a426589cb11ba29ba005c3ab0436002c05cc70309e21c4434b91dd1a3d002e1d5821b05ee1c0c27887110016022440d8697180605044fd408981b60acc01281fb0f1a20e4038913f17e2149c6014071898e11da005c3ab043611f409783ed098e06ac0d984f902da008c06d82b303122f940fd800b017a02ec3c3878f0f1a1ebc3b6875b1072082c106800300e20e0c04581c9011202e44d986328a0344fc62144ff878645aa271c01908c1133e2b3856b144d0d0e1a18a6e89671b448b444a98a9612da239c49909462e821dfd01319690ec601285b28727347c62b8ca50a66009405e8609077d0d2e6508479193d073636686d119b504be277834b039a04bc3858703098e1bbc2e283b107250736097870b0e06131c37781ab0366316a097c4a90696131c0d581b309de13cc24f8baf08e64aa40c580db01ee12cc24c81cd020e138c09787710faa40348168263099e43145db84351361138e277834b093e131c0d581b3031603dc25984a908e61c0c17b830f1922133a254c4c7035606cc50a8bb9095112d625a8d1e89c333dc2558d0689bf26c426589aa89b718ec29244cf96e6132c5bc44b5853a3292259ca0d140d12a61a584ef093f127c53d84cb14e9127e26684d7178511ce1a584ef16422c92205cca50536315a1fbcd0f0566314a1f7c3cd1872305414e8c1c879b0fdc656829b18c90ec62198a77099a2f021c9c34b09de13cc5d884cd14e10d7e0b78cca86970d2c1f7835e872313c427784ab17ad0d2e897834a86bf0d7c1fe823d17f50da6295852d18c90d7e1fd83ef19fd0d2e27784f320220fec1fe8c0c86930bcc17a8323050d067665e819c868f01dc66a821b18910d168e9804686872d3c52b42fb864236744bd82f10dfa253a16fc73b129e1ed216ec5ff0bf10b6e2db85c10a490b662e7925485af004c02f8041028648f216ac6490c721492169cb91093227e2160c09d014242d2076c0ed05e90ae635a84de80e7053c03942b7810a193a15ac1d5206603dc802427189c2056c1384037807600da139c1d70102139c0aa818884e3075c7ef424f83fe156c2a980e68497394c14f8e2a848f13740ad86d4848b439c9298643202a45bc68b42438fca0ec2114c57d0d761ae40b3417982f2059a113c7fb1069089638787010d3108262bc85010aed081e2aa9270840b0dc42ca91a28407444c12482b3183907ce0fc8b3321b507c60128248833f041c24f819e83db00843f641e984ca01120f3c1e7125e125c49241e7894212544a241e19baa086c6cf41c3817a182442b419f83961dca0cec07718ba0874622419b9aa6086c6ba419783623eaa0cac1c71c6905ee1c68a5482f31ad426d4175934e26620b9c32519e9055e050820682a714b45c2414d80b60ad20a5c405056d04e63988b80821313647fa409b8482028c04d4071804201c2080c1e902010386187839281230dcc8cf408d83ce1e82044c3810cc101b60e0886a80370d845304007811a01b40488735000e17147f4826304ca022400d80e10d5e0424264843d1116220480087d90406052a084c01b011a01b404885c504ca098c0f6823f00ce028c4468913011607440e1900081c3224c21e893681234884046c00721ba01b2044c0e103da07bc0369049000e0224042808c811307bc0f6806d20920224444823f0b8a173c048890a8113001c0f6806d02120204044410983de07b4036904904ca023200dc01b021201b40f6800700fe08fc2e7826504c207bc8249239011a0d8409c8b590292053449f84271271053621d84331265052604c8fd0827323bc21d88ea821301b40f6800700fe08fc2e785230a2e148428e8e2924f2023e27192a88037023c21e84431246006c8d68006811f023c084806d00361cd400380a30a46145c290851d11160d8444285c5235a3fa493c888d1126220409c8201110e052426488a3202d05260f781eb05ee0c644f3887c827322340f781eb02720cfc74c83f11d2504e644681eb03da3a241f88e8c8213006c070c00702d207bc0f6806d2092171415c823e811f098c00dc01b011e028c0f781ed00da4124444890b000e076439b8241210a024621f8904811f01b4003801b0e6e005c047925d0081023e03680070036347417b873703b23214051838303de07ac7f9808f112a23444a3808b02a6024447e8a35193230ec4a1894b114a127c08381c9213d024605181ef002e07ac13682011c260ab464d8dae811f006c03680071a3a1cdc0ec8c851fe6028c0f7801703d61474047888111261abc048888704da080470982af1d363fb474b8569112e07d40204091800e01b405185d31a3a0bdc1c181ef03d628d464c8c3b1122225c43e849f0cb21c9c2b48686811f028c003824100da006c0ec8737190a3fcc842808f0122))))) (q (q (q (ReplayFast.packedGroup 6 0xeca075c1f9021603ac26381b303561c4400584f1037205144fd90e709de27240c4812f0e061a6c32589e1054e0a3c6118c1d2026101c1e081c883f3027c0858ce5190207e46178c5704320a9c1058d1b0bfa002c381871109e6161c34d864b153a10cc54f420b985e0a9c012821909e213bc298920d0f0e1ebc6e482d1194a404c68380bf17ca05bc66741fb84ca01220fcc0db013e042c672800b0e221c0c62b84750d3607ec2fe8586839b131c385870308ea1ba20c5cce50256308a04fc5530a72160c018825f20c5016600587030e224412005c00b03fe062c02c83ab0aa614e42c185fd01d6062c27884f30016027c1278cef0a6607fc02c83ab039a19d42778ced0d9a07e441988390c56082c3038c9f2026338a0fcc18b09e213cc005809f049e33bc67686cd03fe01641d585530a72160c2f780eb0a6604bc1f685a903f21634670418b8016342c0c541cd801614e4823418b8316002c0ff81eb025e131c385870303561c442778031039a0eac073869708ee0ec4223804505c22a6c1398b1912f21ba42e1924a876306ac097800b039a0f0c1d541cd9fce0e8c67d8c95208d062e00581eb025e062c36281cd0746411c1d583b10062011413982db878603320e6c00b0e06192c38886970aa6062c0f5812f0e160e8c2c183cd057611ac0e6862105b50f3632583cc87670f04066418b898e06ac0d98a1507a20f5406d816f03160ecc53743d5a2e20ec607d84c7142a002c09783a3076203321e8c4f5199d0f3626384f109de47a416543b389e213cc5408a8687630f0c1d58cfb0aa60cc42c241cd898e07348b4424f83fe1c643858703049e039c29c86930b090eb63c186f304150d2e27183ea83c71464831400b81d613d40f1834b0756002c34991d10b0e11a40858ce509de13cc1d681c883c7002c1a583ab0d26078c09783ed08ea11a408583b1190230bc6838ce5005600941d080bf076633dc8a69151192e300c026816d22750ece1e584ab025e131c27784f30b0e17f420980b313690ec61a583ab0216002c234869323a2161c1d883c119c612ac2508ca887630f0427784f3095e0eb61f5801303d10d2e1a583c70e950d2e00583ad04360ec489b834a876313bc563434b80160f341a5826b08d200941d6821b0762338c0e4914721a210421d8c3a100160f341a58615025e0e8c0f787150ac21c442af85250b16009429683ad043611f40f183b108921e1494143b189e22b121a5c469004a0eb427884ef184e0ec43ab8ca5226e0d2c64f8b9b076613341fa87e6876311a409783a3226e309c012852d075a086c23e856103c61c54388855f0762102c6838ca507a21a745f283a10c1a005c3c381690f0a03342c584da876311f425285490762209414d87df1942080c64f43d1984e06e40d980db01b20094296821b03c613bc2058d0719ca1a745f283a100561e1c49387410096007a1e6c5611832002a1c9cd2b17490da612b8268840711e41d940cd880213342658a6e801f0504024400b819a003c09784c709e213bc53e84050016080c8f483ee85c313bc27883ef20260fdc6154203851604bc1f684ef09e611ac07581c9078212d46018cf709c2008c027841702820f444da915b0fea029c0b48c0a801704bc007840514fa0334005846b09de13cc07581c9078232046018cf71a0e13840158023009e105c20d8b27057632920e4c1c9082e11fa0e4c4ef09e62e4c27a84e081d713d462b400b801e29f400585fd0b0e19d427a84c708ee44fc6178c0302da0e4a066c00b021613d4672400f8016080c007810b19dd003e10180cd01d61c0c38584c70dd2002c09783ed0a66042c6118ced08d61b346718ce50c0e07243158843108a3f3c3fb8ff903f2338425583d5001e0b820fcd14d22a2324c0fc8bf6841714cc14e922a8407033407581fb83f613d468d41fb83c614c4381870b098e1ba40fd84f51a3d07ee1ce84ef09e61b3427a8c81185e152c2358d070c0e07ec5e8812f07da13848a68c970b1e12da0fdc4f109e62f342168ba0839313c4250849717410336075800b187a30546328c610d9a0334297812f07da080c0e481e5041503ae005812f07da03ac6328c3d18c214bc0f286cd03920d040fd8c4f21e63134105c39d095107ee632834103ca318410581fa8683181c304850118a5082e2a58203821631320fdc39f0392319429787810f0a1fec4218c7910ca314c89f83cc839316342c78c4f229a3102075c0eb0a6214cc69840eb81b607240fd913f07de44fc65680bd004a04bc0fe878f0eda03a4075812502da3044041804883f7036c03841c981b6131c0e4844708ed07261598025039231f4646913f18d61824888886483930acc012800b025e0fb40e486cd03f62194319850b0cea161c2f785a9221e20da0fdc2b3004a44420e4c2b3004a036c6868411227e02f430482031a3604bc26384f109de13cc33a84a518fe474407484610ece00643ef83eb0826042c676840719fe02e61e0915680170eac64483690392086c105800b017204bc012821b07da0acc0fd878d0f1620e47fc84b30682142c30384110d9a17cc2d4441189e213bc65590131a190d061a084108967009410d82b303f61e3441c86090a4e10464328d1a8017322411e800a84170eac64481c90436002c1b4820b19be0eac1b48c890016072410d820b0e2a) (q (ReplayFast.packedGroup 6 0x170c1d582b908ee02bc0b443ef808a14e463643e3832211dc0a080f10d36198c14243bf852e05ec1e88af116120efc58543d599ba2fd466c8c49198e27bc35e43d1852e05ec24a8b0a879b14e494a82e2877f0ea424187e907910ece248927706bd0ec62218968875713948b642098e8a082209ec489212503be09b813d00aa03bc043817f037d0e4603083e886a30e2408b818a869f076c04b818a849736fc1258da085f70884557874c85c74a3c9314101816a02bc031914b23aa011c0df816504b608da06fc0df08822594947921881bf2b244b5842d251e2b5206ec27905f500a635781c7094a471c40888031fca0e7c0a784b110261ddc3e188150f760dfc3948c8318360d441a7860b2166013c06f80dd02022bbc7ed87fd00521ecc171876486bf14e42c2409b88c2026c94b818a81df001c02a80ef010d0d06552831b1671095e08c814480732c3c04d8256806b00e401a818a862f06bc8078e290bc61092185c70f0ab205241dd403785f22a5c4bc83051531000e001803685fb000c84b42078006081a16bc00305ad0916001824485bb000c16e42e180061862064c00301910b6e001859285a3000c225429f8006441a148c00324dd01560018054851f000c307427580062cba137c00321f5097e0018fe2849f000c8ba420b800640820fcc003217d073600190c68393000c84c41bf80063f020dec0030ab506e600190148367000c7ea41ab80061c6a0c5c003037d05d60ea9173028905a6001861b2305054e0018037077504be00181eb0dbe1b8c2dc904082172a3424f40c78006075c0ac81bf0312031c84c40758a36185c005d06305e9000e00180750016103402cc53d0749002e00180750216103c20180590016315a02cc1690216000c03a847100b204bc207815304ca26720b4c10b000601d42388059025e103c89c8153a26e11e46768bf71846408c6624059825e000c03a810b080644dc02c84f109e633bc3b48d02825f000c03a8059025e118c687412f800601d4231800300ea042c201840f07da34346798d2317fe105c2c68fef1f9e20b43a48cca8217042c8b6870300b21c4434b87150c060eac279812f0be634c433c8bb4825f042c8b6870300b21c4434b87150c060eac89b84f3235619e46778d3114e6340c8a9913908f2343a085d16d075611f438a87030c0644dc02c800309de13cc3df8d1f19ca341c68d839d0c0e17cc5398cf7229a45441f18c971806162c085406f82d601ba095c26502e9042e364882d20fd03ae82980232261039e24b8b168017002c68d8c030d7a33da072cb69093227c205dc40f22d902de24c8b16813f103c1d24089882e090a005c0590112319466f82ad001630e2044c08918960acc0058c2081130abc158800b182901c61e281f880b3000c23780748017000c2388074800701c423a80eb00060494278800b011227ec68f82a918ad002e03880eb001601641d584f712f203ec0758059000604941d584f109de27ec3a5839280e3000c09280590756206c044812b013e01c489f8d1f194a0aac05e860918d2210c3d6827505a233ec20c409f80b2000c044800b0e061c4434f81b901ce07fc17983ab226e062c1e1809f05fa0c5c5a2409f89de027c4bc8ba50ca2435204fc00b0e2206e402c80e703fe0bcc001870303560c2c18e8ff116690226001812500b2002c0de81b90e0613c40d581b30e221a7c04f400380b2002c0de81b90e0613c40d581b30e22022400180db0d3e051404fc9fb196d000e02c8c190005022602c80031832016400180e7075602ec10d852d173e0a9c886878f016e1db4309809e800702ec02c800b025e206c0018cc101122fcc072876b0f1a202a044c0590e2a1c0c2798a7d0c0609ba001c059025e206c89b83ab017614b410f82a702a616ac886878f0f1a02fc3b68839000605a40b6810b011219ec53e86330d9a1042097d13700b21c4400587030d3202ec1d584f109ee04bc4bc80f913f61d2c500412f80b21c4400587030d3211ac06d84f9075613dc09782a90542337a097c00b025e06f40dc81ab036632c45f98cb5196e101c1c88cb2821701641d584c70e161c0c6778c1114fa1ba416d40e5801613c4277816d0042039408580bf077e327205dc0590756002c62381c918ca02ec1a08beb09f205b463482ab145a21220e4c059001606e438184f103561c4423a869f028a27ec62b410b801602f40748291053e3302075c05900161c0c388869e819b135c2658a3e813f402400180bf06bd016600581bd037206ac0d9810b00b232dc65883c10e22002c38184f1036606f40dc81ab00b232dc04f814513f61a6c32590e7183e042c658812f098e13bc0668b190312311c14d8c9d2026101c0e4409f8016042c02c8cb1036606f40dc81ab196e027c637871105e61c0c07581cd0d3611b47d98cb5193a07e623c82030c5a2bba0e6c0eb001601640d981bd037206ac65b84f113f6049412f85870bfa0732075c00b0216016465881b3037a06e40d583c1196d01660fc80590782027c0fc80eb0416002c38881b905e613c412f90e713f6093c92c921c84bf13bc06680f713fa132c501405981d607e404f810b18ea313410c8059049f13c48ee420b80161c4438184f1024a44144fd40eb83f2042c00584c7037213c40d581b30e2205144fd90e701d6062c02480b30312) (ReplayFast.packedGroup 6 0xa24164828d077d022600780b5036200e4017802d103e0ecc0b48476801f00e4017802d103e01244cd86010bf6022400781430766083423b82730d1a099c0d88169832e05a2133c04904e6266c3008539007200b401885fb0112050c13391970ac209d41c580d484e714e401c802d006201244cd86010bf602240a18267001e083423b881f005e0ecc00a85610b0a31fc2a7846104ba065c13a838501a9065e25d819684cf212c1a885850a9e0b42106c039009202240a1899b0bf61804018802d0a721a4c2c2854f04ba08341688350841b14e43498c7f0ac20834328824384c60cda106c655065a0352044c0391336022429c85850a9e00c4433856104c6038a100c4bd07d502264cd8049007200c40178561109602240a281dd01c7097406ac0d50762110c21689711302038c4c840d581a2035410080e30407259421a8ac2840325fc21a8b4081c70c0410082fa81ab25bc21a8aea81a347e44c640899336180423a869b24b60222049c093088626ea049c9a5086a2e62044c039002e14e493f804901ee266c2fd85fd22da022411f814d0b4502262d08239082500162c6839f0a5e18bc4218849108a1e143ad8ff9000a07943a490771aa9020e02780ea80730fbc2a78047103e035408a846b0112020c8b680450a3a11b416385530a9a146c28c81db014e158404985fd0b0e00e442583d101a2064417b829701be2d9c11187970fae45e2049c0b3014e0fb4209809318c62fa462c8c5f10be30fc60986cd0a5e4222049c0af008e076c0e681010125035606a8089010611b41f7851d0a320114023916d18a202cc057824301c5035622382430112020c06a8c59088e11b41f7851d0a320114023916d016602bc071c41301c62d8c10140d581aa0e74044808322da01141f7851d08da150428c826701660832133c4470487022402383ef08da0b1c2a9851b0bfa161c01c884b07ea11da106c447008e0fb420980af01c60fac8a58061040601dc61f81e518be163c63180c58c0e0312101c25f08ed038e94b84c307be1c348ea40d58112020c40f8e5b09ea3962062c52f0d9a143c3c28ff9108616a486d85ef23390226041916d008a011c1f7851d04e611b4163854f0aa6150409280a7103e34942318471081e100c1a280cd011207b2015c02b01361da473a409b8ed200862c680bf073e387c6a58e77009e0084303852f018900ae1cf8e6f1cd239b470e84170a5e0f042c681e50056090c58a86251731022607180d50112352404d8e6c8113022473a83c108f22c5a044c0bf073e16341018d4d1a96350c303852f0782079401580888407008417f907681c70e7c72f8d471cba395c70c86070a5e008483b858d03ca41ba06ac41701aa0f045328b9101c611e46a487ed1cd907b67318e611cce386c72a80e7878211e405f86070cee080a06acd4b03da39d2066cda51b52369c3b48da28137008420b87ec812f12840734083808a099413382830073011c1f7854f08da161c40f882122da0114163851b0a3214e401c873321ce050423b8083057100e6023854f0b0e0f442a9884b103e208428e851b03b600e40a0813b0d2a11dc1f180cd0716025c0e6809a819b0fdc023851d04e6161c09d881f1042146c28c81db019a143406a8095003e11840c5870d2151035600c83d5046d03362a6851d0a36024c06a845d06ae407c0bd81b9037613d46684093812a007c2308079252e0f7c0324039808e0f44425827303b6034492d869b01b642d4078871d0e0a024c854825f028e058402f803908360fdc0bd81c5072a1f643bc81771632033410643f7960a10b458443d186661cec34d4283808e0fbc2a985871096099c8b680450a3a09cc23682c70a9e153428d881f0ac234941d58471081e13642018401008e161c199813b0aa6212c40f88210a36076c1e88285050605741eac38708210f4628e80af07a20e1c1fb818a87a3153480f81b903760f441ea44019042076c053814524b61a6c0d681130e760a141ad83bf877e10021e8c3d121e90efe20c83bf0695100620c842f077e3c821a5c419085e0f0478f4267808a011c1f7846d058e153c2a9851b03b60d2c1d5847104ce219c0a28113050a36fa133c04708fa161c1338587008e04ec200833688fb04ec2a785530a9a146c425869508fa06ac1c382831b7d11f628d81db0e1a36fc14280d3082302bc0c540d1a4b603421fac14108f909ce07b82728697104423682c707de153c2a98047103e050408a847707ea212c0c88dbe8573173c15c834b08250fd6023813b0282153402281db0b0e120c1c483f50801120e133833688ff2c0c159829b1e2910061c48400882311b416383ef0a9e154c28e851b008a011c40f916d10ce10440ed882124b6034423ec0f1050a0a32068c477028a034423081ad1f7a0f7c262446d858e0fbc2a9854d0a3a146c022804703b645b423a846908de09942c3884b0d26190c0a281ad036e044c7de81b3050a112465f901e885f037c5b3841906022bd42178af28897037c1868b6688930f7c260441b943228dc5198a41147a2cc45154419963610cc58a42c7808a0b1c325841184ca161a163c04507de147402380f90aa6146c0ed81e90b0e49f442590fd24b63ef4089903b05120b1a205c4d7099629a2200c54f0a3a076c057820b031632bc80f83f782c212121fad16d0e6a))) (q (ReplayFast.packedGroup 6 0x2d2200bc09712f1003e40b83ea800b00e4018802f002a004c013881f22da14e4007846f1a4a0eac2318471081e13642738403076600140b3833d103e03ac0108017011200ac0468f85018a3dea046c08d1a721af46f5408d8a6202fc01281fd0f0e1e3c3d6876d01d204940248c6d0a8202347be91591dfd023629883a10b1a39f48b08d648113395c7bf808d1bd9005e19e839d002e02240668e6d1c3a39bc7308e2f0a9614bc2c681c2811302240468f8b1f3a363c7868533017a39f2046c0250a6207f43c387df0f5a02347c682771e09023635e808d1b19022605c8dfa802f00ac044809b01aa005c35e8d3e81ab00ac3b4809b9bea37dc69d8dc320a611946334089805602fc0128089013611e406a853103fa1e1c3fb8c6708a2181c784409b867a3c1c7c99159190e202a044c02b004a02fc1ce833d0ed2005c29881fd1cfa1e1c6cb8d670f5a4562015c0cd01c6026c0628e748043039c6e0802b0ed2005c0448021160503ae1a9823e81cf038c0738df9055a3d7a073c2af05663772015c0eb01ce00ac06682af1bbd03ae6fe8e6f055a3d9a015c28b056638742a5802a81cf37cc1598e6081c707b406640c5818a1da46c440d59bee3af47ca80e71ef503161d087691f0e37bc72e8533017e39f204dc09b1cbe351c8118e46817334f435e8df2811b1af46c380b91ab102266388de105663dba00bce031f4a36547c88f9b1cea02fc1cf8533056639f2002c039000a06fc29c8039006202d40248143002e07742b080e31335005e832884b0a9e1612002c81f007200bc00783b322da100c273840f08e2118c692846f07da14e42b0838507160e2406a81bb0e0a0e2438983850062207c053803f13f619d434d8335051631b41328541002e01340448005181e30dc0b589ca81132ff44e5816b1851001630380050ed233aa026cd01184a2fe4678902319f9005e6638cc30ed23322007c039002e004c40f800f007e02d402681bf0e2602247da81ba8113003c1328089103e00e401792770cea003c05a804d037e0e1c1c48385016600fc053853902d200548b685830a360a2404692a905b206ec0628a530272051c4e5816b01d5051e27a8c04818b0a2c1658c4919ba2fd4235802302ed023600780b5007201340df8389070a02243828713007e0cd434d4089903e00e400780b5009a06fc1c38389070a02cc053853902d2005423a86930c9618dc3218189050a09940628146809b003c05980b50072029c29c81690062005400b8013103e45b40d8804d08ea0224349864b03661a2431b868f10ce0a1404681730bfa104c2ce928082e705a47f881478202112c31e408d802602240c78ff1011a2d9c08080c786da272a062c17b16cd023600a8017002615ec1144089836216148e885870a9e17f420982010415013600780b3016a00e401f802f005a207c8b68539011211ac1d981970b0e160c33a851b009a101404680c501f600e429c85830a9e161c40f802f0766036c01f80a702d20054009916d028e0aec34d90e70e76272c0638b66828f161c0d882c5065e06e40a381670d6a294c39680ea828f2d9c84a89cb018f0dc406380c9885a11045ea40c7975604e407540c5836203240fc815b19ae03140638101055e0a547848f030ed23c52080c419085a0402063c0c7028e106408083c1082e3e220a3c2af052a3c3a080c41908822ca2063cf011b0e0afc7c040c5818e031473584f51cd1031e73184f51cc9031606280c70532397c3b48e76818f38c43b48e2c818b106406284ab1cb60f0473840c5965a10cc593408d801e00e4026916d080a14e40cb8583103e00bc04483b308d605a4059802d0a82161c0d8803f014e00bc00b8013103e037c0f2833d018e429c145817304c208ec0628f6f1dba392c7b08f5b0a66181c04640c5938e2d9c2c381b10ac204040dc84f51e4603147a941018cea496c1aa82f7071e1f543ca82230202051c01184f502ee3dd20f2c81f016600fc018802f04c2029c06f851b0b0e2d9c0f9873103c907ce28d91db19ae438419a90b9069610bc79041e58cea00540098561214e059c4e3828b097e0e5492d87d505ee0c947db8795044604040a3802302ee3dbc7b387691ebd05de12491130c0e3bca0a3cd7d1b021da46bf41019eb235ec15f8ef0809b14e40cb85830a9e150428d85190b0e19d40078089103e00e401783b308d6036c0d88147016600fc05381690062005400b801322da0fb42b0841302020fac874815b097a429c12781b9048a0a2c38e873b10ce0a24026817714a603ae06f8b6723ae1104219831901d501364e380a7009a294c06f8b6723ae110421980c501d70b4c5f3404d8b0e19d4053856101be2d9c1ca87d50f2a0314111804d1dda3d3c15f8d76818b2d9c4f4831908822842026c39d014e1584110822303ca01346bc8d731ade357c2c780c4809b414c0758787009a1fdc76c8ed718ce3b320bbc17713d23b4c7738f2d1ad607cc7984177938e037c5b383950faa1f643f58779079213d47968177138907ce799860903e5065e132800e8113003c059853902d200e40178015002e207c8b680890a9e0d7c2c192770cc649fc2fe841308ee0f7423041698bf64682044c1b1001e029c01c8031005e005440f916d0a72158404486fd0c02161c2c1927703721cec399851b08ee219c230827102ca) (q (ReplayFast.packedGroup 6 0x96c05988a70016024403a839123e5024632583350c86012434586930c4602d405780b304ca229c8c3923f05ee032467d83f5229241cc0488313016e09dc4e580c70981032626384d90122039424f89cb040a11ca015d2850055031e0638b6680eb03245b3402b8476012412d80b5016609944539187247e0bdc1be80590a7a007c67d85cf0b7a1034202802f037e49fc58092770d2e116c8ca871d0d7e173413f802b066a01d423b80db025a0e3c1c88101093e2d9c1b0836f093a2d821c7c49f17ce2d9a096c04904ca120c25e80e503a60e3c24f87d50ee204b408384f193ca2e7225eceaf2435120e57e9267163d03264e58371019111fe18984f0853f092c080409186260242005c2652302411424184e9035a139c25e847f053e002a267ca530866272c2678b6689e3405c5b3408381063dda031c0070892018c947870f07e913be7398fa11b261af47c743059eda17cc7b540839eba36140418e4e852f0a5c18244e38b8a04d430144e184363b2a26dcd3707e63772267c37116bd067e757819e8983393459d84b384363dc214bc0190966062a125c297049512562008e4e840f407c10342b98572125225ec421251e178c7e3449596ca09945318489092a1fe49478b59171d109e24f843b084d0c5e04283168977173c47043ef8a22414214fc2870bda0a7a067c0cf07dd12de2ee855e896b1c4c38286988313056c26e818889670bd40b09148816f02dc4ef44b192f212c454d8569163512c62b6926a883310649088acf0ace2b420b9c17307d112be39986988957190c951428f8bda0a3a0b9c59902e505de2cc85e702ed12a69098441159d024680b8b0516e227c40488a56893f48cc8eb842d141d12564fb8b8b1626298c3969164892340344d684351765122692092028907075c827431da50a0df217cd12b06ea179c0a4427185f209c4241831d2391120e5a88abc88ff144454a4427884e48ba0a3c5cb028d11f639986ec83f30e240fc44799b2205ac6ff435386a62ba4144402ba3b600aa236c67120c511964f591c0882311944eb8411157511964f98a1688b71c1c37e8696889311243f1444b8e1e1c243108fd688934a7c8a5402b82ce116c015442f86e22d2a20ec4cf151e15b4512441b9fae109220ccac1171a15a45c54411863a2b7a15fc2bf24690d6629e84050749067e1ac8807033d102e94291e48803100415682951b8d100677c829b1bc904be2e4812e80df0ab40374349822e0d221e6c0070edd01d630f8074869b14c41a64381838e21b21bec3cd00090c7e30a8c3482c7058c22442df86520b7a0ffc61d063d06f60ff81bc85af071c1be411187020442091c673024501460e9805080f70ab41578dd88073075403d80388453001c114405d80ba0b5a1fbc05d00be097a1facd150609092612481eb05d90fbe069818a87d741dc843900287cf297c1848a4687cb135c5c7435986b22aac1b8836315650d66514924d143d09fe13f835887c744cc6f08e4b05363bd21efcb1115f5006e00d8a5c87ab047424743d186c62d5a114caa10451020e1fc808284cf494413343c980be08da1a7ca39160a0dc458f42b9857212542518a0485730ae44fb42158ce60452014c4cd0051070e0e181aa806b08540ed8035069e084a1dfc06107c9003e0078524876707141cb43ab82c23f221d0c30d063625e21cac7090ddd05560aa8e371c2e0874727415582aa087c10c8eb287230f1c1e08f5487170574872435f8c06176c2ee864686ab0d4403090e48697477c1a541bd80ee06f21a5d06715410d1637e87090c050afe15f89f10636280213fc27d04fe0cd2189c40b14de13345d3418d8062418c87c8cfb0a3606f41a88313252e007c0ae86c282ab3a7410d8f248237001c0aa818c80cb06b4032811a863f0d54069828885bb16fc2da85ff0bfa49fc0a386df05b90c4e0b181610d850c161c4811b003e062c06982f485ff4a5c1c841ed84f207b217cc31305f20c3418a89f485f30be44bc42fb84323b2217cc31f063627720cfc9d515722b5c0cf8ad2806f0be401b42f1800e18d437542d98e6a180c384922c85a7289c50d8305143d0b4638287170c050b2637f910a858f101c1f342c582363ef419c42bf863e0c645b740538b22014c20b8b3d22ad0ae624c8b8685570e942388412853300142a883cc8507491c903427793a612645624273946a00f48554271939a274418889d8806f00dc4bc831b107509be5548abf060a2b8a133c7350dd509260c082f0848b060483641a7836a069c0a242298b461492111cbdf09ae132c544422189ae296a107c3db1fa100ee01d841d031508366c9867b1b2d05465a181511751080601a820e8313075c0c441f9830206aa0f9c73304dd07b6191906c83cb38e420b8e3a83873424337852483732c0c23f91c51ced06c68658ae4832f35c433c8d74830319c4336852482d340340b441778c8e46520b9c59d035505a621e89b6827b11bc12a403b807604f209cc13902d23de433e8f6a82d319ec3408f6e828f49fc34c41399e4e3c9433c8f2081d31ccc37540e7885a2642071c7070dfa1a6206ac1850302062a066cb6b14ad031679382b31b9502e6371828e80ab050c09d80548137050c09d818a812f0aac729408d829e1aa48514089805a46da01ccfbd1ff50086220802080571ae425f4021885a) (ReplayFast.packedGroup 6 0x14609780508537161c03184b11f3d0a5e337917f00660f64185412f88de11a41bd85af035a06bc0038cae80a318ec328864308de11a423a826100a1033605780fa817b12142684051a1da076c0928265027600fc14c833703fe0b3c06680510962005c7008f991ce63c4c05e900920321d92028c337071201440318e0723ba2f642b4856b0be62dbc536829b06da29f409784c0819b0cdc0f782e505d202bc1c4829680a3188c26f8393090a469406680512496159c56244858942125c242439388820e4a26fd24909be12848d2924b083a133456e44df97ba2a3a268cbcf1a56133454244859416299a066d1e10b0e46942b380cc853739ec704829b1e3108861108b7c848b418c12290f8852b3c8c71f82951dd50d5e1ab8cbf090912f625e84de87ef42d41fb8231071242b2038cf691dee3d8c7a98f7100e23ac225ec4d3099226fa1fbc3f7216912ce75884b31c9910667b78f611c9620646f043b99bc60d56726829b1ded0d4e296907d0ae9051e2dd86e5028d07de36781f685e342e403d4181a4820602162c43708310ac627483b88553017c1a9408f82b6023a0f5c4dd058906360f5818c854b076c1aa408d89a202320fbc52f03ed0a8e39982f080771c4c01d41b185ee06c2103c2a31526132c545406580ca081a0b7c0c502e205bc69a42a389ae13345f040c59b963c8c0b68d6880f701ec04bc2a9018a025c6d040c5854a0a8c6d6407b818a01ec72282b11b3d0aa615382a1055237a2102c2051e690c2618d830912f90fce6fc83f31a8112d64cb895513160d8c4af4427884e2dfa23fcfd10842179c1de438f88fe0e3a1f4cd271c15036601880448033006406c845d07d110fe0d782ff08410bbe17780c68687108c8c68342885702747eb8fd0885310a421f842b17a510a64e08429137112ae1f98052876345141d840ed81da0cda24ec389220112460a090a71935122604e842489071104111447f8882110c4bb420f803e027410744738aaa0dd2217c09d24be108220cc00718f6497a148c6df0dc60a421d8c3b108763eba0c0c48908762e52076c18101d90d0e210841f0142155a0b4c1690921063e274818e84030d0c1008419085d11261c283870035109e1b88be288330cf41b5834287bf2db45d5837114d505ee5d6837314d9006e1ef854302f6006a1efc17b07be150a13dc27b04d1102e221844112d50f9e27383e687eb25942228ac887cf03dc83c409d813a4a321e8cb0714b20d9c5a643b981ee063a1dbc361149d0ec68a28fb1171503b60768336851f0e1412c828e86bf0d7c24742118a6a493a100c3d116e107fe4d78fdd066d070e37f81c2837b24840de41c38e0e1c3c0e141bd842208040ff81bc874336ac1588e8087233ffc00542d7960a28e416b8b1e871f2c6c222897486bf1c1c387871303850cd619183210015091628885190a36335c12242d3866a0b4a1a7c43514c90cd61f3831b0602292a192c67d0d0236620a9c0030316054c04e801e8623060483242ef88860bba16ec2dd0c8612d2179c00706bd0bbe4a9897312ad031e063834e84070ec410142e7800e1cd42714065836a0192162c45d219d0aee12e918c85731ce4320860284ef09dc55a8a9b06222b2a155c44312cd0a768a5823e840b3ce433c8f3c807b00f410240fb819e0a12075c0fb01d50a260ee873d1fe109fe363896c84f742ec4cd427787422dbc18a8b04849f10940509060846f093c292420783020bca102d1a7076e0ee42ac82f283bf2b040d5c43d12c9067e0c082ee823f047c81b4197819e0a220c3c1971af104b67a78e4305660a746eb904d1dd903ee57c8e4b054a39da062c0c51c6d03ae71e8f21055e3d1a072c0cf050d03260ef873b1fe1031e0638b7106e6295a05ec0bd017e3c2a005c00b07120cd419c864b00160e2419c831d22110246927837c80c73c446ff829b1ce1002e02480b5015e02cc8c3923f04b6002c19c833b01220af431f8653250a11bc1d282c519f643842e6823f00c6104a048c00b06760a2c19c804904ca161c12d80b5015e02cc4539187247e024415d8d0b003e0b141fa8a350066329c870870f05c627ec23880e5047e11244278413019103962e680588123002c19d80910595032620c84ee8123002c19d83392366012412d80b5015e02cc132918705ee0ba413d82e705ca062c048823f23ce08dc289859f074a06ac25d873e81234a1402482650b0e02bc05988a7230e48fc02c853d080a173c4c2841b02ce102c84d84cf033d01d65ae8b7906c629ea005c8a7009202cc05780b5001601d4048868b0c960cd468a8046818f0dbc1b68a6e816f081c1de4091857a0c7c8a482e701d6062a03ac075066a19a4005804904b602d405988a7230e48fc00f81bf1a2a03ac143851f210501d6005804904b602d405988a7230e48fc17b8325012201d415d81c9003e08fc0d6803324ee02dc1be83a5232a144c17183c9253e031c7df8ce8818f012413292410092099415c842708fd02de8c3923f114e007c0198049016608fc12d837d07460aac8ca82e3089101d68c388a7009202cc05a825b00160c9491f801f00ea06fa048c0fb012208fa03ac075047d02460c3807586a60b2a015c43b09a62eaa005d285005611d4015864b066a42ac02482650d161a4416d84ab0a7602bc91f86370836190c349823b0b4a)))) (q (q (ReplayFast.packedGroup 6 0x5c13290bd094a127a048cb6d14d62e8c81a8baa8107151c2a58ebe80ef1c0438486ea80e30bb4236906c807f00fc1b683b6809b14c4026404b809612a2037c6e7028d0196377859f0d6e0f22031c41d144229b42b48a6a80c329340bc405194d610ec531403f9e2e295a01dc40112c6125201ac4b9077d005e059803b002e00d4892403b80c60e94288803f015e098412d8213074a145c28a851300b20994028803f002e00d40ed806501e211ac85a806100de40ac68c830b00ae0bfc01d4061850e0184616406f8a220dd409b82550a2e144c1768037001a47740ce8181087e097a032c2550a2a05140898119022e0a1401b800d00ee04b478e85f317b1018e037847101e203e41d1803f002e02bc12d806303de21641fb8061082630b42de90ad048a0192030c03f10b207bc1528061215a0e1c12f406384b60984037846b026e03e400b803504ca014412a83a300c600dc038902b0dfe001c14b407181f20954146807680df005c01a82cd002e076c0a28117023200d4132805104aa098401b807b00ed018e4f381e30491017e0388b7480af44ac8bf866f2055005e059803f002e03dc0ed83cc803714ac00d404d809a39fc2978e80809b14b429585291d05005e0a08016809710e4909401b8cf218aa00bc26500a2012c231813b006a005c145833106460b2c02b8059015e02cc0ed823f04b6006c389885f20560be4580804c80af00d41658323065a0cc4145800704ca0144231813b03b6103420184e50746103c39f829705f22c04057804d84ca08fc12d801b037647741a38483009a302462e86bd1a51006e0c580cf0551005e130800704ca01440258463007e00d40ed81ff002e13941d280590a22144c1de801b066e02bc1a8843f0301006e22d82a2802f00d41328051093a012c23181ff000e00fc09d81db014e015c19b80b3015e0d4405b801b002e0e9402c85130a2a0bfc02f401788c600d4132840d0e7e076c092823f04b610642cd8017225a092a02fc0e5049612c40414057806a0994028849d0096001c09d919500ae02bc65784ec80af00d42068403081e052400381db04ca08fc057818b00be4394067829e80a314e4048404b827600d40ed847700960c8c003805108b2025487282cb13da0eac06b4051806a11dc16589ed00a1012e130800700960a6401a847702760cdc24e82cf00c601bc02b406383b6116404a90e51f920a940b088690246108c1394057806a11dc0038063007e014413282e900ad01be3628299006a11dc01f826500a2015c03784b1002e3e8c7008e73075a3c4a037c0510372079c03180bc80af0a64132829b002e477470383e90cf22f642b585f3194610cc02c8b97080a02bc23f405183de018c809404b806a11dc09d81db0cea0ccc195800700a2144429e853907461bc488480630216012c22c927721ca054c02b805f047d014601a84770656064409d83330496001c33a803f04ca0e940489109232a116c350806300a21164107810080a30994174804b8322012c00d805080c7076c22e885321c901467ba8e4d1bc607c477b404b8322076c057929f039a062c23081610a46439201ac53f08ea11bc02883a5006a02040ba403584ca14fc23a805101220e94237846900c600d4328853f074a0994048826103b605140038fbd02c601e402581170232099403780bf040e0c4c05682d309ae088418d826e815b05bc20e8f4280df0994053806f05a62a8c2208bd90682109c7b4406f9e4638fc7a48dd31ae614b4037403583b605140038fbd02c6045c08c811304ca2c3401a9259006e01dc14a80bd07c501c673c82191d8100d60ed81450226045c5868119036e06b4092826507de195401a881700e202fc1c94071853602b403880171fb2381a05fc11903ce434c0b18fbc815b477409740778962005c7a140719c7e3bac7a48dd316ea16aa031c2650a7e11d40288091074a076c0a28117022606d40d6803f08de11a432586430c6e40bc3208b0d098603241ad801b000e083c031831302020f8c1e3849480c702b4080405180a211d429f91cf07490146028846f08ea076c03883330d26192c31b832b027601dc00380c300c502b66688de301f60d52031c26505d202fc0318e07078e031c1dc4077807e04ec29f83a500e211bc23489af065618dc32586930666014423a8265000e030c1748077015a101c23f8100818711bc23490e9215e066203bc00702760bdc31181db00ee02fe63b80cc80ef076c09280af00ee112400d818b016f05841c540779c9a360c7b18de31ee23da477b80c3078e3f2c16b407181da001c132927d065a18fc15e805108de11a423a853f0e7e0e9409d8297017e066405991dd21a601c403b8c5904363482038c0af007e0e94132873f000e076c0c580b702960be423f85bd04b608ec0c68357099e01c205bc0af007e001c209806121ca057405b841b05390666234847506f6066205fc007037606640fc8dff1f2e39c47cf8f69017e14b425680b31b210a5e8158d19052e0d7a0ccc1db10a6066487241f984ca0ba2076c0510a7e19548df846f08ea099429f83ef0afe19543088523145e2fbc130873f066e03b41c4811703f200d40d7923b195e17ac1c9801723ba434c703848397b215a485e439385360ba6241831280a311bc23a904500a104be6ff8f971ce23e7c03180bf2231) (q (ReplayFast.packedGroup 6 0x21a02bc1c1235100e608387310932459a00fc0070071006e2ef90bb049d006600c81531bc900666d081bb036e379c00c801b0806103c6ee8d370f9a20b47e7926103b63fba00dcda10376007c00c83ed036e379c6d085311bc6017469b84071bba16342f98057004e1b342d4882f0e8a20cc41c801b1bc1015e6f18de1078e11a46ef801900ba34dc2038ddd036e379c2f983ed1b4214c40dd81632006376c416907b00ae3f3c0b0405d9b4206ec0db8de724c203646ed81751b65007e10d80d91b6500660dd92611bc20f1c0db8de70be636842988ddb0a8e00642b78679004e11bc27a8de28033151c1ce81b71bce17cc6d08531104a20a47fc80191b763ff436483fb1bc611bc2319217004d00660ce88291ff2025c6e58da1037606dc6f3800703c2086c02e8db304a200c483190f9003e1f3428c850d05ca0bac00c8ddc83c336840db8de722be078204bc3c71b4206dc6f3821f0d02457c69b81e3036e379c6d0821f17da20a47fc85470be614c47fe835307f6025c2378de283c708e46dd41e1847234da0ddc1bb01f637920ddc1e1036e379c2f9801704ca4a140dd8ac883c3005c1308cfb001636cc10e8dca83b7105c6ed41bb8786376a0dbc1531bca3684296823d1a6e008c11d8dbb0296376c0db82930f0e3f3c1ac8ddd09b62f6a0dbcda102a6379410f821b1b9636cc07880d88353030c1eb911e833b06740f081db02a606dc1c381a90712051423a80f905020bc44bc419d83c2054c0ed819d242a06ea0f0c1db02a643fa0edc153070a002c00b8c1701aa0b42027c39f009e3f0a0e7c0b3027507360a0800a823f154c08f41cb83c236c20e1c72f076506e6132801713ad066636683fb178d06361fc900282df01dc091416b9ee23ea43678fa6819b098406641638a5206320a5c033008d006e33c801b0a1215c2099c5251fee0b6c37740ef8a62202c3c688390f1e00941598607224e457206fc14b01dd023e17b808e81a7034c15440c584c60a3a061c3d7029102b60b780c51ae605ac6e94095971e132c5c4403d891e12342ac83ba804302b400b8391004200f4855402184ca09845b38017093e037c04a83190e9a00843ea8771060d02560b1826504c22d9c00b849f01be0c640e5923f230e02b43a687d50ee202540618132812b047493b809481bf005c0569285002e48fc8c38265014e037c38791c0815b099400b849f015a09845b38319191602b41308265002e127c5b38319243502b600b8265093e09845b381cb015a1d343ea8771033102b627884410159066624c905e832711145b6418f896a110c10041718bce02c620f814924c1016e20583f4804f054c70681711a8229f470785f300b6011c6fc80270066022427f8df080b738340b88d4114fa383c203811b0a26145c1638e051062016c2f98027186e0f1c5c583fb1c1613747e382c5016202f408e918e831b17cc20b917b032220ba0b8cdad1c1a05c400b818d043633ec6dc418d82e2029c0dc8e0f00ce06641f98e0d1b5a14b40c9818c82e306e47078059081a382c033819907e637e47068dad0a5a063c6f48171023106e6033819907e637e46d680231c1a14b42f9837907d64504053818e8333383401383591c1e0ffc2f981b91c16100c0cc8b8a837338346d681b9043605746dc41b99c1a17cc6d683fd0a5a470c10b87890a0e1d142b98199878e38120c7cdad1c1a086c06c8db8831b08ec6de4027804e03562e38058804f03546d681531c1a07a40188db9006637c401385ef1c1e063410d852d089a209441588290fbe1e447fc880f22fa400c2d684151a8237e42c582c681ab0fb406a818f1a8103561f680591c1e099461b81e9005a00bc21b80d507f6382a0c5c05b000e0b140c58fbd01a906462a387e10e8a0ebc24b856e831f0ffc02c8e0e831b0f14702418b8086113c016802f01a9052e0598c1704ca052c3828717047a180a05cc53b01720a420bcc017253505d610d915e826b17cc720412d80f625e203ac075025a0d8c5a98441156e09942218986825b05e48fe407580ea256c132818c80eb29640e7818b02ea01d4003818d0b8a04d412e82e71462288c045818f14f21cac18d83970faa1f64428876303221acc35a8a63086229c40558067025906462b090430c461a0c32b865b1492082a0c7c0070c8a099a0c6cab70882298a0c5c3d1031629441b08a3a83170d8c1b68afe82f309944c7844316c905d60ba91ed14b105d61b8845282db070c2454163802e4a120b0c415079d05760188047808a005c023405580aa27aa0a9c0fb029749841be411b880e0e92047c11b1a3a023c8c9864304e1046e2749257011f17142e79187009208f40eb808f0b2e060404484e90235051e92191930a7e051c04283a4828f063c23a9192827708e41b441378dfe3712097c12f010a45b2097c539031e11d427583a4825b08fc2ae82531fa1048e39a86028233008c1bb917c82274a0422d405f96ea3f6402f410b92c21a0433e8e8081731cd429b86df0b6a17dc05c82368203163c11540fb802e0c72078c01701db098400540e58f8a417206bc7010729033e00a8044819b0cb402440a5805a0292041c0831d723e0a064d0171575030e08291fe817f02fc86b8478817f37846c0816d1ed102f600b8265087627fa05bc44114ed02be21c8441164502b62168bc8812b) (ReplayFast.packedGroup 6 0x6404c80ed03ae056c00183e104ca02fc90f807e817f131c043808f0032026407680bf01cd03b67e8870920b5039e0eb815b0006021c1f0807f81e601fc0c440bf9262134c491409583ae06ca047c08f012a078413284bc811f03b413080ed002e0994073843908822f0426680b7011e13ec27e84f5098e47f41cb87d50ee2005c04780bf0262036c82240ed81ce10e42218087076226ac266811b016d039e0768b8909ea133405b80e70762021c08dc735025e17144e740ef84c247f2076c43d087613244cf82651745025604a843b09a610e45d54095812a110481640e7802e023c076800081b30bec74040cb81962b7c2208aca819709944b68443159503160958046817f02fc504844113ed02fe1328951088627da051c1b7010d027e79786791e6502761a581228113110c5b64085845a08fa03cc089034d01569478020808714fc30a80e6808319a413c8cd312f6096c08f902e807b27ec00040338e4a218c7f0402f8166012200cc087036e0ec2002c149005e0014019801908de00f4078814b01b2058410184f5096500f6059801908de11a429f8033005e00140a480070472052c02a803d080e021406c8049019e011c0a1802d025601040218709032e059c8148aa1014609a2021c2390a7e04ec16483450abe065c114902902cd0106003839903ea0cb4062817b0ca900f687680198066006401e802f039a098c4cd403d803200cc0a080ec803300cc0788019005e00140a480d9010e266c1019189222e491475b8eaf01261b3425990b708c619e40204033805e0014019814900420ae44cd4033829200f423884750de200bc002813908d6001c0238013006600c4866815515ae2b8c56d8acb07523d647ab86cd1ea500f60a5803d005e0014059875902aa080a01ec149005e0014096853f08d211bc01e8047006205548ee80191eda392c0008f61017e483c021403d800e433400980071a5a00f4245816d034a1c1c8458a2f023a0b0a02ec42102ee1092021c2a7237501067b58f771c9e3d940778f78805f001c017807900821c3c380870900860e8c02e8047002600b404481730166062c0cb405d800e00bc03c804100860e8c29c87010e1e11ac09680470166015402e808903d20122021c11b013e3f5c044804308ee117c22b809d08fd010e08d8089074a1c3c235844b0086032c239842e808300bc03c800700820e94289814b000e107c947848910620b14123903c8083103c20380890082107c107847708b205c41ba4079805e14fc08d80891425010e81583d500f2010a017c02f0a7e14e41d181b7033211c409680f107610666017853f0a720e8c0db81490de206647b48f731b063dc41ff83c7241506660e4819909ea3db20e4c4f51edd06660cc84f5060906de1329286805f0e940db83d70806052400381530296011c171802f0062177c06b8fd702ee19ac0fe81cb239a07240b041fd9ed212cc8ee41cb8446434c182414986b205240dbc089008d052602c85c7034d010604481491fa20b0402041a78042266a0c2c209105d04b6166812c82f7035c09941619d5e4812096c13904aa04b2075c1dd1fe21c0414480ea8203005c0d1816081d7005c931899a81c705ec4bc40838106268a05ec2c1034d020e2228ba8806b2cfc21d8b42803f005c05e89f6801b190c0714001810602cc00083ed047a3d14003800d02960fec1f88f411e6a0b1401a801f030a06da000c083001a000404f8f408003020c79082391db208f47a28e3d0da60d3441688331f9a20e40758001004a0404056833d067e3ba45e58f47245211ac79f40eb9c7a020c11c8ed9047a3d141a688370f2214c479080eb03f9020e71e8d710046072c11d8f4502a63d0c2f98083008d072e6b88ed902a63d0c11f8047006600c47958ea3078612ac1ac8f34810738f40a98f430a5a00cc0188f2b0106235c1e186ca81d70ab407581b588ea02b20d5c0b3036d065e25f90cf0299009e15682af004d05d621c81aa823309fc184896d132a0c044c140ad815a374c27a8dd0815b046405680bb1a69046608c853f1baa065c0134119874a02b469a840701661d6450981cb0112080a056cd9f02a637540568dd7029637340ba815d1b6102b608c80ad02ba072a08cc0fb023217f41d8411981f6171c02482110b0e07d413d40ad80b20fb46cf81531baa14b453e8d3506b2373c02c840d015a04620cbc5611ba2188c03d82cd0c46375412a911a823b147c0d681b5023a065c11a835c826f001c10084af05ba04da100c0070bfa099a0ffd0910efd02de0ff80b700a107fe132895b0886298a0d1c1a3200907e68aa917a83e33aac7a641ef843a38920f4c24702e5079e13e82ca83c7001c10741e1888610f404a4043a322010a0edc34f12b1072607b89fa81cf001c55040a38482028c58740e381c611f205cc0b90dbe039a06fc0b30589007e06f801e837f03dc80d40b9800e02e2099d08b0abe04ca01ac1af006a3f1c28f841a833b067410c821f1d8d067673f821d1c4504ce0ce81328137067404d4197833a065a0ddc19d2361062e0ce818a8173067405c4055833a01520b6c19d02d905ce0ce81728007067400141b7833a0bf20d9c19d039106060ce82e082c3067413a412b833a06fa073c19d0365034609580e701a104ae22180d0812f00cc50940878256060202ec19d00aa))) (q (q (ReplayFast.packedGroup 6 0x29ac048805500ce00845c5402f975600145b6801106ca0dbc5aa8b1b02b2476c07a802e804300645d18bab09962db40e9801114d60f7c07390590796344a008c017076226840e880211756131c00c8ba307da139c535801116da02441ef80e700d24164019858d0a5e10d40c687f307a500460108bab13420fb42738a6b00322e8c0a781d10e46131c12c8aed00220e0c045804520ae47bc01e808d03fe06540be852f0c0e030423d9003044e114201ec019174629ac0a7802117561c8c263837306d62c6c5aa80dd168600f44ff81050ea63f6c3ba8072807b29ac5d5836b16aa0dcc58d80dd168600645d181dd007a0cb407c8ba904ae04445ce404583a2202409080aa802300845d589a109ce29ac054806b00d210d44cd80191746053c0e88aed070600441c0804f0ea61df43ba880d20ae47bc1e5844700e627fc02e8045092501ce00c8ba3231612640398b9d02122c6a027c4e714d600845d589a103a210d4034806b01522bb4008838101fe013c0838105231604a40938b9d1686290c19484670159013e2738a6b00422eac4d081d1086a01a403580a915da00441c089ff009e01760588bd8809f27fc4cd84631a3201161da804480230e0c00c8ba309ce29ac0a783ed00422eac39184c7125224b440888130f46200c3a9884720ae47bc06084470022043c081810d173a27fc5a18d1918aa40aa008c04f002234443fa884d07a6175412640218042139489a4055838a40d4073837107f2416200cc021014e006489a403d83ea0f7a010c0171341006e1d88017802e3ffc07880b5007a03ec0a580c5035a008402a870f044a006c9008827000100f607880fb002e11a429f802104c202640ae923f0296106c02e92930c7618fc040803c813b101c0b4407d814607ec0ea80f7000e01f2041c0d5059100d606a80070139005615f8017003e00540c9898c803f005415f8aa305ee099408b85e10172034200dc5eb1489005655182f7057e005c00380ef0106006c85b843d0bbe2e3400f801502ae0284244929114fe0f641d18310803f005c0678017015e42da00dc2bf002e020c551827705ee0c6c101801f0036469c15d82148037035400d8a7f20ca1544164401b80362ab42ef90bb084a06bc01c84bb056e09ac56680e51441006e06a811703da3fac01a82c914fe006a041c0830636016a077c9650636268a03ec07d0289038607080ed829605e485d8017133503860a9825508ea0402064c0cf063d02c6064805901c202c40a992888163005c070899b0762100c05840e182a611bc8ca40c982a604f2061c0c301f902065f78a2f0101004e00980468033136400c40b9802e498a059c46f082502060cf89da80df30c402c839a80db0b940de405980b203c42e384050296266c21080a10089007e076801e801b003492d80e8801b1ccc0069225244e199405c869a801b001c037800c80970334248404181660454232400b817a106a001c00312d6110c56440038082000c512804b00162b841b890808017012c0018a25071a005c040903f099a2b740368411001501b635a806d0d41002e025838d002e002c0794081944a0db454f800b8976002a036c003144a06e41c68017098e1cc402580c9207e038417b84112332488c1b88a9f19a619a413c825b15c2047c57340038006002e0778ace8007051c57081d70102139c001836520622ac2001c00303722b24253800a809706e425280038006032a005d03f0996012c2048adc800706e4036800b0002126456c866721ce000a036c38d0372005c17b830f23322a7c3348e330007000c570404184c22aea001c38d024a2b242518001061e466454f804115620d9481f84cb00062b7200ec71f038201b4252801c80170e3400b800a823b00e487c40b7816e3a0c0a980471f5a00c427040b782a602dc1c880170237016c9438202816f02dc12a80ca8213199c325873b065e1a6a079c33b000103be0ba83ed01db099402540e7a0ba201482b40d98e7208f417991168187060c0bf80f7035502fe131801707ce0ec205bd0cb03620002039c37300e502be2ef81e2811f14c47fe407f84c2465a038c3c30321018639b806080af0f1c0b14051833a236201cc11700e100d613c82ec805707c406c821f03dd007e0ef817505550066003899b07460f5c0af81090855000e00184c700420f5c06181a9213a179c22a83748007023c00c8265002e000c01586b50072007c02884d504c247f402b830f0606466c589807f0069015e00c8265098e023c01580390006014426a826123fa2e2c00f808709f613d40e187d5100202bc5ac8651251e0e9c02b80db08ee111c22a8481170d015e047801909ea000c01c801f04ca014426a826123fa2e2c0e187d50ee241c402b8b87213600d2057d2731625025609a8e428073006413280ef000610e405b8019002e09942208a090056023c01c8b4706062a0c00c826508721104047802b000602dc01c8b47002e28243b88307009500e621c84410d6a099401c909b177500e621c801704ca11045048039093602bc5e2807f96b207ca015c003003209940158441087247aa015c00300320994028802b07c9000e00c8007010e026404784c702b603b41f08003251e1c240f580948007023c04384c70032026407683e102b606ec00186b51f7607ac243851d0129000e04384c7011e) (ReplayFast.packedGroup 6 0x1114008401b8886110400d4003800603b201ac00300b9004600180108067000c02740318006073a017c00300c500ae00180a0804b000c02440238006069a010c00300d5007e0018068803b000c022401b800600f200bc0030065003e32680dd0e6e184404e400d8d9e0012004ca4d0e6e0c9c0c040078006052400680470eb2025c2c3802d0036000c8c484e50c9a18ec06b809d0e6e073a001c15304c600240018001000e007c2218090801300240149069000602a412e803904f2057404183488007028c003800f04c60ce406480090006054c17380ad0009000e001800901aa08fc051801702a60af406d929f06b606bc00e914b016500762ef814b0849005e0db80a30006035412e801d082608fc1188263000e003c19c914b02ca005a00ec0090006035411f82310466098c0518007001e0ce420180f907460b2c0f3806701a605c400bc0a50135003e19a80098052054c041815d0012028c08b82f5001e237402180e6801f098c067809900090026003824304c600dc000400782a602d42ed85dd02a6022c07240038052098c067800302a6020c06d8239003a008400280810a7e026431f80f0800706dc0148263015e033c00380bd0042010404380c101aa054c002840f06e2000c049856d02d5001e0a980d880071b4c36880b6800301440018009001600042038079008d0006004800b081e101c0a586750002054c06d808300fa00840148007001e005c86984c5017211ac0d140179e92015c796400f8002081479c8f3708d20f1c25f83128017028c00d40098016028c33a80090052002c201814b02a6020c08a807d0002057400980c1096e017c01a83a3036e434c02083dd0d9a003c01584750345002e00480290296054c0a481a7017642ec212923b0036100c1d183d7056a016c005805f20ce0ba2004c14b0012005c0a4846f0826006a00bc1490166028a004c00102a6013404f810b0112081420b86bd0ffe03a2001c00100a2054c0a480090296000c00b802f1c763ce479482831ada14c41e385470ade20ac41487911ff204fc002928b0da63cf42378f36802f005c0db8153010603ca00bc1a7029642ec0a9806b005202fc0ee925901c2032c037840307ae0f6c103806d00be051401888590239000e0a5800301de101c06f807d002e031485d81d900d5000e0a580090002054c0a4802f1c763ce47948531078e151c2b788291ff2008c00180ab068633ec11c8ed51ffa0fec05380b11e6d008e00081531e720f1c2988149005e3ca42a3856f10523fe40418d05225208e4039808f1da900260008153029216341f88023012a3904294814b078e0f2c0f28e390a8e01c42b787ef104a0f4c3ef8009101d008e02980250a62054c002807519f6066c35e802306f24a2c15681b501d101d60a4815300a600140a583cb00ea020c68280f3a25202f203ac1bf079601d40fa81dd1fe24a6485e407587e20f2c035823f217608b403a8413016242f2029c0250296000402980570436057474f40538472052c1f881531e5e3b6c1e0805302ba3a9a012c3f10002054c07980251e9a07dc002402582a600040798531004a33e42378f490da60012012c531106e1e4401240f38be60f1c0c2917a81d3054c7a681f902963cca055cea11c76086c79c405182a605240ae80510181009614980250369003632180ab026e0032055c0590c86462407486b30d6202ac00d40f181aa08a2077c3170101039e06a816e81cb035488b404d8b4a013206ec1492039036e06a834481a30f9c067801a8193139c06440cf8192139c05140c981ee41e405140b582924a22024c441009102260c3832504190126221804880bb064c02e404f8112013a04ec0d70169005e00b809c8127005c0ed4041802e024a003c0070081012e00b804a8017001c00540c1802e046a05ec017216d02ee00380bc8173005c0cb40b5800e04ca057c01701a102b600b818e8157001c08940a9802e033a052c0170149029e00b84288143005c1c74099802e0bba02dc01700b5024600b8118801f001c007408d800e0b52045c0070c8d020600b814c80e7005c861406f802e1622036c0071f7901ae00b826880d3005c4c44067800e149202ec0171319015600b89a4809f005c4c94049802e2572022c017138100f600b89c28067005c4de402f9e7217cc79d4029802e0122010c02901760082014c0d505b1008606a80d702a6048a00ec0970eb212da00cc261064e0322008c02100322c6c00880eb006500460178a6b0042004402c832f065a0c8492b8ba913fe2d0c00e8baa8033008400c81dd0065006601e80210052096400c802f249229ac008806f17560dcc01981f500062ea42c383151e460e6403684b2807b00a40178a6b038e0064924802100222e8c01e8bab06e600cc0fa8ba906aa3b9201ecb5b00dd00ce7ff802080530064017924914d600840088ba316aa0d9c001803304d609b45a182df17520c546668f2300520c9c4ff40338042004400c802f249229ac5aa836704c2268412c8aed01160dfc1458ba3029e071c3a18ef70f9221a43cc8779034243bc60d8b7b01fe2e2c06d89ff03ba07d40198ba91756402c8ec8737211a3f743848180806700840a28333064e0542017c021017e3ffa010c021028e005c1d88b6d14d6008425d8b1b06da0012010cb6d00322e8c5d584cb005e)) (q (ReplayFast.packedGroup 4 0xe440a08017000e0c9c006800904b243e40a5846f001d00361c8800700fe050400b8037001a006400d803a801b005c006801b805e0dcc0024009851601dc004824a800f005c145801b000e00fc00240078042001c042401b818e0012006c0131cfe003474040178056033400b40138182005c12c8029002e077406280a90026054c0fa800b000a052400d823f017e0074075801103ea007c196856901c500760a4873700c211bc03240178296005a00dc029003a008c0a981f500160044012832d004e086c2f9801a804f00a40a980bf003d009601480eb0047284c0168759004200c42f58022803b0bdc0a98a130eb200b400282a1005600740108031007217a400a808d044900560058014803b0124014401b8056007400080590eb249140a0801a803b000455380590056491445382ad018636da00dc2ad1b6d005e01e8020801700a401a801d0036008401980c10636128480b844308820094011800b099a409400b401f800a0cb4025802b0076006401383a08037013c0158049006a007400280250dea0d9c22084430016006c021801e809f0cb4075404d81f200aa024c2f701d500d60688028806700d42208032808f192c015401d8882110c00e404580f60b3401540438d6e4232020c007056100f685d8022807308bc2f2403780aa) (ReplayFast.packedGroup 2 0xa400381f50066000c0048005000100260268003008a011c003c00301d6002c008800302a6052400a80090be6001a001c05902a6000a004c0131c81001e0098e42800b0c34060400387220014001800a800b0e4400380bf0722001c00b8033000a0dbc0208036800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25220 : (runProg 6 (evenMask 217) (s25220,get4 s25220 0) p25220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h68 h82 h84 h86 h88 h94 h98 h100 h104 h106 h108 h112
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s25220 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,(R Z5019 u100 100),Z922,Z922⟩,⟨Z1944,(R Z6082 u108 108),Z1944,Z1944⟩,⟨(R u88 Z2903 88),(R Z7164 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z288,(R Z3982 u84 84),Z288,Z288⟩,⟨Z1282,Z5171,Z1282,Z1282⟩,⟨(R Z2211 u47 47),(R Z6276 u108 108),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3091,(R Z7291 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z513 15),Z4466,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1399,Z5529,Z1399,Z1399⟩,⟨(R u49 Z2509 49),Z6626,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),Z7599,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z706,Z4830,Z706,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5751,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2695 u84 84),(R (R Z6987 u94 94) u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3463,Z7786,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z995 u4 4) u24 24),(R (R Z5063 u84 84) u100 100),(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨(R Z2025 u104 104),(R Z6128 u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2961,(R Z7184 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z344 79),Z4086,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1299,(R Z5236 u84 84),Z1299,Z1299⟩,⟨(R u48 Z2259 48),Z6428,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3123 u108 108),Z7335,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4551,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1421,Z5554,Z1421,Z1421⟩,⟨(R u113 Z2536 113),Z6690,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3266 63),(R (R Z7638 u94 94) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4865 u100 100),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5778 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z7042 u82 82) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3525,(R Z7846 u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u84 84),Z3832,(R (R u68 (R Z188 u66 66) 68) u84 84),(R (R u68 (R Z188 u66 66) 68) u84 84)⟩,⟨Z1129,Z5112,Z1129,Z1129⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z6176 u82 82),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z3002,(R Z7235 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z421 1),Z4178,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1330,(R (R Z5268 u84 84) u100 100),Z1330,Z1330⟩,⟨Z2343,Z6492,Z2343,Z2343⟩,⟨(R u127 Z3166 127),Z7392,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u68 Z605 68),Z4646,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1454,(R Z5609 u100 100),Z1454,Z1454⟩,⟨Z2594,Z6900,Z2594,Z2594⟩,⟨Z3317,(R Z7678 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z759 15),Z4901,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1823 40),Z5808,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2791,Z7098,Z2791,Z2791⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3878,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5147,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2135 u97 97),(R Z6228 u82 82),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3037 63),(R Z7266 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z471,Z4358,Z471,Z471⟩,⟨Z1364,(R Z5311 u84 84),Z1364,Z1364⟩,⟨Z2383,Z6572,Z2383,Z2383⟩,⟨Z3211,(R Z7441 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z658 79),(R Z4771 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1501,Z5697,Z1501,Z1501⟩,⟨Z2647,(R Z6935 u94 94),Z2647,Z2647⟩,⟨Z3395,(R (R Z7718 u94 94) u108 108),Z3395,Z3395⟩⟩,⟨⟨Z811,Z4974,Z811,Z811⟩,⟨Z1912,Z5868,Z1912,Z1912⟩,⟨(R u127 Z2841 127),(R (R Z7123 u94 94) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3738,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z935,Z5026,Z935,Z935⟩,⟨Z1958,Z6090,Z1958,Z1958⟩,⟨(R u49 Z2921 49),Z7168,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z300,Z4002,Z300,Z300⟩,⟨Z1287,Z5184,Z1287,Z1287⟩,⟨Z2235,Z6284,Z2235,Z2235⟩,⟨Z3099,Z7299,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z524 15),Z4494,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1403,Z5534,Z1403,Z1403⟩,⟨(R u49 Z2515 49),Z6660,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z7611,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z719,Z4846,Z719,Z719⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5756 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2699 u84 84) u100 100),Z7007,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3489,(R Z7803 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3795,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1046 u22 22),(R Z5072 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 Z2033 40),Z6146,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2983,(R Z7215 u82 82),Z2983,Z2983⟩⟩,⟨⟨(R u40 Z357 40),(R Z4122 u84 84),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1303,(R Z5246 u84 84),Z1303,Z1303⟩,⟨Z2295,Z6440,Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z7341,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z575,(R Z4577 u100 100),Z575,Z575⟩,⟨Z1427,Z5563,Z1427,Z1427⟩,⟨(R u49 Z2542 49),Z6702,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7652,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4870,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1770,(R Z5786 u100 100),Z1770,Z1770⟩,⟨Z2774,(R (R Z7048 u82 82) u108 108),Z2774,Z2774⟩,⟨Z3542,Z7850,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u84 84) u100 100),Z3848,(R (R (R u68 (R Z193 u66 66) 68) u84 84) u100 100),(R (R (R u68 (R Z193 u66 66) 68) u84 84) u100 100)⟩,⟨(R Z1150 u24 24),Z5118,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2095,(R (R Z6190 u82 82) u94 94),Z2095,Z2095⟩,⟨Z3006,(R (R Z7240 u82 82) u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z437 65),(R Z4206 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1338 u82 82),(R (R Z5274 u84 84) u100 100),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u48 Z2350 48),(R Z6510 u94 94),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3190,Z7396,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z619 15),Z4706,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1465,Z5629,Z1465,Z1465⟩,⟨(R u49 Z2598 49),(R Z6911 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3322,Z7682,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z763 15),Z4916,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1842 u4 4) u34 34),Z5825,(R (R Z1842 u4 4) u34 34),(R (R Z1842 u4 4) u34 34)⟩,⟨Z2796,Z7106,Z2796,Z2796⟩,Z3595⟩⟩,⟨⟨⟨Z249,Z3883,Z249,Z249⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5152 u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6242,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u127 Z3051 127),(R (R Z7278 u82 82) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4378,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1371,Z5463,Z1371,Z1371⟩,⟨(R u106 Z2393 106),Z6592,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3224,(R Z7573 u108 108),Z3224,Z3224⟩⟩,⟨⟨Z671,(R Z4776 u84 84),Z671,Z671⟩,⟨Z1507,(R Z5711 u100 100),Z1507,Z1507⟩,⟨Z2665,(R Z6971 u94 94),Z2665,Z2665⟩,⟨Z3415,(R (R Z7723 u94 94) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4981 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u97 97),(R Z6034 u82 82),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u127 Z2850 127),(R Z7127 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z965 u84 84),Z5044,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u98 Z1969 98),Z6100,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u113 Z2943 113),(R Z7173 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4026,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1291,Z5191,Z1291,Z1291⟩,⟨(R Z2240 u108 108),Z6292,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3110,(R Z7321 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z531 15),(R Z4514 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1407,Z5541,Z1407,Z1407⟩,⟨(R u113 Z2525 113),(R Z6674 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),(R Z7623 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4851,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1628 u24 24),(R Z5762 u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2719 49),(R Z7027 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,(R Z7810 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3813,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1057 86),Z5093,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 Z2037 40),Z6156,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z2990 u42 42),(R (R Z7222 u82 82) u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u68 Z390 68),Z4142,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1307,(R Z5255 u84 84),Z1307,Z1307⟩,⟨(R Z2318 u47 47),Z6460,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3151 127),(R Z7349 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z589 u4 4),(R Z4586 u100 100),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1436,Z5587,Z1436,Z1436⟩,⟨(R u49 Z2548 49),Z6712,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7658,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4875,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1788,Z5791,Z1788,Z1788⟩,⟨(R Z2778 u22 22),Z7056,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3860,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1156 88),Z5129,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2107 u42 42),(R Z6210 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3010 106),(R (R Z7246 u82 82) u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4242 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R Z5283 u84 84),Z1343,Z1343⟩,⟨Z2358,(R Z6518 u94 94),Z2358,Z2358⟩,⟨Z3196,(R Z7423 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z630 15),Z4742,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1471,Z5662,Z1471,Z1471⟩,⟨(R u113 Z2623 113),Z6919,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3326,(R (R Z7700 u94 94) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4926 u84 84),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1893,Z5831,Z1893,Z1893⟩,⟨Z2800,(R Z7113 u108 108),Z2800,Z2800⟩,Z3614⟩⟩,⟨⟨⟨Z269,Z3895,Z269,Z269⟩,⟨Z1247,Z5157,Z1247,Z1247⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z6250 u94 94),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u127 Z3062 127),(R (R Z7283 u82 82) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4418,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1390,Z5510,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6606,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3228 u94 94),(R Z7579 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z691,Z4805,Z691,Z691⟩,⟨Z1516,(R Z5716 u100 100),Z1516,Z1516⟩,⟨Z2669,(R Z6977 u108 108),Z2669,Z2669⟩,⟨Z3434,(R Z7727 u94 94),Z3434,Z3434⟩⟩,⟨⟨Z878,(R Z5002 u100 100),Z878,Z878⟩,⟨(R u40 Z1927 40),Z6052,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2860,Z7144,Z2860,Z2860⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z972,(R Z5059 u84 84),Z972,Z972⟩,⟨Z1989,Z6108,Z1989,Z1989⟩,⟨(R u113 Z2953 113),(R Z7179 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4046,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1295,(R Z5224 u84 84),Z1295,Z1295⟩,⟨(R u48 Z2249 48),Z6336,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3119,Z7330,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z545 79),Z4534,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1411,(R Z5546 u100 100),Z1411,Z1411⟩,⟨(R u113 Z2530 113),(R Z6682 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3262 127),Z7628,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4859 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u88 Z1650 88),(R Z5767 u100 100),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2738 113),Z7035,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,(R Z7834 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5105 u100 100),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z6168,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z2995,(R Z7229 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z408 1),Z4154,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1314,(R Z5260 u84 84),Z1314,Z1314⟩,⟨Z2330,(R Z6476 u108 108),Z2330,Z2330⟩,⟨(R u127 Z3162 127),(R Z7365 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z594,Z4610,Z594,Z594⟩,⟨(R Z1445 u84 84),Z5605,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 (R u98 Z2570 98) 113),Z6892,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨(R u127 Z3295 127),Z7664,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4881,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1813 u97 97) u100 100),Z5802,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2787,Z7067,Z2787,Z2787⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5139,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2113 106),(R Z6218 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3024 63),(R (R Z7260 u82 82) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,Z4326,Z455,Z455⟩,⟨Z1356,(R Z5300 u84 84),Z1356,Z1356⟩,⟨(R u106 Z2379 106),(R Z6526 u94 94),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3200,(R Z7429 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),(R Z4758 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1495 u94 94),Z5677,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2634 113),Z6926,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3376,(R Z7704 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z787 79),(R Z4935 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1900,Z5860,Z1900,Z1900⟩,⟨(R u63 Z2826 63),Z7117,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3618⟩⟩,⟨⟨⟨Z277,Z3931,Z277,Z277⟩,⟨Z1262,Z5163,Z1262,Z1262⟩,⟨Z2191,Z6264,Z2191,Z2191⟩,⟨Z3085,(R Z7287 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u106 Z501 106),Z4434,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1395,Z5520,Z1395,Z1395⟩,⟨(R u48 Z2467 48),Z6616,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u63 Z3241 63),(R Z7585 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z695,Z4824,Z695,Z695⟩,⟨(R Z1526 u22 22),Z5724,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2673,Z6981,Z2673,Z2673⟩,⟨Z3456,(R Z7731 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R Z887 u22 22),(R Z5013 u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1934,Z6070,Z1934,Z1934⟩,⟨(R u88 Z2889 88),Z7151,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z923,(R Z5020 u100 100),Z923,Z923⟩,⟨(R u98 Z1955 98),(R Z6084 u108 108),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2906 u104 104),(R Z7165 u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u86 Z289 86),Z3990,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1283,Z5178,Z1283,Z1283⟩,⟨(R Z2214 u47 47),Z6278,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3093,(R Z7292 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z517 15),Z4470,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1400,Z5531,Z1400,Z1400⟩,⟨(R u49 Z2510 49),Z6628,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),Z7604,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z708,Z4836,Z708,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5752,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6988 u94 94),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3465,(R Z7788 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z996 u4 4) u24 24),(R Z5064 u84 84),(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨(R Z2027 u104 104),Z6136,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,(R Z7186 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),Z4098,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1300,(R (R Z5237 u84 84) u100 100),Z1300,Z1300⟩,⟨(R u48 Z2260 48),(R Z6430 u108 108),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3124,(R Z7338 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z557 79),(R Z4554 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1423,Z5556,Z1423,Z1423⟩,⟨(R u113 Z2538 113),Z6692,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7639 u94 94),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4866 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z5780 u100 100),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨Z2750,(R Z7044 u82 82),Z2750,Z2750⟩,⟨Z3536,(R Z7847 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u100 100),Z3842,(R (R u68 (R Z189 u66 66) 68) u100 100),(R (R u68 (R Z189 u66 66) 68) u100 100)⟩,⟨Z1141,Z5114,Z1141,Z1141⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z6184 u82 82),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u106 Z3003 106),(R Z7236 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4182,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5269 u84 84) u100 100),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2344,(R Z6498 u94 94),Z2344,Z2344⟩,⟨Z3175,Z7393,Z3175,Z3175⟩⟩,⟨⟨(R u68 Z608 68),Z4682,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1455,(R Z5614 u100 100),Z1455,Z1455⟩,⟨(R u49 Z2595 49),(R Z6901 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3318,(R Z7679 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),Z4902,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1824 40),Z5810,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2793,Z7099,Z2793,Z2793⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5148 u100 100),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 (R u98 Z2167 98) 106),(R Z6230 u82 82),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨(R u127 Z3045 127),(R (R Z7267 u82 82) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z476,Z4366,Z476,Z476⟩,⟨Z1366,(R Z5312 u84 84),Z1366,Z1366⟩,⟨Z2384,Z6580,Z2384,Z2384⟩,⟨Z3214,(R Z7443 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z659 79),(R Z4773 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,Z5706,Z1503,Z1503⟩,⟨Z2654,(R Z6960 u94 94),Z2654,Z2654⟩,⟨Z3397,(R Z7719 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4977,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1918 u97 97),Z5872,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u127 Z2846 127),(R Z7124 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z940,Z5027,Z940,Z940⟩,⟨Z1959,Z6092,Z1959,Z1959⟩,⟨(R u49 Z2929 49),Z7169,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4006,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1288,Z5185,Z1288,Z1288⟩,⟨(R Z2236 u108 108),Z6286,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3101,Z7303,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z525 15),Z4502,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1404,Z5536,Z1404,Z1404⟩,⟨(R u49 Z2518 49),Z6664,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),(R Z7618 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4848,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5758 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R Z7011 u108 108),Z2700,Z2700⟩,⟨Z3491,Z7806,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1048 u22 22),Z5088,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 Z2034 40),Z6148,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z2986 u42 42),(R (R Z7216 u82 82) u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4130,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1304,(R Z5247 u84 84),Z1304,Z1304⟩,⟨Z2300,Z6444,Z2300,Z2300⟩,⟨(R u63 Z3128 63),Z7342,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z581,(R Z4578 u100 100),Z581,Z581⟩,⟨Z1430,Z5565,Z1430,Z1430⟩,⟨(R u49 Z2543 49),Z6704,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),(R Z7655 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4871,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1782,(R Z5787 u100 100),Z1782,Z1782⟩,⟨(R Z2775 u22 22),(R Z7050 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3543,Z7851,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z194,Z3849,Z194,Z194⟩,⟨(R Z1151 u24 24),Z5125,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2096,(R (R Z6192 u82 82) u94 94),Z2096,Z2096⟩,⟨(R u106 Z3007 106),(R (R (R Z7243 u82 82) u94 94) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4210 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5275 u84 84) u100 100),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u48 Z2351 48),(R Z6512 u94 94),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3192,Z7397,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z620 15),Z4722,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1467,(R Z5653 u100 100),Z1467,Z1467⟩,⟨(R u49 Z2610 49),(R (R Z6912 u82 82) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3323,Z7685,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z764 15),Z4920,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,⟨(R u86 Z2797 86),(R Z7107 u94 94),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3596⟩⟩,⟨⟨⟨Z258,Z3884,Z258,Z258⟩,⟨Z1235,(R Z5154 u100 100),Z1235,Z1235⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6244,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u127 Z3056 127),(R Z7279 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4386,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1375,(R Z5465 u100 100),Z1375,Z1375⟩,⟨Z2394,Z6594,Z2394,Z2394⟩,⟨(R Z3225 u94 94),Z7574,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z688,(R Z4781 u84 84),Z688,Z688⟩,⟨Z1510,(R Z5712 u100 100),Z1510,Z1510⟩,⟨Z2666,Z6973,Z2666,Z2666⟩,⟨Z3417,(R (R Z7724 u94 94) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4989,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1923 u97 97),(R Z6036 u82 82),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2852 127),Z7137,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),Z5045,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1974 u104 104),(R Z6102 u82 82),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2946 113),(R Z7175 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4030,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1292,Z5192,Z1292,Z1292⟩,⟨Z2241,Z6316,Z2241,Z2241⟩,⟨Z3112,Z7324,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z539 79),Z4518,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1408,(R Z5542 u100 100),Z1408,Z1408⟩,⟨(R u113 Z2526 113),(R Z6676 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),(R Z7624 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4856,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1629,(R Z5763 u100 100),Z1629,Z1629⟩,⟨(R u113 Z2727 113),(R Z7028 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,(R Z7811 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3814,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1058 86),Z5102,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6160,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R Z2991 u42 42),(R Z7224 u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z4146,(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1308,(R Z5257 u84 84),Z1308,Z1308⟩,⟨(R Z2319 u47 47),Z6464,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3152 127),(R Z7350 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z590 u4 4),Z4590,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1439,Z5589,Z1439,Z1439⟩,⟨(R u49 Z2550 49),Z6885,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3291 127),Z7659,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4877,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1789,Z5793,Z1789,Z1789⟩,⟨(R Z2779 u22 22),(R Z7057 u94 94),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3861,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),Z5135,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2108 u42 42),(R Z6212 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3011 106),(R (R Z7247 u82 82) u94 94),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4246 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1344,(R Z5286 u84 84),Z1344,Z1344⟩,⟨(R u48 Z2362 48),(R Z6520 u94 94),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3197,Z7425,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),Z4754,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,(R Z5663 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2624 113),Z6920,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3327,(R Z7701 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z4927 u84 84) u100 100),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1894,Z5835,Z1894,Z1894⟩,⟨(R u63 Z2815 63),Z7114,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3615⟩⟩,⟨⟨⟨(R Z270 u22 22),Z3903,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1248,Z5159,Z1248,Z1248⟩,⟨(R u106 Z2181 106),(R Z6252 u94 94),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3063 127),(R (R Z7284 u82 82) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4419,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1392,Z5513,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6608,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3229 u94 94),(R Z7582 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z692,Z4815,Z692,Z692⟩,⟨Z1519,Z5720,Z1519,Z1519⟩,⟨Z2670,Z6978,Z2670,Z2670⟩,⟨Z3437,(R Z7728 u94 94),Z3437,Z3437⟩⟩,⟨⟨Z879,Z5009,Z879,Z879⟩,⟨(R u40 Z1928 40),Z6056,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u40 Z2871 40),Z7146,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z974,(R Z5060 u84 84),Z974,Z974⟩,⟨Z1990,Z6112,Z1990,Z1990⟩,⟨(R u113 Z2955 113),(R Z7180 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4050,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1296,(R (R Z5225 u84 84) u100 100),Z1296,Z1296⟩,⟨Z2250,Z6340,Z2250,Z2250⟩,⟨(R Z3120 u108 108),Z7331,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4542,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1412,(R Z5548 u100 100),Z1412,Z1412⟩,⟨(R u113 Z2531 113),(R Z6684 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),Z7629,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4860 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1655 u94 94),(R Z5774 u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2739 113),(R Z7037 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3521,(R Z7835 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5106,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z6170 u82 82),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u106 Z2997 106),(R Z7230 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z411 1),Z4158,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1317,(R Z5265 u84 84),Z1317,Z1317⟩,⟨Z2340,Z6480,Z2340,Z2340⟩,⟨(R u127 Z3163 127),Z7373,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u68 Z599 68),Z4614,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R Z1446 u84 84),Z5606,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2572 113),Z6893,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3297 127),Z7665,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4882,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z5804,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u86 Z2788 86),(R Z7071 u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5143,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2115 106),(R Z6220 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3025 63),(R Z7261 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R Z4330 u100 100),Z459,Z459⟩,⟨Z1357,(R Z5301 u84 84),Z1357,Z1357⟩,⟨(R u106 Z2380 106),(R Z6528 u94 94),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3201,Z7431,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),Z4759,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1496 u94 94),Z5678,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2635 113),Z6928,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3378,(R (R Z7707 u94 94) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z789 79),Z4966,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1901,Z5862,Z1901,Z1901⟩,⟨(R u127 Z2834 127),(R Z7119 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u86 Z281 86),Z3939,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1265,Z5164,Z1265,Z1265⟩,⟨Z2193,Z6270,Z2193,Z2193⟩,⟨Z3086,(R Z7288 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u106 Z504 106),Z4450,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1396,Z5521,Z1396,Z1396⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6620,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7586 u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z696,Z4825,Z696,Z696⟩,⟨Z1553,Z5729,Z1553,Z1553⟩,⟨Z2678,(R Z6983 u94 94),Z2678,Z2678⟩,⟨Z3458,Z7774,Z3458,Z3458⟩⟩,⟨⟨Z888,(R Z5015 u100 100),Z888,Z888⟩,⟨(R u40 Z1938 40),Z6072,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u88 Z2892 88),Z7161,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,Z5023,Z924,Z924⟩,⟨(R u98 Z1956 98),Z6086,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2912,(R Z7166 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u86 Z293 86),Z3994,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1285,Z5181,Z1285,Z1285⟩,⟨Z2229,Z6280,Z2229,Z2229⟩,⟨Z3094,Z7294,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z518 15),Z4478,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1401,(R Z5532 u100 100),Z1401,Z1401⟩,⟨(R u49 Z2511 49),(R Z6654 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),Z7606,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z712,Z4838,Z712,Z712⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5753 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6989 u94 94),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3467,(R Z7789 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1037,(R Z5070 u84 84),Z1037,Z1037⟩,⟨(R Z2028 u104 104),Z6138,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2972,(R Z7187 u82 82),Z2972,Z2972⟩⟩,⟨⟨Z349,Z4110,Z349,Z349⟩,⟨Z1301,(R Z5244 u84 84),Z1301,Z1301⟩,⟨(R u48 Z2261 48),(R Z6432 u108 108),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 Z3125 63),Z7339,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z565,(R Z4566 u100 100),Z565,Z565⟩,⟨Z1424,Z5558,Z1424,Z1424⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6696,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u63 Z3268 63),(R Z7640 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4867 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),(R Z5781 u100 100),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100)⟩,⟨Z2753,(R Z7045 u82 82),Z2753,Z2753⟩,⟨Z3539,(R Z7848 u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u84 84) u100 100),Z3845,(R (R (R u68 (R Z190 u66 66) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u66 66) 68) u84 84) u100 100)⟩,⟨Z1142,Z5115,Z1142,Z1142⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z6186 u82 82),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z3004,(R Z7237 u82 82),Z3004,Z3004⟩⟩,⟨⟨Z429,Z4186,Z429,Z429⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5271 u84 84) u100 100),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2345,(R Z6500 u94 94),Z2345,Z2345⟩,⟨Z3177,Z7394,Z3177,Z3177⟩⟩,⟨⟨(R Z614 u108 108),Z4686,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1456,(R Z5615 u100 100),Z1456,Z1456⟩,⟨(R u49 Z2596 49),(R (R Z6906 u82 82) u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3320,(R Z7680 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z761 15),Z4908,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1826,Z5814,Z1826,Z1826⟩,⟨(R u86 Z2794 86),(R Z7102 u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3591⟩⟩,⟨⟨⟨Z244,Z3880,Z244,Z244⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5149 u100 100),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2168 106),(R Z6232 u82 82),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3049 127),(R Z7268 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4370,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1369,Z5430,Z1369,Z1369⟩,⟨(R u106 Z2391 106),(R Z6584 u108 108),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3217,(R Z7567 u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4774 u84 84) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,(R Z5708 u100 100),Z1504,Z1504⟩,⟨Z2660,Z6962,Z2660,Z2660⟩,⟨Z3405,(R Z7720 u94 94),Z3405,Z3405⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4978,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1919 u97 97),Z5890,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u127 Z2847 127),(R Z7125 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3741,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z941,Z5028,Z941,Z941⟩,⟨(R u98 Z1967 98),Z6096,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u49 Z2932 49),Z7171,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z314 15),Z4014,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1289,Z5186,Z1289,Z1289⟩,⟨(R Z2237 u108 108),Z6288,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3106,Z7305,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z529 15),Z4506,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1405,Z5539,Z1405,Z1405⟩,⟨(R u49 Z2522 49),Z6668,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3256 127),Z7621,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4849 u100 100),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1606,(R Z5759 u100 100),Z1606,Z1606⟩,⟨(R u49 Z2706 49),(R Z7022 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,Z7807,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3810,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1051 86),Z5090,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z6150 u108 108),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z2987,(R Z7218 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u68 Z380 68),Z4134,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1305,(R (R Z5248 u84 84) u100 100),Z1305,Z1305⟩,⟨Z2303,Z6448,Z2303,Z2303⟩,⟨(R u63 Z3137 63),(R Z7345 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z586 u4 4),(R Z4579 u100 100),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1432,Z5578,Z1432,Z1432⟩,⟨(R u49 Z2545 49),Z6706,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7656,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4873,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,(R Z5788 u100 100),Z1783,Z1783⟩,⟨(R Z2776 u22 22),(R Z7052 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3553,Z7852,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3854,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),Z5127,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2099,(R Z6200 u82 82),Z2099,Z2099⟩,⟨(R u106 Z3008 106),(R (R Z7244 u82 82) u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4218 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5276 u84 84) u100 100),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u48 Z2352 48),(R (R Z6514 u94 94) u108 108),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3194,Z7411,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),Z4726,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1469,Z5654,Z1469,Z1469⟩,⟨(R u113 Z2621 113),(R Z6916 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3324,Z7686,Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4923 u84 84),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1873,Z5827,Z1873,Z1873⟩,⟨(R u86 Z2798 86),Z7109,(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3602⟩⟩,⟨⟨⟨Z262,Z3885,Z262,Z262⟩,⟨Z1236,(R Z5155 u100 100),Z1236,Z1236⟩,⟨(R u106 Z2172 106),Z6246,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3057 127),(R Z7281 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4387,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1388,(R Z5470 u100 100),Z1388,Z1388⟩,⟨(R Z2398 u112 112),Z6596,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R Z3226 u94 94),Z7576,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z689,(R Z4782 u84 84),Z689,Z689⟩,⟨Z1512,(R Z5714 u100 100),Z1512,Z1512⟩,⟨Z2667,Z6974,Z2667,Z2667⟩,⟨Z3418,(R (R Z7725 u94 94) u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4991,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1924,Z6038,Z1924,Z1924⟩,⟨Z2855,Z7139,Z2855,Z2855⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),Z5050,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,(R Z6104 u82 82),Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R Z7176 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4038,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1293,(R Z5211 u84 84),Z1293,Z1293⟩,⟨(R u48 Z2247 48),(R Z6330 u108 108),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3115,Z7328,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z543 79),Z4522,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1409,(R Z5543 u100 100),Z1409,Z1409⟩,⟨(R u113 Z2527 113),(R Z6678 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),(R Z7626 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4857,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1630 u24 24),(R Z5765 u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2731 113),(R Z7029 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3510,Z7817,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1069,Z5103,Z1069,Z1069⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6164,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2992,(R Z7226 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z4147,(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1310,(R (R Z5258 u84 84) u100 100),Z1310,Z1310⟩,⟨(R Z2321 u47 47),Z6472,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u127 Z3153 127),(R Z7351 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z591 u4 4),Z4598,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R Z1441 u84 84),(R Z5598 u100 100),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2568 113),Z6889,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3292 127),(R Z7662 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4878,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,Z5794,Z1809,Z1809⟩,⟨Z2781,Z7064,Z2781,Z2781⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3863,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1161 88),Z5137,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2110 106),(R (R Z6214 u82 82) u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3013,(R Z7257 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z450 65),(R Z4250 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1345,(R Z5289 u84 84),Z1345,Z1345⟩,⟨(R u48 Z2363 48),(R Z6522 u94 94),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3198,Z7426,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z645 79),Z4756,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,(R Z5669 u100 100),Z1492,Z1492⟩,⟨(R u113 Z2632 113),(R Z6921 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3372,(R Z7702 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z785 79),(R Z4929 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1896,Z5836,Z1896,Z1896⟩,⟨(R u63 Z2821 63),Z7115,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3616⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z3907 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1259,Z5160,Z1259,Z1259⟩,⟨(R u106 (R u98 Z2182 98) 106),Z6260,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z3071,(R (R Z7285 u82 82) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z497,Z4422,Z497,Z497⟩,⟨Z1393,Z5518,Z1393,Z1393⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6610 u108 108),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u63 Z3237 63),(R (R Z7583 u94 94) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z693,(R Z4816 u100 100),Z693,Z693⟩,⟨(R Z1521 u22 22),Z5722,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2671,Z6979,Z2671,Z2671⟩,⟨Z3451,(R Z7729 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R Z885 u22 22),Z5010,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1932,(R Z6058 u94 94),Z1932,Z1932⟩,⟨(R Z2881 u24 24),(R Z7147 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3767,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,(R Z5061 u84 84),Z979,Z979⟩,⟨Z2016,Z6120,Z2016,Z2016⟩,⟨(R u113 Z2956 113),(R Z7182 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4054 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1297,(R Z5227 u84 84),Z1297,Z1297⟩,⟨Z2251,Z6404,Z2251,Z2251⟩,⟨(R Z3121 u108 108),(R Z7332 u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4546,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1413,(R Z5549 u100 100),Z1413,Z1413⟩,⟨(R u113 Z2533 113),(R Z6686 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,Z7631,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z735 15),(R Z4862 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5776 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),(R Z7040 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3522,Z7842,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5107,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z6172 u82 82),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z2998,(R (R Z7233 u82 82) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z414 1),Z4166,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1318,(R Z5266 u84 84),Z1318,Z1318⟩,⟨Z2341,Z6482,Z2341,Z2341⟩,⟨(R u127 Z3164 127),Z7375,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u68 Z602 68),Z4618,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1447,Z5607,Z1447,Z1447⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6895,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨(R u127 Z3299 127),Z7666,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4895,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5805,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u86 Z2789 86),Z7081,(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5145,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2116 106),(R Z6222 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3031 63),(R Z7263 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z460,Z4334,Z460,Z460⟩,⟨Z1362,(R Z5304 u84 84),Z1362,Z1362⟩,⟨(R u106 Z2381 106),(R Z6530 u94 94),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3203,(R (R Z7439 u94 94) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z656 79),Z4765,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1497 u94 94),Z5679,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2636 113),Z6931,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3380,(R Z7709 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z790 79),Z4968,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1905,Z5866,Z1905,Z1905⟩,⟨(R u127 Z2837 127),(R Z7120 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3620⟩⟩,⟨⟨⟨Z282,Z3974,Z282,Z282⟩,⟨Z1268,Z5167,Z1268,Z1268⟩,⟨Z2197,Z6272,Z2197,Z2197⟩,⟨Z3087,(R Z7289 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R Z506 u66 66),Z4458,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1397,(R Z5522 u100 100),Z1397,Z1397⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6622,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u127 Z3248 127),(R Z7587 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z697,Z4827,Z697,Z697⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5746,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2684,(R Z6984 u94 94),Z2684,Z2684⟩,⟨Z3460,Z7775,Z3460,Z3460⟩⟩,⟨⟨(R Z889 u22 22),(R Z5016 u100 100),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 Z1939 40),Z6078,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u88 Z2898 88),Z7162,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z934,Z5024,Z934,Z934⟩,⟨(R u98 Z1957 98),Z6088,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u49 Z2920 49),Z7167,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z295 u66 66),Z3998,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1286,Z5182,Z1286,Z1286⟩,⟨Z2230,Z6282,Z2230,Z2230⟩,⟨Z3096,(R Z7296 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z519 15),Z4482,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1402,Z5533,Z1402,Z1402⟩,⟨(R u49 Z2514 49),(R Z6656 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),(R Z7607 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4840,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5755 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2698 u84 84) u100 100),Z7003,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3488,Z7796,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨Z1038,(R Z5071 u84 84),Z1038,Z1038⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6140,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z2978,(R (R Z7191 u82 82) u94 94),Z2978,Z2978⟩⟩,⟨⟨Z353,Z4114,Z353,Z353⟩,⟨Z1302,(R Z5245 u84 84),Z1302,Z1302⟩,⟨Z2262,Z6436,Z2262,Z2262⟩,⟨(R u63 Z3126 63),Z7340,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z569,(R Z4570 u100 100),Z569,Z569⟩,⟨Z1426,Z5561,Z1426,Z1426⟩,⟨Z2541,Z6700,Z2541,Z2541⟩,⟨(R u63 Z3269 63),(R Z7642 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4868,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R Z5782 u100 100),Z1765,Z1765⟩,⟨Z2767,(R Z7047 u82 82),Z2767,Z2767⟩,⟨Z3540,Z7849,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u66 66) 68) u84 84) u100 100),Z3847,(R (R (R u68 (R Z191 u66 66) 68) u84 84) u100 100),(R (R (R u68 (R Z191 u66 66) 68) u84 84) u100 100)⟩,⟨Z1145,Z5116,Z1145,Z1145⟩,⟨Z2083,(R Z6188 u82 82),Z2083,Z2083⟩,⟨(R u106 Z3005 106),(R (R Z7239 u82 82) u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4198 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1337 u94 94),(R (R Z5272 u84 84) u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2348,(R Z6502 u94 94),Z2348,Z2348⟩,⟨Z3186,Z7395,Z3186,Z3186⟩⟩,⟨⟨Z618,Z4698,Z618,Z618⟩,⟨Z1464,Z5622,Z1464,Z1464⟩,⟨(R u49 Z2597 49),(R Z6908 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3321,(R Z7681 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4910,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u40 Z1835 40),Z5815,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u86 Z2795 86),Z7104,(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3593⟩⟩,⟨⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u88 Z1228 88),(R Z5151 u100 100),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2169 106),Z6234,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3050 127),(R Z7271 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4374,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1370,Z5443,Z1370,Z1370⟩,⟨(R u106 Z2392 106),Z6588,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3220,Z7569,Z3220,Z3220⟩⟩,⟨⟨Z669,(R Z4775 u84 84),Z669,Z669⟩,⟨Z1506,(R Z5709 u100 100),Z1506,Z1506⟩,⟨Z2664,(R Z6966 u108 108),Z2664,Z2664⟩,⟨Z3412,(R Z7722 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4980,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1920 u97 97),Z6032,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u127 Z2849 127),(R Z7126 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),Z5033,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u98 Z1968 98),Z6098,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2940 113),Z7172,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4018,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1290,Z5190,Z1290,Z1290⟩,⟨(R Z2238 u108 108),Z6290,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3108,Z7306,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z530 15),Z4510,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1406,Z5540,Z1406,Z1406⟩,⟨(R u49 Z2524 49),Z6672,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),Z7622,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4850,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1627 u24 24),(R Z5760 u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2707 49),Z7025,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,(R Z7809 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3811,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1053 86),Z5091,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u40 Z2036 40),(R Z6152 u108 108),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z2989 u42 42),(R Z7221 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z4138,(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1306,(R Z5249 u84 84),Z1306,Z1306⟩,⟨Z2304,(R Z6452 u94 94),Z2304,Z2304⟩,⟨(R u63 Z3140 63),(R (R Z7348 u94 94) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z588,(R Z4582 u100 100),Z588,Z588⟩,⟨Z1433,Z5584,Z1433,Z1433⟩,⟨(R u49 Z2546 49),Z6708,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),Z7657,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4874,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1786,Z5790,Z1786,Z1786⟩,⟨(R Z2777 u22 22),Z7055,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3858,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),(R Z5128 u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2105 u42 42),(R Z6204 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3009,(R (R Z7245 u82 82) u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z446 65),(R Z4234 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R Z5282 u84 84),Z1341,Z1341⟩,⟨Z2356,(R (R Z6516 u94 94) u108 108),Z2356,Z2356⟩,⟨Z3195,(R Z7412 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z622 15),Z4730,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,Z5660,Z1470,Z1470⟩,⟨(R u113 Z2622 113),Z6917,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3325,Z7687,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z766 15),(R Z4924 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1892,Z5830,Z1892,Z1892⟩,⟨(R u86 Z2799 86),Z7110,(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3613⟩⟩,⟨⟨⟨(R Z268 u22 22),Z3886,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1241,(R Z5156 u100 100),Z1241,Z1241⟩,⟨(R u106 (R u98 Z2179 98) 106),Z6248,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u127 Z3061 127),(R Z7282 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z486,Z4410,Z486,Z486⟩,⟨Z1389,Z5509,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6600,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3227 u94 94),Z7577,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z690,(R Z4803 u100 100),Z690,Z690⟩,⟨Z1513,(R Z5715 u100 100),Z1513,Z1513⟩,⟨Z2668,Z6976,Z2668,Z2668⟩,⟨Z3420,(R (R Z7726 u94 94) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5001,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1926 40),Z6040,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2859,Z7143,Z2859,Z2859⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,Z5054,Z969,Z969⟩,⟨(R u40 Z1978 40),Z6106,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2952 113),(R (R Z7177 u82 82) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4042,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1294,(R Z5222 u84 84),Z1294,Z1294⟩,⟨(R u48 Z2248 48),(R Z6332 u108 108),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3118 u108 108),Z7329,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z544 79),Z4530,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1410,(R Z5545 u100 100),Z1410,Z1410⟩,⟨(R u113 Z2529 113),(R Z6680 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),Z7627,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4858,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1631 u24 24),(R Z5766 u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2732 113),(R Z7030 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3512,(R Z7833 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1075,Z5104,Z1075,Z1075⟩,⟨(R u40 Z2040 40),Z6166,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 Z2994 106),(R (R Z7227 u82 82) u94 94),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z406,(R Z4150 u100 100),Z406,Z406⟩,⟨Z1311,(R Z5259 u84 84),Z1311,Z1311⟩,⟨Z2326,(R Z6474 u108 108),Z2326,Z2326⟩,⟨(R u127 Z3154 127),(R Z7352 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u68 Z593 68),Z4602,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1442 u84 84),Z5599,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2569 113),(R Z6890 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3294 127),Z7663,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4880,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1812 u97 97) u100 100),Z5795,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2782,Z7066,Z2782,Z2782⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3864,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1181,(R Z5138 u100 100),Z1181,Z1181⟩,⟨(R u106 Z2112 106),(R (R Z6216 u82 82) u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3018,(R Z7259 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),Z4322,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,(R Z5290 u84 84),Z1355,Z1355⟩,⟨(R u48 Z2364 48),(R Z6524 u94 94),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3199,Z7428,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z646 79),Z4757,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1494 u94 94),(R Z5671 u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2633 113),Z6924,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3375,(R Z7703 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z786 79),(R Z4934 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1899,Z5855,Z1899,Z1899⟩,⟨(R u63 Z2824 63),Z7116,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3617⟩⟩,⟨⟨⟨(R Z273 u22 22),Z3927,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1260,Z5162,Z1260,Z1260⟩,⟨(R (R u106 Z2185 106) u108 108),Z6262,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3080,(R (R Z7286 u82 82) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u106 Z498 106),Z4426,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1394,Z5519,Z1394,Z1394⟩,⟨(R u48 Z2466 48),(R Z6612 u108 108),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u63 Z3238 63),(R Z7584 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z694,Z4823,Z694,Z694⟩,⟨(R Z1522 u22 22),Z5723,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2672,Z6980,Z2672,Z2672⟩,⟨Z3452,(R Z7730 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R Z886 u22 22),(R Z5012 u100 100),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1933,Z6068,Z1933,Z1933⟩,⟨Z2886,Z7150,Z2886,Z2886⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3769,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z985,(R Z5062 u84 84),Z985,Z985⟩,⟨(R Z2024 u104 104),Z6124,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z7183 u82 82) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4078,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1298,(R Z5232 u84 84),Z1298,Z1298⟩,⟨Z2252,Z6416,Z2252,Z2252⟩,⟨(R Z3122 u108 108),Z7334,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4550,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1414,(R Z5550 u100 100),Z1414,Z1414⟩,⟨(R u113 Z2534 113),(R Z6688 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),(R Z7634 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4863 u100 100),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5777 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),(R Z7041 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3524,(R Z7843 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3830,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5110,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u40 Z2046 40),(R Z6174 u82 82),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u106 Z3001 106),(R Z7234 u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4170,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1324,(R Z5267 u84 84),Z1324,Z1324⟩,⟨Z2342,Z6490,Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R Z7389 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z603,Z4638,Z603,Z603⟩,⟨Z1452,(R Z5608 u100 100),Z1452,Z1452⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z6896 u108 108),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨(R Z3316 u112 112),(R Z7673 u108 108),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z757 79),Z4897,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1817 u97 97),Z5806,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2790,(R Z7096 u94 94),Z2790,Z2790⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3875,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1218 88),Z5146,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2119 106),(R Z6226 u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3036 63),(R Z7264 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z470,Z4350,Z470,Z470⟩,⟨Z1363,(R Z5310 u84 84),Z1363,Z1363⟩,⟨Z2382,(R Z6532 u94 94),Z2382,Z2382⟩,⟨Z3208,(R Z7440 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z657 79),Z4767,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1499,Z5686,Z1499,Z1499⟩,⟨Z2645,Z6934,Z2645,Z2645⟩,⟨Z3393,(R Z7711 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z792 79),(R Z4969 u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1906,Z5867,Z1906,Z1906⟩,⟨(R u127 Z2840 127),(R Z7122 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u86 Z287 86),Z3978,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1274,Z5169,Z1274,Z1274⟩,⟨Z2198,(R Z6274 u108 108),Z2198,Z2198⟩,⟨Z3089,(R Z7290 u82 82),Z3089,Z3089⟩⟩,⟨⟨Z512,Z4462,Z512,Z512⟩,⟨Z1398,Z5523,Z1398,Z1398⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6624,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3249 127),Z7597,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,(R Z4828 u100 100),Z702,Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5750,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2694 u100 100),(R Z6986 u94 94),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3462,Z7785,Z3462,Z3462⟩⟩,⟨⟨Z917,(R Z5018 u100 100),Z917,Z917⟩,⟨(R u40 Z1940 40),Z6080,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u88 Z2900 88),(R Z7163 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25220 ok25220)
