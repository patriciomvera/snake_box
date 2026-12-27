import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s27139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212853215260) (lf 57349) (lf 57349)) (node (lf 4362346521) (lf 900815587817979950) (lf 4362346521) (lf 4362346521)) (node (lf 64327672045651) (lf 103364025614356) (lf 64327672045651) (lf 64327672045651)) (lf 16846315707)) (node (node (lf 13624369291) (lf 1117002666804314147) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299827) (lf 963883575726948416) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398294557) (lf 11946229810) (lf 51133398294557) (lf 51133398294557)) (lf 8658067577)) (node (node (lf 14161240211) (lf 83567179038744) (lf 14161240211) (lf 14161240211)) (node (lf 138551150198940) (lf 12819251250) (lf 138551150198940) (lf 138551150198940)) (node (lf 7449976939) (lf 9002893916859104002108) (lf 7449976939) (lf 7449976939)) (lf 3359023)) (node (node (lf 14698111115) (lf 981870486714056732) (lf 14698111115) (lf 14698111115)) (node (lf 12175256455500754599946) (lf 81370839941128) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16443662515) (lf 3539297))) (node (node (node (lf 1335431) (lf 13086752812) (lf 1335431) (lf 1335431)) (node (lf 10846928735012479320070) (lf 102258876825652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1540295949585891350) (lf 846758100785922068) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 114852675792889672658288700)) (node (node (lf 1171471) (lf 8043465042451602014224) (lf 1171471) (lf 1171471)) (node (lf 2039961) (lf 1135039055815114816) (lf 2039961) (lf 2039961)) (node (lf 23623073824) (lf 120959433146436) (lf 23623073824) (lf 23623073824)) (lf 3195139)) (node (node (lf 702645114753925252) (lf 927825091357048856) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 565315) (lf 1564776) (lf 565315) (lf 565315)) (node (lf 68727060930667) (lf 1098997069488488516) (lf 68727060930667) (lf 68727060930667)) (lf 3408193)) (node (node (lf 86322065875085) (lf 95661806960684) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613965) (lf 93465468026888) (lf 1613965) (lf 1613965)) (lf 112434528969722038816768052) (lf 3375473))) (node (node (node (lf 13221666949) (lf 138549404860468) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723179) (lf 1135017065582231604) (lf 59927477723179) (lf 59927477723179)) (node (lf 136903762043081) (lf 118757188763668) (lf 136903762043081) (lf 136903762043081)) (lf 139104664395965)) (node (node (lf 7600842263877932630150) (lf 837748699420852240) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001260044443) (lf 1135039055815114836) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925315) (lf 14765719644) (lf 1925315) (lf 1925315)) (lf 3293453)) (node (node (lf 14429642899) (lf 9150666008041444212760) (lf 14429642899) (lf 14429642899)) (node (lf 1026930679425286276) (lf 1062972120223285308) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960527) (lf 1098993765584797778) (lf 7449960527) (lf 7449960527)) (lf 3342663)) (node (node (lf 6936696433977169445004) (lf 900819985864507436) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16040714439) (lf 972858892767887372) (lf 16040714439) (lf 16040714439)) (lf 16712130775) (lf 3219847))) (node (node (node (lf 9740205143286557491204) (lf 113262784528448) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1974447) (lf 927843783054721082) (lf 1974447) (lf 1974447)) (node (lf 50033349713947) (lf 97867943788586) (lf 50033349713947) (lf 50033349713947)) (lf 2105591)) (node (node (lf 1204243) (lf 9150485859658302554128) (lf 1204243) (lf 1204243)) (node (lf 68723570860061) (lf 14967046152) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 14496366630) (lf 7047274567) (lf 7047274567)) (lf 3522845)) (node (node (lf 10805780629) (lf 85767544537116) (lf 10805780629) (lf 10805780629)) (node (lf 8486466154191170060422) (lf 14967046248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1657395039200723052) (lf 3424597)) (node (node (lf 1564833) (lf 109956800512044) (lf 1564833) (lf 1564833)) (node (lf 63228026200147) (lf 7231970430594467725324) (lf 63228026200147) (lf 63228026200147)) (lf 16712130777) (lf 900809545336029200)))) (node (node (node (node (lf 90119) (lf 981874339434151964) (lf 90119) (lf 90119)) (node (lf 532513) (lf 900815587818078254) (lf 532513) (lf 532513)) (node (lf 64327135158293) (lf 115458653700116) (lf 64327135158293) (lf 64327135158293)) (lf 9298289549712696230074)) (node (node (lf 24740152582155) (lf 1135026963804553306) (lf 24740152582155) (lf 24740152582155)) (node (lf 1387172460931489812) (lf 1135020364117164096) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 8389369885) (lf 108864268189756) (lf 8389369885) (lf 8389369885)) (lf 8658034801)) (node (node (lf 29138736029715) (lf 1080947480969183256) (lf 29138736029715) (lf 29138736029715)) (node (lf 516155) (lf 13154902084) (lf 516155) (lf 516155)) (node (lf 8255266891) (lf 118759873118268) (lf 8255266891) (lf 8255266891)) (lf 3326259)) (node (node (lf 15944730714125) (lf 900805693018800156) (lf 15944730714125) (lf 15944730714125)) (node (lf 15772377291) (lf 12616957960) (lf 15772377291) (lf 15772377291)) (lf 16846315699) (lf 3260771))) (node (node (node (lf 1335443) (lf 119857706909740) (lf 1335443) (lf 1335443)) (node (lf 32438747504683) (lf 1135009369000722484) (lf 32438747504683) (lf 32438747504683)) (node (lf 135804250415315) (lf 972885281584218132) (lf 135804250415315) (lf 135804250415315)) (lf 139105067245757)) (node (node (lf 5301739535) (lf 702640709660016656) (lf 5301739535) (lf 5301739535)) (node (lf 67623924949035) (lf 1080973869248577608) (lf 67623924949035) (lf 67623924949035)) (node (lf 843877) (lf 14497136710) (lf 843877) (lf 843877)) (lf 3285391)) (node (node (lf 85772108734596) (lf 1080947480969347096) (lf 85772108734596) (lf 85772108734596)) (node (lf 1614019) (lf 16376127604) (lf 1614019) (lf 1614019)) (node (lf 13429734148749317144620) (lf 1062957271447568452) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522881)) (node (node (lf 121506572230797) (lf 100059182432300) (lf 121506572230797) (lf 121506572230797)) (node (lf 15906611397) (lf 103361072824328) (lf 15906611397) (lf 15906611397)) (lf 1135043461982863588) (lf 3506545))) (node (node (node (lf 1543577607) (lf 102265520652346) (lf 1543577607) (lf 1543577607)) (node (lf 1351139264859291660) (lf 119852807913524) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 136354006221000) (lf 1098959680724336660) (lf 136354006221000) (lf 136354006221000)) (lf 9445872513900345000124)) (node (node (lf 10035172900632860393480) (lf 1116971880478572560) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9224227824150619963546) (lf 122609103093823) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 14764802140) (lf 1876069) (lf 1876069)) (lf 3457297)) (node (node (lf 7896026202252887867526) (lf 85766202294300) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 98531217785703672605851654) (lf 107764958167108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194319) (lf 1098999263142936668) (lf 16175194319) (lf 16175194319)) (lf 3260747)) (node (node (lf 8117414155484147122316) (lf 102260219002924) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8781650092016033906830) (lf 97865930522636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577781975) (lf 3506557))) (node (node (node (lf 1006739467) (lf 13086916672) (lf 1006739467) (lf 1006739467)) (node (lf 32439284441139) (lf 1116994970222854202) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407855819) (lf 115460130095146) (lf 138003407855819) (lf 138003407855819)) (lf 2056439)) (node (node (lf 5570207763) (lf 9298140877041540218896) (lf 5570207763) (lf 5570207763)) (node (lf 35738221912093) (lf 1004418175020449804) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911047) (lf 8707709972986590625834) (lf 16040911047) (lf 16040911047)) (lf 3473695)) (node (node (lf 1269787) (lf 819740898383806492) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 9395339272) (lf 40136939708425) (lf 40136939708425)) (lf 1974511) (lf 3473751)) (node (node (lf 1564827) (lf 1117002666804314156) (lf 1564827) (lf 1564827)) (node (lf 102158438020456222141603906) (lf 7748515293456293724172) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 1153058410315284696) (lf 1080953530431176720)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490021411) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521156264080) (lf 1116988373153087534) (lf 88521156264080) (lf 88521156264080)) (node (lf 64327135043605) (lf 129752305074196) (lf 64327135043605) (lf 64327135043605)) (lf 70926889558109)) (node (node (lf 9887652990688889487364) (lf 684626311150501904) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437512784544503578646) (lf 136347495596096) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853149) (lf 120958896275516) (lf 14832853149) (lf 14832853149)) (lf 8657969217)) (node (node (lf 46732801155093) (lf 83568521281560) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564855) (lf 14966931530) (lf 1564855) (lf 1564855)) (node (lf 15906726059) (lf 972886384317087812) (lf 15906726059) (lf 15906726059)) (lf 3424567)) (node (node (lf 51129237020685) (lf 927827290783072284) (lf 51129237020685) (lf 51129237020685)) (node (lf 1810635) (lf 1769480) (lf 1810635) (lf 1810635)) (lf 68727329415253) (lf 3211625))) (node (node (node (lf 872488965) (lf 95668450787374) (lf 872488965) (lf 872488965)) (node (lf 102816082649227) (lf 117653516058676) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804116164807) (lf 972886381095862292) (lf 135804116164807) (lf 135804116164807)) (lf 141304224719085)) (node (node (lf 9731956875) (lf 8855139796094808195088) (lf 9731956875) (lf 9731956875)) (node (lf 103916399648939) (lf 9298276015816687157320) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 14497169482) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 5838675991) (lf 927825091759816728) (lf 5838675991) (lf 5838675991)) (node (lf 1613893) (lf 14967046182) (lf 1613893) (lf 1613893)) (node (lf 16980517101) (lf 9003002008747719229510) (lf 16980517101) (lf 16980517101)) (lf 3227973)) (node (node (lf 121506840682645) (lf 113254932578348) (lf 121506840682645) (lf 121506840682645)) (node (lf 1695823) (lf 118761349333000) (lf 1695823) (lf 1695823)) (lf 138555110105316) (lf 3309941))) (node (node (node (lf 13355835527) (lf 1135009371618508858) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 1117024657037197364) (lf 61026049810471) (lf 61026049810471)) (node (lf 1117012018962432152) (lf 13153894438) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1056891)) (node (node (lf 1224996691971768328) (lf 927820693310537744) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35738222026797) (lf 1826824) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 16375513192) (lf 7852630117) (lf 7852630117)) (lf 3277077)) (node (node (lf 10330320810210796666888) (lf 1116978477548273692) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 127008023060679) (lf 122610043633734) (lf 127008023060679) (lf 127008023060679)) (lf 16040911023) (lf 3440975)) (node (node (lf 270351) (lf 109955995140140) (lf 270351) (lf 270351)) (node (lf 13893181585) (lf 115458116829196) (lf 13893181585) (lf 13893181585)) (lf 2039929) (lf 3408255))) (node (node (node (lf 2885902347) (lf 119859854393408) (lf 2885902347) (lf 2885902347)) (node (lf 133603213631667) (lf 1135009369000935482) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191345281055680184474) (lf 129753781469226) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2023663)) (node (node (lf 5570453523) (lf 702645109048705048) (lf 5570453523) (lf 5570453523)) (node (lf 68723570810925) (lf 1004418175557320724) (lf 68723570810925) (lf 68723570810925)) (node (lf 66527500755017) (lf 972880885550907442) (lf 66527500755017) (lf 66527500755017)) (lf 3211559)) (node (node (lf 6107389979) (lf 837755298235498524) (lf 6107389979) (lf 6107389979)) (node (lf 119310502125765) (lf 76972793364488) (lf 119310502125765) (lf 119310502125765)) (lf 1990771) (lf 3277149)) (node (node (lf 1564815) (lf 131948912214060) (lf 1564815) (lf 1564815)) (node (lf 133605092909203) (lf 891789699013197836) (lf 133605092909203) (lf 133605092909203)) (lf 8255332443) (lf 107212584779800)))) (node (node (node (node (lf 1335429) (lf 102265520603180) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 837769590141796404) (lf 1400995) (lf 1400995)) (node (lf 12544308438262509764628) (lf 972875385979420692) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 68727329235005)) (node (node (lf 86321394720901) (lf 684626312492679184) (lf 86321394720901) (lf 86321394720901)) (node (lf 1107989974220161174) (lf 1080983764853276736) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827035) (lf 108864805060676) (lf 1827035) (lf 1827035)) (lf 17249018097)) (node (node (lf 83418980840616371454885892) (lf 9297978751853001097240) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11806492703664705601568) (lf 1769663) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250155) (lf 945863680867319876) (lf 16846250155) (lf 16846250155)) (lf 3440955)) (node (node (lf 85837127663781805736280084) (lf 1134992876326518812) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15906611403) (lf 16375513096) (lf 15906611403) (lf 15906611403)) (lf 66528305913909) (lf 3244397))) (node (node (node (lf 4630618117) (lf 4295393315) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981793255562) (lf 138546787123252) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8191327264458147414166) (lf 8117513229723985657876) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141304224653501)) (node (node (lf 13892706443) (lf 927820693310373904) (lf 13892706443) (lf 13892706443)) (node (lf 138001394393259) (lf 1135024762163740756) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 120960372670546) (lf 1925351) (lf 1925351)) (lf 3293449)) (node (node (lf 10268893319) (lf 1116976278525345816) (lf 10268893319) (lf 10268893319)) (node (lf 11953940565910645915652) (lf 1004413780195098684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211051) (lf 118761349513298) (lf 7584211051) (lf 7584211051)) (lf 3162439)) (node (node (lf 103914386137229) (lf 131948911951916) (lf 103914386137229) (lf 103914386137229)) (node (lf 1504262753983447054) (lf 1098999263142838280) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 7986896983) (lf 3449251))) (node (node (node (lf 13745036271621) (lf 109964249595968) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040452267) (lf 100061195796534) (lf 16040452267) (lf 16040452267)) (node (lf 51133398278171) (lf 14764703782) (lf 51133398278171) (lf 51133398278171)) (lf 1007727)) (node (node (lf 10805715085) (lf 1080943082922835984) (lf 10805715085) (lf 10805715085)) (node (lf 33539064504349) (lf 122608163454984) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906676933) (lf 118759872757798) (lf 15906676933) (lf 15906676933)) (lf 3490073)) (node (node (lf 1261025489527668744) (lf 837755296490618908) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 127008023044231) (lf 122610043732050) (lf 127008023044231) (lf 127008023044231)) (lf 62129856946281) (lf 3162451)) (node (node (lf 10551816850932691550222) (lf 119852807749676) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 131955221397648) (lf 129751768203276) (lf 131955221397648) (lf 131955221397648)) (lf 1693419988264583272) (lf 89619861700624))) (node (node (node (lf 11476770955) (lf 136352529055808) (lf 11476770955) (lf 11476770955)) (node (lf 1089971177395601554) (lf 1080973869248479296) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810525) (lf 108863597101106) (lf 1810525) (lf 1810525)) (lf 1958079)) (node (node (lf 14161191059) (lf 9150287705672744402968) (lf 14161191059) (lf 14161191059)) (node (lf 12685099164) (lf 1564710) (lf 12685099164) (lf 12685099164)) (node (lf 108807751488355205487820872) (lf 7748515319844572790844) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3309867)) (node (node (lf 14698127515) (lf 900805692213428252) (lf 14698127515) (lf 14698127515)) (node (lf 1663051) (lf 891794094777597960) (lf 1663051) (lf 1663051)) (lf 7718199347) (lf 3440993)) (node (node (lf 2214830097) (lf 1135026961187029036) (lf 2214830097) (lf 2214830097)) (node (lf 1089988771729391762) (lf 1098997065730392076) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16980599019) (lf 837759151358033948))))) (node (node (node (node (node (lf 90117) (lf 900805692213190684) (lf 90117) (lf 90117)) (node (lf 270361) (lf 95663149187118) (lf 270361) (lf 270361)) (node (lf 51132995624981) (lf 107762072190996) (lf 51132995624981) (lf 51132995624981)) (lf 16846250203)) (node (node (lf 13624500363) (lf 1117002666804314179) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 981897974504865856) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605853) (lf 129754318340146) (lf 68725718605853) (lf 68725718605853)) (lf 8658067569)) (node (node (lf 14161436819) (lf 900803493190008856) (lf 14161436819) (lf 14161436819)) (node (lf 16912982172) (lf 14966734898) (lf 16912982172) (lf 16912982172)) (node (lf 7315742795) (lf 891816087292264508) (lf 7315742795) (lf 7315742795)) (lf 3408175)) (node (node (lf 14698373275) (lf 1080949679992602652) (lf 14698373275) (lf 14698373275)) (node (lf 12175328513094792527882) (lf 311304) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16577880275) (lf 3162467))) (node (node (node (lf 1204363) (lf 113260637044780) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 102260219002932) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1540295949585793046) (lf 9002857866071852417044) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 114852675792889672121417788)) (node (node (lf 1140973579) (lf 8855121781696298680336) (lf 1140973579) (lf 1140973579)) (node (lf 16644489368) (lf 1135043453861691456) (lf 16644489368) (lf 16644489368)) (node (lf 193522637176864) (lf 13154189380) (lf 193522637176864) (lf 193522637176864)) (lf 3219847)) (node (node (lf 85772108734610) (lf 83568521379864) (lf 85772108734610) (lf 85772108734610)) (node (lf 581699) (lf 1826920) (lf 581699) (lf 581699)) (node (lf 62129722712109) (lf 990899677141106756) (lf 62129722712109) (lf 62129722712109)) (lf 3440961)) (node (node (lf 103914386186389) (lf 900815587817930796) (lf 103914386186389) (lf 103914386186389)) (node (lf 1941725) (lf 882808885621522440) (lf 1941725) (lf 1941725)) (lf 112434676543674628493180980) (lf 3441009))) (node (node (node (lf 107762072780933) (lf 100066497396790) (lf 107762072780933) (lf 107762072780933)) (node (lf 59926403964941) (lf 113255335444532) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311441666201) (lf 1098997066267262996) (lf 119311441666201) (lf 119311441666201)) (lf 139104127525053)) (node (node (lf 1187857) (lf 79169132593168) (lf 1187857) (lf 1187857)) (node (lf 7010609527555859234970) (lf 14965792776) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925283) (lf 1769576) (lf 1925283) (lf 1925283)) (lf 3326221)) (node (node (lf 12282159239) (lf 9298239960631389061144) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 1099000917242314812) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 1062970472834891868) (lf 7449731119) (lf 7449731119)) (lf 3162443)) (node (node (lf 8117288054694580748428) (lf 963870381587218476) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13893165199) (lf 666609717644263436) (lf 13893165199) (lf 13893165199)) (lf 16712130743) (lf 3375485))) (node (node (node (lf 9740205143287027277830) (lf 5637668899) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1974417) (lf 102260219052090) (lf 1974417) (lf 1974417)) (node (lf 12765696388745191374874) (lf 103365502009386) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 2105583)) (node (node (lf 1543675923) (lf 981863889644453904) (lf 1543675923) (lf 1543675923)) (node (lf 35738221977645) (lf 134155384815624) (lf 35738221977645) (lf 35738221977645)) (node (lf 7047274535) (lf 7231970447087142141994) (lf 7047274535) (lf 7047274535)) (lf 3359007)) (node (node (lf 14563877013) (lf 1080949679992504348) (lf 14563877013) (lf 14563877013)) (node (lf 8486466157489704943750) (lf 129757339123820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1657395039200723048) (lf 3359063)) (node (node (lf 1826977) (lf 963880277192015916) (lf 1826977) (lf 1826977)) (node (lf 63228026216531) (lf 972880883000770572) (lf 63228026216531) (lf 63228026216531)) (lf 17249018101) (lf 927831143100301328)))) (node (node (node (node (lf 155655) (lf 1080953531236483100) (lf 155655) (lf 155655)) (node (lf 10805813401) (lf 927837185984954414) (lf 10805813401) (lf 10805813401)) (node (lf 64327672045637) (lf 14496727060) (lf 64327672045637) (lf 64327672045637)) (lf 2072701)) (node (node (lf 24740152582149) (lf 1135039058432458864) (lf 24740152582149) (lf 24740152582149)) (node (lf 1499191) (lf 117653516222528) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 111063291478076) (lf 68725718556701) (lf 68725718556701)) (lf 1056889)) (node (node (lf 46730922074131) (lf 783709902341521432) (lf 46730922074131) (lf 46730922074131)) (node (lf 516151) (lf 14966882372) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 1098997068951617596) (lf 7181262891) (lf 7181262891)) (lf 3424565)) (node (node (lf 51129237069837) (lf 8043681221830785957916) (lf 51129237069837) (lf 51129237069837)) (node (lf 14698504331) (lf 13153894408) (lf 14698504331) (lf 14698504331)) (lf 16309182643) (lf 3309923))) (node (node (node (lf 1597587) (lf 131952334995500) (lf 1597587) (lf 1597587)) (node (lf 58827026554891) (lf 109955995140148) (lf 58827026554891) (lf 58827026554891)) (node (lf 119311441748119) (lf 8117450179329202356244) (lf 119311441748119) (lf 119311441748119)) (lf 139105067180253)) (node (node (lf 5301723147) (lf 702640710196887568) (lf 5301723147) (lf 5301723147)) (node (lf 94905178124558541550665770) (lf 1117002666804412488) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876647) (lf 13288407110) (lf 876647) (lf 876647)) (lf 3293443)) (node (node (lf 1237015) (lf 1116976278525181976) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 16376389748) (lf 1630403) (lf 1630403)) (node (lf 13429788191944845590572) (lf 1098986069003403332) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3547567)) (node (node (lf 121508719730843) (lf 102258474123308) (lf 121508719730843) (lf 121508719730843)) (node (lf 14832672909) (lf 118760409694216) (lf 14832672909) (lf 14832672909)) (lf 138555110105330) (lf 3539313))) (node (node (node (lf 2617319431) (lf 107214866481210) (lf 2617319431) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 131948912214068) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311374549144) (lf 11408850982) (lf 119311374549144) (lf 119311374549144)) (lf 9445872513899808129212)) (node (node (lf 1224988445433233416) (lf 819734301314039824) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9224227823600260169882) (lf 122609640030271) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 129757136912476) (lf 7315726437) (lf 7315726437)) (lf 3490065)) (node (node (lf 1253401) (lf 900805692213264412) (lf 1253401) (lf 1253401)) (node (lf 98531217821732469624815622) (lf 1099000917779185732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943823) (lf 9003074078436385194076) (lf 16040943823) (lf 16040943823)) (lf 3293515)) (node (node (lf 8117414157133615890572) (lf 981886979388424236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1695945) (lf 103363488743436) (lf 1695945) (lf 1695945)) (lf 16577781943) (lf 3539325))) (node (node (node (lf 2885787659) (lf 117658683621440) (lf 2885787659) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 1135009369000771642) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407855771) (lf 14496907306) (lf 138003407855771) (lf 138003407855771)) (lf 2056431)) (node (node (lf 5570224147) (lf 9150666003643397701648) (lf 5570224147) (lf 5570224147)) (node (lf 68723839311917) (lf 122610043158540) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577781959) (lf 7305793452179133595690) (lf 16577781959) (lf 16577781959)) (lf 3490079)) (node (node (lf 1946378251) (lf 819740899725983772) (lf 1946378251) (lf 1946378251)) (node (lf 57729259986953) (lf 882782497342062600) (lf 57729259986953) (lf 57729259986953)) (lf 17248952557) (lf 3490135)) (node (node (lf 1826971) (lf 1135017065582231596) (lf 1826971) (lf 1826971)) (node (lf 102158438002440724053245970) (lf 972885281047347212) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2056315) (lf 1134996725959720976)))) (node (node (node (node (lf 1106053) (lf 10939170860) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 1135002771931004974) (lf 319523) (lf 319523)) (node (lf 12544308438262509879364) (lf 134150351650836) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 70926889492573)) (node (node (lf 9887652997285959254020) (lf 684626311687372816) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11437512784544503480342) (lf 138546787287104) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 139103053766813) (lf 12617318460) (lf 139103053766813) (lf 139103053766813)) (lf 1056833)) (node (node (lf 46732801187861) (lf 1080947480969248792) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564847) (lf 14094426194) (lf 1564847) (lf 1564847)) (node (lf 16040943819) (lf 8707755023276515573828) (lf 16040943819) (lf 16040943819)) (lf 3506487)) (node (node (lf 51131384569877) (lf 981870486714220572) (lf 51131384569877) (lf 51131384569877)) (node (lf 1941707) (lf 14764703752) (lf 1941707) (lf 1941707)) (lf 64329148440629) (lf 3309929))) (node (node (node (lf 1409359877) (lf 95668450885678) (lf 1409359877) (lf 1409359877)) (node (lf 129205167055019) (lf 119852807749684) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211661586583) (lf 8117459186528457113620) (lf 118211661586583) (lf 118211661586583)) (lf 141304224719069)) (node (node (lf 9731956871) (lf 79168327221264) (lf 9731956871) (lf 9731956871)) (node (lf 103916399648923) (lf 981897974504915022) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925349) (lf 13556842570) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 5838659603) (lf 9298086838244058185752) (lf 5838659603) (lf 5838659603)) (node (lf 11953868501719538221060) (lf 1004406082942500914) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16980484325) (lf 1062958370959196230) (lf 16980484325) (lf 16980484325)) (lf 3260741)) (node (node (lf 103914654638221) (lf 5637570604) (lf 103914654638221) (lf 103914654638221)) (node (lf 61028197556295) (lf 990907372917112840) (lf 61028197556295) (lf 61028197556295)) (lf 2023543) (lf 3252619))) (node (node (node (lf 13355901063) (lf 109955995140131) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 1135043453861691444) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 136354006106264) (lf 13288128550) (lf 136354006106264) (lf 136354006106264)) (lf 1056887)) (node (node (lf 9731956877) (lf 79170474868752) (lf 9731956877) (lf 9731956877)) (node (lf 35738222026781) (lf 122606955347976) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 134156257230956) (lf 7315693637) (lf 7315693637)) (lf 3293461)) (node (node (lf 1261025489527685140) (lf 1134992876326191132) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 118210990497927) (lf 1004418179181199434) (lf 118210990497927) (lf 118210990497927)) (lf 16040714415) (lf 3457359)) (node (node (lf 221207) (lf 113254932676652) (lf 221207) (lf 221207)) (node (lf 1974473) (lf 14496661516) (lf 1974473) (lf 1974473)) (lf 66528440393833) (lf 3506559))) (node (node (node (lf 5033517067) (lf 131952334995520) (lf 5033517067) (lf 5033517067)) (node (lf 133603213598867) (lf 927851479636181056) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675162) (lf 134151828045866) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023647)) (node (node (lf 10134659219) (lf 7379400274593406222360) (lf 10134659219) (lf 10134659219)) (node (lf 68723570810909) (lf 122610043224084) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642341) (lf 8707709977384637136946) (lf 66528037642341) (lf 66528037642341)) (lf 3309863)) (node (node (lf 10537361555) (lf 8855274910680699322396) (lf 10537361555) (lf 10537361555)) (node (lf 14564270279) (lf 9932275720) (lf 14564270279) (lf 14564270279)) (lf 7852679251) (lf 3318163)) (node (node (lf 8191210140627507527822) (lf 136347495596076) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133605361344659) (lf 972892977628856332) (lf 133605361344659) (lf 133605361344659)) (lf 8255266907) (lf 1134996726496591896)))) (node (node (node (node (lf 1597573) (lf 4295327779) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 100059853537332) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 7231970434992514236436) (lf 1761367) (lf 1761367)) (lf 68726792364093)) (node (node (lf 10537279629) (lf 7379382255796850196496) (lf 10537279629) (lf 10537279629)) (node (lf 1499289) (lf 1117012562409111616) (lf 1499289) (lf 1499289)) (node (lf 1827031) (lf 111063828348996) (lf 1827031) (lf 1827031)) (lf 141304157634800)) (node (node (lf 86321931657363) (lf 837753097870065688) (lf 86321931657363) (lf 86321931657363)) (node (lf 11806492703664705601568) (lf 1827032) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15772246187) (lf 9002956971651933814852) (lf 15772246187) (lf 15772246187)) (lf 3506491)) (node (node (lf 85837127663781805736280076) (lf 9298140883638609985564) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15906463885) (lf 846770192460890120) (lf 15906463885) (lf 15906463885)) (lf 68727329169461) (lf 3309933))) (node (node (node (lf 4630683653) (lf 10939269172) (lf 4630683653) (lf 4630683653)) (node (lf 1053944578863022218) (lf 109956800512052) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9076798002144061571222) (lf 945837292588253204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304224522429)) (node (node (lf 11745222791) (lf 79170474704912) (lf 11745222791) (lf 11745222791)) (node (lf 138001394393243) (lf 1080983764853276756) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990887) (lf 14093713490) (lf 1990887) (lf 1990887)) (lf 3326217)) (node (node (lf 12282175639) (lf 1134990677303263256) (lf 12282175639) (lf 12282175639)) (node (lf 15369576645) (lf 1004418178241675324) (lf 15369576645) (lf 15369576645)) (node (lf 7584211047) (lf 1098997070428012626) (lf 7584211047) (lf 7584211047)) (lf 3211591)) (node (node (lf 121506572181645) (lf 136347495333932) (lf 121506572181645) (lf 121506572181645)) (node (lf 13893198023) (lf 129749620686856) (lf 13893198023) (lf 13893198023)) (lf 7986667575) (lf 3506553))) (node (node (node (lf 40133315338245) (lf 113254932676643) (lf 40133315338245) (lf 40133315338245)) (node (lf 16040452239) (lf 1080963973643763766) (lf 16040452239) (lf 16040452239)) (node (lf 67626206978123) (lf 852006) (lf 67626206978123) (lf 67626206978123)) (lf 974959)) (node (node (lf 10805715085) (lf 1116971880478670864) (lf 10805715085) (lf 10805715085)) (node (lf 68723570860085) (lf 122608834625544) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 118760543928358) (lf 16443547845) (lf 16443547845)) (lf 3391773)) (node (node (lf 10268893333) (lf 85766202359836) (lf 10268893333) (lf 10268893333)) (node (lf 8486466157489772093634) (lf 1062972121699680338) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 70926084186217) (lf 3227987)) (node (node (lf 1319067) (lf 131948912050220) (lf 1319067) (lf 1319067)) (node (lf 1728595) (lf 134149814779916) (lf 1728595) (lf 1728595)) (lf 1693423836756623464) (lf 837759150552727568))) (node (node (node (lf 11476787339) (lf 138549404860480) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376418857106) (lf 1117002666804314176) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6241869909) (lf 111062620389426) (lf 6241869909) (lf 6241869909)) (lf 1827007)) (node (node (lf 12013723795) (lf 9297861658262689251352) (lf 12013723795) (lf 12013723795)) (node (lf 16912982202) (lf 1826854) (lf 16912982202) (lf 16912982202)) (node (lf 13282160193960349040712) (lf 972885284268572732) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3326251)) (node (node (lf 12550627475) (lf 927827290380304412) (lf 12550627475) (lf 12550627475)) (node (lf 58829979639883) (lf 945837291111350280) (lf 58829979639883) (lf 58829979639883)) (lf 16577896691) (lf 3473761)) (node (node (lf 4362346525) (lf 1135043453861691436) (lf 4362346525) (lf 4362346525)) (node (lf 1089990970752647314) (lf 9932423188) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16980599003) (lf 85766202220572))))) (node (node (node (node (node (lf 286725) (lf 927831143905607708) (lf 286725) (lf 286725)) (node (lf 4362346513) (lf 1116988373152989230) (lf 4362346513) (lf 4362346513)) (node (lf 64327135158341) (lf 108861583835156) (lf 64327135158341) (lf 64327135158341)) (lf 16846250171)) (node (node (lf 7453250302387237781643) (lf 119857706909780) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524299797) (lf 1080977167783411776) (lf 64325524299797) (lf 64325524299797)) (node (lf 8389369941) (lf 134152364916786) (lf 8389369941) (lf 8389369941)) (lf 1056893)) (node (node (lf 7748434236364146507923) (lf 83568521216024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 12819333180) (lf 1564735) (lf 1564735)) (node (lf 7315742763) (lf 9002956967253887303740) (lf 7315742763) (lf 7315742763)) (lf 3506479)) (node (node (lf 8043618171440365453450) (lf 1116978477548437532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328519691862294538) (lf 11408850952) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16577880243) (lf 3195235))) (node (node (node (lf 1335435) (lf 10939433004) (lf 1335435) (lf 1335435)) (node (lf 10847144912192639614982) (lf 1080966172666970164) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12618104419007622332438) (lf 7305793440084505690132) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 139105067245805)) (node (node (lf 1140973575) (lf 9150269686876188377104) (lf 1140973575) (lf 1140973575)) (node (lf 1531963) (lf 8043708267617806041160) (lf 1531963) (lf 1531963)) (node (lf 193522637176864) (lf 129755526299716) (lf 193522637176864) (lf 193522637176864)) (lf 3227907)) (node (node (lf 83572884127876) (lf 963853888912883736) (lf 83572884127876) (lf 83572884127876)) (node (lf 614467) (lf 15839256684) (lf 614467) (lf 614467)) (node (lf 68727060930605) (lf 8707854102468317904964) (lf 68727060930605) (lf 68727060930605)) (lf 3473729)) (node (node (lf 121506572230805) (lf 927837185984806956) (lf 121506572230805) (lf 121506572230805)) (node (lf 1810573) (lf 891816085010481160) (lf 1810573) (lf 1810573)) (lf 139104933028083) (lf 3457393))) (node (node (node (lf 1105927) (lf 107214598045750) (lf 1105927) (lf 1105927)) (node (lf 59927477723149) (lf 1117005965339246644) (lf 59927477723149) (lf 59927477723149)) (node (lf 136903762043033) (lf 990873288862040084) (lf 136903762043033) (lf 136903762043033)) (lf 9445872513900345131228)) (node (node (lf 9346855575561) (lf 79170474770448) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224227824150620029098) (lf 1826879) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 15839461484) (lf 1990819) (lf 1990819)) (lf 3375377)) (node (node (lf 14429642887) (lf 85765396987932) (lf 14429642887) (lf 14429642887)) (node (lf 47834058006599) (lf 1004418178778546244) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194347) (lf 1098999269853921372) (lf 16175194347) (lf 16175194347)) (lf 3195211)) (node (node (lf 8117414157133615939732) (lf 102258876825644) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 131405532717255) (lf 9395552268) (lf 131405532717255) (lf 131405532717255)) (lf 16577880279) (lf 3391869))) (node (node (node (lf 9740205143287027277828) (lf 10939433024) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16107552912) (lf 981886979388473402) (lf 16107552912) (lf 16107552912)) (node (lf 12765696388745191309338) (lf 107763548586026) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 2105567)) (node (node (lf 1812111379) (lf 1080943082922999824) (lf 1812111379) (lf 1812111379)) (node (lf 35738221977629) (lf 12818939916) (lf 35738221977629) (lf 35738221977629)) (node (lf 7986798631) (lf 7305757423382114566186) (lf 7986798631) (lf 7986798631)) (lf 3408159)) (node (node (lf 14563942553) (lf 1116978477548339228) (lf 14563942553) (lf 14563942553)) (node (lf 1646665) (lf 134155385634932) (lf 1646665) (lf 1646665)) (lf 1657395039200706664) (lf 3408215)) (node (node (lf 1269911) (lf 981894675969933356) (lf 1269911) (lf 1269911)) (node (lf 50033618214931) (lf 9002857861673805905932) (lf 50033618214931) (lf 50033618214931)) (lf 16712114393) (lf 89619862028304)))) (node (node (node (node (lf 155659) (lf 1134996726765027356) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 95663149285422) (lf 10805813393) (lf 10805813393)) (node (lf 51132995510293) (lf 120956211920916) (lf 51132995510293) (lf 51132995510293)) (lf 68727732084845)) (node (node (lf 24740957921293) (lf 1135043456478969976) (lf 24740957921293) (lf 24740957921293)) (node (lf 30239992635415) (lf 119852807913536) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839492372788973043740) (lf 115461338054716) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8658034753)) (node (node (lf 29139004497941) (lf 83567179104280) (lf 29139004497941) (lf 29139004497941)) (node (lf 516143) (lf 14966898758) (lf 516143) (lf 516143)) (node (lf 16040960235) (lf 9003002003250161090620) (lf 16040960235) (lf 16040960235)) (lf 3522869)) (node (node (lf 51129505521677) (lf 9150485866255372320796) (lf 51129505521677) (lf 51129505521677)) (node (lf 8634058124478159274122) (lf 13288128520) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 9224480056519836713138) (lf 3342691))) (node (node (node (lf 7158066364012550996100) (lf 136350381572140) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 113254932676660) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 135804250415303) (lf 882786897804951572) (lf 135804250415303) (lf 135804250415303)) (lf 139105067180221)) (node (node (lf 5301723143) (lf 702640711002193936) (lf 5301723143) (lf 5301723143)) (node (lf 94905178124558541550665754) (lf 1135017065582329928) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 129755660517446) (lf 942187) (lf 942187)) (lf 3318163)) (node (node (lf 1677910035) (lf 1134990677303099416) (lf 1677910035) (lf 1677910035)) (node (lf 1663171) (lf 122609103093798) (lf 1663171) (lf 1663171)) (node (lf 139104396091627) (lf 972892981521170502) (lf 139104396091627) (lf 139104396091627)) (lf 3178821)) (node (node (lf 88521223348365) (lf 4295393324) (lf 88521223348365) (lf 88521223348365)) (node (lf 15906611341) (lf 1062957271447273480) (lf 15906611341) (lf 15906611341)) (lf 136355885498596) (lf 3178869))) (node (node (node (lf 4764803079) (lf 102265520816186) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 138546787287092) (lf 1433647) (lf 1433647)) (node (lf 136354006220952) (lf 11945787430) (lf 136354006220952) (lf 136354006220952)) (lf 9335178535360133824700)) (node (node (lf 1224996691971784716) (lf 837748699823554576) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1548349) (lf 14967046207) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 134155183489116) (lf 7852597349) (lf 7852597349)) (lf 3522833)) (node (node (lf 13745439023113) (lf 85767544471580) (lf 13745439023113) (lf 13745439023113)) (node (lf 118211393167559) (lf 1004413780866187334) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943791) (lf 1099008059235991656) (lf 16040943791) (lf 16040943791)) (lf 3342667)) (node (node (lf 270363) (lf 1116994970222805036) (lf 270363) (lf 270363)) (node (lf 1974479) (lf 107761535320076) (lf 1974479) (lf 1974479)) (lf 16577650871) (lf 3359103))) (node (node (node (lf 5033271307) (lf 117660831105088) (lf 5033271307) (lf 5033271307)) (node (lf 92487031319405306755432466) (lf 9298086856935755857978) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407790235) (lf 120957688315946) (lf 138003407790235) (lf 138003407790235)) (lf 2056415)) (node (node (lf 3422773267) (lf 702645107706527768) (lf 3422773267) (lf 3422773267)) (node (lf 68723839311901) (lf 12819005460) (lf 68723839311901) (lf 68723839311901)) (node (lf 135255904018630) (lf 882798992432857130) (lf 135255904018630) (lf 135255904018630)) (lf 3522847)) (node (node (lf 3959660571) (lf 837755296893321244) (lf 3959660571) (lf 3959660571)) (node (lf 57729259970569) (lf 891789696731021320) (lf 57729259970569) (lf 57729259970569)) (lf 1974509) (lf 3359067)) (node (node (lf 1237135) (lf 113255335444524) (lf 1237135) (lf 1237135)) (node (lf 102158438020455122562727954) (lf 882782499758440460) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8389615707) (lf 89620398571544)))) (node (node (node (node (lf 1138821) (lf 4496719916) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 9298059828740921819182) (lf 352291) (lf 352291)) (node (lf 12544200348022960848916) (lf 846758097832951828) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 68727329366109)) (node (node (lf 86321394720907) (lf 6715299469142098378768) (lf 86321394720907) (lf 86321394720907)) (node (lf 12282388631) (lf 1080981565829988416) (lf 12282388631) (lf 12282388631)) (node (lf 16980353181) (lf 129754989428796) (lf 16980353181) (lf 16980353181)) (lf 17249050873)) (node (node (lf 83418980732527781374738436) (lf 819738699360550936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1441187619047702560) (lf 14966997074) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16040943787) (lf 972892981386952772) (lf 16040943787) (lf 16040943787)) (lf 3359035)) (node (node (lf 51131384569869) (lf 1080949679992766492) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663117) (lf 851976) (lf 1663117) (lf 1663117)) (lf 68727597867093) (lf 3178861))) (node (node (node (lf 4630585349) (lf 107214061174830) (lf 4630585349) (lf 4630585349)) (node (lf 837765199679471754) (lf 131948912050228) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135804116066455) (lf 891794097059708948) (lf 135804116066455) (lf 135804116066455)) (lf 141304224719037)) (node (node (lf 13892722831) (lf 79169132527632) (lf 13892722831) (lf 13892722831)) (node (lf 138001394393267) (lf 1135020364117213262) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990885) (lf 134153975529546) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 5838921751) (lf 981868287690965016) (lf 5838921751) (lf 5838921751)) (node (lf 11953940559313576148996) (lf 122610043469874) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1135039063399416036) (lf 1098997069891141706) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293509)) (node (node (lf 121506840682637) (lf 117653515960364) (lf 121506840682637) (lf 121506840682637)) (node (lf 43435743043599) (lf 1098993765584617480) (lf 43435743043599) (lf 43435743043599)) (lf 8121147479) (lf 3375481))) (node (node (node (lf 108861718642823) (lf 109962102112320) (lf 108861718642823) (lf 108861718642823)) (node (lf 11142328850567594819598) (lf 900819985864589366) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794139) (lf 13556596774) (lf 1794139) (lf 1794139)) (lf 1056879)) (node (node (lf 9731956877) (lf 963849490866372624) (lf 9731956877) (lf 9731956877)) (node (lf 68723839311931) (lf 122607492284424) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 846770192460890150) (lf 7852564549) (lf 7852564549)) (lf 3326229)) (node (node (lf 1261021641035644936) (lf 783712101364776988) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 127008023109831) (lf 122610043666506) (lf 127008023109831) (lf 127008023109831)) (lf 8855513644349823500462) (lf 3490127)) (node (node (lf 221199) (lf 5637668908) (lf 221199) (lf 221199)) (node (lf 1646737) (lf 120955675049996) (lf 1646737) (lf 1646737)) (lf 70926621122665) (lf 13086752803))) (node (node (node (lf 9597722763) (lf 131954482479168) (lf 9597722763) (lf 9597722763)) (node (lf 837769598262853778) (lf 109956800512064) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029609626) (lf 103366038880306) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023615)) (node (node (lf 10403094675) (lf 7600761203478323494936) (lf 10403094675) (lf 10403094675)) (node (lf 68723570745373) (lf 1099000914557960212) (lf 68723570745373) (lf 68723570745373)) (node (lf 66527500738633) (lf 1098997068280528946) (lf 66527500738633) (lf 66527500738633)) (lf 3326247)) (node (node (lf 10537361547) (lf 9150422815860589019164) (lf 10537361547) (lf 10537361547)) (node (lf 14564270277) (lf 846758097832804360) (lf 14564270277) (lf 14564270277)) (lf 7852679219) (lf 3375457)) (node (node (lf 1318945) (lf 138546787287084) (lf 1318945) (lf 1318945)) (node (lf 1089990970954113218) (lf 990910674673303564) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8255135803) (lf 89620667007004)))) (node (node (node (node (lf 1138823) (lf 10939269164) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 100061195714612) (lf 56628540203047) (lf 56628540203047)) (node (lf 65426781003847) (lf 972880883537641492) (lf 65426781003847) (lf 65426781003847)) (lf 114852675792889672658419804)) (node (node (lf 10537246853) (lf 684626313834856464) (lf 10537246853) (lf 10537246853)) (node (lf 2039991) (lf 1135026961187029056) (lf 2039991) (lf 2039991)) (node (lf 1827023) (lf 115461874925636) (lf 1827023) (lf 1827023)) (lf 3162371)) (node (node (lf 86321931657349) (lf 8855274908481676066840) (lf 86321931657349) (lf 86321931657349)) (node (lf 1441222253865320480) (lf 14765514844) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 9224444023324234301610) (lf 990910678431400004) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3350935)) (node (node (lf 85837127663780156267462668) (lf 9150666010240467468316) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1810629) (lf 882798990016725000) (lf 1810629) (lf 1810629)) (lf 64328208916533) (lf 3342701))) (node (node (node (lf 10000375941) (lf 4496818228) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 1080973869248479284) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798002144061472918) (lf 9002956945263654748180) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139104664527069)) (node (node (lf 13892706439) (lf 783705504295010320) (lf 13892706439) (lf 13892706439)) (node (lf 102816351084699) (lf 1117012562409111636) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 129756465823826) (lf 1892515) (lf 1892515)) (lf 3178765)) (node (node (lf 14429659287) (lf 8855401009271242670104) (lf 14429659287) (lf 14429659287)) (node (lf 13490495621) (lf 990896933999181884) (lf 13490495621) (lf 13490495621)) (node (lf 7584211023) (lf 990907373722501202) (lf 7584211023) (lf 7584211023)) (lf 3260743)) (node (node (lf 121508719730837) (lf 138546787024940) (lf 121508719730837) (lf 121508719730837)) (node (lf 16040714443) (lf 81373255860236) (lf 16040714443) (lf 16040714443)) (lf 16712130803) (lf 3539321))) (node (node (node (lf 40133852274697) (lf 113260637044800) (lf 40133852274697) (lf 40133852274697)) (node (lf 1071961176664260750) (lf 981884780365381686) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398212635) (lf 15838576678) (lf 51133398212635) (lf 51133398212635)) (lf 14093889000144529899582)) (node (node (lf 1187981) (lf 1134986279256588304) (lf 1187981) (lf 1187981)) (node (lf 33539064438813) (lf 122609103093768) (lf 33539064438813) (lf 33539064438813)) (node (lf 134156258156740) (lf 990900775847247910) (lf 134156258156740) (lf 134156258156740)) (lf 3473693)) (node (node (lf 119307280507029) (lf 900805692213329948) (lf 119307280507029) (lf 119307280507029)) (node (lf 7896134315035445444742) (lf 1099000918718709842) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13577380161132323242088) (lf 3277139)) (node (node (lf 1319063) (lf 136347495432236) (lf 1319063) (lf 1319063)) (node (lf 50033618231379) (lf 846753699786440716) (lf 50033618231379) (lf 50033618231379)) (lf 1693423836756607080) (lf 89619861864464))) (node (node (node (lf 13624270987) (lf 138551552344128) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 1135017065582231616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389369947) (lf 14496972850) (lf 8389369947) (lf 8389369947)) (lf 9445859000902036996286)) (node (node (lf 14161207443) (lf 83566373732376) (lf 14161207443) (lf 14161207443)) (node (lf 138551150198940) (lf 12819185706) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282196222757368004680) (lf 8117450201319434911804) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3391789)) (node (node (lf 14698111123) (lf 85767544635420) (lf 14698111123) (lf 14698111123)) (node (lf 50033081278475) (lf 118757188075528) (lf 50033081278475) (lf 50033081278475)) (lf 16846332147) (lf 3490145)) (node (node (lf 270365) (lf 837765192095268910) (lf 270365) (lf 270365)) (node (lf 8929206034056095482002) (lf 93468420816916) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16980598971) (lf 89620667170844))))) (node (node (node (node (node (lf 548869) (lf 89620667334684) (lf 548869) (lf 548869)) (node (lf 270353) (lf 837765192497971246) (lf 270353) (lf 270353)) (node (lf 46734814781461) (lf 111060607123476) (lf 46734814781461) (lf 46734814781461)) (lf 16846119099)) (node (node (lf 1155085) (lf 1080983768276009050) (lf 1155085) (lf 1155085)) (node (lf 1387172460461703188) (lf 1117005965339246656) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241820701) (lf 107764756545596) (lf 6241820701) (lf 6241820701)) (lf 8658067521)) (node (node (lf 1220629) (lf 981868287690637336) (lf 1220629) (lf 1220629)) (node (lf 532543) (lf 14966816828) (lf 532543) (lf 532543)) (node (lf 7449960523) (lf 990910677894529084) (lf 7449960523) (lf 7449960523)) (lf 3162419)) (node (node (lf 1286173) (lf 1134992876326354972) (lf 1286173) (lf 1286173)) (node (lf 14698537163) (lf 11945787400) (lf 14698537163) (lf 14698537163)) (lf 16846315731) (lf 3228003))) (node (node (node (lf 1597579) (lf 117658683621420) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1116994970222805044) (lf 1400875) (lf 1400875)) (node (lf 119311441748167) (lf 7748515297854340235284) (lf 119311441748167) (lf 119311441748167)) (lf 139105067245789)) (node (node (lf 3154255887) (lf 9297843639466133225488) (lf 3154255887) (lf 3154255887)) (node (lf 33539064487979) (lf 981894675970031688) (lf 33539064487979) (lf 33539064487979)) (node (lf 23623368736) (lf 134153572876356) (lf 23623368736) (lf 23623368736)) (lf 3260675)) (node (node (lf 85771907383428) (lf 981868287690801176) (lf 85771907383428) (lf 85771907383428)) (node (lf 680003) (lf 15839518828) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 9003002007648207601732) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506497)) (node (node (lf 103914386186381) (lf 95663149137964) (lf 103914386186381) (lf 103914386186381)) (node (lf 1941645) (lf 118759872757768) (lf 1941645) (lf 1941645)) (lf 139104933028069) (lf 3482023))) (node (node (node (lf 1006706695) (lf 1135007172595253302) (lf 1006706695) (lf 1006706695)) (node (lf 1351112876580225036) (lf 117653516222516) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 136903761928345) (lf 9003001981259928535060) (lf 136903761928345) (lf 136903761928345)) (lf 9445872513900345131196)) (node (node (lf 18143082815497) (lf 963849490866274320) (lf 18143082815497) (lf 18143082815497)) (node (lf 9224227824150620029082) (lf 122607492390962) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 16376332404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440913)) (node (node (lf 14429905047) (lf 837755296490553372) (lf 14429905047) (lf 14429905047)) (node (lf 56630687948871) (lf 122610043617348) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194343) (lf 1099008065946943596) (lf 16175194343) (lf 16175194343)) (lf 3244363)) (node (node (lf 8117414157133615939724) (lf 900822184887795756) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113813078204559) (lf 93467883945996) (lf 113813078204559) (lf 113813078204559)) (lf 16577880247) (lf 3416479))) (node (node (node (lf 1138699) (lf 5637693504) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 1080966172667019322) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 108863060230186) (lf 138003542139091) (lf 138003542139091)) (lf 2105535)) (node (node (lf 3422724115) (lf 1134986279256752144) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311925) (lf 14966423564) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912794663) (lf 846770195413827626) (lf 6912794663) (lf 6912794663)) (lf 3440927)) (node (node (lf 972865490711134356) (lf 1134992876326256668) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 57729259987013) (lf 666609712007053320) (lf 57729259987013) (lf 57729259987013)) (lf 16175194349) (lf 3424599)) (node (node (lf 1269903) (lf 1080973869248479276) (lf 1269903) (lf 1269903)) (node (lf 63227757748243) (lf 7305793435686459179020) (lf 63227757748243) (lf 63227757748243)) (lf 17249018073) (lf 981874338628845584)))) (node (node (node (node (lf 286739) (lf 95668450738220) (lf 286739) (lf 286739)) (node (lf 10805780625) (lf 1080959575597252654) (lf 10805780625) (lf 10805780625)) (node (lf 64327672045589) (lf 9932963860) (lf 64327672045589) (lf 64327672045589)) (lf 70926889558125)) (node (node (lf 9887580933094851559428) (lf 5756068777307456864272) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 65424633258023) (lf 131948912214080) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353243) (lf 14497054780) (lf 16980353243) (lf 16980353243)) (lf 1056881)) (node (node (lf 46731190542357) (lf 900803493190074392) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564859) (lf 13557555274) (lf 1564859) (lf 1564859)) (node (lf 16846266603) (lf 1062952873401057340) (lf 16846266603) (lf 16846266603)) (lf 3359031)) (node (node (lf 33537050976269) (lf 9298059818845317169180) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663173) (lf 14093533192) (lf 1663173) (lf 1663173)) (lf 2007157) (lf 3178857))) (node (node (node (lf 1089541) (lf 138549404860460) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 5637668916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311441649815) (lf 9002893894868871446548) (lf 119311441649815) (lf 119311441649815)) (lf 139105067049149)) (node (node (lf 5301985295) (lf 702640712344371216) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550600218) (lf 9150566955237920948296) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 134153707094086) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326211)) (node (node (lf 3691192343) (lf 900803493995544600) (lf 3691192343) (lf 3691192343)) (node (lf 1728707) (lf 122609640030246) (lf 1728707) (lf 1728707)) (node (lf 16980484331) (lf 118760544206918) (lf 16980484331) (lf 16980484331)) (lf 3195205)) (node (node (lf 103914654638229) (lf 109955995041836) (lf 103914654638229) (lf 103914654638229)) (node (lf 1062970471896088716) (lf 1062958370958917640) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 138554908754148) (lf 3277173))) (node (node (node (lf 4765048839) (lf 1080966176089964602) (lf 4765048839) (lf 4765048839)) (node (lf 25841409253391) (lf 1135026961187029044) (lf 25841409253391) (lf 25841409253391)) (node (lf 1117012018962432152) (lf 12616957990) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 9445872510601273245884)) (node (node (lf 1224996691971784712) (lf 900799095143661584) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35738222026805) (lf 1564680) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258181) (lf 15838576744) (lf 7047258181) (lf 7047258181)) (lf 3178773)) (node (node (lf 18143619751945) (lf 1080949679992438812) (lf 18143619751945) (lf 18143619751945)) (node (lf 127007486189767) (lf 1004418178912763974) (lf 127007486189767) (lf 127007486189767)) (lf 16040911055) (lf 3359055)) (node (node (lf 270359) (lf 1135009369000722476) (lf 270359) (lf 270359)) (node (lf 1695889) (lf 108861046964236) (lf 1695889) (lf 1695889)) (lf 9150697582724241866934) (lf 3383707))) (node (node (node (lf 2885804043) (lf 119857706909760) (lf 2885804043) (lf 2885804043)) (node (lf 102816619585683) (lf 981886979388637242) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675210) (lf 11409358890) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056383)) (node (node (lf 5570256915) (lf 6715317487938654404632) (lf 5570256915) (lf 5570256915)) (node (lf 33538661785629) (lf 14966489108) (lf 33538661785629) (lf 33538661785629)) (node (lf 66528037642343) (lf 891806191687614506) (lf 66528037642343) (lf 66528037642343)) (lf 3162407)) (node (node (lf 6107144219) (lf 7379535384781250838556) (lf 6107144219) (lf 6107144219)) (node (lf 13490512069) (lf 118756651139080) (lf 13490512069) (lf 13490512069)) (lf 2105585) (lf 3391835)) (node (node (lf 1564823) (lf 119852807913516) (lf 1564823) (lf 1564823)) (node (lf 120410953375891) (lf 972886380558991372) (lf 120410953375891) (lf 120410953375891)) (lf 8389615675) (lf 89620398735384)))) (node (node (node (node (lf 1204357) (lf 100066497314860) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 981880382318870574) (lf 417827) (lf 417827)) (node (lf 12544308438262509879316) (lf 891794094777745428) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 68727329366077)) (node (node (lf 10537246859) (lf 6862873421732043227152) (lf 10537246859) (lf 10537246859)) (node (lf 16577388723) (lf 1135024762163740736) (lf 16577388723) (lf 16577388723)) (node (lf 138553297944732) (lf 134153036005436) (lf 138553297944732) (lf 138553297944732)) (lf 17249050865)) (node (node (lf 83418980840614172431630340) (lf 8855256894083166552088) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1441222253865320508) (lf 1769535) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 16846250187) (lf 8117513256112264724548) (lf 16846250187) (lf 16846250187)) (lf 3391803)) (node (node (lf 85837127537679366701088780) (lf 1116978477548601372) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14832722117) (lf 15838576648) (lf 14832722117) (lf 14832722117)) (lf 68727597867061) (lf 3195245))) (node (node (node (lf 1409392645) (lf 102265520603188) (lf 1409392645) (lf 1409392645)) (node (lf 1053944579064422562) (lf 136347495432244) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9076798002144061571270) (lf 972892978165727252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304224653533)) (node (node (lf 11745222795) (lf 900799095143497744) (lf 11745222795) (lf 11745222795)) (node (lf 103916399583387) (lf 981902372551442516) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876131) (lf 14497235026) (lf 1876131) (lf 1876131)) (lf 3227913)) (node (node (lf 10268893331) (lf 1080947480969510936) (lf 10268893331) (lf 10268893331)) (node (lf 97926681115941660810297348) (lf 1004410481660166204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 990910679370924114) (lf 1957999) (lf 1957999)) (lf 3342661)) (node (node (lf 121508719763613) (lf 119852807651372) (lf 121508719763613) (lf 121508719763613)) (node (lf 1504262753983479822) (lf 120960775323656) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 8121147447) (lf 3424633))) (node (node (node (lf 13745036271623) (lf 109955995164736) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745452175) (lf 927841584031465526) (lf 11745452175) (lf 11745452175)) (node (lf 51133398278219) (lf 1769510) (lf 51133398278219) (lf 51133398278219)) (lf 1007735)) (node (node (lf 1187983) (lf 981863889644290064) (lf 1187983) (lf 1187983)) (node (lf 33539064504365) (lf 105015977410568) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443613413) (lf 891816085010481190) (lf 16443613413) (lf 16443613413)) (lf 3424537)) (node (node (lf 1261025489527685128) (lf 7379481341585722294300) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 118211393151111) (lf 1099000918181838922) (lf 118211393151111) (lf 118211393151111)) (lf 1974385) (lf 3539279)) (node (node (lf 188431) (lf 117653516058668) (lf 188431) (lf 188431)) (node (lf 1974417) (lf 9396092940) (lf 1974417) (lf 1974417)) (lf 1693423836756623476) (lf 734172510832263184))) (node (node (node (lf 10403029131) (lf 136350381572160) (lf 10403029131) (lf 10403029131)) (node (lf 1089973376620322978) (lf 981894675969933376) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956382669815962) (lf 107764085456946) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1958111)) (node (node (lf 12013707411) (lf 8855139800492854706200) (lf 12013707411) (lf 12013707411)) (node (lf 139100906021021) (lf 516134) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642313) (lf 7305793462074738245692) (lf 66528037642313) (lf 66528037642313)) (lf 3162411)) (node (node (lf 12550643867) (lf 9297996768450533867548) (lf 12550643867) (lf 12550643867)) (node (lf 118760746303684) (lf 882786895388639240) (lf 118760746303684) (lf 118760746303684)) (lf 7986896947) (lf 3408225)) (node (node (lf 2214830105) (lf 1117012562409111596) (lf 2214830105) (lf 2214830105)) (node (lf 981902380672499858) (lf 118756651892748) (lf 981902380672499858) (lf 981902380672499858)) (lf 16980599027) (lf 89620667072540)))) (node (node (node (node (lf 1204359) (lf 4496818220) (lf 1204359) (lf 1204359)) (node (lf 56628540137479) (lf 963870381587218484) (lf 56628540137479) (lf 56628540137479)) (node (lf 47834326425623) (lf 8117414150532183326740) (lf 47834326425623) (lf 47834326425623)) (lf 114852675792889672658419772)) (node (node (lf 702640716170477700) (lf 7895891089861657165840) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16711606425) (lf 1117024657037197376) (lf 16711606425) (lf 16711606425)) (node (lf 23623368796) (lf 14497120324) (lf 23623368796) (lf 23623368796)) (lf 3187075)) (node (node (lf 702645114753925252) (lf 900803493190172696) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1597507) (lf 14967079004) (lf 1597507) (lf 1597507)) (node (lf 1941613) (lf 118760409989188) (lf 1941613) (lf 1941613)) (lf 3375425)) (node (node (lf 85837127663781805736230924) (lf 95661001654316) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1941701) (lf 891806189405683720) (lf 1941701) (lf 1941701)) (lf 112434676557187077582389332) (lf 3285391))) (node (node (node (lf 13221601413) (lf 13086752820) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898317) (lf 1117002666804314164) (lf 33538124898317) (lf 33538124898317)) (node (lf 9076798001593970114710) (lf 990910675210174484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664527037)) (node (node (lf 13892968591) (lf 819734300642934800) (lf 13892968591) (lf 13892968591)) (node (lf 138001260109995) (lf 1135026961187029076) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 134154512400466) (lf 1990891) (lf 1990891)) (lf 3244301)) (node (node (lf 12282159251) (lf 8855419023669752184856) (lf 12282159251) (lf 12282159251)) (node (lf 15369543813) (lf 105015977771068) (lf 15369543813) (lf 15369543813)) (node (lf 7584210991) (lf 9003002015344788996178) (lf 7584210991) (lf 7584210991)) (lf 3293511)) (node (node (lf 121508719730829) (lf 100059853537324) (lf 121508719730829) (lf 121508719730829)) (node (lf 13893197967) (lf 7231790286609372577804) (lf 13893197967) (lf 13893197967)) (lf 16712130791) (lf 3187075))) (node (node (node (lf 9740205138888510980100) (lf 113254932701248) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433745) (lf 900822184887844922) (lf 1433745) (lf 1433745)) (node (lf 67626072694859) (lf 16375513126) (lf 67626072694859) (lf 67626072694859)) (lf 2105595)) (node (node (lf 1319057) (lf 900799095949033488) (lf 1319057) (lf 1319057)) (node (lf 68723570860077) (lf 122609640030216) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 1062958370958917670) (lf 1892455) (lf 1892455)) (lf 3490077)) (node (node (lf 14563877015) (lf 927827290380206108) (lf 14563877015) (lf 14563877015)) (node (lf 8486430125394151096454) (lf 122610312216668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1657386792662171752) (lf 3391829)) (node (node (lf 1319055) (lf 138546787123244) (lf 1319055) (lf 1319055)) (node (lf 47834460741651) (lf 6936777489418304241676) (lf 47834460741651) (lf 47834460741651)) (lf 16712130805) (lf 107212047908880))) (node (node (node (lf 11476885643) (lf 927851485340483656) (lf 11476885643) (lf 11476885643)) (node (lf 33538661834773) (lf 113255335444544) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241869853) (lf 120958225186866) (lf 6241869853) (lf 6241869853)) (lf 2105473)) (node (node (lf 12013756563) (lf 819738698689380376) (lf 12013756563) (lf 12013756563)) (node (lf 138551150198940) (lf 14966669354) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925227) (lf 882808888037507132) (lf 1925227) (lf 1925227)) (lf 3457325)) (node (node (lf 12550627467) (lf 963856087936139292) (lf 12550627467) (lf 12550627467)) (node (lf 58829979607051) (lf 990873288056143880) (lf 58829979607051) (lf 58829979607051)) (lf 16443662547) (lf 3514795)) (node (node (lf 2214797329) (lf 95661807009838) (lf 2214797329) (lf 2214797329)) (node (lf 51132995625029) (lf 97866467393556) (lf 51132995625029) (lf 51132995625029)) (lf 16846315739) (lf 85766403784732))))))
set_option maxRecDepth 524288 in
private def p27139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x362a6c3c21b1b0d36ae1848daa8f830c8c3e04d638926358a12ec31304b90f2624e83c8846b086411a4239843208e211bc219046d11be24c846e871b0cb41c645b1843616c214cc31105310fd619783f485970c3c16542c5861e0b12161c30f058508ee10c823a9abf08646af4275843609d213cc21b04f10ff619783fc87ef0cbc1fb436186560d8221fc49b087d10f624d843c8877126c21d427d843609f213bc21b04ed09ee10d827a847b086411e436386560d8a1afc32b06bd0d6e195835a86bb0cac1ae43fb865e0fea21bc49b086d10e624d843888ef126423b4473893211ca238c49908e111d624c84749bfb0cbc6fe4de9843237a26bdc49b1af5369610d8da49c8706f40914e4182a638fe3bc86d78f721b5a372c6e503b138f62428e169c77068c0f94e3980760cda3b5c77f0ed51c463dc87109c6f05dc0e04e358b420cdc719c7350f6138c60738d009c5f095c03d82389c5b02ec05b802c866f0c8419b4e2b8d26128a714ce29081210146144e29986e104468a43f9865e0fe2713c2e91c4b121c70b4d178812345a711c41108123462710c68b1c2a0f743b6876f0f9e1f1c3ba87650946387e0e784209c3b1a2c70dc4871a7e38660fe878103321b8639586e0832f066412281969c2f08246fc4e1582e217d4709c3dd08c538462fe82c49c1f02346d981969c1b08cc1624df39be6327460184031941382e24d84489c13151c2a284c69c0f1de43dbc7b90f6d34fe0fe84870945349e6238d27080e34fa682c6610cd21912680c3210076045c5da833687f3162c1fc4975939a26144ba82d112a1308e6118d05080e34021fcc10307f138161bb83bb06c537e634984a31b5e0c6a4e6cdf913ba0b4c4e64d6f807a35ba163c30f058d1bee38e86fa9c0703e41fd4e01996e0ffc64f4dff893611326fec49909360fd2135c21704d537ee2038baa9bf30b741748a689bef0cbc07c83f89beb17f41634df39be630241ff8c0c9be710342038cb89be30cbc1fc47a180c21e4e3c986b98ee61ae2380c7a10e0115de053825489cb13942bb828f095e0894356878c9bdf083417b84951bd50b2618782c89bdb0c3c2fe82c89bd705dc0e34de98a36020c11d4ddf9bbe08b26f2c4cf09f915362a8854d098d0cce1908332845b0854035822c9a3f0ddc1e083629a23379468f836b1a211bde12186f69bcf356c1bb4de586da0da46974de386da133c19b4de1877a0e326efcd890d79377634186209bb704f421d4dd98072374a6ebc1db03ca059a6eac30f0afa16041624dd389a60ce237bc4d30a0a0c8410a806b007208b437b83388e6b1dcc39a46d38ee61b4a6e8c6410b552ed639b86d58e3a1b525d9cbb3081e100c5da4bb3976610245dc4dcf897212ec3044dcd822606626e5c53f061a029c12943198d0e0c62252c68f094937266db86950cf91c1e3df87069b8f32942688ca69b8b040c1fe429186160a426e1c6b50e5d36b61838dac9b8300d419a4dbf8656014405f83629b7b1f3c3804dbb8eee1b6e3e386da9b731e843a74db78bf217dc2634db58a2615526d9c1d5019936c62fd84930c9536be393877d8efe1df26d6c209063936ae2fa8171055936a618786050a8a19f26d3c499061e181c33e4da58b16040c13c41cb8af6131c2df85ac839307240ed81ca9b3712bc6cd852a9b470a0c20880e702311f06273804f06951ad63e086b49b4317f433e4d9f8d2e19126cec6150a55366e3ca87bf0f05366628185289b2f027c0d081ad03e5365619a852b1b271cc43ccc7b30f31364630b85a28def364437b47438e8636463df872c9b17135401d84110671361e2c4860704f5360e20480e9023135ee2e6814708751b463cf86d09aef1b643bf87ba825317ec23941238252005c0914d6f80f2027a6accd5902c2047a6acc05b03e6056c08f473f8a0614aa37ac4c70aaa15f433e405b81ea03cc0f94007800e016c1d0805b006a361a378c4350b9d001627180050ddf13f4327cd8b0ddd016e01a80311aed001e05380a900b6193c1d080068d4712742a983c8800f00d40038003072a35bc28183830e8a1a8c378800518a1193e1d086f48c9b193432f864e8deb00d465146b184363562356c6b10de91a7e37983418ee61cfa02dc0a700b602a40188bc51af6138c00286ef0de61a7c356878f0e7e360c1a047a18f9e1e826c7c6f10f821d126c6c7bf0e851ce634f8738800b001400084e30445362e3df878e9b131efc37b4d87874e32926c2c023024d1d7609e81f28d531aa43ae4d83800e00046c0c4e106911e4635187908e771a8c39d4341806a00c4019802f177a2f345e7832906de0d0426484fd0ba22f4c0b184529aff1d1c3d9875a9afb0ca41a04d7b80622f5a6bcc7c10de135de5e6839f17b135d607b81268e971ab43a54d738d12175a6b8c7bf0ddd35be1d08c9a9adb03e40934d6b8ef61b263d386c89ad305040a2802c9acf050c09f802c9acb04e409b802c9ac717ec0bc84729ac3029c067431b860e0c6a6afc07b04ae08f22d8c0f704f116ae2d884b50b55272e6af82e3059e272c23d89c89abf357c6b082d708f627626b0c47b14c9357e4ea8d5d85ae298a6adc36107960d8a6acc0f70b0209e26abc1dd03ca071a6aac1df03ce071a6a9c6670cbe05dc1634d51807a049a6a7cd4f1aa200c45de4d5196e6353e019803716d1) (q (ReplayFast.packedGroup 6 0x5dc6fa4f0b8b0216b2784c16f09023732783c38b030639ec1644f0583ce38bc16447d38fa63c0e6b580cc9e0312540bc85fb038e0e5423a4a518d1e081c52846e98dd20332745c2071d16033a51fc1f9021a017451f81589def3bdc0be82749dff012c1124ef79b4a3bdc13b4efd8a3208ea77dc1fd0fa53be62f686229dc33b840cc4d8781ee09ec6c3858b08e53bde2c484729deb0edc779c7530ef53bc61348daa9ddf09a41564eed890a080c6f0470d8e1a1e02775c0f704e93ba60a3843c9dcf12147304de1894637843104de38d0a378a772c32f065a11c2771c5bb05210e2e1c5818108e93a6600f811e8ea33a643a847578dce1d5a770c6df0e353b7e0b181229cc314947304edd8096138c6cb4e8d8a7a3a3276dc03d013d3b663c887849daf1b0c39b4ed589fa3b4e3c8872e9da3342c60e841119f53b3e36b872304a539ae2fd8e6a9d9312cc25f85ac9cf708e411a851b1cf53a9e3b387789d371dbc3bb4d0f8636066c36f872694a702a40664a518a7a1b3605486cc946f1d8c3ba84a692cb16142e748c991920f5c4b249bb82da26ea380c7010ac1289e0b98175005925964b28209146d26ee1708ea692cb23245288e9b1a1e2594106809b146e0c544dd8a53144d3aa6097815692cb29446878965146e3aa418a4d0f8d1e396a522c57f1bed1ba636486e8947f1b1c0674a0582ee37b2464cec9140a232476483cd148a0f4c51f89bb0ada081c74d8d0f1d9a1a4c51b4ecd840e129a687c54301521dd43bd8dbd0e9e1b2475b83b9019a033c121836b047e343a765ce8b01993b26528868f1192081c72d8e45146d3b1e2538e3f02b13b1626d85ac9d871984334864a9d8314ac75fc6c30f39294e23c84951bf20bac5294ebd8b8a19f275dc543076d3ae62c2867c9d6f150c1174eb58aea1e0a513cdeb05a2289a759c1e71bd93ac617683069c0b38140664eaf814e0332756c67104b93aae34284a29d530ba44dd4e8385da3a0a753c5ef055d3a9628882369d47136c6be475d89361d72750c6870636188c3cf87209d3f047408d802c940b09845024e9d84520aba74dc2cd1cbe28da74cc76708453a5e02e80ce9d2b17ec749c1791cd5388671085609d23081c02e8e8f894e38fc0ab47978f221e5a746c379076d39963488e648d8f1b5c3634e8b9ad6129a744cdbd0d893a1e05783b89d0b122472a4e8383f612246fc4e818c0e11da72ac1fd011a391c72a877b03aa1b240664e7f8b7604d42114e538a7a394a73ec0a70d970c6c36580cc84e718040bd8273059539967328e350ac139ee0c184748f971b6c37246e18dc21f2a73cc1710bea0aba73bc19b0dba033273ac1df03da059a739c13102ad39c60bc84749cdf14f41db4e6d8bda1192735c38708e939560fe8e549caf395c1db4e618d0639847234e69870e399e0c1860708e91596338843c8abf159432a855e9ccb07ec7314e618eee1dec3cf87a51cc1398e348831a9cc3188c32c85608d971b2c3934e5f84123976349831b1cb71c9c72cc77d094d1bfe37f87249caf0de41d74e559c8e36ec0cd4e5381520eda728c6c9019d393e3d285629c9b17ec23a4e4b8a7a0d141dc4e358e521eaa710ce0d094d384e0b785ed1c25383e2518e0d8efa1ea2702c74f0d8909562a182548dbb1b2436e4de38946188c6f0c79f0eed374e7238dc19ad6033a6d1c09b0385367609881529b2f1aac3754d9583b21e2a366c0cd0ac21b343d54d8189aa38d26adc0a9019d1f4e342848909451f46081858b04f51f3e009801f024d1f360fc8e0e8f8f00f46cb47c5865a38123dfc32d1bc11ee61908d948f6716d471044e5842613923d7c68b09451e9e2688d9c8eff0c4c7064577806a378a18cc30d0aed0c1e18383188ee70c846e94755864237021a5c3231b010c7601d8da284a70c1c18e422f861a094a10ac215045d0c2e191834a85270c2c149422584260892111c21304450886109822084ab0c3412a4383864a0e0a155c309055509b610b826c862f0c1c18b4315860e0c52395c32b1ab50cd6190833486730c8419c43eb864e0faa1a4c32306910fa619383e88dcf1cac37347298e561ca2386c72b0e191b3639586cc83b31dfc0ec46df8efe1b7a38ec77f0ea91b2e3bf86ca8db31dfc36c40118e3a0042361c71d0d851aee38e86ba8e131c7438446ab8ee61aaa360c7730d811e963d387a48ea71e9c3a946ff8f4e1bfa3b0c7b90ec11c2e3dc870a8ecf1ee43b3479f8f8e1f123b7c7c70edd1d7e3e3875e8e2f1f1c38b46fd8f8e1bf23c4c7cf0f111abe3e786ae8edb1f3c3b647638f9e1d8a3a7c7cf0e9d1c563e787148e1f1f3c387478d8f3e1eba3b8c79f0ee11d1e3d987468d7f1ecc35f47838f7e1e0a34ec7bf0d391d663df87588cbb1f4432e478b8fa619723c4c7cd0cb912be3c484ae8f0f1e1c25747858f0a12ba3c1c783095d1bb63c684ae8dd71e2c25741d98dd60762374c6e903b11b9e37681d88dc71b9c0ec46af8dc60762008c6af00211aae35580108d4f1a9c00846a58d4a0042350c6a100211a7634e80109c930eec1c642ad86120ab2157c309055d0e061928380870b0c941c243ed864e0fb2717c2191c5d38ae1048e2a9c230c3c7084129893204a26edc49b1bb537d61878df49bdf026c6f74e03865e380a723c207094939163498dac9b8b162c6e24d8b8642) (ReplayFast.packedGroup 6 0xac417d4fd1893612646e24fcf8936126424e835b06ba12e400e838c9f9b0ac417c4fcb85320a8a7e4c0f702493f1e2c085ae9d6f02bc75b4e4f8a620f625dac3a70c892d860fe8b3509451afe5da81148d6f1afc35b4b5f8d2214f410286ad8d5a094a5a8c68f1c8e2cd6706856296631afc3524af38d220c5a356ce4f0e4913d61b2849b093212745b08ae109e213d41b6836b168e2d441ae835b1662011400e801f097212ec109838d07fa2d545ac839d073e0e841928b5f16c62bac22b8503006201b41c2874d0e961ab400886eb169203a4078857305162bcc59a86b116c93f1624d84991f8537f62bf8dfc9f8703e41fb4dc5865e3712366c1ff0d993f064cc8fbf88fa264a7dec60703060b227ddc5031f57134c7d54fb9890a16543d78e070bad368634b8da09f6f3b4c27d4fb581fa37c27d9c04f04453e9e0368fa69f632e1c1418b729f5f0a941164f95897e08ea7c8c5fb08dd3e260a5844c9f0301b40484f7d88a63ccc34c867c9ed705940af81f29e67114c2e0844a9dff138c02582229b230ac413d4d0f80da343a6bfc4e106d601341a44d0f8a060e0a116c505048608b25a4c4e31dfd2bf6270836b09f928666bc86a0822f1b5408b49fd8b9a3cca076c0ed0bad2306357871e8f6317946e84709879a0992376c1fb1a1d1b4e078857907d91b4626b85ae89930db4030439b8a0a14aa182c2d513590a9e25985ac843b17942d540ed8e521ef2039c39b16022c245728073160a03b4576803b043a101c2088b1316522c642bf85e50b5a16ac26484b309ae182c5678f8916422c9457e836d048214143dc421d960a09fc0738b0906422be4187831106263dcc57e82a713fa286410e8f9516422b3c1b685771a021cbc0a587910546174427e40ed873601cc5828b0101da0a046bf40ed87362c0407685751afd03b60398b0507362c045848ae51ee62bf41538f9506422be4189830f13fa0c4450c828d043a093c5108ae504260c147be80dd164a230428282050dd203b413687090dd919ee3de831d8e52094a17fc68d04a501ce1cd8b0116120bfc58980f10af22b945a4830f1ee60bec17c8afd037206fc576831d00e62c9218ec66f0cce147c368864485ff2b9433d8ae51692039c18e87b10da22ca42ba828305fd1b4601d80e716920c3c18882fb05f21b440c387370daa04540a58f9105450c7601d830f0da61cd418e8b2905f61b4631f877316490c76187831d030e0be217fc4d500760c3c2d1860b05fe061c08cc1190da21ccc19c4b499692101c2028aed1aff2c647b58b2896932c4c1878b49163a06fc17c4b49881a19ee576803d0cf529be18782fe942f12cc7c6467b837235b21d6c6ad0e6d0e6e5a4867b15c901ce1d6839b163a2c3c039850b08ae0fb46bf83848cf73dd41878311062609d4775827701c2008c25f8581047a2bf46c882fb16262c2457684070cde0c3c33d866706260be40df8d63163a19141cd8b0f08ae29bc50b822913dd36465948b1316122bb40f081e9160a0a147c08d91164a0eb458e81c50c32064c4b34f818cde199c32383ad0c913646208803b061e0a1430b8d91145228e43d882d31f013eb66b8822296933eb426684d516913eb618783111ede2ca2294c5050a513eae19c8d930a513ea618783111edd364620485731b213e2618783131f111e9e28287a69f4f115c1c24fa586d63e3a7d1c06d07053e861ba8d7c9f3f138427d4f9d802635f237cc6f90d823db27cdc0e701d22c047ba8b129f3300d419b8dc300bd3e5e1a086ea9f2b2c842678b088ed30db46f247538ea61da27c9c1311e5a35de6bb81529f23179458c4e31882238c27c7c04d00c13e3625f85a89f17004c00f81249f1301e411e4f8780d602427c2c51b010608f27c1c76b0f153b6676c84fc9f031b4c08c4e5980662bb2389ce590e253dfe39d86a09efb0c4c2b680dd04c93dee2e884529ef301b40494f77884e112a7bac30f0622040c2c5827c9ee70c3c1898f629ee30c3c1898ea49edf160413b4f6d80d6024a7b5c31102c63da62f282a29aa306ec6a84f678c7a16aa7b2c95b12b20b544b34f6380f208d27b0c36b09c201341854f5f862609927aec4271bed3d6e07c81249eb3052c7abc5d1054516862ba85a09eab15fc7014f53861217bc3c44f518d221b2e10286ca87e312ec1af83f1087d3d3e104820711a13ae62c48eb89e9b17bc3114ebb815e3aea7a5c13d02cd3d260ea80ce9deb081c0548ef5094d3d1e04d820d038d0cce025803500c2370c1994f4582621a2c7a1c20302a61b5c3bc84a69e83060c30384729bc31a146f040b1816202cc01642ad82da17bc1564f3f8b960a6279ec68508fa128a529c20714a53cee2dd813505253ce609885b508413cde29e85609e6b04bc2db82929783064c0ca8bc09c3f16d479687bb0efa1dac70f84a69e67051c21f4f318bda378a797c20302ad3cb62da85d6938704bc09889c29e5705cc0e040fd820203f40f94f29838e37ac0ba823a9e4f1a2c747c2031d1d0c1e10082e7060d3c96187817703e53c8e0bb82c89e4305e41c484749d5301747544f1f84121c7c18a4f1d9c66167a771c1351dc53c6e1148e789e3306bc02d4f178082049278ac20904520b442fa8171062a0abc789c7170e413b5676a83349e23144411c4a0585ee2812787c20906293a562478e949e1b))) (q (q (ReplayFast.packedGroup 6 0x11ca802c05306b9400e0f281dd03850fc600f814107e13fde289838c9feb12441fd4fe989d20d7a7f1c6790ce2126c0a2843d1f9f01440f94f9d981609fc63e4f93824a070a7c1c40b082231127a2c4e304453c7675c827a816b127405a81f29da708040a94e3988fe128a47cc8f90222265a715ce2b1c7228bc08689229c73044c087890c9c5723c44ad811112f937961ee84811871152e2a584c696cb029c7818e4696c71494341856096b702a429e83b896af01e411d4b538cc619ac3224b4f8d2a17a25a6c53d16a12cbe0b78ade965b385474d84a095c707f40cc4adf83fa066a56ec68b1e5909ae2ba826a946f1a2c1018a371e712b6e1418b0295b30d9c71c4ad58b0216a23b4c4d70a221da2569cb0304fe2c1a565c72d06692b2624d8fe906ea0a842244ac39bfa100c7f08b58954b3e741ae47a786de0f623b4c63f0a691d5e0dc81228e87126c24e837106b51bde13083d88d6f35c43594611807a04922f9c04b09fa193c11145d580f208e22e9c5e501d5150635d87408a17135c2d6404784c614d2005c00b07262bbc593800b1fae2c8c57f8047163e142c1c78b0a8a171414121806b09960c8401c850716563f1458a83ff1bb21bdc39687370e620a943ac86c30f32107c049852b1606120c36940479fae2bfc1cb8b0b0072132c023833506ca0d9c1b68fcf15b5011e282824300d600e402345099da63792283c32108161e9c6c98dd8895b008c08f44ab8e6e1b0c7c3448d84ba09921f4c0f104d9011e24c83e88017002c588839d1616011c568445986da1d521f4c7370e621b0c3cc80930a56061c1da40479646011c00583e9164e140c0368459099612641b687550f721cdc30586c30126061c24b445d873a2c2a023c3e9164e002c1ce82451646132c0058aef08b23f1424c8b0b162a2c1c0de84970c161904595804708ba10142b98f1c88b30e7422c445d8ba203ac58d445980722c2a1f4c3a300150636288823a808f199424d8673031a0cd42f48365008d0e062718afa831b0cd40c683651c150c2e104869304a636bc715418d968e2d945ac84050671002e0058aee81df03bc55e418b88ba03be23f8996808f058c225400b963e123400580471f8a3fdc5b2866d0cca12645ac840108ae0e7c3228fe316c503ae0b18dfe808f3fdc5aa400b963e1234585800b16222c8c26783211f8a01b40778acb16ba03ac205836d0aee011c39687370e5e35c46c686c30f220e140c68b2f09c6012c5a48223066613f427d85b70a7e04bc2ea845a81df00e41ff8fa70e860ce2075cfc515bd002e58f848d16362c2c5918fc50956002c5a98b5d00da140c283850916b62b7c01c84cf08160ce439787910e6e1aec39687391f8a2b2c24e836d01d6030c2b683d906e62d3c026830b09fa01842e985d51f063ce2075c40b008e00e426783390e6e1b0c0c6836d0e5e1e44565808f03161da47cc85d30baa01246ca404786da133c02385f2801712b458f848d16362c2c01c8b23099e0ffc19c872d0e6e1ce43ac86c307022b245ab8add06da11641f6800d001603ac07783e90a82063428585f3818a3e62285c757076d063601c818d018e023a1f4c499093a35fc1f48aa488b30db45648039099e0ffc19c872f0f221cb46b884ab0be61164596804b1692088c19984fd1f3213ec2db853f025e175406280c71b290fa61b98b4c87032c7c2468b0b00722c8c26783ff06721cb43ac84ad095601b422b83e907da002c1c08ae30e5e1e4439b86bb0072133c1b6876909f61adc03086891f250e062568b1f16362c2c1ff80391646133c19c872d0eb2115c1f680ef07d204cc070800b1b1a01b41c08ff50a161cbc3c887330f1a1cdc36184ff09562b0c2cf861902c61da456a8ad915a61844158801504752b0e26783390e6e1aec0b185d50ba2126c22883d506ca12647a288a10152081c25380610eea2b0c35746118b3e184408f8187011e40060548e8a801f115c1928fa70e921d2c35486eb001e0fb235bc18d018e1adc04746a7864a3fd407886a688bb126455e445b88ba116c6ca4ff782c63fa2246cb2315de3fdc58f848d1ffa3ffe1ff8b0a9ffb37f458a448d962237f42468ac788ae2c523b8c5110a69123604383af09ae2c440368dfd158e2d14267803906721cb43998d8d0ee20e1427f8ffd091a182c7f84ac79616127424c8ab3010e0ebc26b851f162201b42c781e303d6133c01c83390e5a1cdc3998d8d0eb21b0c3b88fa71fea12b428483ed01d603bc7fe8993091a023c0e3860b0d0a02a410382cd0c3e16bc3e48581158e07627fecb110a0e126404383af0a3e061c0c684891fb214c455d8ffb8d1e38827fcce0d0ac13fde26d80411afa0dd458d4ff588ae1b4a7f9c0f704f53fc62b685349fdf3db476b87728d6f1adc02f46e78dce1e042504fed809e139c1a446a78d521a9a7f4c49b1fd13fae35287471a1d3fa61ba844a9fcf381c2ed4fe58262080c342875b9c82128a001c5030eb61aa43a38733070a000c3b94fe38c2a2afa7f0c5e506ea382a7efc4db1f4301047d04fdd86de35f27edc08703c607ac24c81070322070c22b840313251e9e12187a6822f045c39b4fd98932266423f8abe9faf126424e8fd58106146c1c6441f81ee10762c0827a876b182c24b43b3883e10741da83b31b2902b600e809e815702ac056869c9fa7) (ReplayFast.packedGroup 6 0x55602e8154a23313a42aa5117869a10fa88ac2d905b6261a889d0c9144a16b2888c20103ee22b2887c5ed14c9443610484a6a2170d7c21f51098f3e18727f3c68b0b6a3f9a883c10307f544161ab805497ef140c6cd4bef97de0dac5fb47b98a0a1ee21f4c57507d1440e1b38c78a20316b432250ff821a3b82641cc110506320a86ed0dd211143f65188a211466385451749738b0209e249cc973146a299c16c898291f324e447c40b381660152076c5b501d943e610490f8a1f7039c34e50f983fa080c47850f79a1233ec1b68ba6847b145411e50f588fe121c553508589d20d6a512c4b1144924e68428113127143ce6548b9106d6330a4bbc2cf05ca0b9c4bb4cdb89c6336a68fcd1f09d20dda512c4b30aa9287e2da8a1e92e725cc4b182d3144925ce17282cf12e543c603b807503e543be01f809ea1db004c00a80c0a1d703fc1598274a1d301441af4f358b6a0d1479a8422a1cf145411c50e580fe07ca871c4c507f543864ad859912f9437e10c821b10de418442450dd8b1e176286dc01d06bd43660958298a1af408c2ec50d58a2a08da70ec76b0e4d074e72081d3021e3872869c21b053143461728f088eb71a143ad50cf8e3a1c9a866c345094e3bcc743402180420d7a865c1fb05ca0c6a84dc4852135269605389a4a19312ec25f8554a18f04bc2db8d76928f251c4a282d31355251e17282cf128d430e0bf8238a0d31a1408684891dc11b8e83486e2860f430c14c40ed860e165c07646e189161b82862c373087d1d6e1018111090a1d6a861c1e5059543062868534a0d7381c2ec4ee183ee128c3bc87770dae1b6c8358152855b0ab4170816d1dc1152e2a7854aa17f1a042ca85d6a17b121c08784a1217738fc0a850b7828e42dc4fe50b985e6252285bc58b053142d601e8120a16711ec80450b1887610dc0a2835ea15f0cbc1958436a15b0b3c4e350ab84360cbc2c584c6a1530a14663502f850631f2720c203021e390469f49058bea05c423148ed99560da46514653a05e23f4482811311d917762bf85ac8bb3177432985d8a14f0d0c80450a582f2070a851c0c103e540ae0fe88ac8e1f123c23a42918b6e40ac1348fe70f6a073c387829095bf2b7c25050a185ee191a620c43d188210da84fc07b04712ac65588aad0b322902848c203025e42423a8c0af026a1d42370c6210dc2066284ec59b11911b9638b86e48ea30d142dd8750a1370b9c70b509987b627f2776c2031f72165432b8eec9ce305e424884749663124c73840939662024a6bbcd770bad425e1588236a12b1a2c25350938046007c0604dbb9b761282848ce410941423e8448c7906d63ec2846c1350841422e846908b12c54236086810f1495422e0888994a05f422c8178944a117043408789b29c3338642515089981e42246684adf9b762b7a2a0c04d1ec2150402f508985063202843c7c11cad42160a5810d11f1420e342848509451d463a883b88abb080c2ae4c4182820fea618cc2918620d9c6204f93804605d47c9508183ca0a6235ac6b50d4141fe23a846f02fa37c283ec2e31cbd41ee2da8422a0f31a3c2535077825e054a83ac68f093d41ce1728e5e9e6b075c1dc47138e263cd2838c2ef130541be1b6836b193141b602d81488abb1a3c2ae84a69a670b9470b4d29830605ec1fd4bbb977634a41b48d32a0af19ac3318fb385ee192a72bc4e71f650c063be871d093e129c23c81d11cad073607f9056833f03f41fd419d860211d20acc19d039a067a0aac159039e0552835c1d3033141a63888290837f06fc1815067999e2e5c1b68ca4995f0a0c5fe4c79995e30141418c78a0cb1a2c7f35063891e1912830c1830595370e6e18064a0bf012c814505d89c63bfc327c64f09f53ec67d88b98a0b7397c54750599cbe28d2180c18302f20c0282bc2b304f5415610185b7025e1a2c25387790dae1c443db829102a60a0c2eb50538d66017a828cc2d1f063122827c11111a50a260888599051141362f284dca0971a2c824c203094d02b600980aca06b00f481a47c18de60d043e04d119a222e42823c04d1f3141160198b8aa0870adc11d50418402397281fc345084540f60888152a077016c08f4d1386d60db468950398f26017a81bc9b313ea165c4f950358372047c819c023013d40c651b89b49fcf3f9c253502f82222532816c5e508a540ae2db85daa05300d402f90279b861d52812ce07094d408e3db87a28abb1dec3d2855ca0431cd422c49cfa0420b9c16789cea043271416d89de8d4f01b435349fb8b3616644fd501f81f609e280ec03506da406e0258eff20331adc02f5017841a070280ac1311d1d09b62ba80e704d93ede7db8334a0270eb419a501181ce09aa353c2170d4d3ed66fe8fb49d8f080c76347bf8a261efa3dcc4d30f712cb623d8b2c9fb711e47ed4fb98d023ee2798c47d1e613bb63428eec9d5307fc7544f078c0e3c1a73ec2051cf938e60fe8e3896cb081c5b24b2f88fe2cba56cc4cf15b136861878da0a01f00e419c4e8589a61cfa709c2f51d0937e61038df88903120470942ad85c20ab2790c4911e413ac60fd8eb09cd7123c7354e9389223a4a3bfc6050efd37661908dd88aef0c842bb4d638932358a806c2fb060605dc1654459899e1162805c05b024d3ba62e68ee8852316dc148500989463bcc1dc500782f2)) (q (ReplayFast.packedGroup 6 0x422c47b811312251d7e3af8c0aa3c305740818d7aa3bf123c09451dd993e32dc2038c0aa3b705048e751d98afe0fea8ebd141194a132c65151d58b4a169c2634bf397e610145fc51d3847208d428c82c6a3a30d8c25c838ca39f170421d51cd981e09fc6404fb7899e138c7db51cb828e0d8a8e4cbd70322303a8e3c13d0b82111421d44a582de12928e2cef322fd425610390948ea716d4098853d01520edc3a984208a130db428484588df31be4116429189ee0a426dac3bd1b691e4e3c984fc8a3735fc34f8efe8107020c28d8238a38746441fd4cfd9a1a104467e5115890e0c2a252c1fd08fe129474d84629ecb12cc25f85ae92ef3d944bb911512d928a65148a3905a226f275ec0e107f509ae2bf85ae843f1c1c109857501ce1e0c34e821f04d538ee24d8ebc83a33ae413e415d828e173414c40d180b60494093815d1c75032e06581d101a132be34487230e4a1edc3d28caf0bb50a4634782908ebf33042078cc68833128c20c875f0eed4706343816f09061bb28dfc3a70c9546f61b983c895b72bbc56d8b2aa377012c8dcc4cf06da3e628dbc4b1097616ba730c2f11cc138367068e46a1cb08d403d90e4966b1a3c59a917ea36b3b044fe4ecf84023b3a836d06d03e53b5e76b808ea1c704048718a269a9b134c26784d51a9945162679144a367086412e514fa29e329250cca19044546c66b88220a30b1a2c8c247518a861d428d7cebf1ed93fe629e8ff8809f084c027500f880a403c719913ca35b15cc1f64dafa2fe36bc892476f8b8210da3b2c76f0ec946ae18985510cf946a62bf8ddaa33b06048ce51a7827a46961058166a3473b046bd51a18306181c163519f89b635f400c84c6a33b05f40164e8183063a022ffc5ff0c06131a8ccc0411af912b600a84ac8acf159c33e506f8d3217042f44ea7803e37c25b0c50307091b8e29e848716c1108e222806281cb41e4753842281c7039407180e70dc533b62d285a70a9533ae18885c30cf92e766758ced06d62e72476d19920de23b28cdc163211d46665ca8b8b06ce2e328cbc5c908793bf615c8efca32b300c1418c76a3273ae413b4ab19562427451d8597155542762ca909ca323161c2c1867ca31f171433e8587087d46362008c9c9973101465c4c0d88161044606518b8afa15ec33e5189840a19ea0cdc1f905ea02340cd51878bfa0b2a12ac0af04a9396e3498e5aa30b1c9c3be8ecc8e431b6c3908314a3071a4472d51818b7e16f4263507b840a3b3c75445f7826241ea1a8c5fb0bee19a42208b4f0b4e31041a88db6a2ff1a3c766467b8d1619ec56e517d8d2a1912657c65b0ac52f265de8283179131866578c60a2f716945a740658866014c1b040638b8210f2000c0650002018a858c4b1096a42c462083fb003e0d7a8bcc35b210a45de275867ca20312cc25f9100a2eb13646be51739ac617ec5228644a2e3047408d83131c5a07cc0ba8e9ea20317e4880516f9bd2097286bc1c9038605dc17d47a989ee435c3d45129865a0ca41d74ead9d5a0a627c6c05106b90b6e16d82e714c53cd66eb81c28f531a2489447a38a7a1a2427b85630f461ea43b38f349a33348c2018d189e6b1c7479a4d5d89ae3e3429a4c498afe0fd24e4cc491aba26cc16789c89abb0b8c1688a22989327546ae8a2e897b31246954021897a00828b6d16b135e274417389eaa2d745ac51582eb148145ae17182f114f92dc629e8b709ea302a47a85169896212e429a51678482324a86ec4f70d1243748118562860b26ac18289bca2cb143c29a512b8d1244aa8b1c68d1cb7082472d51619d6e3aec8afc71d0e092d863478b60a2b30cac8ac515d8d1e1a14550515b890e11ec4c047b388f61eca899c51f226544460ff9110a16f173485b4e878a863a1a1f8c5c507e12cc62fd8b309e43180c7904f0d85ee3c326f3d11f1bcd347e88f8d1ea25f44bc83c515989d2131a255c4ab066942ee10190baa2af2f1c64a514f979a090c6324bc7a29e09141208bc6a29f453c5e5515592fa11fc546515388fe29da6a0cbc5047e312a624cd41080e312289fd153227e304a8a9c405082230228a6d14d198941d60fd8e349ff31a3c7fc90749c1f1a3c70785609c6b38d4892431d8d22080418e87aaa2a30c2c4e8514f84860914631514ba2962da28a6cc6b04862f4a8a5c2431709398e27483c10aa92dc671a8e6296db2db41b38b70a2430c2c4ea4e359c6a448280cc04b2031452611f8b84809f013c6cb5147997230342048ccca28b13546685143809601346294d0181d2101c680514189a6133c6674d81806a360289fc407197d44f62b985a2a27732746018409194d44e60fe8adea26f114c224813d087d44d62658cc2a20f0f146da4dc38eaa00d46e14cdf809a012c66f4ec18b16441a048c505048601ac7608090a267134c6e351319c2e24024b7c96f12f2274416e8a5ea25f1a3c59a49c79b7a3ada4b7c96f05d20b4c4e3496f92960b444b743f781fa0fda896c2291d6d44ae83c84f7166944a627b85628cef19c427490b12109067e33c8677033d30e661c840518552b8e0b7847f15c5449e405847f110d449634882529c1b38342af4bf186d22fc2891c2031ff5396e72d8e44a18738448618df4a2431a442b0511f86560ca41bb50258d16409456e4de18b2a12146f0511d887e21b288dc04f0449) (ReplayFast.packedGroup 6 0x20ca418c0dd013d203e407883305c620c230fc6830a4a187a430c68324051d8e0c1886087730d143a787630772196c81f4879858e0b0c43ac5190ba921c617b81c490db19c433185e890d316fc27646bf807603a435f8336809f139c02748618436086430382ca90b307ec0fc87dc8d5b1a44356448189022e8c1b58cfe89030da41b38ba8863b0c74240484b8d1e3d0a422c69120f520fe8ca91032111006e72d801a8dc316ec370483584724532410c2d11cb920068a58b968fe319ac32447df86da33ba3e5c0a70f96066a3eac23905911f262cc91888f1700d418f470193fa112237cc5b70bad1b9e33486488d6b1ad403046e187ba42321f2c775093d0d1e1a383e51b2d1abe05080cc8cf7082433d46179c7e1eba2b1c2e71e1d14862928f8089cb0bac70b44c1a2121dda240c6910ac5117e0b791e6882b07ac33e43df97e62faa1ebc17705850eb68fb917e865f1af46c68fa6865b155c1d883d886571384284432988fa3f9218fd02700c10b86273911a81931d541d68e56805738a46908c43080e34ea013c6690c8d006e015887d00360324438401b87be20d41708861015e150c013880103fa0c7c00d830d06560cbc0b7847f09421dd43a78e870d5e0d14095886d07ae10fc43a85c108290b861e7801a804f006c170802b10fa0f7c194802710950ca61ef8835015e150c015887d00360f5c90488750a3e1a3c41082290e0208ba013c027098208e4502431f80360f5442c40c9891e47fa00dc3df04ca0f7c41a87df014e00ac43e830d06560cbc34b86e1063e11e424a848f100221c40fc816f00360f341e9886110b21f543ba877b0efa1d3c35786c907720edc095834510da126c21f85b30cd219c437388790d161e2c22f80c9011a2082064c329065e03241b48be8803700ac43e801b004e0c7c24a809e863f21a4015887d0a621b841ef88350fbe029c186832b065e47fc8948871010e0f341e9820708f6218442c831f100212840b78adf0eea0b343a786af1d860ee4095834522390c7e04387df005621f41ef8835004e130411c8821140a3a24114884a8603081c066402b805620044228491107e12041eb88710f921a143ef820709461de43ba86d70fe21f2434287df040e128c3bd86c90eea1c546de83df106a029c41f830109a2185c015832d061a0c7c43a853f0a4a14845b28dcb019e1e2418c8031009613946d586f8908b20fc85787c98056200423c847d23dd0c0641f851f0d0a0f7c41a8e9b0d0a0c043ef820709461de436b87750f921fc63ef820707be20d4342832d061a0cac19786e10f120f341e991fb10c2216443c90cd10da27f48e388451d521fc23e4c83f090321d42928820860321a441f851f0d0a00ac400832d07be20d4186832906560cbc77283d710ea14fc240849110e20f541e7885910c2127c18087790eea1f243c587610e9e37742d991fb1c9639bc166887910da471c21f87f10256079410186af202e11840838416a15f147c34283df106a3a6e89480871dca3a6c3ef4ee58056026c400483f90d200ac40090af1dca21c423e8685065a127c3bb879f107d42be342832d08f221a4857883f8c3a166c41f50af88f21a14781c7c90efa127a74dc0a71867081c78184a2985714fc707432d865a0cbc2f791f080571b8401588790d0247ec1ef8835061a0cb419781fd0912128c3ba877d0f163d4c8f846e187be20d429f854310ea0f34430448187be20d405380af0fbe0b861e78860805707f4342832d065e21a40158e81109605b417085ef0dc220fa015c869091207f40c3860b00560ca400d832b065e21c424b848110da27f42e091c7108a42bc3f88121025e11040878c33185621641b490bc890312240fe868509023a6c251520b88963ccc21f4dcd85de37321efc25f07bd4826194832d0136481e24a83aea40b081c70746dd8dba2cba901c5251e994806345849ea3ff0cb41978f90a3fb14f47fd51fb86560cbc2db85b5108a27f443646e799d61704422886d026a1b9a8fbc77b0d92294a8f7cee510e1447e1228a528fab11e425043df84c20f7a370c1130b361b82389c74f1cdd1056895887887bf21d48f788610fbe09348fb83d90d1e081c29e87d5063e0ca419683650e26174488f8441088e129c7108ef510da1fc443487790eea1dec28f805700b21d843a786c90f4a2d6c5298563068e021c03684cb09fa14241d7878f08f21a7408583df08291c4e1b2868f040e14f43ea831f10f21c4c0a591fb10da16d42538ef50ef21dd43bd87670e9e1b245ad8a53009a01b401880610d6621a434e813382660f7c21051fb86560cbc8fcc13d088610e2389c87906ca1a3c103832906560cbc3f8904b0eea1d3c5ad8377089a106c4fe90870e2621128fbc7df10ea47bc43080a923eb081c06791f38d921dec8bf51ef8aa647ba8f8c84b0bda3a0443851ef86560cb405f83c89a7b34f42038c449a6f34dc68e84051a893b960bc8ee49d13294c7448eb68d4702fc351500f89aa403a8f6c261047147ae20e87d101fe04a22c3c58707e942961058f2497ff082c85246378c6e304c1408bfe8c6f09fc1428c8488d319f423491c28c5718dc315867ca3d3080c1048928a3cf07f423f8e18a3cb12240fe8de2a3c702041c65195a32a329a287c50d0a1e19f2851d0f1214541a61799068a15735ec855815c9227)))) (q (q (q (ReplayFast.packedGroup 6 0x6c6db46f580361bd23f0c01b1acd1f2e00d8d648f87006c6b4402d803600b2263c01b098d1eae5e48bda8f1300e476b8336805300a400c81248e3f166c24286208e1f2f141218c4a8ac31584426441583d21052376c2df10c1188e05d80548c271a4c88645418bf61c3a298c5bd22f5120e349915c863301e477e430d803609343f48e2c855307f470c41d38d16074a147c36b0a810a362bf8fb484a31a2c70f424f83f64342076c4d30a4d011e10c87e90552011c114824f090615b46739157010e03741e983cd074200846718ce506ce1f84744887e808f120c154824f01da011c3f4830d04361254298828f1d8605c430987d9014e081c12880870c46208c2a18a530dd21b140958dbd0e2a0a6418c8dab051a205a311c3cd0905094602380ed09061a5c2988db1004a130c12883cd0719094624180470a620f4c128461384c6120e154824f01da09a424186130c46207440b8f0f0e3e1c547a3817910523bc440946238432093c3f487ed0551184e0768495008d15863f4888510ca3c54412448384d203b404d80ed008e00a400c849503920a6c09242a98fd209341548265008e15b415482190436384440c824f22ae021c3ed87e910921a4c73e42a9843608640238e111032086c10c80471c220aa4427868f0fd214fc076809b049e2f1c2b087ab0e52184a154c0ed0136093c10d8219008e38442989157103109460768047092a12dc00c8d7d075d093e1278251059e0b44409428f808e1a5c07685311b6220a2128c24f103a0b5c41d424f843608640238e11109220dc171881881db0a3c24187f503fa086c10c80471c2220640b680ed043608640238e11103231d415487e9189e093c1288623102e20743f4830d04361a4c78787270e3e076441087888c471fa41278251061a2fcc349881c890703b414787e90452009400c8c4f04a220c424146139e1e2122241c21b0432011c70887f9178e455c298884f1cca2122147c21b0432011c70887ee84d31fa4126826481db086c10c80471c221fbc10c8c62808f1fa410c80ed04d21fcc023828f09061fb424487f8890712dc2618ff104321fcc3f480ed090608a41478269049a455c67480870136184c13283d3079a0e840108ce719c633941b388551cfa1f82241c04704d20a3c242884c851f011c3f9828f1c2e2122147c2190fe61fa43f680ec808f086c10c82c302ee1d8c13480470912120a023c21b04320b0c0bb8047010e188c1478269058a17ac3b187f30f86098c37647c384123a82023c0470c4703b410d8219058605dc3f984b7004a130c00c809f1fe2455a241c47d10110a3e10d8219058605a40bb87f70ec61fcc13480ed0fd20c34012801910de210c3fe8483051e1f7404f8859011a1f2c5ee828d17bd0a3e10d8219058605dc3fe82690ec621bc24187f710860b142f587f3008e0e9c62787f304d203b410c828f19d214941318872851f1fa43f9826901da0c3410d825104c621cc34185250c4633cc14787c2808f1fcc07684b70986086402391568fe709a4076821b04320bac17a8ba307ae1ff2134c0ed0436086443d826905a20ba442883d7101909a607687e9043209a43f6885084d30864631887b0fd2086c10c82c302ee20340fd83150e3e1c9c3fb884702d20b142f582690fd60c343f982a1111a1a342db87890a7e098c44547f390f620340fd88410fd20c3401480190fe6047c097810d03b2093c60a42698fd203b410c887b04d2214416887ed8452318a134c87b040a1fa405380c301da0c3410d80250432006416187f702ee05a4423809f101a0ba40468bdd17be0a34460831481db2074417880b04d21fd475887270dbe07ec40980ed10321d8c4148f09104909a6417880b103a21ac40c881301db1a1c10d8269102e057414e829b104e20b407687ec84d3086c1348c7490d7086c10c83d69017207410d821910160bb416181770fe90a3e14787889017202c40e48218b664362407c0391ed91fde10d8219058a0b0c33490808fd3203c12f87e88fdf1fbc3fb881905de1fe23fbc2d705b21fd23f7c813106e0b743fb4423827a108a3f4c7ef041239743f4880f0fde20cc10482cd16e21f6c41087d8906708246d747ef8fd2203c41987dd10ba20743f7853d040e1a3c10c90791c421dec28f86c9229a021c52947ef901e20cc13083d90fd21f7442e881d0fde221c43b8207088241e4432886b0ef204c436b8153022220ea443c53d040e1a3c10c904b1dea38843bd83790a3e1494364887b14a6021c046914d0ffa20ae1ba92068fdf1fbc1508877101e1fbc40e883310ba20ec4158443110e0ddc1a191c516b5221e10c83a1073e4532415c20710d640942cc88648fd3203c13087e9101e098410d887310561d8c5b88887059a385c893847d1e1a222a415c873040e20ac72e4bf385520a341478d949113222425147e5890a1f925f5c303230e0be2528c52514a12fa624387e49113121443248079112202423d8806911311fc243888490170b5440c46ed8dda202c44591c1110d1bb63488be9101a22240b786ec97d314943fa91c110512ea61029124889f05742274ba3903a21ec16f8848905720ac43982d1109d2dc610d821905860b140f3866b23652d9600c84b71af92b7e29e907490fb08145b84833817e154c8d947658eca3852407c87d101e3974419487d8412) (ReplayFast.packedGroup 6 0xcc02680e9064e000c58f86b30d761ce43ac869d0e6e3fb41f6837d16220e6459383970ee62c2a115c06715de2b44019804d06ca01820c5c06706862c6c3f38673226d019e2e981eb064e2c6c24d849d1656045c5868afb15de10240748b2315a21f6c3ee803300ce1cb42bb8b0b0e860dc42588aa480cf084c34e80670702084c6b887830d3a3d140c5822b049a2c9c7888afe8ba7101c00187b1163d101e5688b230dca1f743f387b509362c0c58a85d3163600cc2f28e0b089a3c2c1b2814b09b6018458586bb080e1cdc2bb46e596562c1c0018b1f050a2bbc0058ae703761b923f2c02304751ed63da828104fe2cac2e9caef0ba62c6a3dac2670f6a2b4c3da810704ce000c58f8adb0f631ec458d47b5960e2bbc0018b1f037a1b9237cc0131d311b9637281228cdb090c7f74665850638c227ac9b708fa26f20f5c49909362b6c6e28b1483c72d8400691ac822f15cc2ba81171629062e281850516223f5c57f41179fa22c0a071cd8b0076045a001c0e303c617946ff818b03d6163c00184990536455427a868d0df21ef4328c7291c8913d60f58003093225ac23f8a5c81c719940c581e315f6084c59183810ca207ac2c784f5168e2b3457083210aee133c025803506661cb43978f991ae21e440ff8b491dfe13ec09785b7014e1a246bb85d701c61eec3da869d03b236f40388dca8ccb174459183810ca22d1c2848ae0831707ac001818a8ca319443328aef071e0e840f18dfd16b22d547ed8aea8ccb1994020865103c6136c6fe80030932127409380230cda0a842d684bf071a1faa336c00303c619940f58499132607f4150849909362adc2c790251579199600181228ca33f840f141eb83c619440f5840300162bbc2e983a115d519467ff81eb83c637f40f58b45081a2bc42e98b5883d7078c6fe81eb074220120f5cac303c71994336847903d6078c32241eb800619440f58fd88ca311ec24c8487090a266a0f1c1e30ffa19447e287e5081e2bba3f2caf5081a1f923fec40107fe1f961cf8b4a8ca32d74205839f1689078e00181eb03c63f620f5c003093212247df41e388f219b43328649059a000c24c8e5f22a9000e23c81eb03c61f940e18003072a2c42001c47903d6078c3f281c30136021c00188230ffa20b432847fd904611e40f581e30fca070c336866509321ff43f38a4908fa2ed452647fd90460de423c81eb03c61f940e1809b010e000c3fe8650904720a42018ffd104520b61bc8dfd0ff920a63f28aee8ca30b3424c849d1566238c05486511519208e23c81eb03c61f940e18aef081e10341d08b4a8fcb000c0dc84790fc920160058ae8800712644028003103b1b4c4fa847d13dd1b4e242847b13f1000e0f5847903c6071c0e2809d100a000c369848508f6126452782e315391b4e0f5847903c6071c0e2809d100a000c369847d149a0b8c54946d389322afc1788a4880073f1424c8b3b07420e541d38b3716722d041ff845700062afc369861516662d0c07b86b1024a0a7c2d5481991c61214474480588f2078c0f581c70cda19948df47fd958e2c42372cb1b02c62bba184c309015e1b9474e47eb96aa115c5ac47e7893612647e28fd118922b6a3f2c1e303d6070c573810700151f8e0988f428fbb012c57d47db899a2caa3eccd41189d15ae3428e908acf15ac2b347d38a5e14cc4044437886e050421c46cb811a1f4a328c6930d9509a632882688faf17ec83147638486334a381c79116920a2c381472782ba0a8a328c3cd0ca11c960fc808d1ced1c76053882c8e0b04a41c6470389fa3d6403046dd825e04c417046518e06194438e8047059a1b7472f87fc8dbb081c02382cd0fd21b74382808d1d5e1b243bd87251df63c3c43d88490bfa437a36ec047059a11fc36e8e171039066e36d819a8e0b20643b188288dbb081c02382cd0fd2023436e8eae8e07194438e87d70fb61d8c3f3847f008e0b3470b87dc8ca31c9c38e8047059a1fa43eb87e30fb207f40b682291d6e1c14381877d0e2e3a743288be909451c9e3f480a70e3a011c1668727100a21744118693109d1c9e02382cd0e4e397c40e4727808e0b343f482291d123adc0468dbd1e3e1ff238ec047059a1fa442a87e30fba3c3c70b87270e3a3aec1bc88590fca1faa42cc0470fd20bdc59887db0fb23c543f3485590aa21640238861859a397a42cc047059a1fa442e887b05ee212440e822922c23adc1bc870316621c5c78d886e90ab011c1668e5f040e011c16687e910ba21544248763103a21bc79e8f310eea1dec6de86c91d6e090c52948558d0a081c44487e90eea36f475b82291039210e2488179108521460298fce909f0234365484d9016070a423c17710e1210e1068da29083325c1418c74907702f4016483785d2385a04cc2071bc1025610581e50382025404c87ca906319042bf882f9a5237d2416c2071ba510de21b8ee90b8a09e21a4cf9706910fb607483ec904f17ec323482593fe28ac5168a1b0ea228c23e0c0411eb50b863e082e0904313a48bb469f8d3e395a3b2c7650dc1006e00d91d4902f006c87148138036467a2ffc01b0bfd203600d919c9017006c513435180360d42404c01b23011fe600d91708fef006c676454b8036152a058c01b01611fd600d8e9e8a9b006c2a647f3803638223f7c01b1b91072e00d81ca8fdb)) (q (ReplayFast.packedGroup 6 0x8fc6384c3d8dea01fc4244c39810220341c64c35989609046274c2f8a3208da613c04d0096335a027c323009d309628c838097ef385c5154bef8d3217a433a8bee97db2f5c1218c6e85832fb4187842f05822af2217c003085e07ca5f7c6990bd241bc5f74bf396861f7c1218a5c97e32d0c52e824509012fbe3348576856f2ddc5f6830f0fba2fb415b811692ef25dc17482f505ba29aa5f6c237046a12e486d4be985c60bbc178898697cf11445324bdf808245d25eec07f2085038e20880e2979310c41c04bc38a3a131a5dfc07f04752eee0e681f28bb71a242ed44d589aa44cc6694bb58b7216b241fcc79232a3ec441f9046975f2d4c1f54b37861e0e041f18b36974b19a45d24ac995921bd25d6c8090bd12dde28c8b76974b14742e34ba381f6145a5d0c60720c12e7e0a381f2973b14cc29785c68987130c25b8534829300740a44b81885a11425bcd14523292dde15c823696e3174c6f84b6f82ca058c0e14b6d94fa28ac2cb8a7a9227422c489893696d7000c1b04b67804603025aec5b90b5a12c42e74b59841a070a5aac669056a0a62588c62f16212d2e83f83f4968f171c1c04b458886469a5a1cb4316da0db45f84b4397ce2fb41b58b6a886f369421b4b41881a10446664aeb95d6352a59fc40d0fd52cee3f584111a4d2ce6082802c966f18042634b339c7617242634a65981640bc66346b79e9a3be45324099840e026432b8fb880c31adc0304b2b97de2dba593c43303e5206640c847b08fa239a591c203113109ce13982cb0c0e0fd258fcbc316ce0db45df4b1b8ba62c5607e8df0962318ec1c04b0d8416070a585c411081e3472583c7dd06bd0d9e1b38c2d17020da461a4367960e0db41b38b78960f2ddc1b58c2494ab424452a45c78b96171c2634b03849a1fa41898231056e1f2c0f94aff8bfe2bee406847484fb12fc13e4af5a1764122578c5fd15792bbe2ef85e307012bae208840f1a492ba65c88cc315cf0db464f4ae1a32a3ec41b6908895b7144426341498046052256ccc9f181610346604ad39b4a0cae63c919506563ec2474c461035e068c4744ad1856e0be2566c2b700fe0632564c2b703e52b1e12687e9062618e429785330ba6131a562c62d0c720e02561c72105462af62f085e707012a9610581c0953b2c2456b836d167d29be683840d183929765dd8d13175a0d9c5d747df973a29743ef8b9e94bb0d9c1b48ba0944f43d44c44893811a25e2240c481112633da43cc4ed0fd9027e03c8879046901de03b809e93f3133c6e140018d7600024f7c6950c8d06d60f381df038906a60da81a903e526664f782eb05d22662254c035009612a24f7ca9305ea25f24b5d15312f112a602f90290d6612a47d648e9829207ca460c4e319ad224e681836d1749223640483ea911718c42dc442f885e0d72444cc9306da2e22443c80b03e5221607b802c90ff036406981f284d7136c135487b90f621fc4498113111d21fe0878111115521ee44e88c5021a22ba43bcddf1f0d21ce1068177038521c63f6864490df1f0c21f4473901a11ca435c66f08e921967a08f848a2f126413c446d88da11ae28b838c882b11ac20a485d858208ea3c3c5ff08e912be73383fc88af1f447338dc483c71344281832508ae15cc3c384af0e8e1aa40f14859870219145374855979e32b41218c6690a331b45ea82431995213e244847d131521260bd802c902f05e440b484185a2397a416c311027607ca414c20d08b9208e4208c0090430ac43e84805861a09723fec28320211fe601181248fdf13e40d081f28fd71fac3f78c3d0816309a3f7c3ff080230ba3f5cc39188d1f9e03f81f28f8f07cc40587c68da3135c3688f650af615f42b385348007000c42847dd800620822b3c0030acd1f6e00191928f8f000c81d47b58006428a287c0030a1d11a600184688f63000c8e1479180064292315c0030c551d0e001906c81a3000c068472180063daa37ac00321c9074600181d08dcb000c8d543f780060fda35fc003231d19f60018f1c8ce7000c3fc4665800643c22e9c003232116e6001918a8aef000c8bc4521800633aa27cc003201512760018da08937000c7be449980063ae2230c0031e3111760018f2481fb000c07e440780061f1a1f5c0030fdd0f8e0018da88767000c6ac439980061bd202dc00300b50e06001867c83e7000c0f9424f83f60b94390824e822f000c428835e81d7020c73340678b023642005c3e30b721082001cb1b00062b24585400380062b9c5688b1b00ce03ac2e885e51646002c595836d022e10446c040eb95a22c6c59180eb15de0cc424d8f8907010e5e70b89ac8007000c1d28b1e8703019c58584cf06da340458a8dfd1fa22cac58184d50cc908ae25d85ac83d70c945fb4067880e000c58f8b1b00ce062e0de8ede80cf2c6c2e98003163e07ac0338b2b15de10240c585d116461f6c115845d0702045c0018b1f093a00ec56c83670e6e1ccc39786c30f1a1e442cf84f90aae0f6406183a507460e445738b270a422c42115c5d104560dd4585422b86ca0e040748409158a045c0018b1f09322b6439687330e5e1ce43ac878d0f220fb41f5859f09f2182c2f68683092e061c35f839115a22c446bf814f08c20eca0c5cad103160d9457785d303d62cac204811700ce2c6c24d8afb072e3e2411543978426) (ReplayFast.packedGroup 6 0x293423e8a4885b70b6c54982cf14e13456690840b1a29348669d8d20949f11ec2428a4e9f8b11f45534fbf9a16102c67d4cfd827a10ec3308f9c983f33f460f4fbd840647f27dac17908e13eb62fe87da9f3b19a43388b32826f16c413c813702cd3e5e7cb8ec09f3307246f58ff29f2f3ef43e84c7f98fe32427c4c40b07fe32fa5c3cb9905022e1a7c3cda50c6d31fe63f8ccc9f0b323c686ccc7050231f2672cce504f1213e55885ab05e6213c24b8d0c9a2b100468a4e238fba131a42ecc91180206445e544bd897a388c61d840518591f9603f885c83a3146415f87e503a13e0e2ff84769efb12540e1431f806a012c18f4f7393423a1c4e9496b9cbe25aa27dc04b09c613ea365c2070d953dae6b590949eb30f0c08b4f4d800607cc08b80b900593d1600181f300f600b279ec7cb00a93cde13085d48fcf01ec3f34f35802e40ca792c09d012e1f2a76dc6651db53c7e07b867c9e3b102c30a80ec88d310a42344f1b88962c1c21f4dc1803e030459f497792ee0c126c8c12f0ad507060e283a503810d3e1a783550895224e44988ce997b01741038dc12091230627088c0934b396c4ef4609857e1822067cd5b134a033a2dfc5bf1979319e60d850918411dce6338b9689eb020c1d740bd828a02f21cbc30509ea0e5a076c0ed0ee502f605e91048d3f1a7c7f642f385e63642612cf73184a2d5a78cce5b11693c562828faa9e1f17f417c4f0985be0bac5304d93840e07f444740ed9b2603b23d0c1e700a913ee3d084fa9df3174c1fa46098a321822772cb3f04f13b5e09e8b330aca19c48d491589d73010427c4eb18c523abe5ae8380997b19a42de8bc2880f086401e80791ee61f2c203435386a60152634c68f08bd2f466348bd1048632f2754c5530d4602fc8b74ea19e2233aa74fceff20421bca74dc5531d353a7613180ad079a0d7a741ce8319893a6e05f825c98e70f341ad4bdb87021f742e74763879e037c08b44ad97b61d8c63941219cce3b0206cd0b5095a03d4079887f1db5034e09080d301b2016a6dccf371b722d6a74cc2431cf138165ad80a91c093a4603c8e8984b2439a741cc6b0482323a73ec2e31c2d187e1788b630cb2187a73bc53f1ff52cbe0468b2e986f2cfc13d499b978a063c5fd4849858a0b1c1188848931f121c242899a85e7263c53e82f312f130a66148c3707fe30fa537ca6f19f539be72d89da9a4712fc691498f85ce0b944c74e6594fa11f453b4e5d861629d271dccc51c762f4a725d13f227521e65a988789c7f32dc6058409198d018e22080629c7709146474c47996e15e463e4bc7978e311a71ac3f90fd5266615c82fa929b0a5415981f29047329c1408c768c6f18dc41142ed933227d44ea82ed129938c60f68f3f1b7d2ae63188625168d2ade55c847d156d07760f281dc836f06dc0d581f29c5b19d433385e89c5306cc0d381f2974b19c45d24e21a36a11326cbc27b219219f259fc0fb1b2d2cee02d81248fd72cec3f5840f167d31866308c729c3f135c28786250a6932d66038cb5050631ea70ece5b1455386631385fb08d60eba70ac6290b5d362e20a8d8a9c17399c3e84d4992e61604672c0ff01f6339413b466d832219b25f4d0511a922fa2497c92f147604344c44e09a19216e26ffc46b1fee14826fec30b145d21de28288769bc318a46d74ddf8c4e36ba6eec3eb158a011a6e9c2f505d228e2674c5190a2a2bba2b2c56519d135268288f83081a35226e5c6950c912d1e1888b469b932fd40c78c3e9b8b124c0e44db79cb624026d7c6690cbe17a269dc3ff1a752eb634a8bac9b530c2c4694d2b8a7e448a691c4b50a692fa6695840f1a4507760ee81c08e3f1a1438f4959840640f2100c2011b5119ce1058672928f25644a3495397d2254a378c4eb0de125661718958974707bc5d14095808e0252336c0390cd935962c48d649b571a2c69f46238272188a50cc213143136a629f8e349b47124c8b94da184163cd268ecd1d1a42103c6144bc384c609a45e14c7f850231fa68dc68b0d0a2a8a59fc403167e346a694c58b1a521f426cbc0ff03e5365602380b087e309d41f882769a4f3e746474d178f8610ea5e1c7f317852cee6938b3b1a2e1faa6c8c95d14560bb45204d8b81fa1ec2260c6850982128a6a5c9d11a9633ca6c0c36b1d0d2cce59983809a03254c6804305939e0c124a9c9532172277a4e0c90313d2270482a89ae9aef252c4f58e8313a135a634b864a9acf396c4e84bad90122eb431283809acb0ad413b4d59919240c447e4829860620a417d42539c3a094a6a5c94b05ca26ba6a0c68b0b3241ac69f49c7844e271a692c66b0c95344e4e1815292a70b9c172895299f310442048cf89a07397c4d64d01935a26f4741894499ff04444ea49f79e820fe45d0495193ba25444f9824f13ed33de72d89ac99e7397c4e843e3897212fc2e783e290e721cc17d486b83d221aa636cbd5047e31b2677d15b22a9259e5f4895b05d6259a16ec2dd12b5256616882e912b133b618887e1005a07cc07f829899d7323c5e9823f18d50ca6545892315260ca45464935926a11f449d4ce98d7e465c26345c98b9213b21f9c3f30251339618781f299af011c00d8646909f213c87a898e933711ec4cd4c7180a604f41b1464f89c6193c5a44c67970a09045c44c63a2ce31ba623d15717b2))) (q (q (ReplayFast.packedGroup 6 0x28bc3438c66865315b40fa82a1053a17441d1839307960e9c691851f0882257c1948b4105f6399c1fa819496832dd47c343298a3e0ca4560c2cd20790ca66918ac1020e048c1948df71f690ca672d832895830724560495f9f7a2dbc5a0895f05f6399c4e78ca092bf3ef45b7895f16eb37dc0ca495f9f7a2dbc0e48b751c4e257a5a0cb41032a37dc6064b6f949a28bc1758fe483eb15b41d183cb074e45a46918ca71ebe09a40fa8377068609947058b6f053631c47e182fb060605dc6d0820b1f7d3f0e7c285b1204d2dbe2b681f516dd382e1d183cb0a3e0d94464868b16de052c6338db9993e41ec3c5804b18ad319e52588c51b72290a5b7c3a307260f2c691851f02423f0c16682fb1a2a319c7338e0283eb15b41d18393074e0dcc0fa82fb060605dc7338b6f1c15208e4118c86a07b397c4698207211934366d28d0d033a380c5324f879f0e1faa7e1c51f02423e0e1668c2098cf2b64610cc21164708245914c219cbe423260ac62b03292dd618189671c5630845ba8c1509c6319a340c6570d012c8e1038b2292cf254c4b345179f06145a711c50f1c453f0618589ac9f330c2c4614da98346047a45cc0a7015e22e266cc0750181335e72d88d28dcb174c5ed45cb8b961b9260fce5f13a91e86021900303861e844264b5d803620243724b39888e16aa340c6810c392b7e4058b388bff0e0427685fe94e334242718cd894d72e9c67d833319b1293e1d1839308e1273e5278a7088db15c41fa410187f204021f9ca6b139d05f60be83f286ab153c1aa4081810211b2442c21b11092b6e10c8ada868f0c9c1a3421f8506087a559c66116b90d26191834883c710040f147ef807a1fba139c69519ad0406080827291530e9c454498f931e3f02454c39f03eb0e8c13281210886147c13483cb06e60e4c31181630536072402181f515be203472583f9115214cc37387f109da1fb457f884905ba1d945598c96915320344b38c1b183d20364b08a2f05d23f920fac51f04d218dc6d287eb158214cc37387f109da203445481f520fa45520facda9040e07d2454c8a920e62752560c51f12a62b046484d218a7214ec3c144af895e06325cfce8903a1094e3fc818c83eb396c8464121874e0e7c1c983cb074633c41bb834304d2099415181210422048c0fa83db173e18dc0ae903d119107d6091802b1af6409c1294121854607243fc81f51a02362c0ae8121031934067e184b51bed07d60e481070546147c68a8d7b208e1a2c6908f85052e3f640098de709763e640fa8d0120fa423653f91fd151d31b66368c90a1171fc48605081a2922e2283dcb931732102c5c54dd39cb626825f2c08d17c925b6177894705ae25b2680ce5b12021f8c4eb49679a02374c4b350759d360992838ce89070133c615183a307260dcc2268cf102b929ae17182d705e229aa6c9c1f923f9257e4b1895f1b2647f26e9cdd31a0141b683889da99e333c4226494f81ee16c44ca8274915325244a788331151418628890c31d49415672d89bea0a33aa41324435886a07ca0e8c1d10701411e72d8a90a087408c1324adf935a26e44a28adf136137b64d989ad222a25126c9c2031b2503fe13c827701fe37b216ec94714420b744d64b9f86223e5c1fc8d2904ae2e7a81fc25b04c91d966fe8e5b0ec940f672d890d146e28c281dcff30b6204ec3c84fbd91fa26e47de89b09cef396c73b89fea067081c461503186e63882815c207205540be59f8274a04f323c8548c0aa04736fc12e4fed82421f42560c99109122b023b2ca211466286c3b28a309f873f0c0bc8feca04321b4434444f889e0a8a559c40f1565329e8a28ca7099a328a15ac297056a0e027c1c30f04e920364068f82940303f4500496589d625927cec6611f3a13ac395501790d23772808c889190d287e2db8a1ea017402c0e44f3d80a20302705c2a31c42238a2e3c5c704e242046fa4cf59e7a00b2606cc0d1825310e32c8e0e850b0a146858c4304fe33d2678c9fd1c16388260ccc8119260a04668428598320a141418cf0983330641408c1c8baf1a2c2eb4b678f9e13e45b381269793174c5e44ed182463b42805c12501ea071a7e2c03500762dca556cfc5155939de73b8a349fff18c47fece090b593fc62d687ea9fdf28bc53182d912f92de65bc883e94ab295448f4fed9bee3f0c25d87869fcb397c5174c1b9cbe121c24289869577058c7e44ab38816306a471c727089921f655988e3151a21f455d4fe187860dda7edce5f14e90ace0f282b305313f663fc81250fc203dc14c455f89ee157c81185da90770c3c4bb40b9817220ea3f8c6630fe11b9e33086e69faf063c6074e019c0233027e8d0ab0532050c6f3435586aa1722202ccb7080a331a7e7c15b03e53efe0018672836306c40d281f29f13112414f844a9b1705747cb8d7a84a723244888a4b148e28bc888868904a617da3fcc0150ff134ee0ae8f9713f92f267018467179234da472c8d320ea2392690ce5b145d34366868b279f7e341a500ca010ce210c45b84a018a1e398c5b88d8b164d08064878a01147a080451549958b123c8a4c8c99512fa22bc43e899099731f8414c4b1f884e3be22c3c5fb0b0d2b065498ac1156a21f4473419599723e2469041938326065458f4d378ba637da68acd151a6d34868c68ca69973333465c8ca094e3) (ReplayFast.packedGroup 6 0x181e58a90c916e108ae258822a88ef181c23b49518bf641fa412c0470fda372a000c4371002215456080011ec111de7a0839108ed0aee18182f9057619121f8ca271cb90af62d5826309ae0f3c7ff42a780fe0af47ca8c368327136c785417b84be0a8414d80d718e205ec0c9847902c6083c1e783d5074611241538da507e23524187872117e62f1c7259120854f0f3c23c815f02c6098c41285ab0c660a9c4b1896f12da24e44ba82dd12a2374a4b1d1d7041e052c13180c312c61bd45848a9d14b90a9e18790c31c120a9a4b1cbc71c2237b41488d4a904b112402381630086057c10782630c6e1ab44648e1d101a180c5e384f7097a324c213896d01660c3c412419382f6097c06b8c7105420a6c0c9482582be30f4390419382c6083c13183cf07aa064c2d5896309ae14bc7ff8f0b0b5a430c7b8857f160a25bc4b688251ba5258e2d5860b0892058c6a780c323ae0ebc0418bc71a96374c5788427104a160407f48259bda098c7088825127225d44a8c53f21b920966f98c1e832711240b181930c6e3e1c1f88825061e1c845f98e5b13aa4554636419388921ab44648e1d101a1fac5f4842709ee1204301819312c505ee0b1815f041e097c06b8c7105420a6c0a5826301860c0c17c8afb061e1c84875817b08f2374432183d5100e1ab44648e1d1322180a403cca715c22e6a0bdc2f901ae0c3c390818302f60a6c875817f041e057c12f8afb18e20a8418182f90bfa0c3c16681630086057c13183cf07aa11244a8863f0c7214cc2978caf100e00b45998e63016532be0a58263018632bc4648e1d1fca180c27b8be8995f329c5f08b9a92a30ebc4a88ec9071931c6150829b18e20e741ba844902be058c1078263079e0e7c671864d195e1a6c1f8830f16df2cfc5b74ce389b616ac6be85ad1d86004c25d857f221532be131864d0c6e259c4648e1d1fca324c27b8c1b0c0531c60af820f05f22bec187872121d6060c1ce82f9061e0c0c166837502c6098c1e7839f12a225ae31a8e091d892546131896b18e225425e8cbd1080212b24a8c8511bda25442cc8ccc98e3396c8ad496ba08e3f9482d8c1f2112214427b896a98cf434c6764c219a9a371a606cb8717112fce15e902e92972fb44a582e513a12fb617182ef12f10a4672f89db137e277414889c497c33324650836d17252e6e8ca8dc31f612dd6830877096df3b948648516968747346494b41938a0b644a449f992da1f6464990f71682321c4fc908096832da48dd8be096072e6c8dd8ce295f70be41878ac895af34447e18e1c94bb370c56b487784ba3a6c842403796860d9c01b87df97e61f7c5a1887714b92bc652e8b4301221f7a569c6690cbe387a4b6c96d05b92b1e6a590551ba6396c4e9875113ad2b0621b880106d6215213ec2b104fa425a535c43709ee396c51a499189ee10da4afc8e5199e134466848e5899a132c669400180021d02301c30b146911be7a08de90476180c23748a9a29a396c4a4845f13b121f627b8cae904b3c1c77b46d1848a2f5a356c9b9128a26bc4d6899f119214fc27b81fb0d5910de5f68cce87eb299472d882487332cdc78f432984ae2c0a0fac685094d0676774843682432dbc4d940d18ada09a47af80d109ae1b443188625024217942ef85a51c460dda090c0d10ada3d7c368863d0c6218fc26b836504d216b478584bb097e15ec2bf888b07960e6412c8dd502423f44151814b1c022724535412181a2135c2d6856d1ebe1b4431f83cb097609a425f86310af60e6444582591baa0e9c2bf8f0b0c7a147c1b988e302ca058c3d08df31392257a068c1f5074615b40908265033a1a547af80d106ee21b46d78d150fba2b1c6e540d183ea0e8c09082a1053a17440ce856d1ebe147c1b984410bc214cc1c990170a6e1fc481f832907ea14c40d780d1002623a2298cbe915a61faa1face5b146a40cc7fd43299dbe084417c87eb1cce0fda0fac3a30ada0484132819d0d2a3d7c0fa837710da36bc5a785310fba17046df825d0a662b6a0fac26505423d7c1b985e103ea154c578905083eb147c29990171f061fc2090c365074607d4090814b0652329c6dc43298ada3d7c0ce81f502420e8c1c983a7079614cc297837704ca147c13483290c7218b43ee8c7107ea2b1c29b887d1b42082c0d18fbe90fb0b3417c89911cce239443e847f224202345ea43f5859a09a467e836312be368410581a300050ca628f856d03ea0ddc1a1819d0746048414d83cb06521b9c1fa8ddb1b4a3e121fac56d033a0e8c3f8851f03ea0ddc1a1812107960ca413283f5097631c41b18dbf204600740c687910f9e409a1fac51f0ada07d41bb834302420a6c1e583f5065323243458c66824306742b681210c7218b413282a30b960b340fa83a30a3e09a4297853307962e748558c211fa20fe468a41f58ada09940ce83a31ebe147c134837311520b3431c862d065233c4221816502c6188c1d3839300861e8457d895f03ea1faa4afc9911cbe07f4846432986e609947af90511d3602fc1588acd0e42238a0facef9207e0fda0cec56d1a460e9c1e58393074607d414e82a106520ddc6d78343033a257c6868d1492bf348c28f83f595823f0a0cec51f07ea34546d28daf0ba2348c28f8fbd12be17042f48b41033a273c6604b41991e33ac4b38d530d0f094c0e443f5949a)) (q (ReplayFast.packedGroup 6 0xa8a184c12f061115862b0914c81670b3412f800104c602cc14e8cf720aa36dc0978e6f1096044460f40b3859a1624059404f81be037412f80d7009e182414e83d50ec638ec3b182630bce0f3c5b786371c3a23b41ce81c90c9a259c6488c1b10191d8e67b90270c6e098c2f383cf16dd182602780df01ba035c00082a30c122f1c35683d50ea1191e14a86468ea3114471d46ad82ba051c323c2a703e5182667b83d500020fd62299026809f037406f825f01ae000413183f5053a182402786ad07a21d4432346ad89ea0a540f98ac9039a453485b8450809f098c35683d1009e1d4610d8295052e09c40f98ac9148e0acc8a682f906ea1e82027c00111c6013a356c0011c3a2b045648147052a11440274609859a02cc1ea86088c8f00044718a648c130b342c4ccf71ba614fc2c1c4fd19e6307c2cc87a889eb05745f34271852a2cfc6cb827117750c7600082631192267c4d689af137223f427b853f06390fd616680dd1a9e037c12f80d70002030c15185d109ea15941fa8b771592160c0f2858908f20f541ce88ed17ed1676000830b121a27fc1018c2a8b13070c8be83028acb2b0442a84370aca200227ac3d500020a8c2e88d4f018633dc2c1821b21d6339425d84b50b0a13d423c9151073a23b227acbaf09e9160e63c8fb12112423c2b2c4e1009a017c47287928ac3000422940eb81d62e82027cd4f198a453489a808317a6315c63e8cc7181632a4658857501ce01b4281804e89fb396c4ee428f90aa10dc147880089eb2d6418144e78b822d3a26ac44d163600aa24cc2d905ca271216ec94712da2d0416e446b957a2e02218c4990c120e02202c00104c62af4151869b168d0fde27084e719c10e5e3228d0510f108962718224857b1f5c2358644841f10c427585830b9d04ee5a98869175d02ce0008263121241044ed4019a07213f2000c0011632058c00c800103d202cc5528073810e0e8403940b38032026c00081ef003207a45ac81f1092a20a2058c1a31f9d025627a914c800303741ea8019041e000408e811b012a46645ef8be9073a12d425b80b1207602cc0ad81f3034605e43268cc11f0a273a04ac0010276035c0598019023a046c107815b012a1e440f981a302f20f54107825f05421bd415e8bc719ee359c66089cb21ed0a4670190c90f6104ee00c800101ae083c059829b07aa056c3c881f31dd6068c5748f851c3902ce0b18000812b06f46ca81b080030a8400c820f00023d2c73a8da1079e210c24a839d07ee00641078167027602541318da1148e39d40a580c31ba2097c0158b6f100e0482048c6d3183d0086331866b0c8d00060af8019041e097c14d8001154a3cac0bc817704ea1bd40e48495074616ac5e38637072d0006107829b04be057c1ea801904c6030c16680d70f2206dc4148ac91a9e40bc3058021079e0e7c4b584490836000421380910166232470e8a6b1a0502ce84480b317a23f6c82384f720b502ce1488d668123030c4288fc1183e332c6668c610b3a02445ea4001829600046b3919b1a05008610783d501ae0a6c00c815f0f2240bc41481b703e60b3412f814b04c6030c02183cf089202cc0108427085a21341ac8405057a18d431483af220e0e02202c7eb100e3f92059c043003205e410787a10166205c25b84c51fe215821fac2b1205d05ee2028c9e827b2efc12e4019803205ec58c40fda05e16c42c484bf0fa901fe3ee8360806f057479f8362803303740bd829b041e0f541e7825f00320e7c01b80d71d723d2c07e403787aa00641cf820f04be0f3c150817b0536098c06b83031d7225ac7a58ac7229a3f341fa4019841e097c1e783d5054205ec14d801901ae00dc15e83a3027a3c44752801500fe3c1c27c875d07ee00ac5639027101904f6023820f04be05ec14d813d026e369425f84b519fa33ac563413d84be0a840bd814b04c6030c35689f91e0e3844427403782f600dc107825f054205ec14d813d1bae01fc3e78239097212cc25f835f0b5a2b5a09ec75d01fb38ec5634037978e2ba46a5401986060be42fe82cd079e0f54150817b0536083c13180c301ae00dc15e83a3072614bc31c8533194e399c5b780190eba07cc80283f702b61d4200cc1e51bae041c3e784f9160e00642b280fd1a22345441f403787aa0f3c06b8303059a0a840bd820f0296030c8eb80371592020c5688fcd027a056c1d78541200a0fdc6e88d11173500de1ea83cf01ae0be415282a102f60a6c107814b018622a409b8b3f1b4a43ac4b984bb0b0a376c0f98763158e056c01b84d491530c0c17c826317d62e844548dd10c6a0ebc7fe84b323c522a60bd8beb1bae1f3c08382f917420c0c2fe82cd0296030c553867f11512a9e3228b0708f223b426a91508d5b3e14356484f92ce43dc42749f992da2c9c4fc4a478c761a6a2edce070bb5290e0368b6081fb07a40f380fc907f2aa44c48c69154d1d463f5883f1476291c50e8a030ea2290a2ecc4f70bb130f617289b293f742744fd89bc82f703740bd46079906334a07ec0fd0c0d30de0598c6687071d341c14b9b9736392c7f24be989b6466258ac64d12cd20ee41d8637139e2cf257dc5551bb91356400914f09aa370a4a2c2dd1366251471289ac95e300546c24a9d9cbe29e252ece5f14f9289e1228b8893231914787864c92c720048a7836d086d) (ReplayFast.packedGroup 6 0x82c6d080b11e51004e14e829b0d36185c0ae83611c3a13d4009801f02863e146d481af1e89185e14b838108620afc3e88fb48c132ab472e4603840e358209ec1e702ee04f20c8c1c903221572300cda51e823bda2e4c64d1dfa45f22d8c74f1ca5161643e8ba88ad71a142c2856a8b3b1dec0eb8e508b0b075c74545659d6216aa1dcc0a91ab60ee436245619ed60c022aece5b129114c68c28e4489d3080c30b815289bf04bc42544d59d4238ea1fbcefd20e10c762e0886e8613198c692411f807a000404d811e857b28947fe40cb9ad6032a15dc381052e1f6a148c2190f9608ec11c830d0f2109ce2b682bd1ee20a4431686390c7e190c2888219059a09cc5628b4705761f4c3f583090d460f2c4b28f9d0892007460f818d05ee299440643098a220864788909f003a3e741e442bb85222b343218e4d0c7218b42888f71043209cc5628b4705761f4c37280230d463c4215ec553079e099215dc5d316660ff2148c3cd0ee109b6141826c84fb12540e44201884e172209dc3f719b634ba069c05d1b6d02568408b6880d737a41d7404f88a643142264025804a147c04a829d0ba20e8c1cf813b040214cc184882509be097c0278561170e208c2848c18809f04ec04a802507460a74100830904c60e7c02787f104be418437386950a66034c1ea851f09aa061c1068d5500d6405c5008c14840304ec01283a304c6013c069851f000208044b3820d1bd6097c1f9831c8403013c04a829d04c6009469185b122d204ec1cf83a301a60f3c1ea851f0002097c26a8187041a3d1c6ab840502f201ac5938f8b1c061784885844a80d7329c061827d202208045e5882300d61e2209dc04f004a098c1cf839307460f3c1ea8001059a04ec316863904be13a41068b3101ae016c7c58291160e23b40ca8fda8277013c0128263073e0e4c1d18095079e0f5428f829d020e00048b4830305f608340d18e6704be045c06b88290256158413888ed20fa399452a40918aba4542012c02509d2024407ec4950c990246012853109d2083412f8095053a013c00080d7012211e40d281b10ff204ac07e91d3178e0b0c67b830505750246012853109d2083412f8095053a013c7a38deb080a05e47758bc719ee0c140488c7e804b013c27481bd0aca341404a86950bd2068c1e7820d0a6200041ea80d708c210bc78b84dd075e04ec01282bc8b0746641d74565812a0bec152804f09d206f4298820d04be0f3c14e85d1020e00041ea80d708c2117409587f91f160494474802f00820ebc041856506be10cc25c8f411c911596000826301861f7c2b289031096279a2aec9eb08fa2792100c00104c60802138c00104c636dc4258e6e81a7000401e809b01a50256274820d04e2097c29880950a3e00041ea83a31bd610142298ceb0b06157467945838ac2160c2ae90ad13a1160e000826305c60b5c503891b1a56299a2aec00104c613f47378db71ba613dc29f855c8ac30004131831d858239da138c001009e0254091820d079e068c00082a301860f5406b839f03e6329c0a38451200a344413840958a62013c12f800102460834151826307aa035c229805b024a010404a8e3b063a39bc6e98f850a7e0a543238f970b0606c422e8d15139102560008123041a016c092804108a60f3c15182cd1c86068c04a81f319e6051c80290f28a63026c027800101b113a602784d58002048a261c519047110166ab8deb0de906460c88bc11b91064660e8be30322341a1fac65b20c90c2634a87f11f5a372a010c69500423eb44f742bb8002098c8989121056f39bc088884a84fb33545818ce684e718e4316852f166509c664f8c5720be2e42059c4e9220d013e0008263009e147c0598271053a097c06e83d50746072487c8453204e39da138c271009e000413180d704be037c1518ce5097612fc25a85851a460f3c57d4271816618dc027851f0002098c12f80dd04e211e40e490f91ced09c6131859d0c0502ce027851f0002098c16683a304be037406b80df07aa0f3c1cf82b7053a09f405986390c5a400c138829902ba19c42298272856f013c1cf83cf07aa037c06b80dd04be098c1d1800101860a8c2e8827d0c7218b45b782b705760b06101820912190ade6538fb115c2465415b9029008a2c1a15dc51f1ced0ade2988b7884fb010c13184c310520c0c3d08053109909ce2bb84d51a223f6a059c00104c643e417c894d02ba11445328e76809f035c12f80dd01be013c059827304fa0f545e38e3b04c60f3c1608515223109f613e83731c7509f65e3800105461ab43a842738166013c06f825f01ae09f414e804704c633dc31b902f19ca12ec25f84b50c02398c1398405204d09f613e8373204e33da13ec00107ea33da059c3d5009e037c06e825f01ae02cc2b0829d04fa0f3c34a82cd0002098c06182b716de4534217816905760be4304849522fa17ac72f91e914b62a144948a0f0612299a15dc1e5086e2394400845d0bfa0aec583839d008a258c814914e8c131a5415b914d0fae0b341a182f9092a396c30484270ec631844288bd114c608a450647638d1e28b47f2890d13fe28cc29e80af040642ca304c44b229909f641483cf06060bec0bb9003200a10bc1ce814108664534015827d14ca04822b0c0b3009e037c06e825f01ae16241e7856115921ab480245898002))))) (q (q (q (ReplayFast.packedGroup 6 0x26d20bec0231d9216b40be838c8cbb00646cb80231b8101ae5ab806a8c1f27844f18de513c918361d08ac08b4707fc74b428180323e2c0608b3a84ff09fc1408c12876709645ba41f783ee41da05bc019047608dc5df8015004602dc1d943f5a25613dc1fa45a18032082c44343ed89ee0fb22bac9b3090e11ec2ae8d63136d14063208302899f058c7ad43218816304a188c3d501a1009600c8024861f252c4d78a2b05d2257211cc3cf0e1107a600c823880e7138c377406584f2369400f88111a3d00660328fa916020064039839f164901ce0398ae500320c3c5f48acf1cb22bb47cd8b2109b62be4109866f03d2132c1ce838f1afa2c3c23a8017064a01b428191d91dba15e458941f180da140c76e41efa2c628d20c4cecf1da5019600c83a115ca2ca459084cd15f2138c0328019042607bc33781f10cce0c4459283210c8a2c7430a84cf0aae0e3c58783250a06078c5898f75160215d46cd818910523d7a267c019099e0e3c58744cf8a060c9459084cd15f2138c10981e30c2a2c4c2938f750f2a3ad45804311861e45d400c41e181a6359a032c3110cf2199c00b851700ca061c00c8041073e006433786790cce19d41ce838f10b21914435883a80cb0064020803f03c207a41cf839d0386006433786790cce19d41ce838f0c8a2164435898f00c90c861ce801886270c940368fea812701b4049430f80320dd458c426d8b6e175a10fc4d304860c4c294401980322b3a0ecc4cf1da9006657c8b0906222c840ec80c300023d5c00c41d996122c847af8af9006a155c43b4019809600d426784e306da00620c4c24516090196187806512ee2cf208ccc1104822ff2071c84d194901a6208803b064215d407385a31bb2038c08c860f0c1a1cb439981f703121c1c3c687fd04da168409789bb0b6e1c6438d87170e22076432e829300d2140410f487786da3eda437ccf9184521561d783cb1fa9213e68e8b0b081a35122d1c4d10b4638cc6ec484d98ca090464344ad98c212b43d58243190521265b48a27172d20fe14e8d651579143e26387ed0a1e192a412c4931d8120468ed8d7b04f11fbe33888108ed301cc3f745318c7e1da211ec0730a61086610c823c880f00042034819898639ea324c6710c9114462888e2e8a1b098c2864209841243e4000902a8b8f3ccc78d44c5898a171a014c0291fb111a62348b70902f136c5da48158c4a3862408c6751565203e0398eda81b301cc06c4807808e21223efc4d715711f5616b8e788037006c8be42398fce08e23e5c59d1e4d1f260208d6c8f8710045bd440fa28e103c6098403197d103e200840f181114367b8850d00491eb68fe8a2c8ed33dc4445858104b24182286c25f0ed2135c3b8850d1e162dd2286c21909ae1a54288862516ba2dd411c8023053a25ca11fcbd718de08fc64944eb8a1a155221cc43b087213ac1af40d381a63c623d4c48514e91e861038eca88b3231c73f88be86d3012c01a84d308b20db4271872d1f6e40a43c585091ae2156c0ff90c7169103261b480c88f2701347bf8f608f1334b45d8836b1a711e0e8e48cc88ec7079c0ef81c28eb3058c81647539d363e3443b472f8cd6401c7fb4703805a000c3e18fe3096d1aee39687370e5e35c435d87028ea306ec32646ef8dde2d2208cc03b02310fce6eb8aa4860b3c4c77842df87e628a4305830505be0bac5104741800209a4792473d9c2e234a161c177129e0b0a372ca7f14a22a4a21ac43507011ace0748f7e8d53266c627405f9192017c4da414982921f9a324c661052e145a321c023002a08c4402418f831e157231ccafd1f3e35fc7b087531f1d18b626b916521822bbc6ae461781b218da304c1b31eb238a2298d035037205840ad8eda8a2b1f440ae44d9935226bc4de88b31b2223f2204c37308a508f62a6823c87db41ac82540278cc2009a1f5ca21206628cc5968a30876f27844f188b713a21f244f4437f8bfa3eca1bec8c3209e22621bdc8c9152204444954349897212cc7648870868f153413243139d7e203a0b5c23b046a12e428a831307d5050e2f28f0a80bf23f4101868b0ba22054408841b0b6a04c40a189b9209635640729025202a3f9c7a1877509c21334204857306d6013401980e90e9e1db405586b30d9e1eb402f8d83227a12241a38d7f06921d0439e80110d5205ac1f6837f1cd90d1e1ed88110a7a3bd47a9837913563a044db837d06f60d1a055c0e90066138439c87591a421e0c6bf83ed06f602ac1db414384c622cc29889ac8027135c26c8143002614cc18183a312ce2c9c30480d1074e259c18182a121ee2ac44f088df17ca2622304c4d90286034400983a709ae14cc18189671da243dc4f088df131202345e544f599d6064225bc43d0872198433484750f6110ce6f88d148027004c0a1c00109ae009426b83111c5a0a8a032c6670cde1922009c56d09b203441c9853307460e9c26b84b5096612c400983d904ca3d7c83a80bf0d46050c2198e6902f211d47da87d10cd236bc0328fca886710cc68a8e030ebd10ce5f08819126a01745c84361939e37f2009c56d04ca3d7c26c80d1072614cc1d183a709ae12dc25984b107b241d405f85530d46004c0a182a31b5e3a4c26c84d709620d8417d8acd086606bc3af8608886711745b584331a2a18221b0c4d722da136459386088287) (q (ReplayFast.packedGroup 6 0x19fc33785c71cb619fc59189d51202129c08887790e160a1a337cb3106f22c8c72d84a7146a1dd43a788c31ca63a4c51645c78bfa02cc151826f0b020fec50082971b4e171c0838dc5010e41f433f837d0f4202a433781111d2629fa337ce931241171e33f8b230b8e1c3425345c784ce163c143457581660a8c14b8295009e35ea2b3c5690701153e1058e2f105a35221bfc37f083e07222a3c77301c60db463190668a5b297c3ea8a7689ab02cc78543b38c7a18c4312863f09ae05ac1c08567074e07241d98581083e1fa46f7826487670ecc05986250c6205ac12f83810ace0f3c15e43b38c4a05ac2b382650c4a18c40b583810c7e135c2b383b30c7a0e9c6aa8d5709aa02cc75682a289ab1894318816b0702159c1478553073e00040688e4e851f0004132416b8af6135c2d680b38b4e02cc312863f008e05ac29688090acd05ae34a80b30c4a05ac31f8047033f1f4c1c0416b816618fc02386250c7a16942d386950fd21fdc13286710fd2011c4a58001041a026c13e8f471aae402c3d88f8b02f20f5402085c71a2213546b340b38b4a169c0b582f70c82179444589cb0d8e1fa4150819f056e099405980c3041a36d43d8854f0e5e3fdc4218a450f823d6c20d83d51a2200bc1478d66856f098c13487f2833f05ac17b89cb0d8e18a42d285a7033e151c5e1419f82d6222c32083af0b4e16944e587e902d609941068b3105420a7417b86c711161794166914d1b6e307c06b866f033e27fc8e7857513860ada4e5c16b0c521f722bac9ad0aea385a445c16b0c5216942d3888b0fd21f72445c16b0c521f742d285a701ba09a43f982648fd309343f4854c8f6300547c946c784b243520b5c69502d612541bf416b939605ac363888b16ad1b1e24e80dd0bbe011c2d285a70d2a09944da854d13f206d20b5c9cb010e0a7415085e50bbe1a546d880470b4e041c7c587f91eaa18440d0803d035a05ac8ed80f30f621ed40508e83164636dc78c8d130d8e03324e5c2a10bbe1a5402385a50b4e1254184864b0392355427687f902d609744e58239102928360ad8672940f0dfc6124a038c6a18a41c04a01904a415c3e849ff83ba1904801429184161f9c14849f98c4e0e0235dc04b09c61aea4fac5fd214119be1ea8be88b8f000413185c70cde380a3a8c1b90ea127ae13283cd0501213e68e884f064230fa24ec56d0d32098c13485a50b4e1fcc2f285df0fba377c31485fb0542127401e87f91eaa3e2c68b83d3079a0d74276449d84c6169c13485a50fe61a642ef849d184a1f7431485e513d510e621c835c93d715b414e80ff1a4e3a0c67b476982b605843b449e997562edc2068b7c93cf18dc70e49e5853a145a304c1a70c111c0e1ca870293c7014c00f803d034206b446f49e189ae18c429787a3098d273e358829b0245272e1b78be888cf174c4a38e030852119c1c049c98072134c19a42db8bde443a16ac2db145e288c16a8a4c938b2ea48678b5a937b000c1ae415780ba07fc3bc877b0dae1b240ab89bb83ae168a4dcc3a106ed11ce72d8a0c87df00b41f78472936f34a40f944f384be13ca4d3c9a705c60bac52649a793ea0b9c4d944f3934e26dc72f84f2936f13cc1718a028a1f149470744f384be2832055c203026216d4344907901ca3a3c3bc8775009a1edc3a781310b6a080c0728a370d123cb47f387e31d1e15cc27980330156414a276cec309da143a4dac26904ca153424649b1809a305a4d5cbbd04862ff2488c2650aa20972422ca2f118a292c488884514391f0e5d98c130f862dfa4d4c55d03f607e445a499f981e00ec651483f97ae3f5c6494019803220fa287c0190a1d1c0e00c8702886b006421a499b80322cea0a4c0190291182600c86088fcf00643f3456580321592316c0190c5912de00c84b68c2f006430b43f780320fda202c0190809008600c80208577006415d407f803201fa323c0190c8d253600c894c8d5b006435642bd80320af24c7c0191ff902c600c80b092db0064757496b80322fca153c019054d259600c8eb888d700642354431803210c215ac0190569252e00c8e22873300641cc45ff803217fa4a4c019173d074600c81d0928f006469b490980322c7a481c019179106c600c81b091fb00645b34469803211a2474c0191df106a600c81a88b8f00642e348df80323d3240bc019102d231e00c8ed6917f00645ed48b780322dc2454c019167d06de00c81b6911b0064569488b803233a2443c0191c5121fe00c8e0890f30064562486b80322cca42cc019175910be00c842e909b0064588483b803223a2408c01915851ff600c8b068fbb006457747db80322af23e3c01911191ed600c887e8f6300643e341178032045a001c01900051e8e00c87dc8acf00642b3475d80321f6a3a1c0190f691cce00c87b08c570064315472180321d0a38cc0190e411bd600c86f48d7f006435f467d803219f2332c0190cc9174e00c85d28b7300642dc4577803215da05ac019016913e600c84f88e2f00643ae428d80320a3224dc0190935118600c846080b7006402d438180320e020f9c01903e51c2646f89e1011a2622168cf0914da0b4454446ff81521e82377cd09174e33ec5388508848f1bfc1234679931e11fc2438489157d19d6026878a86431034190466f803243242e94667919226bc4dc89b10f46) (ReplayFast.packedGroup 6 0xf4c2b4856d09ba098434c826304d221a41cb829d054204842f4906f1a2216fc8b68079103223a468a8fda824315b426e869904c609a42f08b3705f61d7416f84811c3a185c31b809d012e06b4140405185420e841d283cd07a60aec00f861104f617941d083a5079a0f4c15d805100a6007c14a8359084e0a7409088871d3904861d283a107a615b434c85690a2e193409089e6852b09ec1e9844a84f70a5c1d083cd07a612742ef869904f60e941ca82bb00a6007c00e82630ada09a47b291b70b5e0d6c8588e67083a057416482950c12278c11d82bc85930f4c24e91b71d390af67418d2709b10aee34c828706be0aec2f4849d236d0aee34c835f09721ff41ae8427088a17942b6826304c20a742ea82bb0c9a0af43f582c9068f45b47ed42c98fd6151c72d89d4857b036430887f9035a030402d41218fd62b8409042bb859a08f46b287eb1fb62b847f2429787a60f345f7429584163c9404b8167236e278c3fa42878cd2170403f427b8b7215fc2a486768433302c2088cc6839b11a445b87330f0e10a420a419d92ce3c8c16f419390161d0a0a1c6c70cfa008c1bf88a880cf03740334129987a275207fcc3518b9019e07f85810a16000407f825f00ce0a8c14a8ec901be07a2033c00101fe097c1518295052e019c0328bc7025212c425980651f2e00040a1841f04fa15743298945093230020a1c0010bfa3c8c1648f050246076c0bf8043009e0f5411c8c371b160d6a094cf0b01ff01942c085df0d2a0a7407f406780ca16040c986950bbe019c07fc27901fe008c4a441039c760642033c29d0325019631f8581039a050c033810300ca08ac094819d027e0a5c17c8a030ad213520cec37701be035c1e88003239607ca094c21b0c8218d431f80650692040c03381430b02073480f83bf0b0209e4011860106ee02d672483ae80cb160431a814300ce040c05a86290c7e169c7b782b104f2007c6d2901f239e086c1bb87a3098e01943e2851c816b169c05a410380ce18fc1ea82ba816b160414e85ac80cf18a431f8635028602d42d381030a42019c0ce821901660004094421981ba45320cec0b50b4e18d431481030a42019c31f8143050e45340a180b5020602cc0ce40678b020ac403380230431067614f81298ca6048c6054103816a169c05986410c5218fc0a18581039a18d4358901f1ede09e46d28601239e0ac400b801f00fe35f40818129050e45340ce4129825206762ae86531862183a094c7b52299040e05a85a70c8218a431f858104f2005c6be860100020a1c01183470fb902d60a186410c6a18fc2c0821b016a09e430080230b5a0d2426d82a300020a1c1d78e490f7e06742b240b5816a0a5c50140b58c7e02d415d8287027e040c0a18581039a19041fc8129057a09ec01183478f7e0eba15ec2b10ad2099414d85530ea6048c8a686670ca630c41db40b58c6a097c1318581039a0af414a80df0169040e0a186410c6a18fc3148581043617346bd8ee91406040c3e887a306920fec73383c5068e098c12f8554868f173450181431dd235ec3e886410b02040c1fd8e67078a18a431a87fd0c7e28043e78821050e0a6c8a686531815050e0a183470716037c06b894d0839050e31f83470b02073431a8143002e10741f7842a8a9f3a6c11c442b8c7e050c09f8123050e0aec02143ef856a1c642b4903e877f1ed414343478b0209e41a3838b81be035c45443478b0209e400b863f028505f621688be82870aec1438581039a190431483af028612cc0be82790c02008c3df838d077e20420bec1430b4e0aec1438641075e16040e6817d1cd60f2c1dd8ec10e0105f615d82870c820ebc31a817d056a190414382bb075e050c0be826f0562169c2c081cd0c52086c1a383d306e62894186854f02520e2c4fb83ef08560d4a2a7c29b1c4105f632086350b0209ec8f5817c868f15a41ec42bb8c6a160415d82770c52136c1a385210b590d1e1a38581057609dc26d8635027e086c2a6854b0cba16b414f8210868f160415d827b002e153a15dc2bb002e0d1c2a7c4db07a635f21a3c2b109b618a410d83471406072c1c7851c868f160426d821b068d0aee26d858104360aec1a3858104f20ac426d821b14060e3c5d242bb8b0209e426d86410c6a18a410d87f30a420d245a34287850e0aec2c0813f1e6a09e431a82b509ab0a6c81f821112990aee15d856914050aee09f8f350b020a5c13c42878b0204fc79a827a82fb008c1c68dff096605f209fc28705ee160432091eb04f6008c09f87bf0c6a18a415d413f850e160417b827b04ee04fc00f80230c8218d4314829705760fdc26a88870ad226d426d83ae89ab096c81f83cd01810dfe12b8234850f0a1c20f872f0c4e06d432f837f0cd6153c26a84db0166160413b829704f604fc3e884b309622d5c2e3804f07a635ec7418c7319ee34441db472f89aa0a1c20f84b3092a0c246b481c9036a171e5ab848c8a9f1604143827b02e6107c105849503890a1e26a84b3140a05dc2a7828701661354151826f09b612cc2c0858f1be2396c2e3470d8d760cda337c5fd092a35a22e3c44d05460a5459185fd140a3c1432385751c7606b40d485c7204a24945188a8b022230a22e3c37b18522a422bac9d7204a2772143c0b305460a5c13785fd0b02099c2c7857507f620945008da71ad2))) (q (q (ReplayFast.packedGroup 6 0x5840ad880e80f309a40c9403d80f63682002c0b101ba0e9c00281b90342021c01e82610ade15a404a8e8300f247b404f84b9096603dc324821a812b3c6427e8dd3014e158201ec0b101ba00140dc81a1035a01ec01e826501a23a6c04a8fc913360a8c3938e308163037400281b9037606840d685d100a20a7413280b101a20b0c16f83a10ddd034601e839500f2136412b8e8900060f2404a40b182d602cc5a7409593720f6202fcf8500bd001603d80b1000a01442264005816201ec22680dd0162025403d8f21012e0e9c2f28751007a06e40dd81ad08960d944cd85e50ba22aec1ba83cb18420a04126877f04ae001204ac3a10372011c05881bb007a0e5404a80d10bca0e9c61083650ea2174455d81ad04ca0f1412683d7000b0b7c6498005183e1b4c648400581fe038c271800503b1034603d844b016302c403d81410c2102c601e84cf016102e640e9120816301ec01e81ad0cca06e402380b1063a2aec47140b1807a06843da8abb037206b400184d900f61994471844113d63a6c37b40959a023ed203dc11b023a00040a582a102c60a6c0ad807b016211e46a881b1061a02e41f780d11ece0ea465385810242025411f8ae904ca1f642ab84fa82433e147e040d180f6046c05c8001023a056c05881b1061a06946a88163041609940688bc707a6048205cc11b023a056c05881b1061a082c3f384c3017104866b385690ade34444818003080d03461ce80b181a20a3c05880d102b6058c08d811d04160004134830d141a197c2cb876908ba00740bc81210026348c0c689b48243082c08d811d061a1174000812104ba3a6c7fb87a7075d048608d811d052237a41d784b31fb902c6068807b02b6058c08d811d00020a3c058830d002614bc1d9908b05221232068c07b02b6058c150811b04160f4c1e6856d01a219346b4837f02d63c04130822b17d24764617843b06b6344409040d1879a0f4c03d81630542046c08e820b000216ac0688597038e0c3466c83a1000634448b68ab11a1503462b68179034201ec0b1820b04c2101433b40b980f6056c14d81630236047410582910dea12fc0bb8137058d02c603d815b0542046c08e864d06120a3c7648291100901ee058800104d2068c105807b00061fd403e811d0236056c05c81b9037a07a41b780d1075d07a613488df07b212c42b6858280f7000413480b100f601f43fa80450236047418681b9059a058c147830d0106052c2b6842b071e23b48eb8cf310021e2c8a7407b800209a408d811d016202e418681b902c607a417b828f00f60f4c1668e4f229a43cc67941e9837a046c08e80b1061a0a840d181b9053619cc0ad8163051e0bec2b785691cce12dc1f181e90cef453440e8cc08ce715b4147466f873a0dda32bd09d090a3ee432b84c085cf0b9c72f466787760eba32fc00104d2188c339418f848a063a32ec45514850b66091887b18020b641a988b305d222aa1a9c2e505c6157216cc8c3116a0bbc456416d85b205b20a2c14506a518f601a8876898b12fc262437f85ee19ba03dc07b06fd18961d9813e8bbb136c2ee460f83ce183a153c1e7054d0e6643f84c68437086c1cc461786461e4a23bc18308ed11ae338846a898b12d426240b182c202c2307c1db12d50a9e0ed82a687ff183c6228c2d07fe30ea307cd19081a34f20cdc6cb1df607540cd87768477096411d85f907010bd617a81fd09121494287865923c918261748e5e8c0311e44c84287850e17a22fbc07921dd171e1a18b5b126516fe6e783b88b5b43b447e459782b605840f94581852e2e2c0188bcc833f1a540cf45658166049a2aac57f169515364c883028a930db401a84d3202514a619281f087db1a1429885291e32080c83c87750e9e0fb427e918320d21574342860b0a92276423e8cff21220a744df454982f212444218f47020e0bec7a18e691cce075c74689d287db1a142cb83ed0a6214a629489db04c622d2294d09b0a5114c60ab8ecc8a5322ec13189f08717194c1c54521813a010a288ce5f137d142e346868913b505b60b68eee89eb27ec81b44d9808e35bc03c81a1035a2214016809f04ae016a26acc93093b1b4466744998b0201942d741f18062132c0f844698a6614bc13486250c6218fc1d383cb07260e7c35184690a96131c3ef886b079221a4288828f08a2344467589c088d30e9c31f83b30c7a16942bd857f0a6244dc147812309e907a60ad816103d109ee13d892e81db10340764439834606bc0f9442b871e0dda01dc03b208910a6101868b094e1de43b385f70dae16d4739836b20c9107e43981c8882b26ac6084407878610e21fdc5e70d350fbe13a899504f10f16717840713350efe44686310b7227821dcc7a306ed0ede8d785288717048c609435f9dbe18da1acc5df140616942d3854c852f00e401a8b6884f709ec14b88f286931a4c68d416b9d8605ac37342c98c4e18cc1c042bd826207fc02e83b885772f1462e8245189d0abe4228a3a852f043c089890e852b2df46fd8bb084f7043c088895c823f280c4cc87dc81b71dd43bd87150d923d2415740d5823e036c06a805a847b26bc52085251479032e065909482771dbc2bf8c4082433a0c6b34051824212741e9805107421794688916d074a17441318fdb0dde04ec11e8cc313d2142464f412180a20e841d283cd072a) (ReplayFast.packedGroup 6 0x44288de908ba04ac162833883230b0406f80d7047a0004131847909220d1c414845d036230042418e17067e073c25187770f3e064416d86b70e3e149408d419183220444549434788f20b0411e812b067d045e088859b182646dc08b8366867f0f3c00082630906385c16281911526044419c42c58002098c1628929124214947fc42c584c6080c3ad811b0a4a0b1219ccf4303210b0606f80d701ba08f40008263059a0b7c71b845d020e04ac13882e305e224b44258aa0847b03741ea8263058208f467b8013005e0cfc1a38bf1059a0ce21a3c0df01ae0f3c1ea802f085e2ba219fc263058233dc1978339a0b2149472d8a38865f259c0bb82de861b000413183fb08d60e02160c3cf00020b041318e5b0f5a28d217ac3ed22610b2e11883f6817b097c05e42c7800243e41e782c705960bd48fe8a88859747f44e942c7a3fa25ea162c263023630ac27941919cbe24b20a4c14907ed00be01783d5000240b4012402f87aa2d94163839d07420e3c1cf830d002a00bc02080250322162408185df01860b1430583591406439c8a6913519621cfc3cd86c11f022f4a0c8c025061a010419f802f07aa0b1c1ce83a1071e0f3c061832f03220b3416284990c5233cc31a815d0aaa15dc595878919820b2c658432f804a0c3419f83a1073e0f3c131825f053a16ac4c786351c750c766bd815d028e26da186c3d51d460092165c503065e3e02163c02500020f54816839f19890b1620f830285331a4428589dc85231c3c62e4279861a202c0f940c180ba0302033c0671f9101a6141806884e7394c7798e4684a713f41fa8d66808f0dc4023423996a62012102c56f0d35074612c81d083f714fc34f41ef925a240417a88f0838f1fe41fb41a98b5225dc2be82c6834b3a0c2ea8e3a833f3a0c7b18e3a832b08140fd88b0807700ec601418d910e06a4326418180ba15aa08dce5b151d036603d83f28183081c824859d15e9004e2b68012813f0a8c17d82b502b9019e03d8d7480bf1f0403d87c880270a440094047884e046a022c005013e0362009c04700be348c8b483d900ce0e4c1cf83a304ca41d42a986a30ee2004c0cf8045085a03041fd8381086226640ca8361068e208c60c836d181903062378181149d011602383a300be45a469183d920ea0e4c13286a30ee2004c0cf8553017e09341cf83a70b02019c7c4872b0182011400e801f031a09e415281a5038e07bc65381950472326c64e86a718ed08e619c872d1ae21c1c11c8cd1190230641f48cba84733bfc1b6916d189d07be62c8ca11d3e33220e3cbcb179a2f5c1b6916c834b2da45c98b99171230345c78b8b0c32403a0cfc393084e1cac00e801f095d03064cc8acd102102f672d8a0880bf011c1ec839300be1a8c11c405f808e0f6483a804707b20f0c033839f074e0e8c02f80bd00f6165c0b18acd15d20c3c5e5830f164e1c2205ec04707b20f0402f80bd04d20a8c0608b9d10f1030602f825300be011c1ec806707461b9c1e080bd05460e9c1cf81231aae0a6407b8533098a2b6c1aa8451086603045748e1d1ace0b8c53a40c1a1ee3f6a05ec52f04d207840cf85fd016d017e02383d900ce09941c983c3078214bc299839f074e0e8c134851f04e6072405e821100be1f1c1a7885880bf0a8c0d286ad0c8e114402f8d27101902f602182a1053602f442781c9204e20340c840bd8e3204843078bbf0c6e201c70e88c9017a287c2af81ee80cf011c13481c70c59011e012850d0c5a019c446863f058a0b2c16e839f008e17442f286ee808f14343168067111a18fc16282cb07aa000416e80470a5e18c426b839f21f2147c151825f168e14dc731848101810b2e16583cf22d2009412f84d7111a13ac29a83118fba285a165c3b300490b0e27181d8855f1aec3aa4291873e0c4211fc93912de0fd44ba421b85ba17f44b341e184d202c4150805b003202cc13285e103c2086c3ed862b0bfa0f641d3868720e9086e1d187f083c321e42a983d881833fec54e4019816600643a8807b00b612541ec80fd20ea06bc3d885c8803309a4058849500b602cc34a8d0516a60064503907507b10066059869513ea341402d864d16a609948be85f9027a070c0ef848d0476008c150829d003217ec39980c11f621f0c15740c1816645f42fd8b530d2a27d4682805b0c9a09942fc813d0386077c246823b00461ccc16680c1081e3f6a060c0b316a6341402d917d0bf61a544fa82650bf204f40e181df091a08ec0118733081e0a8402d80c1126e460c49140c185420a7402d805d1cb6232c46c837d09bd016e05986950ad201442b684951b3e19342fd8daf059a098400c82a116ee0784059856d092a0a8432682610436367c6d7869503461fe47c580c109ba3c5c1e6909300b503061348871072e0d3c060842e843715b405984950c9a06bc1058d9f1b5e0b342fd80510ad21a54130801916ee078610d84ad03c23ec210dc0511c3a33dc5608fe51212103a0f4c07b1689071e23483c1077d066e244819a837316f42c641ad8a7a1a3c77a41a588a6213a0d0c1610421064e4d69163119105ae03d91a4824314643f2411d8002098c4948983021a28d208dc35b06ba12ec75340ff88860fe2071c0f71e2e01ec09340d180f6082c0e240b181661a5424a85e90fa6341203bc03f0bee01dc165409f8002)) (q (ReplayFast.packedGroup 6 0x9845088d61014e1b1451f8dbd039e261204fce5b04c60a7444c892b212a1dd43bd8dbd0d920f341318899053a016c10d856d1242294c04688f1013e09841bf890b225a246a10dcb230435083602d829d04c6114410683a1047b02b41ae8d10841b083402d409f80b60a7404f8451027e0836879856d06ba0d6c00e84b904c220d209fc05b0ada0e8409f8e8304c215bc43a85771a2104fe0d981a7137a344204fc15d041a173414e856d0ad204fc011856f0702027c33e82bf178d04fe14e820d0b9a04fc02d8263164615b4130856f0702027c2618bc7043713f478c8db701a6080a09fc29d04c615b434b813f0fae086622991a2841b0f4c10c8d7b02ba47842c58ff5072a083210cc29d08a508360ae8fed1af5080e3e5904a80b7396c02d820314fa29ec13188cf22da026453a420393a209845048263119e029c02d8a7b0ada081c1e68a73212a1dd43bd8dbd0d9244b40668a5f06fe224a04dc1230135016e72d805b14fa1ea413188cf040e0f345398a7d1d56080c3ba874f1d760de46de8eb7014e1a14619820d12f227448b682431e62378c53b85eb1ce1083613188cf14fa066c4e8405b84c6016c106821b14ea29dc8ad897902de080c13188cf014e016c4bc89d104321c9210dc26300b6083410d8989131611ec10c8e168437098c02d820d043243d470b421984c6016c187420d8ada098434c87d70bf6123c2d38d69093203ac17c42038aae09841318a090406285402d8957041a0862101c55704c228244d182eb0406385a10cc1ef04c220dc4d1420383de09841318203142a016c4ab820d890e11ca101c1ef04c2121423941ef9cb629e200cc01908a503a678682f70c4a1932047c2130a51004680c8b48801f323c00783a11795003e6498b89073e0e3c1ba839d192a322c64884cb0a0600447d08fdf096a325c326861514ba0dac6448f5d191a3e9c20085730e92003c3c684f10b3d00461cf8c95071e322c281806d064a0e746488375171200c40438c010392217410181ef191a1af436780e91f4e100c04781150e9a017402b88030021080e64a8c8b179608341018c92841b08645e58c8b00da00c43a287470e7608340738c7507f2106c2138c891ec2324a10cc04b189d083664583250d4a084c62742038a0601b419284cb0062343c5b083b108aa011c7608c8918ea0134270821701ce1aac30b86eb083611b20f7c50300da0c940188d8d1f4e343c5b08c8d076211540238ec1191231d4026821721f5035e26987370e9a1e744e4836501ad073e117837f045229a20cbc0051add06462a48efe81c70104071415391920fd482c411d8002233a08bc7f90501037e03d8bfe81bb0e9473340d78002343c1968d9881ab21bc60040c38432327a05ec039095502ae62184c0813709ec6004081859a0b5471b82ec805f28cc4828a20804b0bf44bb8c008003396c040802f0002098c0128901121a24a434783d5079e247c490853d0156248c04d90f911e238ac1778487017a0aa204dc00112460f3c009802f1086125404d8927075e11ec7ea88508157000401280d507aa247c4808081002600bc09184951bde0ebc6f48962804b00041318203004a28d44d6868f0156256c51781231c5641243bb86db090e098c51a868f005e0f541e78a2b145a14f48fe8197017b0d9c0ea90a68157035c1068263004a28d43478203145e41243bc86d7017a11ec5198179108607cc08380aa817b009404080dd135a004c01784951bde0ebc6f48850815704ac0a940918c96086c6004025804a0a74012808104c602ac54f904b0ef21d9c0488a99017a41b44c181d3023502f6131820d1ac605e406b83db03e63ce40a38a948123098c0558a9f20961dd46de80910102098c54f868b017a0f3c1318a851bde299c896825f141d02f6131906d1306047422f40ab8156037c101868f00020fd41bd8ec681570094145809101860f541e78a7b10ae214c53980bd040647f483c87750e9e36f43bc870b1d6e090412a8e87051202ac17040df879e080c83c87750e9e0fd4543853d225e0dac743825f1421009600082a30102000401285e50166048c7158c0a8123098c737868f012226fc0978cff1e85024614e828b04c639bc10180c313ba0fd44e883d104be080c4e9904b0eea1d3c6de87790dae0fd440d881f13423dcc12a86dd05c22564055408184c608f404080df08f2045c04881911306261c29282c68323098c24189670002064449490691541064687f81ee822f037c23c83d50102259c11e80011aee385c17a89de81bf0f5404089670606037411e8013005e00041d7809101be15746bb89df09120bd206fc0dd0026097c0418bc6812302044b38e5e81030b0406f80dd047a00bc00083d5079e0644040841f108633cc40e91211b6e269408b811103563002040c19101ae0374009802f020e02041d781cf036102061c88191079e0f54160802f04e23d1c040817902ea02443df90f7061a1202138c1070322035c41481cf825609c20c8c0dd0322107c083802f00260ebc06f80d70002073c162848505b6248c131848300263d0c095882908ba37a45e342dba0fa08f2162c0dd0322107c083802f00260ebc1bc823d20fa098c24183cf00022a844968a892092212c3ba81d70e25073e1608e1704c6120c06e8191083e041c0178013075e0f3c06f80d7047a) (ReplayFast.packedGroup 6 0x3440f0812102a60e1424a827d0762100442381c3051e37a45ee82a71a9e09341d784ff097e3b1430390891f6206ac3d58cb502e62fea0d5c1ab190a085c07387ab196a317c025831283570a0c63d87ab189a05ce7d18d8f1dfd054e068836503c200040af8013041601ec1c284950742211c147854f017e01ac764818c82430d9406881e10002057c009820b00f6232409e868b059a048433283a1070a12540e080fd0a4206d40b9829b0b1e0efc23683570686287c2eb87bb0efa1dac766840682430d940f0813d059a01ec13e40d1841601ec06881210742435a09ec8c920b2054c345887d062e0fba090c29b06ca0004150869b00f61484000826502be0e142a780bf0aa61c643c8842f027a04847548357097e22fa068c15f06ca00041c280d1036e02fc14740d1874a01ec552839d065e4042000c3cd000201ec02d839d01a205ac8d390051a21034603d800108f20a8424a849101a215bc2b4839d00b616ac0d587190536098422f87330a2e2b847258dfc81a30a84000807b092a03441d28aa5065e0e74240805a81a30a6c00083a5092a16ac23c820b00f62a947958e3703ba0cbc13a816b0892109c1ce863701aa37f2000c00100f6072403a80d0846b15bc2b3400180f6082c0688075038605d40b984750542368414d826104ea08d4224807500f6353c34b83cd0416070c0b9900301be0a8416685570026061c88091e3075e15a4399843f085a280c2578607095a318484484cb076e000221fc43f0d7e3b1468244af881e3f9223ac01301d2034623a82cd065e034223ac47500f6082c17d81770386155c09f8741110e19941e683a104c2120c476447580f607246498b890aae04fc1b683a1190d0c068f9830088cf08440f944299cbe0b521c4c00f190d08ee11d823483cb0fdc8c1907908de055c491418585be0bec600413b9cb638aa048c57d1c2900962e0806306a211040f2917d08ea04ea00ec2a104220dcc00980250d2a00746ef8de105ba0bcc048401d8d2a0dcc1e583d308520ee4395801d003e000c0c2848f1f220e2400d402592ee0094179ce5f1c550736082802c81f303e423381cc81370bcc04d4433861210ca01dcfc5007512ae7158fef180112364b7809a80f323d44788f5104d10006000807880ef000403b401980020062074c00101d112260008910832f00040cb41178002045a0cac001032907be0f78ade84f307bc13c448380023cf20d0c001034111be0008cd683c300040f042d980020b621ccc1ef073102c60f780b088db07bc67a446b800216b2234c0010bed117e000909288b30004821435983de0d620e6c1ef039911460008624887700044224435800226a2219c1ef09d90e5e0f78396886300044da442f83de168200dc1ef003510a600087a6883f000439e440780021162069c00101a50fae00083ea86fb00041be440583de32e2201c00109191006000907487ef000459143f380023e621f7c00120650fb6000903e87d307bc2ff43e380023cd21ecc00111250f5e0008f1887ab07bc46343d183de30e2056c00101590f3e0f78b46879307bc68b43c583de2bfa1e0c00110f50efe0f7880a86a307bc1a843b583de20221d9c1ef0fed0ea60009110874f07bc2a543a380023d3a0e5c1ef03950e7e0f787ec872707bc3f04265800209921c2c00107b10846000821086f7000444e43718002228a1b3c00111890d8600088c2805b07bc016435d800222ea1adc00111210d3e00088b4868f0004466433f8002225a19cc1ef098d0cb600088bc863b0004468430d8002229a17ac00111350bae00088ae85b7000447342d58002234a163c00111b10b1600088e08583000444f42bf80022252155c00111490a0600088ca84e3000445642698002223a131c00111d5097e000889884ab000446a423d8002236a10dc00111b9086600088a0841b000446b41ef800209a2014c5c3005103be0778a9113e620dc4cb41d380da3de40c385030e5a1cc46c68799070a3a1422a83b483670d947bb8480833f10347d541418a4a04fe02d81ee812b312c6378b850c7a319203ac3a507a601441e6856d04c20e8403a8d6910ea016c043856d04c6151c03ccf191ba613f445c856080eb15b41d0869704c609a403c84dd072e01d42b6869704c201e413183cd1322025c0d981a71e7a1c5c4de40798ad20e8402d8697079a0984131862900f2025c0d981a711da15dc79e843480f318a41318697015a1ff4476805a80eb0f4c02d8051079a021c131845300ea01e41d0813f047901e6130807880eb0144130808700ea01e6131809480eb098c0288453079a09840cf8075002e007c79a814100f1067e2b68263042206cc1bf819e80eb014422983cd04c2098c13481d303ce43b403a870283a7114c18e82a280ff098c14e805b0ada1a5c10d826108a2074c1bf807f079a04fa03fc05b0ada45348798c2f046a007403f41d3853a098c02d821b079a08320e7c5cd0d2e0a742b4815d070217ec10c409f84c60a7402d821b1646396c04f81cf11b610a446a825504c2074a12ac09f053a098c72d805b1646086c0e788db118623741788eed19ad074e72d8263117a0a7446d904b0eea1c544618255115a0bbc0e98cd684ab1a5c2e68263118615b41bf8569119a05741c0822905ae099c2f582aa839f396c2b6805d0a62080c32a83491192)))) (q (q (q (ReplayFast.packedGroup 6 0x232423d802502cf28e40abc50f135904f61ee803d146e2432075ca2d027a0f2c0948a3506c228ac0138157007a03aa0abc361145624340138a3906c228ac0948a350d0614c209eca2d079604f20aacb3520f2196c2ed413d919228ac0948173146904a61e68a2d027a04a448680c186c201740604129825228e41b0803d02a3256c0cd89ac825300f44ad8129027b0f4c515412986c2009c46490950ef61b241e68a2d14a6037e04689ac807b037c01e80d980f6082c3a08166807b037c1f780d9007a11e424a8a390d0a3aac3bb879f027a04a4517413d88f20b3431085ed092228ca094c03d092a28e4150909c81bf048451583ef06c2111c22188c9146228bc34585b5094e1de43ba877b0f6e1db4364815f217e3cb451c858f027a037c094847b146504f604386af031904a603d820b01be43f417b8e3681bf124c06f41038b6a03940eb830081d7256c1b08a391c2626b2060c0c120020d82060c3610d161a144648027147101fe00a869520c500ae06080150056000403f82a2805703ac2ae80150aae04fc0c984fd005604a460f40eb802a3b2408180eb04c201d42b68bc71c5e47b411b817f0e32114a081c261002a3b242b681a501d7005434b822b1d92155c09f85690b72204c574801504563b2434b85b9102618a40328557027e113c14d813d11d903062b785690b72155c09f8f65236e08744098ae880ff073c03f402b8056040c0609115069d03062e881870b320e2c2d58261086a048c08980c105fe0d4c127872318021b5c32082f900ca05540758906818303044804103822600ac2cc8e6f0a1617643dd87bd0db21ca4865834f02aa2402015c599053644540c38435137e121c3d78e0704d9009e1b281e10542048c01380130206005434a87d702a2005434a8b4f09ce21b468288e908f200ac1858922804f0d94081802710c200820a8c39d06ca07840098135802a1a544c8410380260d940f083a9002a1a540ab86010941030651f80a9014e0f345054027804e0a8449140278182078410480270026008416680150d2a121c08984a10eee1dec36d86c915c61f343eb89d8818307842ae86950026005401381e1132211e41048021059a39f44bc827109421de43bd86d70ece1b243eb897d1302030417988f100ba26ec0a840c1888a0a7c4bf86e112d1009e01082cd004e078406081031cbe256a081c695002600540f0899108f2082401082cd094220dc3bd83610d9202346d9913881ab0e141c786a2818300841668d02816733bc72a4027888e110401082cd004e0a7405982f31bfa0fdc2508e5f0ef21ddc518895b14361d9c36d85bb026a1084370819907b628cc0b491de8167004c01082cd002a1a5423c86450bf6397c67740278882009601080150d2a06d400982cd053a009432285fb1fca397c1f5402588f2124c3b240218042005407e4021802a004c4f7802506a20a740138b4f0c9a11e42fe80210d2a209c1af8764804b00540098027169e27bc2fe829d00420784012807504c230bc1af81dd19ed009600a8013004e2d3c0f0829d00420d7c00a80130c9a0e7400a80130c9a0a844f785fd03c212340138b4f053a10ec23c8edf004a24e434783f3061614c448640258366035200ec06517d5005600a810306b2099200ac01502060e14009816d018216942d380b30d2a192c2fe83510b0e0074219401587661f7408186950cd217f401280150476100200ac01507963a8a012c5a7073e05b4060802506aa161c6f9416d81660a840914103818215b434a816d0c9617f41e685e500ea00940598103102a005401182dd0aca29ba081c0c10ada05b42d383d30bca01d48cc810282db17942d285a7056e37843ee40c18b4a169c31380c1056e1f72060c5a50b4e03043f482648183189c3ee402582da1f74009816d0d2a0b3c23c864b10c216942d382b702361a3c1678479074e004c05982d519de29fc8e28e5316b60de41a18951084600947158923018229d2167c5a50b4e1fa415b811b08e60e9c29b80b30ba2182c16782d30412385c20f91c50e3a2d447078e5514fe394c5ad84cb0a062bf43cb852a85a70b3c05982eb1bf225f2167c2cf01660b4c1a9897c85a70b3c17282ef13a90b3e1898a2e82db05b451780b312c217f451182d30bf629241b3847f1bf105b62fe80b302da0b3c7f7416d816605b438d86df0bf60cbc16a8a8d12fa2cbc4ea416d8bfa18a4059816d062e048c2554317816617f41678e5e82db17ec2fe85eb01660c5c7f78a6302da0a7c52c42cf859e0b944b8416d82da3bc44c9432f8bfa0c5e05982dd1cbd0c4e05989611cbe0ba44d941df83be11aa15cc01319890a661a9906c850701ec41d427d91120e220f8c55705310636009818c83bb004c5e341c58026368a0e1c013209906d600989f481fb004c07e40e9802603a20d5c56d06fd05f61b5863882d700d45654153842607c208fc5df023d01a62688068827b05f41c0413985420f4c01e84950d3600f4248807b1cea469c24a816b03ba04e41ce83771bce1e8c2df82b9091104861508121027a054a0b9c3ef07e904f61b28001059a04f20a9c15301a2082c03d8dd7074a07120a9c36501a20484000807b1bae2a9416682a10279048615080d106ca000403d826502d60a6c3a081dd007a37445238a651746154c1c240d186ca0004009820b00f6) (ReplayFast.packedGroup 6 0x9960c9826104ba0e443b1426384c2004c13184950326355412e426387220c22130c49501d237a2127c393110d08d608d8525046908fe08d85251526269c72f423b861a14940bf4141828207ea11bc93b0a4a046a11ac2db02362a4c5af8ab4845f3cec2dd8ee309c6146c50c80f1084907ee72d8a7c822302bc088811a81ab14f40fd4001800203520cac0010329046e000811a845b000411f422980020e6210fc0011cdd07e6000891283eb00041fd41dd800211620e7c001051d06ce00084308357000420141a58002444a0cfc00107d90666000829883270004132418d80020e120bfc00106e105ce000891c82db00045424167800225020abc001058d05460008982827b000454f41298002299a08bc001127903b6000891681d7000447b40df80022a6206dc00104c5033e000893e819b000449440c780022a5205ec001133902be0008942814f0004550409f93921cc43cc87370d861cb46c484d10a0e02f41168f6d0736031c15640758436277c046898680b71c64233405188ae2992023c2cd022d00be28a8d7a8057166413f8c848003000401586510f0100ae3098000804f0054017400184c215bc015856d07a6016c0538027065a00041fb825f013e0a040978051209607d42508047047a086c23c8015132101463bc87750dae1d3c6c08f2e808f412c0fa823d03c2086a000c3d3008e000410440478ada033c1e9805b014e0984013832d01da1dd405783cd00a2037c113800104e23bec0238075043501461a1834504aa129c211868b0479011e77d821b12c6453456084a1073a0e3c023847f1f220832013c0a70152033c1e9805b04c200ac2b68207019a036c07581f5212a3b340138349125a014415e805d152e200442485c116ee08d2013c0a90ada01d4013892b00ba168c40089c70d89036e4858cbd0d161a1450880271425033605380a9019e0f4c02d8261019a00044aa819b011a284c2b080271421033610380a70152033c1e9805b005615b406d80eb212a000407686c5019a02344c38027130903b66de874f1d6e3a1c11383430c1a23b2075c7750ef61d3c3648e8706d6180a06dc0a70a86081c05480cf07a6016c015819b0d0a036c804836b2001036e242800112f9029e1e680a71512036c2428a7e814f0f3406783d300b60984505831d014e03ac4bd83a30002009c4908a8700ba080a06dc0cf079a098450583d300b60c7405380eb12f604a4530822907462a241688eab0bde036c02e80ec82530e8c18e81ab15123aac3bd86c90b4603b6000892081d70c740cd808d151215840138a8681bf150c743915f045d033e2ab80cf07a604fa067ce5b079a098401589d313420d3c10380eb019e1b243bd80de81d70d3c103836b1d0e1d3c3ba80df83ea277c84a802713b9037602e892c81a70e5406e4083852e065c7e2402b81060e845eb8b950062034c041856d0aae333c664838f19660c94036850301be00ac4af8cd10c2a149c3ca8d8d14863e9c22a8cbb0ade15a462d85d304263af434e40df8096316a015c3d30055034e1ce8082812b000c01640838ada333c0418045012a328c607899f01a6155c206819f1e2a13fc79b8c6e812b328c04180750aae09845ca803501be0bec0df8cc9198603ac2ea80950a0a3c7410e8cd081d7155c27f85450c0a0c4478e8cd081bf328c0418b95006a09842ab8c9318c6065c2ea8c0f09fe034c30d80ec81a70e9466440839946155c04183d3027e03ac5eb80df04c215a409480d315d104a62b68557199e00e47dd8cb281a70f4c2ab813f0056034c0b187f90986126a069ccf7172a12f457080d30536369206fc5570ada0f4c09f83cd04c215bc2b480df070223b42bb842d198503ae5eb80eb0ada0f4c66780390aae04fc6378b9501a63c5410f82a119ee350427e408387a6098404180eb17ae328c2b68557027e333c5748b9518de0e4410f80d302c61e0a08bc02112cd03ae2b6843681bf13545bb8436818306bc08b407da1d2097201ec07d090500be00980211bc245f2012c03d145e0d84012895b090e00bc1ce83a106ea037c5fa402f81d60d840948a35004a256c517848704e604f428180c114720de429e81f901521a3c8048013107220f40178087011a0ebc5a6848f09c2132c5198d9b0be20f84252402f81d60d840948a35004a256c0178a2e827b00944ad8361025228d46c980ea81830d840128150807b00944ad8a2f007a28e42458129146a1a0c515836103f203ac29e80a9201247d41b58b4c807b28ac517802512b603ac0948a3506c2009c46484f70dc500be054868f090e30ca012ca2f06c200f448681ff025228d4075853d035a0de409e803d121a030451580eb06c204a451a8025146207fc29e8a3308f600bc22080b102cd00be519847b01d604a401e890d06c228d40ff853d005e12540b3402f919228cc23d80eb06c204a451a803d121a1a3c82487750e9e2d6c1a1876d0ef21edc0128a3102ae163c2d580e904da00bc84c8a1a82af03ac0948a33007a243451a868f06c241243bd86c90eea1c540ff8157147203f407489ad059a28848fe8e9914a5055e519847b01d604a401e890d06c228d40ff853d02ad030606080ea804b0094519803d121a0d840ff8129146a03ac29e81ad06f204f65988a39090a055a012c03d121a106c1b081ff025228d4075853d027a)) (q (ReplayFast.packedGroup 6 0x178414e854703a20094022863681bb0004010807f0026212407782a1004a0b8c17880dd043503be13e807e81d72f341228ca480bb0174574807e80bb0e840098e3a8003064c03f8111019e096402e802501d6048414d827d05f20ac408b825715a2165c5328a030a0208cc2fe818d1cd60004688820f01de0ffc5738294800318d42dc8001117e18d426d83d4822f064c12b8ad10e310446075805d00fe0484181827c81d7017403f812101d503ee171802480bb01fc02e801308a638ec076c3a115d103ae055802481af04f42928aa280bb035c166807f01d6017472d892a81d708f4820802281af114c5c840ab86a60bbc4c2407f802601fc05581e102822e5c62e8ccf019a257c2f28cc4815f004c21b80cd052102ae057807f0542064c012804701560c0c32080eb0246035c84440eb80fe011c05583030c82004c472812304f603ac0668bfa81d700940c98fb101af3f34067ce9b031903360c9824d09c617ca057c07f0026011c0558135060502ae009802102823252027c04f1ccd01fe55580ab00fe0c2c53d40ab858a081c4418881027e05040fd84851c1a143c055853b0a7213342c88ed880ff11ec2438aaf131a17ec749818c809f0e1c0c6403d878e00f2015c4511e19005e0158017015e087c27280cc8057005c05784850235005e08d821f002e11e424380eb01d205cc42080cc802f046c00b8021059a385c066401782ce005c012402386b60dec0bf802304d21a3c01582191c721ddc36d847f02de07f46e68024805700ac18685fb004a004c011826906f60a3c03f82aa805700ac1ad4023809e008c139835b061a00ae01282f10056097a011c0cf02fe1a3c012821900460c3400a80210d2a06d4166833f04be0a746d68305057d008e06b860b0045035e10c802501ae166c1bd40d788fa17b40bf868f1e061872067c0250556005c1bd404f804a097c1fb804f05ce0c32027c2f502fe07841fa82aa805738f41bd402384760d6a00bc599002e008c1ed802b009e045c4198924809f166401183db04a100ae12882c0804703b434580230056081c0dd917f0946358c23d80ce8057005c2cc82c10cf6097a011c0170b321de43db802b00462b74160402b802e166456e8116804703b42e88017089a035c0838833124a16d401185ab1c7d005e14785990ba2044400b826901d645fc3bc87750f6e1d3c13688ef0b9a051c4fe8d7b0686114c5ad911711e9005e08885d102e2005c0ae802b1cb6008c2db891480471a2c2cc85d70f761df414f847b093d005e14b827704ea171400b802301f6013c1e44171805612540744111805603b408880e9104a3c32088c02b01da0f6c2cc87d102e206dc0888455053d06de2e8883322fe1de43db826d0bae24542d981471f9505c6066830b08f60a7a088c68b067e08640b8847b0bea118c3b683e481db035c147826901d620cc715402b851e16640de81bb0eee1dec3cf87a5005623ec075861f0ab900ae2e8859901ae16ac14c81bd03761de43db826d01da06dc0158ec10ec20f6c1428413090a0adc0884285820e004c198832109222bac269828506e63512142c32106ca34c433a8bb8805706f40dd87810e52081c2e885ab01ae041c345802b01320c6c49641b7828e17340838453087a06341dd83c3057a06dc2488ec105090af60838fed14c906f618682bd0f021ca40de42bd861a121490042998ba21a2c2cc829701da09b43dd877d03760c34242849e8377081c8bf9083015d03b615f80ed1232121473088fe81af166414c82bd07ee1ebc3bc87750f021d843db874f0e52105c13683db01ae06ec18681bd8ac6097a0ddc5d10376158c48a80cd0b9a051c4fe8d7b0686114c5ad9117124106ee05782c71231035e2e88299089a16642d58c1302460af41fb87af0ef21d8420b83db0d1610641988d15037a342c0098d4703762fe4122828f0662004c6a383df00720e4469a80d70d863de2163cd7b0b9a051c4fe8453222e171a15ec299090a0c3405782b7906624b214cc28f053211ec14f826901d60ab641988f0853f396c12f80cd124e42545988e950eea0de42d8892085331664345849f0ef21d8420b83db0f6e09b4796830b122a174449282979af610244fe428f9b561dec36487770db6121c0898d3312021f3412f427f869a47e2012ce5b004909ce00d8b3084931bec10a824882f312440bc81c908e2017c1d74265893238d2030ceff0096018212ec78b190d07b63388259060d071647c88c8833707b4551823d038a26140cd89dc838b07b4551823d027a2a442428e470ef61e9412e853d0389097611e813d03da2a8c54884851c8e1ddc3cf8491150e39a453486ed13b907b611e813d03da261474a8b31150e0de40d641ed847a04f412e813d047a060c4ee89cd03da3952131c1131c3509762a08e6b06f22a1c13981ed890e2a420e2cb6313b905d676487050b55036e1ae900113d902f605e808d01b500be6568c9913922f3a00dc39504c2006c0f3817502f21efc0d5401b8326004c01786710cc619ac1c883bd0a261544322801b08a207b412e87f9071a1c9c0e2425da0063f2a0f6c07b161900be017807b04163df2017c26304c2281400982651f161fe472181931d3609740f6838f004e0a8c017837311c6113485b8ff2805f0ddc01780371b0e4742013c027002a1a541b981c3072d) (ReplayFast.packedGroup 6 0x5dc0e0408d804a052c03fc07f05de013203fc025088e01fc83e90e1130901fe0128443088e022c03f405d8886111c0a5858f1672014c02e82cd009a01fe72f820900fe261202ec44704563b240128b390bfa014c221829b02ca058c2c7814b032609341b28f051a922d0c02e83a10796052c0c9824d06ca2d0c02e801323ae02b41b1808b1712309c12e408b841202ac17182ef00ff40944bf407580ea008a02cc8c10a11014e02c805303c2073c229405984e6006c04580130326023c1ba8373092a20ac0748087013a009c02b805900fe24841d6801680ff01640c981e902be188c21780a10602046c06f813d02521ecc0634059841a08f41a3802305aa1ecc0f4825480af01d404c883300ae029c03a8193009e016404680e480b3015c05380750132064c02783cb0d1e1e840eb897b1c8229fa02bc0a700ea0264347814b07ee064c027824d002602a400d8273011e2a0c543885b10be055410184ef00b2015c24a83730206021c3d081d701463d0c03f841b14fe042c23d861714323372054c0a700ea02648bf877b0f4a1de43db8193009e0f2c5438a8916c6196c1e58a7f217e2a22053c075013245fc3ba87150ef21c2c347814b07ee064c02780130dfe47f40d68087048a090c29283790016029c081849515260a2401240a78336035c54d84951cf203a453440999cb604f4345807502960fdc0c9804f0026046c1e5816d0dfe3b34043808d0eee1dec0a8879f0d92026405380a5803620aa04cc0991f7212142ca911f0d0101d603a8e5b02ad01d603a808ba0fa009203ac07504aa1a3c0a5837d0fc501d60c9804f05aa110411e807504e21a3c0a583f7004a0df42cc90c705020574045821b0a4a195a045c193009e110400d8b31206101d6347814b0026061c30482d5021e121c69f87790dae01d40fb828102ba048c16c8fcd02323b8203ac14b07ee367412a404d8412002c03a8193009e046c04583cb0099022e0c9804f049a111c221829b08de001e8bf8e5f06021de45488867151629640658fe703ae029405180a90ece1c44003822e80eb08240058487004a044c6dd8158809b1a3c0118e5f0dfe2482005c04d011a10a4005804d011a008c043801302c600940898415022e3002026c0ef0412002c0c9804f06ca022404580751cbe054447887fb0ffe45fc347844708861de4059897f0ece16d4099804d200203961e5897a809b1ad4024804d01c9002e00580ed011a01d672f897c801703b4046808b01120ea40438193009e004c03a80cf1cb605444bd917f0d1e14f480091fd1dea1de43ba912f0996148c1bc87670e9e2d6c005810386ea0eba005c4e10ff60d9423c848f1302002c20d84410c2e2614096810b09d1002e3ff87fb029611344bf85d10262002c76c40cf83260f2c027407581da396c0468151019e01d2076c193009e0dd40a58193009e0dcc07680ef0206043401241038026475c0918193009e0d941268c03095226c481440ed8326013c1b980870b02004c8eb8365049a2e2c073c3350e5a35c45c180d19cae2e3205ece5f11e102ce05e8e5f130a08f40cd80b2819f397c7738e1312f9023e2a980bf237901fe02b814f00662a1c540885b02aa0c0451b81031afe028c359404f819e014c027807f0002004c66184f7229a0b340478fcd02420472047cb91198603441b68c9f071e31f400085d1198e2fa460582b901ce315c5e98cb1011e177462340d198fa00940098cc317220db464f800109e2163c532839d00be0e3c6608217198a32dc0f18cb0819f014c0098e3b00ff014c076804e80a7033c03f804f00a6034408b411d8d16005c2988e5f02ad03ee1c78c0680ff013c03f80fb0026151a07dc07f00260e845e3404f826a03ec09a811d0282047c126916b0026063402784951d2a29dc53a847b1a85013e0c683b1040e000409f86890ba20f641168979054a013c53b816f1c7211fc3ba8777240a30cc3b686fd0cb214e4051846504920e0a027c48f009d04d608e8e5f028e063474d822702ce04d44bc4167831a125474a80e902cd051e72f811d027e07ec7738a748283047c0a0818d028e125474a8e5b14ee29d423d8cc082cf081c09f8e5b14be29dc73c871b0efa41e20a3c1471cb625e20a3c11d061e04d609f8e55090e3f6a08ece5b0239047e0c68e9b0002174403f8e5b023a425409a877502821c5408f811708a504d60c68e9b00fe0b34113813f0002174472f811d040e45fc7fd87790eea1ddc32d87b70e2a1bf46b9824b07b22db408fc22705ee0984598852d004901fe029814b04ae0934000871902be05940b182a7004a2d0c03f812104fa13dc0cc407f80ba0e8401d807f02232e240308c4e80ff2fb416b82e308ba297a02ec0131092353c03082ba80a73dec000402d859608cc1da4001805a0a84000402d805a064c08880ce805b00b402e800100261d5c5c888010bce17840e3402d83260174000807f0026033c14e825704b2047c088802d0d2a07844c8884d04222b4437c85c10e4100b60c9825904ae0c0c17d899908c210e411887db21e6330c029836d005a010464f4111800201740c98259023e009409a8fd31332044209ac00100ba064c12c811f004a004c34a81e1132218bc7e681118fb62992077ce5f04e103ae333818c81bb004c075405d80ba03740c983a1000201fc00985e50bce))) (q (q (ReplayFast.packedGroup 6 0x19400a829b003a064c03482f8803b375c00e4019802e010c1bb84dd01860c0c02c819305f217f400c863b00fa0964119802d079e0a8a03ec47900f9006617c81930422009c5a98d0500320a8c32182b3010609bc04a4059802e009402c84790112030c03ed14d224101768ca86070f72318202cc08f004900f61bb803d075d00fe5c98c590666328200bc025007e01c42c7801721f20164007804706a60a8c6bd808b0ae9016601f801703260c0c17c80150c5218d403282a303da205a01fc025204e064c181805907560f8c234803f047101661ce8025059a02248a6875f183d005e1508dd700fa136c02c800f002e017416e407d80fa00940478b15001d023e73a80190cc606ac044cfcd14c900d61c48b89006a0222046c36f071e32a46588323012502260888c92806f3ab405d803680b30c0c0c9805905f1020e33086630c86101200fc86d13ca007c143407f838a07e41e08e2b0b0a09ea03ec36f0cdd01e60f2811a80ef095c323407586062d4c0d540238236248c4988f51004501c62ee801504d501be18a8af3032901a656882cb0462095c2bd86f1041e173c2cb81450086073202cc0650c6a136c02c9187059608cc0e5405983b6079c4b28dd680af02b40c982a30e4e0be42e580771bcd014e1ae89d5138a27b2027c34f222a0d72026c3cb034900ce081886510a900060b180008037450c3c540018036000400980450246029410e80328037048c02280130002002410f8107059a390c0c981af0346040c6db801b03ea0bec4d286831e8604ac09781f30a22067c12b8b55056a4032019c123008a004c000800906ca009408380fd03ea0dd41b991d70b0213740268823066a1cb46b8804f103a31fc1c883350e5a35c410f8025183230348a190290f1607fc01982c3044a174434484f5218d00ce62e8c5500662f12027c0fd2342064c16f824d19262e2461388c10446313a026c1230ff203dc324804f053a11347108d3b1d120fa2025c3d71b6e359c0c089a48033004c2a640018002064c05f818c8003004c09180191f161fe4229804b038617842f380450eb21744012829d0326000421c804f10460134029866b0aa63a247f4819d192601645c4405381f208044a3404f9292253a000c5d10002087c083812b1b6e26943418f42809b06c4075920a8097114c2e88001004a01041d08ea317be038c02f81231e2e0064079804b08c206c463f881d071e05e2025d199096212cc7178193033e153c03e920a807300bc10f83f704a500ce39b86c30072074a017c04f0325005e56a81a8801b08240c9804f04a6087a005c11b05aa381453f40098012014c0058013001a1a5400a83a51321003600480530016021c0198075001a015c00b82ad05d21a3c37f80cf124100360298057009a02f2005c01306ea475c00680570012014c046800b0066005c02683cb00f100360048053011a002c019821106ca1744220869500420a742f08149015e2da2004c193049a004c0048ccf18ba2e5c74f8375194900260c9824d00260d94004804b005e0e840228b8b1946314401d800c809708744af402f801201a41098193049a004c1b28375171616046518bcd00963bfc82e901b09c61bcc6b88d790a4602241a086b90e6a1d2c3c78373005e0c8c84387850d42106c2b880e107ce32740be865d07f901a61ba8c50801b033403085d100ad002603f8193049a020c0048c930322313a004c0830026450403f8033032609341b280090096003412b825906060bec4cc817710220a2c8d8816a801b064c126808306ca00cc03f80090322012c00991410a9e10dc0228c0f0eaa1cb46b8822105163da466884110469002600991410326093462d8069008a2fec3aa872d0e6e362436a808f189614140438af7006a0c0c17d81bf030e0a9462c8215081a0024006807100de46e408a81ff029a1ba2047c193011e0c0a034c013178a0a44005819304b2095c1218af705f626647e9817704661f6c4088c4d01322fec03485ab18bd02663ed83310026041c2d5818b0872137462f8c5902560f3c30a840b0cfe08dc0c48a92811f027404b81a71d220c6412b824f1021020e0099141032609341b28b83011e2da404189c8811f2e0c1988193049a0d94022803b066a020e39683731ae2034203fc373002602341d091d7059a064c126836500fe1dcc5c5808301cd01fe04683a10026475c03f8193049a0d940478241228602640508c5118a6028c1a5873902d5028e009808d0742475c03f84e1006a0d9481481d90d161bfa050c01323ae064c1268365019a3bfc82e86890de615241a08c65193235fc0cb803b0dfe406a04cc01323ae32ac65180c918b5023e0098ccf0026475c62e801319be064c12680cd1dfe417434486f30d7232b4652851b01aa00d480e86cd0991023603f82cd032609340098849178a127477f837501ba15245ec407f8026091462e82cd010e21240c9824d06ea329474f849c80f7000c1b1405d9e1637d2019c4470296064c126801306ca017403f8205011a01ec1058b39004a0bec16f8185192618dc64a8b89006601840a18c3480ff052c029807f00490176221816302be059404680530326117412b80bf011e02ec0bb805d02960934009836506ea137401d852104f204040828e5b013210dc40080610521026604383a504ca0b54372811a811f) (ReplayFast.packedGroup 6 0x2fec10984e30a1207ac07d8c02800f0a84002c0010019000e213839d081d00060018005001600042f2821d08a2238a000c007000a0e84012800b001200040018373001e17441ca83a5002e3fb40138fb5081e02e2007c3730546113447182971c42034c3e8400b800e00141d091d7004a000c105815f0cca07a4000837300160874228809d032609cc3118c4903dd002e1b9814b0742021c004800106ca0f2c1ca83a50016087c1eb8fed081e0eb44f64007800e003c01280050002000c1b980a5043a137400885d10882005c13383f91c96046c237917f1cb61de45458711053a3b8c52c401786564222008c0010546238c2268e21052e42dc24887d103921d8c15881b2801f009400180050002029410e800712be082c0a5800906ca0dcc00580ff1c96020460f400b9f62006c8ca400786ea00160018365000e00140088097013a064c1d0837700760f2c1d2800b23ae0a8c1c9800f1d9216ac015845100d600da007c03b0186327c00783368023000c06c8007800e0042005c5d1001500462c091d706ca327c19a800f99862e4435d8c568017330c62b82c3193d001e1b78003004a04e400380b106760cf421583cb00163f240928011236e3d942f185af045215f42dc825904b611840ce800e8023017c3b78029204221b46d781b9067214747c28f8b0506095c060400b879619bc21580030272001c058833b067a0724801876300aa0efc00591b71eca01c42f185df1f8e0244114838103de0964042400b8cde000c801802502721d8c02a800700c607241668d4f085602c419d833d030e40845e983c500a238fc660811b156e24d434787e31cbe40540848cc510c6450c11f808c800f0fdc151836f05160d94215866f162e2f4c6618cc51722315c6549135198232c401891431692084c008864f06460b84039806d0de603142ac855b0b6a1ae43a586ab1f4a290c096845a8007002c00183a123ae00240008365000e00ec3298b7317f6303c1578c02800f000c0048443088e0824003858f043e157402788330ae9001e01280030012002c2218447000e00041d0803b23ae0d9431b80ff1c96005c17683a50c99001e1048087059a0a6c0c9821f0aba07c4126804f0602001c0ea8262802f324c01683888017000c004800106ca002c00c80170ca500668eb8d4f16e62fec6088c0f177a300c35d89c8802f005c13380030002002c00c800906ca052c0af8447003a0a6c307805b04ae073a00ecd4f004a008c0c9821f0aba153c0f8824d0d5220fc089806101b5005e00180250002002c021801906ca18dc2f2821d1d92238c0a5815f02ca110c14d80170fde1f9c00e80330592096402640339d920dcc01983cb0206188c1e88174803b15fc146882f1abd00661b280030002002400c82671f9a002c011801d0275008e6a78b7317f630446078bbd18062ff404f8368803b006400180ff00160b340048001003a01947258c1e803b052c000836516720bf472584770cf2125c01f4019804a000c000800b0086006400e830315a2064c17c825704b208c410885fd03e60e4c408401d8002353c0048365003a1794471401d8f5646543038c6100ba2724305872d05fa36247d74019804a000c000800b0086353c004836502ca110c223820903260c0c17c821f0aba182c194804f106601742c7857480170dd4001c003008a000c01e804100320684011812301ee19241bb829b026e1ac46d284bb02f6376c005860f003a165a011c0030246000c00c81a1041200f4010805308f201041bb83430b02475c1b280250296056c14d801707221f9c02b86330c4e3b240c980b71d12093441882c912da00d401185b304fe0d4c0cc868f09461de43ba87110e9e2e446e1878b063e2d6c024829314ad015e4118c0d18320abc62b4053807a000c0298019139e193200cc0030032048a029c0030246010401e800306ca052c15080190c9a3b2400b80b72342215200bce11002d00660a5803d06ca0062020c0030082019c01e8003004a048c007816100a625940f38df505b9014e4a9800e807b000c181803d01ee1924071837700a6213424787cf02463b046ed8d1e80a701947e681a116a6048c07b8649053604dc6d284bb1bb6077201ec0030246014c00182cd020e0a8401e847900ae05a4568914d043e15740f882a880af165c7f0805703bd00f6150805306ee000c578803d00b23b2405a818305f1016601e8ad103ce01d201ec0530006165c01e805784ae2faa029c0030082068409384f900a6095c0c94053800603d45f540239716328c6528c51179a327463b8c9b064e15e40788152803b3f8403d4003804a000c011801d0042014c10882a31a4e064c1f183a500ee1934184841d1d6606aa029c01d0046000c14d805307c60e944b9864c80a7375c0a5801d00060d946fa801783260b7400b402d97121c346274023800633146058bd3031e323a00ec00312ce323a00cc19312ce005e1268034801701f43264003802e0ddc1a18025059a000c0438303074a0e541e5802705f20f8c1048e670bfa006431a806500ae375c5f5822723b2477408d800b00a6091c037401984120b341bb83430186023c01190410015000e00b837700320c0c00a86410c5218d403283b9003a0844151815d005a2b44001872a805b33146608c0b17a6327c56c866d18d5007631486350772)) (q (ReplayFast.packedGroup 2 0xc0028021000e000404d4009800200e2001c0070246001c00080250012003400585e5089601e409d8b73181e0dac1b68c050006300a005c3030d2a0054005400d800e0004229807f1815002e879801f14c900260038001005e009400285d104f62dcc6088c0f09960c0c3058695002a304c3eb83f10b26) (ReplayFast.packedGroup 1 0x980030002001c0f08005005e012a003c009000b000c0908001005e359a001c003000a001c023827c800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27139 : (runProg 6 (evenMask 217) (s27139,get4 s27139 0) p27139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h44 h48 h84 h86 h88 h90 h92 h96 h102 h104 h106 h112
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s27139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4148 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z764 15),(R Z5421 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2142,(R (R Z7042 u18 18) u82 82),Z2142,Z2142⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z238 65),Z4581,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1295,(R Z5726 u96 96),Z1295,Z1295⟩,⟨Z2355,(R (R (R Z7224 u18 18) u82 82) u116 116),Z2355,Z2355⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z4941 u86 86) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z6182 u18 18) u82 82),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2701 49),Z7696,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3536⟩,⟨⟨(R u79 Z659 79),(R Z5143 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1893 u38 38),(R (R Z6745 u68 68) u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u113 Z2947 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4272 u86 86) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z938 u20 20),(R (R Z5521 u90 90) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z7125 u116 116),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3200⟩,⟨⟨Z300,Z4746,Z300,Z300⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5751 u96 96),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R (R Z7253 u18 18) u82 82),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,Z3319⟩,⟨⟨(R Z507 u106 106),(R Z5004 u96 96),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6222 u18 18) u82 82) u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2755,(R Z7762 u44 44),Z2755,Z2755⟩,Z3615⟩,⟨⟨Z702,(R (R Z5316 u86 86) u96 96),Z702,Z702⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z6790 u68 68) u116 116),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z2989,Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4418 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1085,(R Z5550 u90 90),Z1085,Z1085⟩,⟨Z2276,(R (R Z7164 u44 44) u116 116),Z2276,Z2276⟩,Z3222⟩,⟨⟨Z349,(R Z4814 u90 90),Z349,Z349⟩,⟨Z1493,(R Z5851 u106 106),Z1493,Z1493⟩,⟨(R u113 Z2535 113),(R (R (R Z7283 u18 18) u44 44) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3378⟩,⟨⟨(R u79 Z551 79),Z5054,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1762 u106 106),Z6528,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2820 63),(R Z7841 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3651⟩,⟨⟨Z718,(R Z5342 u86 86),Z718,Z718⟩,⟨(R u104 Z2009 104),(R Z6896 u44 44),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u127 Z3050 127),Z3868⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4524 u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5655 u96 96),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2313,(R (R Z7189 u18 18) u82 82),Z2313,Z2313⟩,(R u127 Z3249 127)⟩,⟨⟨Z406,Z4866,Z406,Z406⟩,⟨Z1510,(R (R Z6012 u44 44) u68 68),Z1510,Z1510⟩,⟨(R u49 Z2597 49),(R (R (R Z7389 u44 44) u83 83) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3458⟩,⟨⟨(R u92 Z603 92),(R (R Z5108 u90 90) u106 106),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1815,(R (R Z6680 u44 44) u116 116),Z1815,Z1815⟩,(R (R Z2883 u24 24) u40 40),Z3710⟩,⟨⟨(R u79 Z745 79),(R (R Z5375 u86 86) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2089,Z6982,Z2089,Z2089⟩,(R u92 Z3107 92),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4170,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z5454 u96 96),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2146,(R (R Z7047 u18 18) u82 82),Z2146,Z2146⟩,Z3175⟩,⟨⟨Z250,Z4706,Z250,Z250⟩,⟨(R (R Z1314 u18 18) u28 28),(R Z5731 u96 96),(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,⟨(R u48 Z2364 48),(R (R Z7239 u18 18) u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u63 Z3269 63)⟩,⟨⟨Z462,(R Z4949 u86 86),Z462,Z462⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6194 u18 18) u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2717 49),(R (R Z7724 u44 44) u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3561⟩,⟨⟨Z676,(R Z5150 u106 106),Z676,Z676⟩,⟨(R u102 Z1905 102),(R (R (R Z6753 u18 18) u68 68) u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u113 Z2956 113),Z3771⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4294 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,(R Z5531 u90 90),Z1025,Z1025⟩,⟨Z2218,(R Z7132 u44 44),Z2218,Z2218⟩,Z3210⟩,⟨⟨(R u15 Z309 15),(R Z4752 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1465,(R Z5771 u106 106),Z1465,Z1465⟩,⟨(R u49 Z2509 49),(R (R (R Z7260 u18 18) u44 44) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3324⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z5009 u96 96),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6230 u18 18) u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2776 u38 38),(R Z7766 u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3619⟩,⟨⟨Z706,(R (R Z5327 u86 86) u90 90),Z706,Z706⟩,⟨(R u102 Z1967 102),(R (R Z6836 u68 68) u116 116),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R Z3013 u90 90),Z3831⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4470 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1099 u18 18) u24 24),(R (R Z5567 u90 90) u106 106),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z7171 u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,Z3226⟩,⟨⟨(R Z375 u40 40),(R Z4824 u90 90),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1497,Z5922,Z1497,Z1497⟩,⟨Z2541,(R (R (R Z7287 u18 18) u82 82) u116 116),Z2541,Z2541⟩,Z3395⟩,⟨⟨Z562,(R (R Z5077 u86 86) u96 96),Z562,Z562⟩,⟨Z1788,(R Z6558 u116 116),Z1788,Z1788⟩,⟨(R u127 Z2840 127),(R Z7850 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3666⟩,⟨⟨Z722,(R (R Z5356 u86 86) u106 106),Z722,Z722⟩,⟨Z2029,(R (R Z6904 u18 18) u82 82),Z2029,Z2029⟩,(R u127 Z3061 127),Z3878⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4528 u96 96) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1236,(R Z5661 u96 96),Z1236,Z1236⟩,⟨Z2338,(R (R Z7196 u18 18) u82 82),Z2338,Z2338⟩,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z415 1),Z4897,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1514,Z6080,Z1514,Z1514⟩,⟨(R u113 Z2632 113),Z7442,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3464⟩,⟨⟨Z618,(R Z5116 u96 96),Z618,Z618⟩,⟨Z1822,(R (R (R Z6714 u18 18) u68 68) u82 82),Z1822,Z1822⟩,(R u104 (R u88 Z2895 88) 104),Z3721⟩,⟨⟨(R u79 Z749 79),(R Z5380 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2104,Z6995,Z2104,Z2104⟩,(R Z3118 u116 116),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4257 u86 86) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5462 u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z2156,(R (R Z7051 u18 18) u82 82),Z2156,Z2156⟩,Z3189⟩,⟨⟨(R Z270 u38 38),(R Z4735 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1364 u28 28),(R (R Z5736 u96 96) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u102 Z2383 102),(R (R Z7244 u18 18) u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u63 Z3273 63)⟩,⟨⟨Z475,(R (R Z4972 u90 90) u106 106),Z475,Z475⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6204 u18 18) u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2733 113),(R Z7736 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3575⟩,⟨⟨Z689,(R Z5165 u106 106),Z689,Z689⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R (R (R Z6759 u18 18) u44 44) u68 68) u82 82),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,Z2971,Z3794⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4314 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1063,(R (R Z5536 u90 90) u96 96),Z1063,Z1063⟩,⟨Z2229,(R Z7140 u44 44),Z2229,Z2229⟩,Z3214⟩,⟨⟨(R u79 Z328 79),Z4765,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1478,Z5788,Z1478,Z1478⟩,⟨(R u113 Z2525 113),(R (R (R Z7267 u18 18) u44 44) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3328⟩,⟨⟨(R u15 Z519 15),(R Z5029 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1712,(R (R Z6276 u44 44) u83 83),Z1712,Z1712⟩,⟨(R u102 Z2793 102),Z7793,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3635⟩,⟨⟨Z710,(R (R Z5332 u86 86) u90 90),Z710,Z710⟩,⟨Z1977,(R (R Z6869 u44 44) u68 68),Z1977,Z1977⟩,(R (R Z3017 u90 90) u106 106),Z3848⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4510,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,(R Z5584 u90 90),Z1142,Z1142⟩,⟨(R Z2293 u112 112),(R (R (R Z7178 u18 18) u82 82) u83 83),(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R u63 Z3232 63)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4851 u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1502,(R (R (R Z5964 u18 18) u68 68) u82 82),Z1502,Z1502⟩,⟨(R u49 Z2546 49),(R (R (R Z7291 u18 18) u82 82) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3417⟩,⟨⟨(R Z587 u44 44),(R Z5086 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1799,(R Z6584 u44 44),Z1799,Z1799⟩,(R u127 Z2850 127),Z3683⟩,⟨⟨(R u15 Z728 15),(R (R Z5363 u86 86) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2063 104),(R (R Z6911 u18 18) u82 82),(R u104 Z2063 104),(R u104 Z2063 104)⟩,Z3071,Z3882⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4536 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1274,(R Z5692 u106 106),Z1274,Z1274⟩,⟨Z2343,(R (R Z7200 u18 18) u82 82),Z2343,Z2343⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z426 1),(R Z4910 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1518,Z6148,Z1518,Z1518⟩,⟨Z2655,(R Z7583 u44 44),Z2655,Z2655⟩,Z3500⟩,⟨⟨(R u15 Z634 15),(R Z5131 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1846,(R (R Z6728 u68 68) u116 116),Z1846,Z1846⟩,Z2912,Z3746⟩,⟨⟨(R u79 Z754 79),(R (R Z5400 u86 86) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2125,(R Z7006 u116 116),Z2125,Z2125⟩,(R u63 Z3136 63),(R Z4080 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4266 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5509 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2162 u44 44),(R Z7102 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3196⟩,⟨⟨Z284,(R Z4740 u96 96),Z284,Z284⟩,⟨(R Z1393 u83 83),(R Z5744 u96 96),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7248 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨Z484,Z4990,Z484,Z484⟩,⟨(R Z1629 u28 28),(R (R (R Z6214 u18 18) u44 44) u82 82),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2744 113),(R Z7756 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3593⟩,⟨⟨Z694,(R Z5177 u106 106),Z694,Z694⟩,⟨(R u102 Z1958 102),(R (R (R Z6763 u18 18) u68 68) u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,Z2981,Z3813⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4377 u90 90) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1072 u86 86),(R (R Z5541 u90 90) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2237,Z7159,Z2237,Z2237⟩,Z3218⟩,⟨⟨(R u79 Z341 79),(R Z4791 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1482,(R Z5842 u106 106),Z1482,Z1482⟩,⟨(R u113 Z2530 113),(R (R Z7279 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3357⟩,⟨⟨(R u79 Z543 79),(R Z5040 u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1737 u38 38),Z6504,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2808 63),(R (R Z7834 u44 44) u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3642⟩,⟨⟨Z714,(R (R Z5337 u86 86) u90 90),Z714,Z714⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6880 u68 68),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R u63 Z3030 63),Z3861⟩⟩,⟨⟨⟨Z152,(R Z4516 u96 96),Z152,Z152⟩,⟨(R u88 Z1159 88),(R (R Z5601 u96 96) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2302,(R (R (R Z7184 u18 18) u82 82) u83 83),Z2302,Z2302⟩,(R u63 Z3238 63)⟩,⟨⟨(R u88 Z393 88),(R Z4856 u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1506,(R Z5988 u68 68),Z1506,Z1506⟩,⟨(R u113 Z2573 113),(R (R Z7348 u44 44) u83 83),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3437⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z5103 u90 90),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1811,(R Z6656 u44 44),Z1811,Z1811⟩,Z2860,Z3697⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z5368 u86 86) u96 96),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R u104 Z2081 104) u112 112),(R (R Z6915 u18 18) u82 82),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,(R (R Z3095 u28 28) u44 44),(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4548 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1285 u90 90),(R Z5714 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2348,(R (R Z7218 u18 18) u82 82),Z2348,Z2348⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z441 65),Z4919,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z6170 u18 18) u82 82) u83 83),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨Z2668,Z7691,Z2668,Z2668⟩,Z3524⟩,⟨⟨(R u79 Z648 79),(R Z5138 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1871,(R Z6739 u68 68),Z1871,Z1871⟩,(R u49 Z2932 49),Z3760⟩,⟨⟨(R u15 Z760 15),(R Z5411 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2133 u106 106),(R Z7030 u44 44),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3152 127),Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4149,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u48 (R u15 Z765 15) 48),(R (R Z5424 u90 90) u106 106),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2143,(R (R Z7043 u18 18) u82 82),Z2143,Z2143⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z239 65),Z4583,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1298,(R Z5727 u96 96),Z1298,Z1298⟩,⟨Z2358,(R (R Z7225 u18 18) u82 82),Z2358,Z2358⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z452 65),(R Z4942 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R Z6184 u18 18) u82 82),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2706 49),(R Z7702 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3538⟩,⟨⟨(R u79 Z660 79),(R Z5145 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1894 u38 38),(R (R (R (R Z6748 u18 18) u68 68) u82 82) u83 83),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u113 Z2952 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4282 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R (R Z5525 u90 90) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2214 u44 44) u47 47),Z7127,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3201⟩,⟨⟨(R u15 Z302 15),Z4748,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R u92 (R Z1443 u90 90) 92) u96 96),(R Z5752 u96 96),(R (R u92 (R Z1443 u90 90) 92) u96 96),(R (R u92 (R Z1443 u90 90) 92) u96 96)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R (R (R Z7254 u18 18) u82 82) u116 116),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,Z3320⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z5005 u96 96) u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6224 u18 18) u82 82) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2757,(R Z7763 u116 116),Z2757,Z2757⟩,Z3616⟩,⟨⟨Z703,(R Z5317 u86 86),Z703,Z703⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6829 u68 68),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,Z2990,Z3828⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4426 u96 96),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1086,(R (R Z5559 u90 90) u106 106),Z1086,Z1086⟩,⟨Z2277,(R Z7166 u44 44),Z2277,Z2277⟩,Z3223⟩,⟨⟨Z353,(R (R Z4815 u90 90) u96 96),Z353,Z353⟩,⟨Z1494,(R Z5874 u68 68),Z1494,Z1494⟩,⟨(R u113 Z2536 113),(R (R (R (R Z7284 u18 18) u44 44) u82 82) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3380⟩,⟨⟨(R u79 Z555 79),Z5055,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,Z6532,Z1765,Z1765⟩,⟨(R u63 Z2826 63),(R Z7844 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3661⟩,⟨⟨Z719,(R Z5346 u86 86),Z719,Z719⟩,⟨(R u104 Z2010 104),(R Z6898 u116 116),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u127 Z3051 127),Z3873⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4525 u96 96) u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5656 u96 96) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2318 u47 47),(R (R Z7191 u18 18) u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z408 1),(R Z4884 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1511,(R Z6028 u68 68),Z1511,Z1511⟩,⟨(R u49 Z2598 49),Z7434,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3460⟩,⟨⟨(R u92 Z607 92),(R Z5112 u90 90),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1817,(R Z6684 u44 44),Z1817,Z1817⟩,(R (R Z2884 u24 24) u40 40),Z3716⟩,⟨⟨(R u79 Z746 79),(R Z5376 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2095,(R Z6987 u44 44),Z2095,Z2095⟩,(R u92 Z3110 92),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4178,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z785 79),(R Z5456 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2153,(R (R (R Z7048 u18 18) u44 44) u82 82),Z2153,Z2153⟩,Z3177⟩,⟨⟨Z259,Z4726,Z259,Z259⟩,⟨Z1341,(R (R Z5732 u96 96) u106 106),Z1341,Z1341⟩,⟨Z2367,(R (R Z7240 u18 18) u82 82),Z2367,Z2367⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z463,(R Z4955 u96 96),Z463,Z463⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6196 u18 18) u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),(R Z7726 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3566⟩,⟨⟨Z680,Z5152,Z680,Z680⟩,⟨(R u102 Z1906 102),(R (R (R Z6754 u18 18) u68 68) u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u113 Z2958 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4302 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1039,(R (R Z5532 u90 90) u96 96),Z1039,Z1039⟩,⟨Z2219,Z7133,Z2219,Z2219⟩,Z3211⟩,⟨⟨(R u15 Z315 15),(R Z4754 u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1469,(R Z5772 u106 106),Z1469,Z1469⟩,⟨(R u49 Z2514 49),(R (R (R Z7262 u18 18) u82 82) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3325⟩,⟨⟨Z512,(R Z5010 u96 96),Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6232 u18 18) u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2778 u38 38),(R Z7767 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3620⟩,⟨⟨Z707,(R (R Z5328 u86 86) u90 90),Z707,Z707⟩,⟨(R u102 Z1968 102),(R (R Z6843 u44 44) u68 68),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R (R Z3014 u90 90) u106 106),Z3832⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4472 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1100 u24 24),(R (R Z5569 u90 90) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R (R Z7173 u18 18) u82 82) u83 83),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3227⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4827 u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1499,Z5930,Z1499,Z1499⟩,⟨(R u49 Z2542 49),(R (R Z7288 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3397⟩,⟨⟨Z565,(R Z5078 u86 86),Z565,Z565⟩,⟨Z1789,Z6568,Z1789,Z1789⟩,⟨(R u127 Z2846 127),Z7851,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3668⟩,⟨⟨Z723,(R Z5358 u86 86),Z723,Z723⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R Z6906 u18 18) u82 82),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,(R u127 Z3062 127),Z3879⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4530 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1259,(R Z5662 u96 96),Z1259,Z1259⟩,⟨Z2340,(R (R (R Z7197 u18 18) u44 44) u82 82),Z2340,Z2340⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z421 1),Z4901,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1515,(R Z6084 u44 44),Z1515,Z1515⟩,⟨(R u113 Z2634 113),Z7444,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3465⟩,⟨⟨(R u15 Z620 15),(R Z5120 u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1828,(R Z6721 u68 68),Z1828,Z1828⟩,(R u88 Z2900 88),Z3722⟩,⟨⟨(R u79 Z750 79),(R Z5381 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2107,(R Z6996 u44 44),Z2107,Z2107⟩,Z3124,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4258 u86 86) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5463 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2157 u44 44),(R (R Z7052 u18 18) u82 82),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3191⟩,⟨⟨(R Z272 u38 38),(R Z4737 u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1366 u28 28),(R (R Z5737 u96 96) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2384,(R (R (R Z7245 u18 18) u82 82) u116 116),Z2384,Z2384⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z478,(R Z4976 u90 90),Z478,Z478⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6210 u18 18) u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2738 113),Z7739,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3578⟩,⟨⟨Z690,(R Z5173 u106 106),Z690,Z690⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R (R Z6760 u18 18) u68 68) u82 82),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,Z2975,Z3799⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4326 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1064,(R (R Z5537 u90 90) u96 96),Z1064,Z1064⟩,⟨Z2230,Z7141,Z2230,Z2230⟩,Z3215⟩,⟨⟨(R u79 Z331 79),(R (R Z4785 u86 86) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1479,(R Z5818 u106 106),Z1479,Z1479⟩,⟨(R u113 Z2526 113),(R (R (R Z7269 u18 18) u82 82) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3351⟩,⟨⟨(R u15 Z525 15),Z5035,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1734 u38 38),Z6408,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u102 Z2796 102),(R Z7794 u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3637⟩,⟨⟨Z711,(R (R (R Z5333 u86 86) u90 90) u106 106),Z711,Z711⟩,⟨Z1989,(R Z6870 u68 68),Z1989,Z1989⟩,Z3018,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4513 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),(R Z5586 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2294 u106 106) u112 112),(R (R (R Z7179 u18 18) u82 82) u83 83),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u88 Z382 88),(R (R Z4852 u96 96) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1503,(R Z5972 u68 68),Z1503,Z1503⟩,⟨(R u49 Z2547 49),(R (R Z7292 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3418⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5087 u86 86),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1800,Z6608,Z1800,Z1800⟩,(R u127 Z2852 127),Z3684⟩,⟨⟨(R u15 Z731 15),(R (R Z5365 u86 86) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R (R (R Z6912 u18 18) u44 44) u82 82),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,Z3073,Z3885⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4542 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1280,(R Z5709 u96 96),Z1280,Z1280⟩,⟨Z2344,(R (R Z7201 u18 18) u82 82),Z2344,Z2344⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z434 65),Z4911,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1519,(R Z6152 u44 44),Z1519,Z1519⟩,⟨Z2658,Z7586,Z2658,Z2658⟩,Z3505⟩,⟨⟨(R u79 Z645 79),Z5135,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 Z1849 104),(R (R (R Z6731 u18 18) u68 68) u82 82),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u49 Z2920 49),Z3756⟩,⟨⟨(R u79 Z757 79),(R (R Z5401 u86 86) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2128,(R Z7022 u44 44),Z2128,Z2128⟩,(R u63 Z3138 63),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4269 u86 86) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5510 u90 90) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2189,Z7118,Z2189,Z2189⟩,Z3197⟩,⟨⟨(R u102 Z288 102),Z4741,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5745 u96 96),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7249 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z486,(R Z4991 u96 96),Z486,Z486⟩,⟨(R Z1630 u24 24),(R (R (R Z6216 u18 18) u44 44) u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2745 113),Z7758,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3595⟩,⟨⟨Z695,Z5186,Z695,Z695⟩,⟨(R u102 Z1960 102),(R Z6782 u68 68),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2984,Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4378 u90 90) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u86 86),(R (R Z5544 u90 90) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2238,(R Z7160 u116 116),Z2238,Z2238⟩,Z3219⟩,⟨⟨(R u79 Z343 79),(R (R Z4792 u86 86) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1483,(R Z5844 u106 106),Z1483,Z1483⟩,⟨(R u113 Z2531 113),(R (R (R Z7280 u18 18) u82 82) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3359⟩,⟨⟨(R u79 Z544 79),(R Z5041 u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u102 Z1750 102),Z6512,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u63 Z2811 63),(R Z7836 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3644⟩,⟨⟨Z715,(R (R Z5338 u86 86) u90 90),Z715,Z715⟩,⟨(R u104 Z2004 104),(R (R Z6881 u68 68) u116 116),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u63 Z3037 63),Z3863⟩⟩,⟨⟨⟨Z154,(R Z4521 u96 96),Z154,Z154⟩,⟨(R u88 Z1165 88),(R Z5605 u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2303,(R (R (R (R Z7185 u18 18) u82 82) u83 83) u116 116),Z2303,Z2303⟩,(R u63 Z3241 63)⟩,⟨⟨(R u104 Z394 104),(R Z4857 u96 96),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1507,(R Z5996 u68 68),Z1507,Z1507⟩,⟨(R u113 Z2575 113),(R (R Z7365 u44 44) u83 83),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3452⟩,⟨⟨(R u92 Z594 92),(R (R Z5104 u90 90) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1812,Z6668,Z1812,Z1812⟩,Z2870,Z3701⟩,⟨⟨(R u79 Z742 79),(R (R Z5370 u86 86) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2083,(R (R Z6916 u18 18) u82 82),Z2083,Z2083⟩,(R (R Z3096 u28 28) u44 44),Z4002⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4550 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1286 u90 90),(R Z5715 u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u48 Z2349 48),(R (R Z7219 u18 18) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u65 Z446 65),Z4920,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z6172 u18 18) u82 82) u83 83),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R Z2670 u20 20),(R Z7692 u44 44),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3525⟩,⟨⟨(R u79 Z656 79),(R Z5140 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1885,(R Z6742 u68 68),Z1885,Z1885⟩,(R u113 Z2940 113),Z3761⟩,⟨⟨(R u15 Z761 15),(R Z5417 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2134 u106 106),(R (R (R Z7037 u18 18) u82 82) u83 83),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3153 127),(R Z4145 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4158,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z766 15),(R Z5429 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2144,(R (R Z7044 u18 18) u82 82),Z2144,Z2144⟩,(R u127 Z3165 127)⟩,⟨⟨Z244,(R Z4654 u106 106),Z244,Z244⟩,⟨Z1307,(R Z5729 u96 96),Z1307,Z1307⟩,⟨(R u48 Z2360 48),(R (R Z7226 u18 18) u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z455,(R (R Z4945 u86 86) u106 106),Z455,Z455⟩,⟨Z1553,(R (R Z6190 u18 18) u82 82),Z1553,Z1553⟩,⟨(R u49 Z2707 49),Z7722,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3542⟩,⟨⟨Z669,(R Z5146 u96 96),Z669,Z669⟩,⟨(R Z1896 u38 38),(R (R (R Z6749 u18 18) u68 68) u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u113 Z2953 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4286 u86 86) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),(R Z5529 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2215 u47 47),Z7128,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3208⟩,⟨⟨(R u15 Z305 15),Z4749,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1447,Z5763,Z1447,Z1447⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R (R Z7255 u18 18) u82 82),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,Z3321⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z5006 u96 96),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6226 u18 18) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2768,Z7764,Z2768,Z2768⟩,Z3617⟩,⟨⟨Z704,(R Z5319 u86 86),Z704,Z704⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6830 u68 68),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z2992,Z3829⟩⟩,⟨⟨⟨Z88,(R Z4428 u96 96),Z88,Z88⟩,⟨Z1096,(R Z5564 u90 90),Z1096,Z1096⟩,⟨Z2278,(R Z7167 u116 116),Z2278,Z2278⟩,Z3224⟩,⟨⟨Z354,(R (R Z4819 u90 90) u106 106),Z354,Z354⟩,⟨Z1495,(R (R Z5886 u18 18) u82 82),Z1495,Z1495⟩,⟨(R u113 Z2538 113),(R (R (R Z7285 u18 18) u44 44) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3392⟩,⟨⟨(R u79 Z556 79),(R (R Z5074 u86 86) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1770,Z6548,Z1770,Z1770⟩,⟨(R u127 Z2834 127),(R Z7845 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3663⟩,⟨⟨Z720,(R (R Z5352 u86 86) u96 96),Z720,Z720⟩,⟨Z2015,(R (R (R Z6901 u18 18) u82 82) u83 83),Z2015,Z2015⟩,(R u127 Z3056 127),Z3874⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4526 u96 96) u106 106),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5658 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2319 u47 47),(R (R Z7192 u18 18) u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u1 Z411 1),(R Z4886 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1512,(R (R Z6034 u18 18) u82 82),Z1512,Z1512⟩,⟨(R u49 Z2609 49),Z7435,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3462⟩,⟨⟨(R u92 Z610 92),(R Z5113 u90 90),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1818,(R Z6688 u44 44),Z1818,Z1818⟩,(R (R Z2885 u24 24) u40 40),Z3718⟩,⟨⟨(R u79 Z747 79),(R Z5377 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2096,Z6991,Z2096,Z2096⟩,(R u92 Z3113 92),(R Z4022 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4186,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),(R (R Z5457 u96 96) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2154,(R (R Z7049 u18 18) u82 82),Z2154,Z2154⟩,Z3182⟩,⟨⟨Z261,Z4730,Z261,Z261⟩,⟨Z1355,(R (R Z5733 u96 96) u106 106),Z1355,Z1355⟩,⟨(R Z2373 u38 38),(R (R Z7242 u18 18) u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u63 Z3271 63)⟩,⟨⟨Z471,(R (R Z4968 u90 90) u96 96),Z471,Z471⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6200 u18 18) u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2727 113),Z7729,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3570⟩,⟨⟨Z686,Z5155,Z686,Z686⟩,⟨Z1923,(R (R (R Z6755 u18 18) u68 68) u82 82),Z1923,Z1923⟩,Z2961,Z3774⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4306 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1048,(R (R Z5534 u90 90) u96 96),Z1048,Z1048⟩,⟨Z2223,(R Z7134 u116 116),Z2223,Z2223⟩,Z3212⟩,⟨⟨(R u15 Z318 15),(R Z4757 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1470,(R Z5773 u106 106),Z1470,Z1470⟩,⟨(R u49 Z2518 49),(R (R Z7263 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3326⟩,⟨⟨(R u15 Z513 15),(R Z5011 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6264 u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2781,(R Z7782 u44 44),Z2781,Z2781⟩,Z3632⟩,⟨⟨Z708,(R (R (R Z5329 u86 86) u90 90) u96 96),Z708,Z708⟩,⟨(R u102 Z1970 102),(R Z6846 u68 68),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R (R Z3015 u90 90) u106 106),Z3842⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4486 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,(R (R Z5571 u90 90) u106 106),Z1129,Z1129⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R (R Z7175 u18 18) u82 82) u83 83),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3228⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4838 u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1500,(R Z5934 u44 44),Z1500,Z1500⟩,⟨(R u49 Z2543 49),(R (R Z7289 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3399⟩,⟨⟨Z567,(R (R Z5081 u86 86) u106 106),Z567,Z567⟩,⟨Z1796,Z6572,Z1796,Z1796⟩,⟨(R u127 Z2847 127),(R Z7852 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3670⟩,⟨⟨(R u15 Z726 15),(R Z5361 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z6907 u18 18) u82 82),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u127 Z3063 127),Z3880⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4532 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1260,Z5686,Z1260,Z1260⟩,⟨Z2341,(R (R Z7198 u18 18) u82 82),Z2341,Z2341⟩,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z423 1),(R Z4905 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1516,(R (R Z6102 u18 18) u82 82),Z1516,Z1516⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z7450 u116 116),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3467⟩,⟨⟨(R u15 Z621 15),(R Z5127 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1834,(R Z6722 u68 68),Z1834,Z1834⟩,(R u104 (R u88 Z2901 88) 104),Z3733⟩,⟨⟨(R u79 Z751 79),(R (R Z5390 u86 86) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2108,(R Z6998 u116 116),Z2108,Z2108⟩,(R u63 Z3127 63),(R Z4058 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4259 u86 86) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5472,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2158 u44 44),(R Z7057 u83 83),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3194⟩,⟨⟨Z275,Z4738,Z275,Z275⟩,⟨(R u92 Z1370 92),(R Z5740 u96 96),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u102 Z2394 102),(R (R Z7246 u18 18) u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3291 127)⟩,⟨⟨Z481,(R Z4980 u96 96),Z481,Z481⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z6212 u18 18) u82 82),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2739 113),(R Z7754 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3589⟩,⟨⟨Z691,(R Z5175 u106 106),Z691,Z691⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R (R (R Z6761 u18 18) u68 68) u82 82) u116 116),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z2977,Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4328 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u86 86),(R (R Z5539 u90 90) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2235,(R Z7142 u116 116),Z2235,Z2235⟩,Z3216⟩,⟨⟨(R u79 Z335 79),(R (R Z4788 u86 86) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1480,(R Z5822 u106 106),Z1480,Z1480⟩,⟨(R u113 Z2527 113),(R (R Z7271 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3352⟩,⟨⟨(R u15 Z531 15),(R Z5037 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1735 u38 38),(R Z6432 u44 44),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2801 u86 86),(R Z7811 u44 44),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3639⟩,⟨⟨Z712,(R (R Z5334 u86 86) u90 90),Z712,Z712⟩,⟨Z1990,(R Z6873 u68 68),Z1990,Z1990⟩,(R u63 Z3024 63),Z3858⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4514 u96 96),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1154 u24 24),(R Z5598 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2295,(R (R (R Z7180 u18 18) u82 82) u83 83),Z2295,Z2295⟩,(R u63 Z3234 63)⟩,⟨⟨(R u104 Z383 104),(R Z4853 u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1504,(R Z5980 u68 68),Z1504,Z1504⟩,⟨(R u49 Z2549 49),(R Z7296 u83 83),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3420⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z5091 u96 96),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1808,(R Z6612 u44 44),Z1808,Z1808⟩,Z2855,Z3686⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5366 u86 86) u96 96) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R (R Z6913 u18 18) u82 82),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,Z3082,(R Z3930 u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4544 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1282 u90 90),(R (R Z5710 u96 96) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2345,(R (R Z7216 u18 18) u82 82),Z2345,Z2345⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z437 65),Z4913,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1520,Z6168,Z1520,Z1520⟩,⟨Z2661,(R Z7626 u44 44),Z2661,Z2661⟩,Z3506⟩,⟨⟨(R u79 Z646 79),Z5136,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 Z1855 104),(R Z6737 u68 68),(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u49 Z2921 49),Z3758⟩,⟨⟨Z758,(R (R Z5402 u86 86) u106 106),Z758,Z758⟩,⟨(R Z2130 u106 106),(R Z7027 u44 44),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3140 63),(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4270 u86 86) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,(R (R Z5514 u90 90) u106 106),Z935,Z935⟩,⟨Z2203,(R Z7123 u44 44),Z2203,Z2203⟩,Z3198⟩,⟨⟨(R u102 Z291 102),(R Z4744 u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5746 u96 96),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7251 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3317⟩,⟨⟨Z496,Z4999,Z496,Z496⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z6218 u18 18) u82 82),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2750,(R Z7759 u44 44),Z2750,Z2750⟩,Z3613⟩,⟨⟨Z696,Z5190,Z696,Z696⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6783 u68 68),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,Z2985,Z3817⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4379 u90 90) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,(R Z5548 u90 90),Z1075,Z1075⟩,⟨Z2240,Z7162,Z2240,Z2240⟩,Z3220⟩,⟨⟨(R u79 Z344 79),(R Z4802 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1490,(R Z5845 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2533 113),(R (R Z7281 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3372⟩,⟨⟨(R u79 Z545 79),Z5044,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u102 Z1751 102),Z6518,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u63 Z2814 63),(R Z7837 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3647⟩,⟨⟨Z716,(R (R Z5339 u86 86) u90 90),Z716,Z716⟩,⟨(R u104 Z2006 104),(R (R Z6884 u18 18) u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u127 Z3045 127),Z3864⟩⟩,⟨⟨⟨Z159,(R Z4522 u96 96),Z159,Z159⟩,⟨(R Z1181 u83 83),(R Z5633 u106 106),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2304,(R (R (R Z7186 u18 18) u82 82) u83 83),Z2304,Z2304⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4858 u96 96),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1508,(R Z6000 u68 68),Z1508,Z1508⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7366 u83 83),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3455⟩,⟨⟨Z595,(R Z5105 u90 90),Z595,Z595⟩,⟨Z1813,Z6672,Z1813,Z1813⟩,(R Z2880 u40 40),Z3703⟩,⟨⟨(R u79 Z743 79),(R (R Z5371 u86 86) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2084,(R Z6921 u83 83),Z2084,Z2084⟩,(R (R Z3097 u28 28) u44 44),(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4552 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,(R Z5716 u96 96),Z1287,Z1287⟩,⟨(R u48 Z2351 48),(R (R (R Z7222 u18 18) u44 44) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z4938 u86 86) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6174 u18 18) u82 82),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2671 u20 20),Z7693,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3528⟩,⟨⟨(R u79 Z657 79),(R (R Z5141 u96 96) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1886,(R (R Z6743 u44 44) u68 68),Z1886,Z1886⟩,(R u113 Z2943 113),Z3762⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5419 u90 90),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2135,(R (R Z7038 u18 18) u82 82),Z2135,Z2135⟩,(R u127 Z3154 127),(R Z4146 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4162 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z5443 u96 96),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2145,(R (R Z7045 u18 18) u82 82),Z2145,Z2145⟩,(R u127 Z3166 127)⟩,⟨⟨Z247,Z4698,Z247,Z247⟩,⟨(R (R Z1312 u18 18) u28 28),(R Z5730 u96 96),(R (R Z1312 u18 18) u28 28),(R (R Z1312 u18 18) u28 28)⟩,⟨(R u48 Z2361 48),(R (R Z7238 u18 18) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u63 Z3268 63)⟩,⟨⟨Z459,(R Z4947 u86 86),Z459,Z459⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6192 u18 18) u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2712 49),(R Z7723 u44 44),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3553⟩,⟨⟨Z671,(R Z5147 u96 96),Z671,Z671⟩,⟨(R u102 Z1899 102),(R (R (R Z6751 u18 18) u68 68) u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u113 Z2955 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4290 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5530 u90 90),Z1023,Z1023⟩,⟨Z2217,Z7131,Z2217,Z2217⟩,Z3209⟩,⟨⟨(R u15 Z308 15),Z4750,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1452,(R Z5769 u106 106),Z1452,Z1452⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R (R Z7256 u18 18) u82 82),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,Z3323⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5007 u96 96),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6228 u18 18) u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2774 u38 38),Z7765,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3618⟩,⟨⟨Z705,(R (R Z5320 u86 86) u106 106),Z705,Z705⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z6834 u44 44) u68 68),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,Z3002,Z3830⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4466,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5566 u90 90) u106 106),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2288,Z7169,Z2288,Z2288⟩,Z3225⟩,⟨⟨Z364,(R Z4820 u90 90),Z364,Z364⟩,⟨Z1496,Z5902,Z1496,Z1496⟩,⟨(R u113 Z2540 113),(R (R (R Z7286 u18 18) u44 44) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3394⟩,⟨⟨(R u79 Z557 79),(R Z5076 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1782,(R Z6552 u44 44),Z1782,Z1782⟩,⟨(R u127 Z2837 127),(R Z7848 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3665⟩,⟨⟨Z721,(R Z5353 u86 86),Z721,Z721⟩,⟨Z2016,(R (R Z6902 u18 18) u82 82),Z2016,Z2016⟩,(R u127 Z3057 127),Z3875⟩⟩,⟨⟨⟨Z194,(R (R Z4527 u96 96) u106 106),Z194,Z194⟩,⟨Z1235,(R Z5660 u96 96),Z1235,Z1235⟩,⟨Z2327,(R (R Z7193 u18 18) u82 82),Z2327,Z2327⟩,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z414 1),(R Z4888 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1513,(R (R Z6036 u18 18) u82 82),Z1513,Z1513⟩,⟨(R u49 Z2610 49),(R Z7441 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3463⟩,⟨⟨(R Z613 u68 68),(R Z5114 u90 90),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1821,(R Z6713 u68 68),Z1821,Z1821⟩,(R u88 Z2889 88),Z3719⟩,⟨⟨(R u79 Z748 79),(R Z5379 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2099,Z6992,Z2099,Z2099⟩,(R u92 Z3116 92),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4254 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z789 79),(R Z5461 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2155,(R (R (R Z7050 u18 18) u82 82) u116 116),Z2155,Z2155⟩,Z3188⟩,⟨⟨(R Z269 u38 38),Z4733,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1356,(R (R Z5735 u96 96) u106 106),Z1356,Z1356⟩,⟨(R u102 Z2382 102),(R (R (R Z7243 u18 18) u44 44) u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z472,(R Z4969 u90 90),Z472,Z472⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6202 u18 18) u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2731 113),(R Z7730 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3572⟩,⟨⟨Z688,Z5156,Z688,Z688⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R (R Z6758 u18 18) u68 68) u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z2965,Z3793⟩⟩,⟨⟨⟨Z35,(R Z4310 u86 86),Z35,Z35⟩,⟨Z1049,(R (R (R Z5535 u90 90) u96 96) u106 106),Z1049,Z1049⟩,⟨Z2224,Z7136,Z2224,Z2224⟩,Z3213⟩,⟨⟨(R u15 Z320 15),(R Z4761 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1471,Z5781,Z1471,Z1471⟩,⟨(R u49 Z2524 49),(R (R Z7264 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3327⟩,⟨⟨(R u15 Z518 15),(R Z5014 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6272 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2787 102),(R (R Z7788 u44 44) u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3633⟩,⟨⟨Z709,(R (R Z5330 u86 86) u90 90),Z709,Z709⟩,⟨(R u102 Z1975 102),(R Z6854 u68 68),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R (R Z3016 u90 90) u106 106),Z3847⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4502,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1141,(R Z5580 u90 90),Z1141,Z1141⟩,⟨(R Z2292 u106 106),(R (R (R Z7177 u18 18) u82 82) u83 83),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3229⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4849 u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1501,(R (R (R Z5962 u18 18) u68 68) u82 82),Z1501,Z1501⟩,⟨(R u49 Z2544 49),(R (R (R Z7290 u18 18) u82 82) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3412⟩,⟨⟨Z576,(R Z5085 u86 86),Z576,Z576⟩,⟨Z1797,Z6580,Z1797,Z1797⟩,(R u127 Z2849 127),Z3680⟩,⟨⟨(R u15 Z727 15),(R Z5362 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z6908 u18 18) u82 82),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,Z3068,Z3881⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4534 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1273,(R Z5688 u106 106),Z1273,Z1273⟩,⟨Z2342,(R (R (R Z7199 u18 18) u82 82) u116 116),Z2342,Z2342⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z424 1),Z4908,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1517,(R (R Z6104 u18 18) u82 82),Z1517,Z1517⟩,⟨Z2652,(R Z7458 u116 116),Z2652,Z2652⟩,Z3498⟩,⟨⟨(R u15 Z622 15),Z5128,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 Z1845 104),(R (R Z6726 u44 44) u68 68),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u104 (R u88 Z2905 88) 104),Z3735⟩,⟨⟨(R u79 Z752 79),(R (R Z5398 u86 86) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2122,(R Z7004 u44 44),Z2122,Z2122⟩,(R u63 Z3128 63),(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4262 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5489 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2159 u44 44),(R Z7059 u83 83),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3195⟩,⟨⟨(R u102 Z282 102),Z4739,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u92 Z1371 92),(R Z5742 u96 96),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z7247 u18 18) u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,(R u127 Z3292 127)⟩,⟨⟨Z483,Z4988,Z483,Z483⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R (R Z6213 u18 18) u44 44) u82 82),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2743 113),Z7755,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3591⟩,⟨⟨Z693,(R Z5176 u106 106),Z693,Z693⟩,⟨(R u102 Z1955 102),(R (R (R Z6762 u18 18) u68 68) u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z2978,Z3811⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4374 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1071 u86 86),(R (R Z5540 u90 90) u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2236,(R Z7158 u44 44),Z2236,Z2236⟩,Z3217⟩,⟨⟨(R u79 Z340 79),(R Z4789 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1481,(R Z5838 u106 106),Z1481,Z1481⟩,⟨(R u113 Z2529 113),(R (R (R Z7278 u18 18) u44 44) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3353⟩,⟨⟨(R u79 Z539 79),(R Z5039 u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1736,Z6496,Z1736,Z1736⟩,⟨Z2806,(R Z7833 u44 44),Z2806,Z2806⟩,Z3641⟩,⟨⟨Z713,(R (R Z5335 u86 86) u90 90),Z713,Z713⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z6874 u44 44) u68 68),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u63 Z3025 63),Z3860⟩⟩,⟨⟨⟨Z146,(R Z4515 u96 96),Z146,Z146⟩,⟨(R u88 Z1158 88),(R Z5600 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2300,(R (R (R (R Z7183 u18 18) u44 44) u82 82) u83 83),Z2300,Z2300⟩,(R u63 Z3237 63)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4854 u96 96),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1505,(R Z5986 u68 68),Z1505,Z1505⟩,⟨(R u113 Z2572 113),(R Z7344 u83 83),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3434⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z5092,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1809,Z6628,Z1809,Z1809⟩,Z2859,Z3688⟩,⟨⟨(R u15 Z735 15),(R (R Z5367 u86 86) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R (R Z6914 u18 18) u82 82) u116 116),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R (R Z3094 u28 28) u44 44),Z3978⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4546 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1283 u90 90),(R Z5712 u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2347,(R (R Z7217 u18 18) u82 82),Z2347,Z2347⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z440 65),Z4918,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1536,(R (R (R Z6169 u18 18) u82 82) u83 83),Z1536,Z1536⟩,⟨Z2664,Z7688,Z2664,Z2664⟩,Z3517⟩,⟨⟨(R u79 Z647 79),Z5137,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6738 u68 68),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,(R u49 Z2927 49),Z3759⟩,⟨⟨(R u15 Z759 15),(R Z5410 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2131 u106 106),(R (R Z7028 u44 44) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3151 127),(R Z4134 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4271 u86 86) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z937,(R Z5515 u90 90),Z937,Z937⟩,⟨Z2204,Z7124,Z2204,Z2204⟩,Z3199⟩,⟨⟨(R Z294 u86 86),Z4745,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u92 Z1430 92),(R Z5750 u96 96),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R (R (R Z7252 u18 18) u44 44) u82 82),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,Z3318⟩,⟨⟨(R Z506 u90 90),(R Z5002 u96 96),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1659,(R (R Z6220 u18 18) u82 82),Z1659,Z1659⟩,⟨Z2753,(R (R Z7760 u44 44) u116 116),Z2753,Z2753⟩,Z3614⟩,⟨⟨Z697,(R (R Z5313 u86 86) u90 90),Z697,Z697⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6784 u68 68),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,Z2986,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4380 u90 90) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1084,(R Z5549 u90 90),Z1084,Z1084⟩,⟨Z2241,(R Z7163 u44 44),Z2241,Z2241⟩,Z3221⟩,⟨⟨(R u79 Z346 79),(R Z4813 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1491,(R Z5846 u106 106),Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R (R Z7282 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3375⟩,⟨⟨(R u79 Z550 79),Z5048,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 Z1757 102),(R Z6522 u116 116),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u63 Z2815 63),Z7839,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3649⟩,⟨⟨Z717,(R (R Z5341 u86 86) u96 96),Z717,Z717⟩,⟨(R u104 Z2007 104),Z6891,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u127 Z3049 127),Z3866⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4523 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5653 u96 96),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2312,(R (R (R Z7187 u18 18) u82 82) u83 83),Z2312,Z2312⟩,(R u127 Z3248 127)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4861 u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1509,(R Z6008 u68 68),Z1509,Z1509⟩,⟨Z2594,(R Z7368 u83 83),Z2594,Z2594⟩,Z3456⟩,⟨⟨(R u92 Z601 92),(R Z5107 u90 90),(R u92 Z601 92),(R u92 Z601 92)⟩,⟨Z1814,(R Z6676 u44 44),Z1814,Z1814⟩,(R (R Z2882 u24 24) u40 40),Z3708⟩,⟨⟨(R u79 Z744 79),(R (R Z5372 u86 86) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2087,Z6960,Z2087,Z2087⟩,(R u92 Z3101 92),(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4558,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1294,(R (R Z5725 u96 96) u106 106),Z1294,Z1294⟩,⟨(R u48 Z2352 48),(R (R Z7223 u18 18) u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3264⟩,⟨⟨(R u65 Z449 65),(R Z4939 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z6176 u18 18) u82 82),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2700,(R Z7694 u116 116),Z2700,Z2700⟩,Z3531⟩,⟨⟨(R u79 Z658 79),(R Z5142 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1891,(R Z6744 u68 68),Z1891,Z1891⟩,(R u113 Z2946 113),Z3763⟩,⟨⟨(R u15 Z763 15),(R (R Z5420 u90 90) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2141,(R (R Z7040 u18 18) u82 82),Z2141,Z2141⟩,(R u127 Z3162 127),(R Z4147 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27139 ok27139)
